import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s30932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 936856480001851428) (lf 57349)) (node (lf 1035927981061849222) (lf 7379382255796850196496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 113254932529192) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 882780298318807048) (lf 7315726437) (lf 7315726437))) (node (node (lf 684626317392527492) (lf 3490127) (lf 6936768498711723900970) (lf 684626317392527492)) (node (lf 61026184060967) (lf 7822320286348798918672) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510062301381) (lf 8264961099116549947444) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726093) (lf 8707800026287440527368) (lf 15906726093) (lf 15906726093))) (node (node (lf 5436219409) (lf 89619861667856) (lf 9002857882564526833714) (lf 5436219409)) (node (lf 16443220149) (lf 9371954879332323426328) (lf 16443220149) (lf 16443220149)) (node (lf 64327135043605) (lf 122607358050316) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798452) (lf 1153019369732063244) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3959660571) (lf 139648916504604) (lf 3959660571) (lf 3959660571)) (node (lf 4094009373) (lf 900822184887795740) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 950373881993625642) (lf 1827019) (lf 1827019)) (node (lf 141304224719037) (lf 9445525680646158417940) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1335435) (lf 3326251) (lf 7674611237864660615206) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 927820693310242832) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13490512007) (lf 1144037459110920232) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 792708304429416456) (lf 1892455) (lf 1892455))) (node (node (lf 24740957921293) (lf 3318163) (lf 9445579735936314867754) (lf 24740957921293)) (node (lf 1450033) (lf 9371954874934276915216) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 9298167919530025418806) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 1152999578522468364) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 774708756306296856) (lf 8560172059089269456956) (lf 7748434236364146507923)) (node (lf 16577388711) (lf 98959536488476) (lf 16577388711) (lf 16577388711)) (node (lf 679959) (lf 950363984509779982) (lf 679959) (lf 679959)) (node (lf 8523800691) (lf 1062963868517138444) (lf 8523800691) (lf 8523800691))) (node (node (lf 4228112399) (lf 123156241842222) (lf 4228112399) (lf 4228112399)) (node (lf 4228341815) (lf 1135019264605519900) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 1071979318672736304) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711701987074490430) (lf 765703198936973348) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 7231925408891845099558) (lf 13221568645)) (node (lf 59926403964965) (lf 900799095143464976) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013061) (lf 8264979109117012951084) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282128667113555558440) (lf 9002758780282980319240) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43433863667727) (lf 3342697) (lf 8560090987698906873904) (lf 43433863667727)) (node (lf 92487031301390908245950482) (lf 6346391613663047041048) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388905489) (lf 9371954907919625748556) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248936113) (lf 134148203511820) (lf 17248936113) (lf 17248936113))) (node (node (lf 117110136316053) (lf 1008913529116033048) (lf 9003056047545201262654) (lf 117110136316053)) (node (lf 94905178124558541550600218) (lf 927836086473162780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 116010422517796) (lf 2023623) (lf 2023623)) (node (lf 2105589) (lf 8560054940210190172174) (lf 2105589) (lf 2105589))) (node (node (lf 237585) (lf 1008908582051905594) (lf 237585) (lf 237585)) (node (lf 69823216672799) (lf 1008893184392364062) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 1044957721847988286) (lf 1843423) (lf 1843423)) (node (lf 17249067261) (lf 1044928579017981988) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1122313) (lf 3547567) (lf 9445588740936546369574) (lf 1122313)) (node (lf 103915728511147) (lf 1143993478645399568) (lf 103915728511147) (lf 103915728511147)) (node (lf 15772262603) (lf 1008905279020367918) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 8560090965708674318344) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854093) (lf 3416479) (lf 8560172052492199690288) (lf 26939175854093)) (node (lf 29140480991253) (lf 837753097467314200) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206733) (lf 1004406080123928584) (lf 15101206733) (lf 15101206733)) (node (lf 1153052362061512880) (lf 1044928579017981964) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 10671546515) (lf 109962102112284) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 837768490630152220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272217) (lf 1004399485067329574) (lf 15101272217) (lf 15101272217)) (node (lf 17114816755) (lf 846758097832935444) (lf 17114816755) (lf 17114816755))) (node (node (lf 88255274414894044227608610) (lf 1008922875703066708) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8657559601) (lf 9371765731446508404766) (lf 8657559601) (lf 8657559601)) (node (lf 106994141370981130044981282) (lf 1099005867393450088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 1098976173398310948) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 1062963868517138468) (lf 548883)) (node (lf 26940786663433) (lf 8264825971336519286800) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377247941) (lf 1008905279020367912) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 1152996279987568648) (lf 7852630117) (lf 7852630117))) (node (node (lf 900803498022609030) (lf 3342673) (lf 8707655929791062081578) (lf 900803498022609030)) (node (lf 34637770743847) (lf 7600977371862391160848) (lf 34637770743847) (lf 34637770743847)) (node (lf 990906280989769924) (lf 8265060178308352278580) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15906676941) (lf 8707908112678497615880) (lf 15906676941) (lf 15906676941))) (node (node (lf 114910844559497) (lf 1008885487810928656) (lf 9445588747533616136242) (lf 114910844559497)) (node (lf 34638307680295) (lf 810734797835190300) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771093) (lf 122608297689100) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662517) (lf 1044938474622779404) (lf 16443662517) (lf 16443662517))) (node (node (lf 10671579275) (lf 1008913529518686238) (lf 10671579275) (lf 10671579275)) (node (lf 68723570810909) (lf 1008908577555300380) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056403) (lf 1071972721200316458) (lf 2056403) (lf 2056403)) (node (lf 139104664527037) (lf 9445534687845413175316) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 6567833615037838524454) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 1143993478645252112) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1646665) (lf 918828887084220460) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1044909887320260616) (lf 16040927463) (lf 16040927463))) (node (node (lf 80999653353768227677749252) (lf 3473761) (lf 8560172049193664806954) (lf 80999653353768227677749252)) (node (lf 26941189333009) (lf 83565970948120) (lf 26941189333009) (lf 26941189333009)) (node (lf 8191291231262545068174) (lf 9298167921729048674362) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 846758097832804364) (lf 16040943823) (lf 16040943823))) (node (node (lf 46731190542357) (lf 810737553325326360) (lf 8560226102284798001212) (lf 46731190542357)) (node (lf 12282405017) (lf 112155286634524) (lf 12282405017) (lf 12282405017)) (node (lf 103367511432038938879508502) (lf 116008409137172) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2089207) (lf 1099005860212703244) (lf 2089207) (lf 2089207))) (node (node (lf 999903581552459918) (lf 927848737702264884) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 1135020364117164060) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 1004407182454145074) (lf 8389369885) (lf 8389369885)) (node (lf 141304358887615) (lf 882796790993436708) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2617319431) (lf 3473719) (lf 9445534697741017825318) (lf 2617319431)) (node (lf 33538393350181) (lf 1134986279256391696) (lf 33538393350181) (lf 33538393350181)) (node (lf 119310502109321) (lf 9371846803936382615596) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908967) (lf 7010528434717234380808) (lf 1908967) (lf 1908967))) (node (node (lf 87420906365063) (lf 3342701) (lf 7010609521500759752752) (lf 87420906365063)) (node (lf 133603213615283) (lf 7600770210677578252312) (lf 133603213615283) (lf 133603213615283)) (node (lf 12396644407632368042000) (lf 9298167936022699835476) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906709681) (lf 846767993437601804) (lf 15906709681) (lf 15906709681))) (node (node (lf 954862087250813074) (lf 107212987154460) (lf 9445795923012080205892) (lf 954862087250813074)) (node (lf 138001528627387) (lf 1144008871808172060) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288981) (lf 122608297689124) (lf 6510288981) (lf 6510288981)) (node (lf 2105577) (lf 7010609502809062080526) (lf 2105577) (lf 2105577))) (node (node (lf 794649) (lf 918844288233209928) (lf 794649) (lf 794649)) (node (lf 140200551866527) (lf 9297933719155262193694) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 1099000917376532542) (lf 1843297) (lf 1843297)) (node (lf 17249067233) (lf 846773490995822628) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 40134926082057) (lf 3293509) (lf 8560226090190170095654) (lf 40134926082057)) (node (lf 103365905588394) (lf 7600869285471334072336) (lf 103365905588394) (lf 103365905588394)) (node (lf 8634004080183119200394) (lf 1008908577555300398) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 7674692286165279014920) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 3383707) (lf 8707800048277673082928) (lf 44531361898505)) (node (lf 64325524299813) (lf 8264952076524132401176) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709085524113) (lf 1004417075240370184) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846332147) (lf 801737494051029004) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 113254932439068) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 954862082686615580) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 1044951123167608870) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 1153002877057531924) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368103) (lf 1135030264486920288) (lf 1368103) (lf 1368103)) (node (lf 1441222253663977520) (lf 8265060166213724373022) (lf 1441222253663977520) (lf 1441222253663977520)) (node (lf 1876163) (lf 1153051261945249900) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 936852081955274788) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1153049056546455588) (lf 1204357)) (node (lf 57727649128485) (lf 79167521783824) (lf 57727649128485) (lf 57727649128485)) (node (lf 7822338331541218279556) (lf 918844280247222312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 7674485120582419595272) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885787659) (lf 3473749) (lf 8560090984400371990570) (lf 2885787659)) (node (lf 61027123585067) (lf 9371864802941729341456) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062970472298815684) (lf 9371954894725486215220) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906480301) (lf 9003074032256896827400) (lf 15906480301) (lf 15906480301))) (node (node (lf 114361021636750) (lf 1135014318145765392) (lf 8781695112063214223410) (lf 114361021636750)) (node (lf 11437512784544503480342) (lf 918821190502694940) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134704470204565) (lf 127558314950668) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549813) (lf 1153024867290284044) (lf 16980549813) (lf 16980549813))) (node (node (lf 837756402512576650) (lf 810742501865848876) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100906021037) (lf 927851479636181020) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056347) (lf 1153044111562899498) (lf 2056347) (lf 2056347)) (node (lf 9445872513899808129212) (lf 9002857866071852417044) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 7674638259462424887334) (lf 4630585349)) (node (lf 1053944578863022218) (lf 6641539514444890226704) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729796874249) (lf 1135001672419229740) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 6494001586253917896712) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136196747268) (lf 3162467) (lf 9003056036550084984874) (lf 81000834017453136196747268)) (node (lf 3288702993) (lf 900803493189877784) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 9298077857433082495048) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 96760244764684) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83417800140907063963435012) (lf 878304192119652376) (lf 8707908141265799938108) (lf 83417800140907063963435012)) (node (lf 12215287960) (lf 138546786926620) (lf 12215287960) (lf 12215287960)) (node (lf 2023641) (lf 950362885400789012) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 1153055653616320524) (lf 16577880247) (lf 16577880247))) (node (node (lf 253981) (lf 918841538581725238) (lf 253981) (lf 253981)) (node (lf 8523341871) (lf 1144030862041055260) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1153044112099770418) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 1071947978161569828) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 8560136018197622521894) (lf 11208302727)) (node (lf 59927477755949) (lf 7527046280379342618640) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443769540) (lf 8265069181109560524844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 6936768480020026228744) (lf 15638241481) (lf 15638241481))) (node (node (lf 711647915559436422) (lf 3342703) (lf 8707709976285125509168) (lf 711647915559436422)) (node (lf 8929061901273753084066) (lf 774702701878804504) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027448521) (lf 116009886015530) (lf 14027448521) (lf 14027448521)) (node (lf 17248886993) (lf 1098969576328445964) (lf 17248886993) (lf 17248886993))) (node (node (lf 3691192343) (lf 10939121692) (lf 9445795929609149972560) (lf 3691192343)) (node (lf 105015911276715) (lf 109955994992668) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 127557509644324) (lf 6510288921) (lf 6510288921)) (node (lf 2056315) (lf 8707709957593427836942) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 927853686511222860) (lf 352291) (lf 352291)) (node (lf 1144019321196298398) (lf 1008893184392413214) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1013431976714764496) (lf 1044951125180874820) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17249050849) (lf 1044931877552914468) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 79791760605869320014209030) (lf 3424585) (lf 8781695105466144456742) (lf 79791760605869320014209030)) (node (lf 129754989961386) (lf 9371756716550672252944) (lf 129754989961386) (lf 129754989961386)) (node (lf 44535388872717) (lf 927853678659469358) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 9002857859474782650376) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 3506559) (lf 9003056039848619868208) (lf 26939175837705)) (node (lf 11363716799950764785684) (lf 7822257240352062128152) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728595) (lf 1153037512211431432) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1044931877552914444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 116559171977244) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8389107771) (lf 837769590141796380) (lf 8389107771) (lf 8389107771)) (node (lf 614427) (lf 1153044111294464038) (lf 614427) (lf 614427)) (node (lf 70926889558077) (lf 9445480644649884631060) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 88859811120685952419553314) (lf 1144052854756982908) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 810742494416699432) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1153055659991761012) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 1098981670956531748) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 6494019617145101828134) (lf 1204359)) (node (lf 32438747504683) (lf 819734300642738192) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630279) (lf 1008918473160097832) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 8707529810309797806088) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3424599) (lf 7674692304856976687146) (lf 13624270987)) (node (lf 61027123585039) (lf 8265096187314162008080) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929465358) (lf 7600977392753112088630) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 792711602964119564) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 83567380234264) (lf 8560145037491505184828) (lf 3422724115)) (node (lf 16577388723) (lf 1134993975837704220) (lf 16577388723) (lf 16577388723)) (node (lf 9002984002601856041108) (lf 140752454680588) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 1071964470836232204) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 4093878285) (lf 1135014320024813612) (lf 4093878285) (lf 4093878285)) (node (lf 138551150198964) (lf 1144024264971190300) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510321741) (lf 1004407182319927344) (lf 6510321741) (lf 6510321741)) (node (lf 70927023726655) (lf 9445588731040941719572) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 9002803832771928522790) (lf 2483200005)) (node (lf 26941055131661) (lf 9297870661063897497616) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 9297969755648862617644) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 7674593206973476683784) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789811215) (lf 3178857) (lf 6936777509209513541680) (lf 43432789811215)) (node (lf 11879678096) (lf 1008889885857382424) (lf 11879678096) (lf 11879678096)) (node (lf 53331750412361) (lf 9372081006510169096264) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960177) (lf 114354578292748) (lf 16040960177) (lf 16040960177))) (node (node (lf 117108257235091) (lf 927848735823216664) (lf 9445795918614033694780) (lf 117108257235091)) (node (lf 33539064487979) (lf 819749693805658140) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728663) (lf 116009885581348) (lf 1728663) (lf 1728663)) (node (lf 17249001717) (lf 6494001589552452780046) (lf 17249001717) (lf 17249001717))) (node (node (lf 253969) (lf 1008913531129298998) (lf 253969) (lf 253969)) (node (lf 69823216705591) (lf 774706000279437342) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 1062965523153518652) (lf 794719) (lf 794719)) (node (lf 70927023841377) (lf 846770192460890148) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 9445579733737291612198) (lf 13355835527)) (node (lf 59926403915789) (lf 819734300642885648) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 9371900847131911159852) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 8781442887394336833544) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394254614662) (lf 3449251) (lf 8560145030894435418160) (lf 927828394254614662)) (node (lf 1482805) (lf 8264916047727113371672) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 950352988990685192) (lf 14027448465) (lf 14027448465)) (node (lf 1153052362330144976) (lf 846770192460890124) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10268893331) (lf 100066497314844) (lf 9003083092232709718120) (lf 10268893331)) (node (lf 102816351084699) (lf 123151745138716) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777877) (lf 130856044576804) (lf 1777877) (lf 1777877)) (node (lf 17114833147) (lf 9445615749340171108366) (lf 17114833147) (lf 17114833147))) (node (node (lf 1466531) (lf 954876383787122766) (lf 1466531) (lf 1466531)) (node (lf 4228358193) (lf 9297969747952281223198) (lf 4228358193) (lf 4228358193)) (node (lf 843877) (lf 1062965524495695952) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 1153018270220419108) (lf 3252619) (lf 3252619)))) (node (node (node (lf 84122371432581) (lf 3359055) (lf 9445795906519405789222) (lf 84122371432581)) (node (lf 26941189349391) (lf 9371765723749927010320) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344237589254090412032012) (lf 1135030259721961518) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590572) (lf 8781505937789120135176) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 44533509398541) (lf 89619861569552) (lf 9445831940813982957616) (lf 44533509398541)) (node (lf 16443154611) (lf 8265060162915189489688) (lf 16443154611) (lf 16443154611)) (node (lf 1990867) (lf 122606686879756) (lf 1990867) (lf 1990867)) (node (lf 64329148440629) (lf 846774590507466764) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14563877013) (lf 123151745310748) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860061) (lf 954863182198259740) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810643) (lf 950362886877184042) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658288700) (lf 7010555462912068419604) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100066766635142) (lf 684626310882066448) (lf 100066766635142) (lf 100066766635142)) (node (lf 97926681079912863791333380) (lf 1135001672419213352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 792708304429219848) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 1044939574134423588) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 1062957271447273508) (lf 90117)) (node (lf 26940786663461) (lf 7526956208386795044880) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713432342661) (lf 123151745138728) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 936823494652559368) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3539279) (lf 7010555475006696325162) (lf 7379382255801213173892)) (node (lf 34637904994319) (lf 8265042144118633463824) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323589) (lf 8264979113515059462196) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 8781587002582412951560) (lf 15906726061) (lf 15906726061))) (node (node (lf 97316511015049) (lf 878301992559493136) (lf 9445579740334361378866) (lf 97316511015049)) (node (lf 16443154581) (lf 86864103194652) (lf 16443154581) (lf 16443154581)) (node (lf 102762974726248130400632900) (lf 116011093688332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676543674628493180980) (lf 855787287454646284) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3959676955) (lf 139651063988252) (lf 3959676955) (lf 3959676955)) (node (lf 8389107757) (lf 918836583665713180) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 1044951123436044330) (lf 2056415) (lf 2056415)) (node (lf 141304224653501) (lf 6936777493816350752788) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597579) (lf 3457325) (lf 8560054953404329705510) (lf 1597579)) (node (lf 102815948431499) (lf 954842291477118992) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503843527) (lf 1144052852273938472) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 846751500763168776) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143965709) (lf 3375457) (lf 8560145027595900534826) (lf 42333143965709)) (node (lf 26941189365801) (lf 711652306021744664) (lf 26941189365801) (lf 26941189365801)) (node (lf 113813078204559) (lf 9371954895824997842998) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503584176538450182190) (lf 81366276538380) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220629) (lf 878296495538143256) (lf 8707746011679214305340) (lf 1220629)) (node (lf 105015642742935) (lf 100059182333980) (lf 105015642742935) (lf 105015642742935)) (node (lf 974919) (lf 1004407180038225934) (lf 974919) (lf 974919)) (node (lf 8523800679) (lf 1153035862406725644) (lf 8523800679) (lf 8523800679))) (node (node (lf 86441664369572064459407374) (lf 123158389325870) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228341807) (lf 1144026463994478620) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 1099000916437008432) (lf 6241820701) (lf 6241820701)) (node (lf 115457101795695841518534718) (lf 792724797103849508) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 7674647266661679644710) (lf 13221666949)) (node (lf 33538124898317) (lf 918813493921382416) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107132035269) (lf 9297996777246626889772) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 9445480638052814864392) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81605370723237347941498886) (lf 3178861) (lf 8781451916583824146480) (lf 81605370723237347941498886)) (node (lf 92487031319405306755432466) (lf 6641539518842936737816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395921) (lf 9372081008709192351820) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040730801) (lf 140746078584844) (lf 16040730801) (lf 16040730801))) (node (node (lf 117110136283269) (lf 1135014318682636312) (lf 9445777905315035807806) (lf 117110136283269)) (node (lf 105016045559987) (lf 954857684640038940) (lf 105016045559987) (lf 105016045559987)) (node (lf 1630359) (lf 116011093688356) (lf 1630359) (lf 1630359)) (node (lf 16443580633) (lf 6936768483318561112078) (lf 16443580633) (lf 16443580633))) (node (node (lf 6509797393) (lf 1008913531397734458) (lf 6509797393) (lf 6509797393)) (node (lf 69823216607263) (lf 1144001175226744862) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827023) (lf 1062972120357503038) (lf 1827023) (lf 1827023)) (node (lf 17249067261) (lf 1062942977795899428) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 22541666230281) (lf 3178821) (lf 8560172046994641551398) (lf 22541666230281)) (node (lf 130304007577771) (lf 6715425569931664982032) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 837769590141796398) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 9445534681248343408648) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 3441021) (lf 9002893910262034235440) (lf 44531361898509)) (node (lf 64324987412517) (lf 1008889885857529880) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556881) (lf 1004407179635572744) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153051262549885104) (lf 1062942977795899404) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 12282159251) (lf 109964249595932) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 900818886352863260) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777865) (lf 950362886608748582) (lf 1777865) (lf 1777865)) (node (lf 17114816747) (lf 855765297221894164) (lf 17114816747) (lf 17114816747))) (node (node (lf 88255274378863047984037892) (lf 1008922871206674499) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1056831) (lf 8264979101420431556638) (lf 1056831) (lf 1056831)) (node (lf 1892581) (lf 1153049062116687976) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 1153019369732063268) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 1153035862406725668) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 9297843639466133225488) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747289221) (lf 1008906378532012072) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 6124958618387998687240) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803498022609028) (lf 3375445) (lf 9002803834970951778346) (lf 900803498022609028)) (node (lf 25841409253391) (lf 7822338300747308433424) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027697860) (lf 8265069185507607035956) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676909) (lf 8781695088973470040072) (lf 15906676909) (lf 15906676909))) (node (node (lf 96766755192968) (lf 1008895936393117712) (lf 8560172053591711318066) (lf 96766755192968)) (node (lf 11437260579116744491030) (lf 819741997224149020) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134705007206597) (lf 116011630624780) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 1062952873400696844) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550660251) (lf 10939121704) (lf 12550660251) (lf 12550660251)) (node (lf 95509714816837451367415836) (lf 1135009369000722460) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1728667) (lf 1071979318270083114) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131228) (lf 7231970434992514236436) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3522863) (lf 6936768496512700645414) (lf 1089541)) (node (lf 1053944578930204834) (lf 711647908646338576) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874309) (lf 927836086473179180) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1062924286098178056) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 8560226092389193351210) (lf 81000833945388945089052676)) (node (lf 3288719377) (lf 810731499300290584) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 9371954898024021098554) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 1153002877057400844) (lf 17114718439) (lf 17114718439))) (node (node (lf 46730922074117) (lf 819744752580083736) (lf 8707800054874742849596) (lf 46730922074117)) (node (lf 1499317) (lf 113254932480028) (lf 1499317) (lf 1499317)) (node (lf 1777875) (lf 122605478903828) (lf 1777875) (lf 1777875)) (node (lf 2023655) (lf 1153049056546455564) (lf 2023655) (lf 2023655))) (node (node (lf 999903581552427150) (lf 1008905283517022260) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228309023) (lf 1144027563506122780) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 1044951123972915250) (lf 15101305045) (lf 15101305045)) (node (lf 140204578824383) (lf 936839987327189028) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 7010609516003201613862) (lf 2617368583)) (node (lf 26941055082509) (lf 1143993478645350416) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 7822338316140471222316) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 7674611221371986198536) (lf 15638257865) (lf 15638257865))) (node (node (lf 113809185431687) (lf 3162479) (lf 7231970450385677025328) (lf 113809185431687)) (node (lf 133603213631667) (lf 8264852997332330070040) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858317001) (lf 9371954912317672259668) (lf 114912858317001) (lf 114912858317001)) (node (lf 17248919761) (lf 1044926379994693644) (lf 17248919761) (lf 17248919761))) (node (node (lf 7822230218758660702340) (lf 10939072540) (lf 8781695128555888640080) (lf 7822230218758660702340)) (node (lf 103916399648939) (lf 98959536537628) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 116011630624804) (lf 5973385289) (lf 5973385289)) (node (lf 2105561) (lf 7231970431693979353102) (lf 2105561) (lf 2105561))) (node (node (lf 794641) (lf 927851487487967304) (lf 794641) (lf 794641)) (node (lf 140200551833759) (lf 810734797835321374) (lf 140200551833759) (lf 140200551833759)) (node (lf 8657838161) (lf 1153037515835310142) (lf 8657838161) (lf 8657838161)) (node (lf 17249067233) (lf 855780690384781348) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 8707800042780114944038) (lf 79790579942186610048679940)) (node (lf 1062952877965025450) (lf 7822230214356251344912) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1679437) (lf 1144016568389681198) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 8560136001704948105224) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288473615) (lf 3408255) (lf 9002947953457562779696) (lf 3288473615)) (node (lf 64325524299797) (lf 6863008534118911098904) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027399313) (lf 1044951121154342920) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 846773490995822604) (lf 16443662515) (lf 16443662515))) (node (node (lf 6715326495144419672198) (lf 113260637044764) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094124085) (lf 1008905279020367900) (lf 4094124085) (lf 4094124085)) (node (lf 1007709) (lf 1044957720237375526) (lf 1007709) (lf 1007709)) (node (lf 9372081034555501134010) (lf 6494001592850987663380) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 30239724216359) (lf 1144037461594194016) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 8265096195010743402526) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1153052360651571310) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 1044938474622779428) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1071986461069115428) (lf 1335429)) (node (lf 57727112224777) (lf 774698303697944592) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 927851479636181032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 8781289765007005958152) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033271307) (lf 3490133) (lf 9445534699940041080874) (lf 5033271307)) (node (lf 61026049810447) (lf 7822347307946563190800) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 8264979114614571089974) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 9445795890026731372552) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 936845489248256136) (lf 1144021517400522768) (lf 9003056040948131495986) (lf 936845489248256136)) (node (lf 12819292339) (lf 927828389891653660) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406084) (lf 129756532932620) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443547861) (lf 1062953972912341004) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944730714125) (lf 1008900885470511148) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100905971885) (lf 954873077803057180) (lf 139100905971885) (lf 139100905971885)) (node (lf 9224371956932425629850) (lf 1004400585250062384) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 9445579723841686962196) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 8560081975002093977638) (lf 1409392645)) (node (lf 1417261) (lf 6715326490739862650896) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 1144008871808188460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 6567788562548890320904) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017453136398098436) (lf 3195235) (lf 9445777894319919530026) (lf 81000834017453136398098436)) (node (lf 3288670225) (lf 918817891967795224) (lf 3288670225) (lf 3288670225)) (node (lf 44535523156041) (lf 9371864833728054919240) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960233) (lf 97859890610188) (lf 16040960233) (lf 16040960233))) (node (node (lf 83418980840616371454885892) (lf 900809545872900120) (lf 8781695117560772362300) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 139646432772124) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 1004407180440879124) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 846754799298052110) (lf 17114783975) (lf 17114783975))) (node (node (lf 6509813789) (lf 927848737836482614) (lf 6509813789) (lf 6509813789)) (node (lf 8523341855) (lf 1135030259721961500) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1004407183125233724) (lf 16980353237) (lf 16980353237)) (node (lf 9445881518900173848766) (lf 1153012772662198308) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355786375) (lf 3244349) (lf 8707709970787567370278) (lf 13355786375)) (node (lf 59926672416781) (lf 8264916043329066860560) (lf 59926672416781) (lf 59926672416781)) (node (lf 7969930299079227113608) (lf 9298086849239174463532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908937) (lf 7010555456314998652936) (lf 1908937) (lf 1908937))) (node (node (lf 927820697673220230) (lf 3482023) (lf 8781496952580097933360) (lf 927820697673220230)) (node (lf 8929043885775664726162) (lf 6715389545532692463640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858284177) (lf 116007603634184) (lf 114912858284177) (lf 114912858284177)) (node (lf 17248886961) (lf 1153012772662198284) (lf 17248886961) (lf 17248886961))) (node (node (lf 3691175955) (lf 13086605340) (lf 9445804936808404729936) (lf 3691175955)) (node (lf 105015911276699) (lf 112155286683676) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 127558314950692) (lf 5973286937) (lf 5973286937)) (node (lf 8523849851) (lf 8781496933888400261134) (lf 8523849851) (lf 8523849851))) (node (node (lf 417827) (lf 1008918479804039244) (lf 417827) (lf 417827)) (node (lf 139650796044446) (lf 1144001175226794014) (lf 139650796044446) (lf 139650796044446)) (node (lf 1153045214564942040) (lf 1062965523690389572) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105569) (lf 1062946276330831908) (lf 2105569) (lf 2105569)))) (node (node (node (lf 79791760605869320014209028) (lf 3375437) (lf 9003056034351061729318) (lf 79791760605869320014209028)) (node (lf 129754989985965) (lf 6863008529720864587792) (lf 129754989985965) (lf 129754989985965)) (node (lf 59928820162573) (lf 1008918473160097838) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 9445579717244617195528) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3539327) (lf 9445777897618454413360) (lf 44531361882121)) (node (lf 11363716799950764670996) (lf 8264979098121896673304) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 696403) (lf 1153044109281198088) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 1062946276330831884) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 116561319460892) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504349) (lf 900819985864507420) (lf 33539064504349) (lf 33539064504349)) (node (lf 1007643) (lf 950356289807319082) (lf 1007643) (lf 1007643)) (node (lf 70926889492541) (lf 6936741465019331723284) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88859811084653856798556166) (lf 1144052856904466556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 819749693805658152) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 639585914816921608) (lf 1990891) (lf 1990891)) (node (lf 3211535) (lf 1153024867290284068) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 6567806593440074252326) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 837748699420655632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302198343) (lf 1008919572671741992) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 9445399573259522048008) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 3359067) (lf 8560136020396645777450) (lf 11476885643)) (node (lf 91276186993368266130636814) (lf 9298113855443775946768) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929432590) (lf 8265060179407863906358) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438324303) (lf 801718802353078284) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013707411) (lf 107212584484888) (lf 8707718990081450033212) (lf 12013707411)) (node (lf 12819292327) (lf 1144001175226662940) (lf 12819292327) (lf 12819292327)) (node (lf 729159) (lf 950352989393338382) (lf 729159) (lf 729159)) (node (lf 139104664461493) (lf 1098986069003108364) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 33537050976269) (lf 107214597963822) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198956) (lf 927853678659469340) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389402717) (lf 1044951123838697520) (lf 8389402717) (lf 8389402717)) (node (lf 115457138711704186634747998) (lf 9445615752638705991700) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 9445525690541763067942) (lf 4630683653)) (node (lf 59926672416811) (lf 9371657637358869921808) (lf 59926672416811) (lf 59926672416811)) (node (lf 110514274869385) (lf 9371756731943835041836) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 3211625) (lf 7010564485504485965872) (lf 43433863553039)) (node (lf 1466419) (lf 1134990677302804504) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 8265069198701746569292) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040927441) (lf 127550328438796) (lf 16040927441) (lf 16040927441))) (node (node (lf 117110136283283) (lf 954870333587488792) (lf 9445804925813288452156) (lf 117110136283283)) (node (lf 94902964506261946789871642) (lf 837764092583575580) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827015) (lf 122606955348004) (lf 1827015) (lf 1827015)) (node (lf 2023669) (lf 6936723447322287325198) (lf 2023669) (lf 2023669))) (node (node (lf 794655) (lf 1135014320695902262) (lf 794655) (lf 794655)) (node (lf 69823216705583) (lf 86864505929758) (lf 69823216705583) (lf 69823216705583)) (node (lf 778319) (lf 1062972120223285308) (lf 778319) (lf 778319)) (node (lf 8658083965) (lf 855777391849848868) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 7231979452087373643814) (lf 11208417415)) (node (lf 59927477723149) (lf 954842291477266448) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443753096) (lf 9298167914032467279916) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960523) (lf 9002803816279254106120) (lf 7449960523) (lf 7449960523))) (node (node (lf 1187857) (lf 3187075) (lf 8707718983484380266544) (lf 1187857)) (node (lf 33538661834789) (lf 9297933715856727310360) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709085556937) (lf 950356287525617672) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153052362330144944) (lf 855777391849848844) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10671562903) (lf 107214597963804) (lf 9445804950002544263272) (lf 10671562903)) (node (lf 138001260109995) (lf 138546786975772) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 140751649374244) (lf 14564368537) (lf 14564368537)) (node (lf 16980599027) (lf 8781695092272004923406) (lf 16980599027) (lf 16980599027))) (node (node (lf 29140078370853) (lf 1008919579315667022) (lf 29140078370853) (lf 29140078370853)) (node (lf 516157) (lf 6863008537417445982238) (lf 516157) (lf 516157)) (node (lf 876645) (lf 1153037517043269712) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 846774590507466788) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110510650499205) (lf 3408207) (lf 9003083055948826001446) (lf 110510650499205)) (node (lf 61026184060971) (lf 7822257235954015617040) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947084) (lf 1144037459110920238) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 7674728314962298044424) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3288473609) (lf 79169333723152) (lf 7010609522600271380530) (lf 3288473609)) (node (lf 134702859460787) (lf 8265069170114444247064) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728659) (lf 116009885581324) (lf 1728659) (lf 1728659)) (node (lf 68727329300565) (lf 855781789896425484) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14563877001) (lf 123158389325852) (lf 14563877001) (lf 14563877001)) (node (lf 4094074925) (lf 1008906378532012060) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 950363986388828202) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672121417788) (lf 7231916391796985692180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 126456052375714) (lf 684626311284719632) (lf 126456052375714) (lf 126456052375714)) (node (lf 97926681115941660810297348) (lf 1144008871808172072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 801715503818178568) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 1062953972912341028) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 1098986069003108388) (lf 90119)) (node (lf 22542605918217) (lf 7600743184681767469072) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 138546786975784) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1062924286097981448) (lf 7047258181) (lf 7047258181))) (node (node (lf 900799099506311300) (lf 3211601) (lf 7674638261661448142890) (lf 900799099506311300)) (node (lf 61027123601455) (lf 9298059812248247402512) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306960629957) (lf 9297996781644673400884) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 9002947931467330224136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059465) (lf 878304191582781456) (lf 8560145031993947045938) (lf 114908697059465)) (node (lf 1098981675319574676) (lf 774706000279355420) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 102762089264516544363790356) (lf 122608163454988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549875) (lf 882808885621522444) (lf 16980549875) (lf 16980549875))) (node (node (lf 3959644179) (lf 927848736225869854) (lf 3959644179) (lf 3959644179)) (node (lf 8389107741) (lf 927843783054671900) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 1062965521945559082) (lf 1826971) (lf 1826971)) (node (lf 141304224522429) (lf 7010564470111323176980) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335443) (lf 3440943) (lf 9002776811174164250662) (lf 1335443)) (node (lf 129205167038635) (lf 1008885487810871312) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893165191) (lf 810742494416715820) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 855758700152127496) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3408225) (lf 8707718980185845383210) (lf 42334217707533)) (node (lf 3288719405) (lf 83565568294936) (lf 3288719405) (lf 3288719405)) (node (lf 131405532684431) (lf 9298059835337991585850) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503516619794991923246) (lf 747678904554258444) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46730922074131) (lf 89620398587928) (lf 8781532987974186729532) (lf 46730922074131)) (node (lf 135802505322663) (lf 102258474024988) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 1071979316391034894) (lf 581655) (lf 581655)) (node (lf 8523800631) (lf 1062977062656868364) (lf 8523800631) (lf 8523800631))) (node (node (lf 999886538786652302) (lf 138549404860462) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228341791) (lf 954876376337989660) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 1153044111965552688) (lf 8389369933) (lf 8389369933)) (node (lf 141304358985967) (lf 846767993437601828) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 107762072748165) (lf 3408183) (lf 8560090982201348735014) (lf 107762072748165)) (node (lf 59927477723179) (lf 927820693310341136) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455598217) (lf 7527172396562072010796) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621353597059530792) (lf 6494019600652427411464) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 87420906365067) (lf 3244397) (lf 9002812845468741419056) (lf 87420906365067)) (node (lf 102816619602099) (lf 7379409281792660979736) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750363153) (lf 8265096221399022469198) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248919785) (lf 792724797103849484) (lf 17248919785) (lf 17248919785))) (node (node (lf 810731505810817156) (lf 1144021517937393688) (lf 9445669822222513602628) (lf 810731505810817156)) (node (lf 105016045559979) (lf 1008900880973791260) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023575) (lf 122608163455012) (lf 2023575) (lf 2023575)) (node (lf 2007273) (lf 9445525677347623534606) (lf 2007273) (lf 2007273))) (node (node (lf 794653) (lf 1135009371618508858) (lf 794653) (lf 794653)) (node (lf 105015911309471) (lf 6862963501421172195358) (lf 105015911309471) (lf 105015911309471)) (node (lf 2089183) (lf 1071972722542493758) (lf 2089183) (lf 2089183)) (node (lf 141304359002337) (lf 1153014971685486628) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 40133852274697) (lf 3195205) (lf 9002893904764476096550) (lf 40133852274697)) (node (lf 130304812884139) (lf 7379508356586416799760) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772278987) (lf 1008906378532012078) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 7010609499510527197192) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973577) (lf 3506557) (lf 9445615768031868780592) (lf 1140973577)) (node (lf 64324987412501) (lf 1134990677302951960) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432081) (lf 950367282642059272) (lf 14027432081) (lf 14027432081)) (node (lf 1990771) (lf 1098971775351734284) (lf 1990771) (lf 1990771))) (node (node (lf 10671546503) (lf 112161125400604) (lf 10671546503) (lf 10671546503)) (node (lf 9224218816401005428890) (lf 918833285130780700) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564270233) (lf 1004406082137194534) (lf 14564270233) (lf 14564270233)) (node (lf 17114816699) (lf 882786895388770324) (lf 17114816699) (lf 17114816699))) (node (node (lf 88255274414891845003001860) (lf 1008922877850550356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1056829) (lf 9371783745845017919518) (lf 1056829) (lf 1056829)) (node (lf 1925349) (lf 1153049062921994344) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 855787287454646308) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 1062977062656868388) (lf 1106053)) (node (lf 57727112241161) (lf 9371630615761105649680) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840311429) (lf 1144014369366392872) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693605) (lf 6493893499862860808200) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3391829) (lf 9445525692740786323498) (lf 1138699)) (node (lf 61026049810471) (lf 8265060158517142978576) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472298815690) (lf 8265096207105371308084) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16980484301) (lf 9003056017858387312648) (lf 16980484301) (lf 16980484301))) (node (node (lf 114358941237384) (lf 1008885487811190800) (lf 8560226096787239862322) (lf 114358941237384)) (node (lf 11437512784544503578662) (lf 837756396002066460) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 116012436029452) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 1071960072789655564) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627475) (lf 123156241842216) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665325) (lf 1144016568389681180) (lf 103916399665325) (lf 103916399665325)) (node (lf 2056395) (lf 1098994318964588586) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 8560136008302017871892) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 872488965) (lf 3178801) (lf 7010555472807673069606) (lf 872488965)) (node (lf 1053936882281627786) (lf 6346391609265000529936) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535120437257) (lf 954857684640055340) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1071931485487136776) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 9445669807928862441514) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 819738698689249304) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 7822338331533634011208) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 91262015537164) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801155093) (lf 878301993096364056) (lf 8781587031169715273788) (lf 46732801155093)) (node (lf 1499289) (lf 116553870016540) (lf 1499289) (lf 1499289)) (node (lf 1827033) (lf 950352989795991572) (lf 1827033) (lf 1827033)) (node (lf 2023607) (lf 1071986461069115404) (lf 2023607) (lf 2023607))) (node (node (lf 8191210140077751713934) (lf 1008905279020490804) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 1008922871206674460) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 1044957721042681906) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099734106334) (lf 1044926379994693668) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 7231970444888118886438) (lf 9597689991)) (node (lf 59926672416805) (lf 774698303832293392) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668971721) (lf 8265060173910305767468) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257865) (lf 8781415865796572561416) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124972175) (lf 3211631) (lf 7674692308155511570480) (lf 113810124972175)) (node (lf 133603213598867) (lf 774702701744554008) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027448525) (lf 9372081013107238862932) (lf 14027448525) (lf 14027448525)) (node (lf 17248919729) (lf 1062940778772611084) (lf 17248919729) (lf 17248919729))) (node (node (lf 954862087049461892) (lf 94568939094044) (lf 9003056057440805912656) (lf 954862087049461892)) (node (lf 103916399648923) (lf 100059182383132) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385241) (lf 116012436029476) (lf 5973385241) (lf 5973385241)) (node (lf 1908953) (lf 7674692289463813898254) (lf 1908953) (lf 1908953))) (node (node (lf 303139) (lf 954873085252239432) (lf 303139) (lf 303139)) (node (lf 105015844192414) (lf 819741997224280094) (lf 105015844192414) (lf 105015844192414)) (node (lf 106390194929471084095537232) (lf 1153044112905076798) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105597) (lf 882802288551657508) (lf 2105597) (lf 2105597)))) (node (node (node (lf 79791760533807327459983364) (lf 3375433) (lf 9002947947960004640806) (lf 79791760533807327459983364)) (node (lf 129754184655018) (lf 8264952072126085890064) (lf 129754184655018) (lf 129754184655018)) (node (lf 59928551710733) (lf 927851479636181038) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 8707709954294892953608) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398543) (lf 3441023) (lf 8707908134668730171440) (lf 44533509398543)) (node (lf 64324987297813) (lf 8264961083723387158552) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206673) (lf 1044957718224109576) (lf 15101206673) (lf 15101206673)) (node (lf 16577880243) (lf 855780690384781324) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 113254932701212) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 1135006070465789980) (lf 4094124077) (lf 4094124077)) (node (lf 1007699) (lf 1062972118746890278) (lf 1007699) (lf 1007699)) (node (lf 2072701) (lf 6936723450620822208532) (lf 2072701) (lf 2072701))) (node (node (lf 56628540153895) (lf 1144037459110920259) (lf 56628540153895) (lf 56628540153895)) (node (lf 581699) (lf 9298167906335885885470) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1153052361456877678) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 1062952873400696868) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1153051255569743908) (lf 1597573)) (node (lf 57727649128457) (lf 79167924437008) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 1008916274136809512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 9445372551661757775880) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885804043) (lf 3539285) (lf 7010609518202224869418) (lf 2885804043)) (node (lf 61027123585063) (lf 9298086833846011674640) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465414) (lf 9371783759039157452854) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127393965) (lf 9445831918823750402056) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114361021636744) (lf 83565232750616) (lf 9445777898717966041138) (lf 114361021636744)) (node (lf 12282388647) (lf 954849988058529820) (lf 12282388647) (lf 12282388647)) (node (lf 8117540287063797563540) (lf 129757338238988) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547829) (lf 1153025966801928204) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946329101) (lf 1008913530458210348) (lf 1946329101) (lf 1946329101)) (node (lf 103916332548268) (lf 1008916274136809500) (lf 103916332548268) (lf 103916332548268)) (node (lf 1810525) (lf 950362887279837232) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 8560145015501272629268) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483134469) (lf 3227955) (lf 8707655927592038826022) (lf 2483134469)) (node (lf 26941055131685) (lf 7822131135164449013776) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 6862999537914772619308) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 6936723444023752441864) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3309923) (lf 9445795908718429044778) (lf 1171471)) (node (lf 11215841098488869093392) (lf 927825091356753944) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412365) (lf 9298167929425630068808) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248936173) (lf 103358119837708) (lf 17248936173) (lf 17248936173))) (node (node (lf 83418980840616371656237060) (lf 918841536568459288) (lf 9445777904215524180028) (lf 83418980840616371656237060)) (node (lf 34638710399027) (lf 94561087356956) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728711) (lf 1153044110086504468) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 1062927584633061390) (lf 17114783927) (lf 17114783927))) (node (node (lf 253977) (lf 1008906383028650038) (lf 253977) (lf 253977)) (node (lf 34638576148527) (lf 1144037459110920220) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 1044951124644003900) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 792726996127137828) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 8781496947082539794470) (lf 10134610055)) (node (lf 33538124849165) (lf 9297933711458680799248) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560226109437932765320) (lf 9371873825534146887724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 7674638242969750470664) (lf 1925227) (lf 1925227))) (node (node (lf 927828394321764490) (lf 3277173) (lf 9002857881465015205936) (lf 927828394321764490)) (node (lf 8929061900174174208146) (lf 6862963498122637312024) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101206735) (lf 116007603830792) (lf 15101206735) (lf 15101206735)) (node (lf 15638077617) (lf 792726996127137804) (lf 15638077617) (lf 15638077617))) (node (node (lf 3691241495) (lf 98966985670684) (lf 9445831958406169002064) (lf 3691241495)) (node (lf 105015911211163) (lf 113254932529180) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 129756532932644) (lf 15101272277) (lf 15101272277)) (node (lf 8389615675) (lf 9445579720543152078862) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368227) (lf 1135019269370642508) (lf 1368227) (lf 1368227)) (node (lf 139650796011678) (lf 6862999530218191224862) (lf 139650796011678) (lf 139650796011678)) (node (lf 1153045214564942032) (lf 1153037516237963332) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3187075) (lf 1071953475719790628) (lf 3187075) (lf 3187075)))) (node (node (node (lf 84122371432583) (lf 3391821) (lf 9445777892120896274470) (lf 84122371432583)) (node (lf 26941189349415) (lf 7822239221555506102288) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 1008919572671741998) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478765) (lf 7674701293364533772296) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3288473613) (lf 734170311808974864) (lf 9445795912016963928112) (lf 3288473613)) (node (lf 12685058227) (lf 9297996766251510611992) (lf 12685058227) (lf 12685058227)) (node (lf 1745107) (lf 14160265228) (lf 1745107) (lf 1745107)) (node (lf 68727329415253) (lf 1098975073886666764) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10268893321) (lf 123151745048604) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 918834384642424860) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608356753915930) (lf 1004399485335765034) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329366077) (lf 6567833605142233874452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88859811120682653817520134) (lf 684626310076760080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 954857684640038952) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 74769206706184) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 882809985133166628) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 6936741474914936373286) (lf 1597575)) (node (lf 90068884532267570048622626) (lf 900799095143366672) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893181639) (lf 1008922871206674472) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 747672307484622856) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3391835) (lf 8707709972986590625834) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 9371900831738748370960) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 8265069186607118663734) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324271) (lf 846754799297871884) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 734173610880778264) (lf 9445588753031174275132) (lf 12013723795)) (node (lf 12819292311) (lf 94560953106460) (lf 12819292311) (lf 12819292311)) (node (lf 974937) (lf 1004396184921784334) (lf 974937) (lf 974937)) (node (lf 9298262528114529304756) (lf 1153029265336860684) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 85837127663780156267462668) (lf 109964249595950) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150149804) (lf 954875276826345500) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510321693) (lf 1044957720908464176) (lf 6510321693) (lf 6510321693)) (node (lf 115457138711704186634616894) (lf 9445777882225291624468) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 6936777503711955402790) (lf 4630814725)) (node (lf 33538124898341) (lf 774698303698042896) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035271) (lf 8264961094718503436332) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059760200) (lf 8707610875103090622472) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 43433863536651) (lf 3228009) (lf 7231925414389403238448) (lf 43433863536651)) (node (lf 32439284441139) (lf 1143997876691763224) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412305) (lf 8265096220299510841420) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040927409) (lf 129749620129804) (lf 16040927409) (lf 16040927409))) (node (node (lf 99516071190661) (lf 1008895936929988632) (lf 9445831947411052724284) (lf 99516071190661)) (node (lf 94905178124558541550665770) (lf 900814488306286620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023647) (lf 116010288283684) (lf 2023647) (lf 2023647)) (node (lf 2105591) (lf 8707610878401625505806) (lf 2105591) (lf 2105591))) (node (node (lf 237593) (lf 1144021519950659638) (lf 237593) (lf 237593)) (node (lf 34638307647519) (lf 819741997224230942) (lf 34638307647519) (lf 34638307647519)) (node (lf 1040479) (lf 1153037515701092412) (lf 1040479) (lf 1040479)) (node (lf 8658083937) (lf 882798990016725028) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 8560145025396877279270) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 1008885487811018768) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302231115) (lf 9371954890327439704108) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 9445525674049088651272) (lf 7449960491) (lf 7449960491))) (node (node (lf 9346855575561) (lf 3219847) (lf 9002866888664269963312) (lf 9346855575561)) (node (lf 33538661834773) (lf 9371720692151699734552) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432137) (lf 1004399483054063624) (lf 14027432137) (lf 14027432137)) (node (lf 1071986469257216176) (lf 882798990016725004) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10268893319) (lf 102265520603164) (lf 9445831971600308535400) (lf 10268893319)) (node (lf 7010609527555859234970) (lf 139646432821276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272265) (lf 140752454680612) (lf 15101272265) (lf 15101272265)) (node (lf 16980599019) (lf 792714901499183124) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139809902597) (lf 1135020368882270286) (lf 29139809902597) (lf 29139809902597)) (node (lf 8657559613) (lf 7527091324072197799966) (lf 8657559613) (lf 8657559613)) (node (lf 876647) (lf 1062977070374420584) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 855781789896425508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370117) (lf 3440975) (lf 9445831935316424818726) (lf 110511187370117)) (node (lf 34637904994343) (lf 8264979093723850162192) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082885) (lf 1144052852273938478) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824868412175078228012) (lf 8707745983091911983112) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5435957257) (lf 107212047613968) (lf 7674692309255023198258) (lf 5435957257)) (node (lf 134702322573461) (lf 8265096191712208519192) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 122606955347980) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 1044932977064558604) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972861642219094152) (lf 138549404860444) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 1135007169977434140) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 1004407181917274154) (lf 2056413) (lf 2056413)) (node (lf 114852675792886373586534460) (lf 8707655917696434176020) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 126455045701766) (lf 6715299469142098378768) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115943859833552900) (lf 98959536537640) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 846751500762972168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 1098982770468175908) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155659) (lf 3178789) (lf 1044949469739221028) (lf 155659)) (node (lf 57727112241189) (lf 7822104113566684741648) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 139646432821288) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1098953083653816328) (lf 7047258149) (lf 7047258149))) (node (node (lf 900803497552822404) (lf 3293521) (lf 8560081977201117233194) (lf 900803497552822404)) (node (lf 61026184060943) (lf 9371846788543219826704) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 7822338320538517733428) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 9445669789237164769288) (lf 16980484325) (lf 16980484325))) (node (node (lf 114910844559503) (lf 918841536031588368) (lf 9002866889763781591090) (lf 114910844559503)) (node (lf 1499191) (lf 86864505847836) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 116011227922444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 936852081955274764) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579283) (lf 1008895937332641822) (lf 10671579283) (lf 10671579283)) (node (lf 33538661785629) (lf 954865381221548060) (lf 33538661785629) (lf 33538661785629)) (node (lf 1728715) (lf 1062972119015325738) (lf 1728715) (lf 1728715)) (node (lf 139104664527069) (lf 9002812830075578630164) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3457327) (lf 9445498668943998795814) (lf 1597587)) (node (lf 129205167022219) (lf 1134986279256293392) (lf 129205167022219) (lf 129205167022219)) (node (lf 8486430125394151096454) (lf 900814488306303020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 936823494652755976) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 3440993) (lf 9445588743135569625130) (lf 42334217805837)) (node (lf 3288719401) (lf 774702701744455704) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297862) (lf 8265096210403906191418) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718443) (lf 792714901499052044) (lf 17114718443) (lf 17114718443))) (node (node (lf 46731190509587) (lf 107212584632344) (lf 9445615774628938547260) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 109955994943516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 1153044109683851278) (lf 974871) (lf 974871)) (node (lf 2023667) (lf 1071984262045827084) (lf 2023667) (lf 2023667))) (node (node (lf 999903581552459926) (lf 138551552344110) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341883) (lf 1008919572671741980) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 950362887414054962) (lf 6241755165) (lf 6241755165)) (node (lf 141304358985919) (lf 855775192826560548) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 8781451911086266007590) (lf 1006706695)) (node (lf 59926403964941) (lf 1008885487810969616) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906181) (lf 9298059827641410191404) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621353596925313064) (lf 6936741458422261956616) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 113809185431691) (lf 3309933) (lf 9445534703238575964208) (lf 113809185431691)) (node (lf 102816485367955) (lf 7526983234382605828120) (lf 102816485367955) (lf 102816485367955)) (node (lf 12396576851988690042896) (lf 9298167932724164952142) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906709713) (lf 801731996492808204) (lf 15906709713) (lf 15906709713))) (node (node (lf 954846693886673028) (lf 89620801110044) (lf 9003056050843736145988) (lf 954846693886673028)) (node (lf 105016045559963) (lf 1135001672419213340) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002143725928598) (lf 116011227922468) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007257) (lf 6936777490517815869454) (lf 2007257) (lf 2007257))) (node (node (lf 204817) (lf 1144021520219095098) (lf 204817) (lf 204817)) (node (lf 140200551866551) (lf 8264916051025648255006) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826975) (lf 1071979319612260414) (lf 1826975) (lf 1826975)) (node (lf 2105599) (lf 801737494051029028) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40134926016521) (lf 3227973) (lf 9445615762534310641702) (lf 40134926016521)) (node (lf 130304812916909) (lf 7527082309176361648144) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 1144014369366392878) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 7231970428395444469768) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854089) (lf 3359103) (lf 8560226095687728234544) (lf 26939175854089)) (node (lf 33538661720085) (lf 6862999526919656341528) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101206729) (lf 950373879711924232) (lf 15101206729) (lf 15101206729)) (node (lf 7852679219) (lf 1153014971685486604) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282224791) (lf 112163272884252) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 927840484519739420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777817) (lf 1004407181648838694) (lf 1777817) (lf 1777817)) (node (lf 16846315707) (lf 1098959680723779604) (lf 16846315707) (lf 16846315707))) (node (node (lf 88255274414894044026257412) (lf 1135030262339436640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1056817) (lf 8265042151815214858270) (lf 1056817) (lf 1056817)) (node (lf 1990885) (lf 1153051261139943532) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 882808885621522468) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1071984262045827108) (lf 1138821)) (node (lf 26940786647049) (lf 711647907975233552) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 1008908577555300392) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 6936615357632695353352) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3424597) (lf 6936777505910978658346) (lf 1006739467)) (node (lf 34637770743823) (lf 9298077826646756917264) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062970472097464516) (lf 9298167918430513791028) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980484269) (lf 9445777875628221857800) (lf 16980484269) (lf 16980484269))) (node (node (lf 936845489248256136) (lf 1008913528579162128) (lf 9445669812326908952626) (lf 936845489248256136)) (node (lf 11437512784544503578646) (lf 900806791724777500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134705007206549) (lf 127557509644300) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549845) (lf 1098981670956531724) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550627467) (lf 123158389325864) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021045) (lf 918844280247222300) (lf 139100906021045) (lf 139100906021045)) (node (lf 1663131) (lf 1153037514493132842) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 8707709960891962720276) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 7231916401692590342182) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 711647909048991760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259970569) (lf 1008900880973807660) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1152996279987765256) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017453136398098442) (lf 3539297) (lf 8781695107665167712298) (lf 81000834017453136398098442)) (node (lf 26941055115281) (lf 837753097467166744) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092016033906830) (lf 8265060189303468556360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 93461307228172) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801187861) (lf 837759151089598488) (lf 9445669817824467091516) (lf 46732801187861)) (node (lf 1482905) (lf 123151745089564) (lf 1482905) (lf 1482905)) (node (lf 1777863) (lf 950357387842568212) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 1153051255569743884) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080612377) (lf 1008913530995081268) (lf 2080612377) (lf 2080612377)) (node (lf 4228243487) (lf 1135023662652096540) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 1153037515030003762) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099733975230) (lf 1062940778772611108) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 7674692302657953431590) (lf 10134560903)) (node (lf 33538393350157) (lf 7379472327789397770256) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035209) (lf 9371864818334892130348) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908965) (lf 6567833598545164107784) (lf 1908965) (lf 1908965))) (node (node (lf 113810124955783) (lf 3285391) (lf 8560136023695180660784) (lf 113810124955783)) (node (lf 6863008549520194945170) (lf 1008889885857480728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573321) (lf 9372081019704308629600) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906513073) (lf 1071947978161569804) (lf 15906513073) (lf 15906513073))) (node (node (lf 954862087250813060) (lf 107213926793244) (lf 9445777915210640457808) (lf 954862087250813060)) (node (lf 138001394393267) (lf 102258474074140) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288969) (lf 122609505796132) (lf 6510288969) (lf 6510288969)) (node (lf 1153056760913527000) (lf 8560136005003482988558) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 319523) (lf 1135017070347386952) (lf 319523) (lf 319523)) (node (lf 139650796044470) (lf 837756396002197534) (lf 139650796044470) (lf 139650796044470)) (node (lf 9445746397716005191888) (lf 950373883738456132) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 17249050849) (lf 936845484885409828) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 79791760605864921497911300) (lf 3408201) (lf 9445669805729839185958) (lf 79791760605864921497911300)) (node (lf 1062952877965025450) (lf 9297969740255699828752) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 59928820162629) (lf 1008916274136809518) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 8781496930589865377800) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140957193) (lf 3473791) (lf 8781695110963702595632) (lf 1140957193)) (node (lf 11363464594523139899412) (lf 9297978751853001097240) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8265082710607389065360) (lf 1062965519663857672) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16846315699) (lf 882802288551657484) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677893641) (lf 113262784528412) (lf 1677893641) (lf 1677893641)) (node (lf 4094124061) (lf 1144013269854748700) (lf 4094124061) (lf 4094124061)) (node (lf 1007691) (lf 1153037514224697382) (lf 1007691) (lf 1007691)) (node (lf 70926889558125) (lf 7010510426915794632724) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88858040197222780681601030) (lf 1144037463741677664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 9371954882630858309662) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1153055659186454644) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 1071960072789655588) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1153055653616320548) (lf 1138823)) (node (lf 1400875) (lf 810727101253779472) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 1144024264971190312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 7674512142180183867400) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3359063) (lf 7231970447087142141994) (lf 11476787339)) (node (lf 61026049777679) (lf 9371873810140984098832) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 8265042165009354391606) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 78067741605900) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1204243) (lf 89620398440472) (lf 9445831941913494585394) (lf 1204243)) (node (lf 12282388631) (lf 1008893184392282140) (lf 12282388631) (lf 12282388631)) (node (lf 9003002018649834406036) (lf 140751649374220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443416757) (lf 1044942872669356044) (lf 16443416757) (lf 16443416757))) (node (node (lf 4093878293) (lf 1135001675037114412) (lf 4093878293) (lf 4093878293)) (node (lf 1135011022429913260) (lf 1135017065582231580) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510321749) (lf 1004406082808283184) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 9002866873271107174420) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 8781442903887011250214) (lf 4630618117)) (node (lf 33538393350187) (lf 8264852992934283558928) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614661) (lf 8264952087519248678956) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 7010510420318724866056) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 3342691) (lf 9445831937515448074282) (lf 25840603766799)) (node (lf 11879686289) (lf 954846689523630104) (lf 11879686289) (lf 11879686289)) (node (lf 44535523155985) (lf 9371954905720602493000) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040960209) (lf 104457765683212) (lf 16040960209) (lf 16040960209))) (node (node (lf 99516071190675) (lf 927831143637172248) (lf 8781713131959281877052) (lf 99516071190675)) (node (lf 34638710399019) (lf 810742494416699420) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023635) (lf 122606686879780) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 1071934784022020110) (lf 16577781943) (lf 16577781943))) (node (node (lf 6509813785) (lf 1008906378532118582) (lf 6509813785) (lf 6509813785)) (node (lf 34638576148511) (lf 1144052852273938460) (lf 34638576148511) (lf 34638576148511)) (node (lf 1135030266232471756) (lf 1044957721713770556) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2105473) (lf 801734195516096548) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 9002857875967457067046) (lf 11208351879)) (node (lf 59927477723173) (lf 9371720687753653223440) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262138234951729288) (lf 8265096202707324796972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 8560081958509419560968) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394321764486) (lf 3252619) (lf 9445579739234849751088) (lf 927828394321764486)) (node (lf 8929061901273685835922) (lf 7527046284777389129752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573265) (lf 122604673597448) (lf 123709085573265) (lf 123709085573265)) (node (lf 17248690353) (lf 801734195516096524) (lf 17248690353) (lf 17248690353))) (node (node (lf 3691175943) (lf 107214463729692) (lf 9445795942803289505896) (lf 3691175943)) (node (lf 138001528610987) (lf 116553870065692) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 129757338239012) (lf 14564368585) (lf 14564368585)) (node (lf 8523833403) (lf 8560145012202737745934) (lf 8523833403) (lf 8523833403))) (node (node (lf 1400995) (lf 1144026468625399884) (lf 1400995) (lf 1400995)) (node (lf 1144019321196298398) (lf 8264952079822667284510) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1153045214564909264) (lf 1044951125986181200) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227907) (lf 1098975073886666788) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110511187370119) (lf 3457357) (lf 8781713119864653971494) (lf 110511187370119)) (node (lf 34637904994347) (lf 8264961079325340647440) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827939109294114947140) (lf 1008922871206674478) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 8560145008904202862600) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5435957261) (lf 878285499884830736) (lf 9003083061446384140336) (lf 5435957261)) (node (lf 12148170901) (lf 8265042148516679974936) (lf 12148170901) (lf 12148170901)) (node (lf 1728707) (lf 14965571596) (lf 1728707) (lf 1728707)) (node (lf 68727329415221) (lf 1153018270220419084) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10268876937) (lf 123156241842204) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860077) (lf 927841584031383580) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827037) (lf 950357389318963242) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658419772) (lf 6936768486617095995412) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 127005875298439) (lf 5829855753602429288464) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 1008900880973791272) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 765686706262343688) (lf 1925283) (lf 1925283)) (node (lf 3326223) (lf 936853181466918948) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 7010528451209908797478) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 918813493921284112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503794375) (lf 1135030259721961512) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 765686706262540296) (lf 16443547845) (lf 16443547845))) (node (node (lf 909820593553129611) (lf 3490139) (lf 8781496949281563050026) (lf 909820593553129611)) (node (lf 91277957943850287122137102) (lf 9298167898639304491024) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 8265096208204882935862) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438291535) (lf 1062927584632881164) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013756563) (lf 89620398538776) (lf 7674728343549600366652) (lf 12013756563)) (node (lf 12282290327) (lf 3087335452) (lf 12282290327) (lf 12282290327)) (node (lf 729111) (lf 1004399483456716814) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 1044949469739221004) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 112163272884270) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1008918473160097820) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1062972119417978928) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186097745982) (lf 9445831925420820168724) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 7010564480006927826982) (lf 10000343173)) (node (lf 24741897609229) (lf 79167924535312) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 9297978762848117375020) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353597059760168) (lf 8781397851398063046664) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 43433863536647) (lf 3309929) (lf 7674647272159237783600) (lf 43433863536647)) (node (lf 92484965266054652776169490) (lf 711652306692849688) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750395977) (lf 9298167931624653324364) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248936145) (lf 130849265975308) (lf 17248936145) (lf 17248936145))) (node (node (lf 117108257235077) (lf 1008889885857701912) (lf 9445669818923978719294) (lf 117108257235077)) (node (lf 94905178124558541550665754) (lf 918828887084204060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 122607358050340) (lf 1826967) (lf 1826967)) (node (lf 2023657) (lf 6936741461720796839950) (lf 2023657) (lf 2023657))) (node (node (lf 6509797401) (lf 918841538850160698) (lf 6509797401) (lf 6509797401)) (node (lf 69823216672815) (lf 837756396002148382) (lf 69823216672815) (lf 69823216672815)) (node (lf 778271) (lf 1153044112770859068) (lf 778271) (lf 778271)) (node (lf 8658067553) (lf 936842186350477348) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 9002866883166711824422) (lf 7305658333200028598407)) (node (lf 90673421238059478307602444) (lf 1134986279256440848) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893214411) (lf 9372080991117006307372) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 7674647250169005228040) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973581) (lf 3391869) (lf 9445588746434104508464) (lf 1140973581)) (node (lf 64325524299827) (lf 819738698689396760) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912724066449) (lf 950362884595482632) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153052362329948336) (lf 936842186350477324) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 12282175639) (lf 107214866432028) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029098) (lf 819754091852234780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843417) (lf 950352991003951142) (lf 1843417) (lf 1843417)) (node (lf 16980598971) (lf 801722100888141844) (lf 16980598971) (lf 16980598971))) (node (node (lf 88253503491431971867082756) (lf 1144027568137027662) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516145) (lf 8264961087021922041886) (lf 516145) (lf 516145)) (node (lf 942187) (lf 1099005866588143720) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 882803388063301668) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187435657) (lf 3457359) (lf 6567833617236861780010) (lf 110511187435657)) (node (lf 26941189316623) (lf 7527172381168909221904) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871749) (lf 6863008549512073887796) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484331) (lf 8560226073697495678984) (lf 16980484331) (lf 16980484331))) (node (node (lf 44533509398537) (lf 878288798419763216) (lf 8781496953679609561138) (lf 44533509398537)) (node (lf 12685058197) (lf 9298167903037351002136) (lf 12685058197) (lf 12685058197)) (node (lf 64327403610133) (lf 116010288283660) (lf 64327403610133) (lf 64327403610133)) (node (lf 64328208916533) (lf 1071954575231434764) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1269787) (lf 138551552344092) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 1144014369366392860) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 950367284923760682) (lf 1810587) (lf 1810587)) (node (lf 139105067180221) (lf 9002803822876323872788) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1035927981061849222) (lf 6862873421732043227152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 100059182383144) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 855758700151930888) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 1153025966801928228) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p30932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c60ec831505ae00640fc41e59caa076471c81e504fe45fc140827d1c223a0c73a80970cd60d4411841e59caa389c0e681e511b6201c8dc81ef03e2078a0f7c8c31c4d077e0ec8e27039a0da412481ef1d0a0be437581df1d0218340f081e31c9200ac01e9161023639ec288832d0295077e0ec86eb10c60be471381cd19ce33a430d833703be078c72486130c0e458473d8e7f06320fbc02185110872105219bce2703e300d470141ef839a184417481e083cb38e472a81d91c4e073440d81ef03ca0b6417b82f505f2385c7348e85049207c473c8e4b17fa0cdc73a91c10ee23a1c8e98e830c4e19748e151d38f520f3a8e0ce27039a00e40ef880d119e235430891d9043e177c3804e799c4e073472a8e69049200e40ef880b11ae23143088e790cd619948e091d29cf3389c0e68e551cd2092401c81df1016235c3f68e030336177470880971cf208ba8e9ce811d06472632b86789cf3389c72a8e69049200e40cd82730bba460c70845dd811e038405441f19c4e073472a82491c720ccc5fe87951c9507be40d881303b2389c0e6830703e20c4c0f785dd0c4e39d4002804b1d0638448dc821f1c9619ac04b8231069639e28dcce270496380a0f2ce391caa076471381e5059e47547138333039a47245fec81b1026087410d85dd000a07ca3cac3512371079640d8e5503b2389c0e6801f0022009c08b811f0236385c01c8bfd23a60b442f385f30dca1bbc3758e850c220bb40f2880b101a235c46788c50ff623548eb91db045e1e5473482651d02477c381876d0731477e713861109fa140473d841708d619ea3cace2705da18448ef8e810eea1e5433e51df9c4e0bb401c8ce719d2380c0cd813309fa14048eece7b08fe105a8edce27039a206c725821f23b3024470151d79c4e08cc11a822f1c95474e71391d323ab092411a9184a3a70ccc71381cd043a47225fece271036204c71c8e55039a17740f9800517fa0ccc8d391c99c960d441a58e791ce9469e0e6823504352ff6713811b1c2e076416886eb1d0a0bb45fe4e7987b239a20f8ce27039a0c1c18a8e39040607c20ffc8071c4e00d40e681ff03ce230e3088607234e3a12431c2f9062e047416941ff83fe38e44618863100e389c01a8ce719d20b6473c8e810cb218348af82071cfe472474282e305da205c72f8e171cf60fbc30c80430e7e1d24743876f0cfa11ac2098439062e05cc19851c99c72389c40380350c1a47248af4e799c4e39e474291d322be181c8d351d39c4e472610391a69cf3389c30882e922be39a410182671ca907fe4038e27006a339c67481d51cf239fc31791c91cbe474c16c87451d0a0bb470b831503fe458402d805d0dda1d342a351d38c5e075471381cd03ce17fc30686110c263a047428e7b0dd60fbc8e8c6830bf9472673c8e7f100e389c01a81cd23a2079c30891c8a3a339e473f8e2705c647263a28e849cf3230c4038e27006a0734303915f03ce084472a91c704ce3a0432c82d903aa389c6738ce90cf619e473c846b1cf6472472f83150662159c8e68e8505da1dbc70b8e8722c205cc39e85ef0a8e473e02e81fea39b0c540ea86eb0e760b4c00c811d03fe472e31b8546a393389c17082e31c2e3a14334c0430cd1471e16c81d51c4e39a472482db05d2397c74283150dd6458245ec8d7117947160c7818d0051470e0e88813103607cc002821e8fd723743f54e4d9d021dd433e47d9903e1f6472651c18eea3a028dfc6eb1d0946f6311863ea3770fac307850107f911fe242847f0b2546e61ec8e749067236c41951b78b1a12323cac70308d646da3c6c78d0afa1e528dbc4fd0a02105c73d51b587de105a8d9c05d0a8d39e632c81d1012211d473c51b180ae07f28d7c7eb11ba20ba8d6c1f903f6005c2f682309cf339e410f51ab803205323efc7df119146a646d8812a34f1d1473f48178c120fac01b847507fa1bf433e47d58faa204a3ecc7d9102d22de2f087df116d46963a086e0a3470fc402c84a50c62109a8c2d1851c95468632c821ca33f19843318592a33b204c46d882ca337024411c821aa333237440e5197801a003c0fe85ed04590afe08c82be8fbb1f743fe449191b6206a245c4910af6122a8cac8c70fdf22843f751938fda464646b8866a31f1bac16a518d918a462e46b880aa313183401c81e6a30f19bc04e822ea30b0d2c73447d58faa22e431f4e798cf6206c46d88c29cb316ac2aa85d09c9b0744025828b03e5035e30e878a81ab035400b80d69c93389c73482e71c2d28b60868e271c22392c7018e7501be08fc0d08a2c9c8b39147248e5305223962724c27b04ee39e2722ce451c9a0a147245183812e199411851818c66197c358517f9c72395413a8e4a9c53082c1018e28a2e717042af87d30ba5111e2e191728873111c21c85469a0f341c6848546a2fb19b4116517b8b8a0f546a447698ed21d9c2fe5179831200a222dc41f0842080222ac45b0a5e1152334c3ef0a22187c20b46678cd2199c2c94647914a1916470888c8bb3191c2ec8644a2ef2384452517588ba11e23f0c7e1110145ce20e84aca2e31d943d8516f88be121a8b6c66b04610dce0c08373067d0d7e43288dd11090d761af859106b945ae32c8678a2d3188c32e86a4a2cf062c0d3516587420af41875163857a0dac178516182360b4a8afc1cd03c5) (ReplayFast.packedGroup 6 0x16bc3e785d2903723a442b48178f76202e3a987788ffb056c8b347f98b8239620f1c03d03c51e562d883ff0a29105e3b283dd8e6a1eba1c5c6030c7d0d4e0ea8637239d066e0ea83530642151c31b819a86a707540fd834f8e56472a19bc5f70bda01440fe42619066201a110c0df0155087604d85928437199411540958cba0a4c04a821e83ff18bc8d8405580aa151a0f8ca11037e291a0f7c0950516087a0efc5ab0a2d066e02e81fc8267025c1164117822e0c4c4318117062a38e41898e7503360ccc0ef81d903de0d2c725828903e204cc7408e031c4e073473a8e390512468440e88dd119a207c46b880b006a078c10387951cfd04ce71381cd1c0600d420b821b103e235c40581e3040e04ca0f8c117062639d40cd834b1c960b14713823304823a041ce878307c63a1a08bc19b1c4e07c4740811704ae09048c2411783e23a0471381170e063a14308819b0666077c0ec81cd19ce33a47018035043a0d4c73482f506960d0c1a782d31c9639d42fc86ed0cb202441308221066e207c410881b05da235c42a88db1c2e219c46481ff102e39ec19880430ace05cc2a39167145a0164014814d013214342c943539c4e380c01a81f11d02045c3818e850c22066c19981cd07ba1dd40f3880b11ae214c1c5421d83e23a0471381170e063a14308819b066607640e6834d06b20d4c7348e4b1cea0f7432c826103ce08743ccc491100d1c0e0ec82f90dd60b4a130c28f0512098470880571c711b964508868882f02340488e4b04c60b1e332822c83e3066c19981df058e07c21c5c19907150f760ec8e2705b20ba48df82d2858f098c7258e030122389c01a826704660b1a0f8c19b03be07647138ce903e20d2c1a886651cd239d411680971c06384412a86cd0d723a1c741917105321e6461942cda352201a0f8ce4b1c0607c40cd833303be024471380351cd208f4163c1cd0d921ae473f8e83058e1974110881f11ae202c0f381e3238e19520f8c19b0666077c71381cd068639d436486cd0d7239fc7438e830f32188c32e82911c061a8c11f88d1043a215441041178336389c08b81f11cd20d2c725823f1c050b1e713860702671b2473f41179c4e046c70b803903360b34163811f022e009c0088333039a339c67484171cd239241ee8e81032e1b94742861b0e061db43af838b10a6235c40587f903ce04cc30984fd23b91c0e7138039039a1c743a284fd1cfe04cc30387fd03ce228440746e59c4e00e40e6861103ce203446787fb026205b4198467d883e11621eec11b082e39247348e1703360ccc71381cd2312202c46b885307ba3a143ba819707150f7608d84171c92389c0e68e172312202c46b88c51cd2389c306819b0e823a1c3b9916b07ba392c1a88e74882f389c08d8e170072066c16380190666077c0ec81cd19ce33a40f7834b0686392c73a8261066e0bb474284171d02468440f88d71016078c3a287471cfe473432ac2071c71105e133878907390cde71381cd03ce201c46d881b23423a041338c2484c30a240fc8e388337077c0ec8e27039a066c32a88c305a20b3c2f385f90dca1bac008811b1d0a385c308803905da079c405880d11ae233c46288d5066e39a41ca839904c2099c3b68e4b1d021c0c32c84fd0a0219f420b8e7a866f077c713819b03b2230c16886eb1d0a0b3c08d8e1705da195419b48c38caa066c0ef8e27039a0c4c18a8e751c72230c1ca826104ce380c7258e810512196404881ff0922087a461c31310c739d41ed8e688f2b1af436486d31d063a0474386270cae0a54380c7990d45190e31286428cab066c11981f1072a39a20f8c1f11c4d066e71382f51cd2066c0f8c2551c05066e3808e27039a0be4742861105b20bdc70b803903ce203446787fb1016235c3f688c505ea39a40ec8ce719d2380c0cd81f11c7219541038e7f06560b5c0088027022e047409984fd0a0239ec3ca8619082a10e4409c62b0bf91e562f28795082f11ac20b46559c060bdc70b82f51cd2066c3808e27039a0be4742861105b200e40f3880b11ae1fb440388db03be076432a88130462007c19582d69027380c40d8e27039a392c04880a901b6204c10f86590cba3a0435c8e829027392c1468e8305721ae413846559c060bdc70b82f51cd2066c3808e27039a0be4742861105b200e40f3880d119e1fec40588d70fda231440388db1036204c0ef86550f2a11ac43180a901b6230c725821f051a3a0c32f82710571230e32a8e270c22199474087750cf1218e2fa85e51c4e00e40ec81cd000a001c04881331c9613f4280866b1cf63a0c20b8627002207d418382d68f2b195471386110162024472586651c991c0617c8e8505b20bdc70b82f51cd20cdc0ef43fb884200a219bc6e51c4e0734308803903ce203446788d50e021dc43ba8e870d9a3a020f2c091016107861f5850107f5077e72a8e2703be080c71c831503b2084473f862f03f5077e72a81e5066e0c540ec81e103f20ccc18a81d91c4e006402b82d31c220bd473481df100e236c40d87951c9609e404a91a683c30ccc18a81d919ce33a42f782cd0dda1bac16482011d0a003402e805b00ae151c70881e11c960d2c1a88359238e39d40d6828303422f2a0f0ce270c22073413c8235012a086c40f88d7101607841768e1702f2051219bc1e5062a07640f885ef03f5)) (q (ReplayFast.packedGroup 6 0x45b60eb916c881f0fbc207441587de1052378c4f90de1048627d812084030754100422983ae08a22eac5c10ba917462e085d08b9f17042e741fd83aa07f20fdc1d503f507e60ea81f88a2b13d428a451989ea1462234c3f308d110461f7841088270fbc20944a98b8612a22ebc5c10bad109e1f884268463075c1184e5f83ae08aa117c1d7045d08b60eb822c8957170c25544a78b86129a256c5c3095912be2e184ae8f6b17143da47ad8b8a1eb23d8c5c50f61045e08b8e5e85ab076416a42d783b20b5a169c1d905a50b3e0ec82ce85a30764168516183b245820d5c5c7035506962e381a4834f171c0d347af8b8a1eba3d9c5c50f65136e2ae84daa3bb0f148ee51f78eb247da8dcc72f237107fe0ea81fea30f075c8c3523182b205f20d6c5c7035948be20f8546a45b0fdc21a522b945a0cc2914c0190295489e22f848ca44b158c3e692238ca61d3a0d4c5c70351488633f91c69cab171c72a521d857a40f21c4c6fd0711136e2e084da8ef317042b187d324390e2627985a907121de25fac89311c9238e2e08bf490df106c8ba843510de21d23bcc779025e238a90fc1eb20b122364468432a43b139c2eb521b818a032401444db8b5a136c2e8521989d601fc0be854308b1485e17f8330a42b07ac815520f90be0fa28f0c81b07d12fe63ae875b0bf91ff63fe85670abe4812438c8d910e11ff68f087cd0ffa071490c87cd17f2264c4ca920ea4171a1c90b51e18f9a486c0e287fd243a1f340e0921517f2294c62e8757074e482c6288c5d02b6108461782a70d420cb46178c5d0b7a171c1e78c3d03561c940f580b523c21e8a90ecbfd1881200e4308802a3cb16bc8f24e4d8b5e393290dc1c5243306f45fc8ad8a42f19fc2fe521597f2239a8f9c15b00fe05f2473c1b123e5219e47382a710cd484e17f8394903b170440e521191d216f4473879c97f317045fc483591ae20d2461c7570b7a0ee4392879c909b230c426520f8f9a159c2e287590e5239e43d6874f0d660cbc1ca878ca41b1d5c1dc8372a417056c2e380cd03560cb41e74e4d8b8239328c2c5c50d5e1eb43d887350799134e2e3841d09a646121eec5c707960f72904c5c70d5e03343d6854117ed21b643c886c8a0b13cc2824e3f8b8e16bc71f45d38b82174a28bc5590a2d1ff60d887fc8fb7002c45087daa40f18542fe44178b8a105a3fecbfd0ff9224e4568892a407170471fc5610ba538b67458e2d040e38fa43cc8e910f147b63af838f0e221e3a163c1d7058d47963e891c291030efc8f247fd8ffa47ca423c7290f8239e4415c74f2372214a3fec1c523da171c3fe815b038a10841e28c3d185e07ac15383c918ba1c942de839f0316171c0e081a514a602d40668c510d420a7c4148825105622b446c88611102211c47992030f4614942b7849c8a2f13d428b451389ea144a3cac4f50f2948160e291eca4070e7c18881eb185d48062da868d0f1547fe39586490e9d42ee86e8fcb05c642ea8fec5470e9e194c21351fb8b6a1e2a8fcc75f079247de2e287c10e521eba8fac3c90b8a1ff28f9c1c5178d145e3878516a3e31f3436f51ef8b8e1ff28b3c5c722cd47b60de8ad8a3d7414c2398ec8a3d31f3470b51e790c220aa8f2c1eb0621478e2688446a3c30a7c477882791a6209a8efc143027600a28eec5c702ce062c0d651db8b1e123a385c70b0bf947661ba8778a3af15f42bf8360945b171c5164417878e105a8eac07900ea00a20c1c183061e474e19f91cf908a4736470884ca39713cc1fb850298671d4c619484391d2210a44bc8e9112e14a28e3c72f0e6617f28e1c5c109ce15742e7485f90c2217a8e0c8ef10ff234c43f4e598d1a13942464e4d89da17521b9c2bd06e52fee2e383c922cd2fe62d785d297ef13642564bf58b5a13842e74bf38c9e17f45f8c67f0eba1e2a28bc5b30a2d077e27a81de89c716b427185d097730ba47f14b1d91b2211a434c72b0e4e17f2210c4211c9a2ee2433c8e910cd108658e84210ace3962210c86917ee1f4c210481b9036239a433c85707d1108658e8e590b8e10845fd832f065a2fc45f9837d038a2fdc43385d317f216542d58c250dfa2fd28dfc7630ec217f28dcc4f90ec21bc28d3c29321a546862e2876507921ed28c2c0cd095145fe27a85b10a2d235627a8516884310843e488d48a270ffc2894acd89ea144a455c8ad115528f608d82ce884310842b3855f159a07245fb442191aa10842e284ed0bad108651e81c11639022e0b284210a8d0226044800d011545de2d7878e90a7193c429516b8e121c542fe4e798f8e1ca42e287050e1a1d6473c4e878eaa0dc43bc4e85857a43ea73dc2c506c139e63d68e758d4e1aac2fe4e59837a2b3272ac189018a0692726c1b11639392e4518e4991d2239a71cc75f1c2f16d43468790902f0e1440b4e118b7a1c941d6879c99d3062c2e3916706c205840b382d291ab235458e4c338b7a1c941e0879c984b1c941d688cc97fb17044334bcb883a116246fc8e111bd238e4718bcb0a0d223e447877911b2238a446c88d10df23844374bcb91b2223a516c3c502ce459a46ac1c517ed23362de87530f76205c3ce88c991be230e47088ea8fff223447087fe90d3071458e48678abe2072431d17711bd214e39485c50c9217f43b186a70f59207e382870d0bf920164568804903b) (ReplayFast.packedGroup 6 0x95476b4ef9847a08fc77c4eb39f6e3f6c1218eb2a6374c6c7f4823f1e0d4c6e121823d1d713b7e84c8edf04aa3efa38cd31b0e323b641208eb48e33091c38c531b9e163fb411f909ca6334c6412182551f854c66771823d1d794c5e007801f028d4c560068019028d4c4e103820b1f914c4600d801d238d4c3e103820b1f954c36788823f21411c6612c8fb881af16cc38c80d715994c2e1718f9ea61319ac72f5307841a3e8a982c01f02994c0e2d380a7033949de3199276a60316ac2aa85d2a5ff010c01452fd8b661a1c38c878aa5f716642dc52f98b3212fc2dc52f78dc6128436d52b38aae4aca978cacd25e2235297ac2d10dde1bb43d752f391aa2b3408d92f180860512977c54302ca12a4976c46700511e562ab87948cc7198c23452eb877e48fe350841b08ba48fc3d1521ba5be486c8bcd2df035606a40b29178a5d3471c3d952e78c824b964508810a5c71d5c90852e1831606a2065c425019612a296fc18702c2069a94cd29907f14b762758114a32f061c8cb52db8c8201bc96cc7e5117d4b5e906884d11854b5622e8498a5a71a3c3c852d1825e3e4291cc165247148f6051923c89d3157427485d6a59f1a3c3c652cd8aba139c2eb52b581823d0a8aac3b50432429a178c507256a0bc2887d155221e0b8c80552cba3161fb2964c6770ef54b1e3478272a45348a496492c72102095476a52c9846a092c1248ed8a58f08f411f8eeaa45348a47e48eb104863ed2914d2291d5e093c7dc52c5846a0934124909ca58708f412090d0a45308e411b8eb49c970034914462d808646d2226c7a11c9616e221ec44d087a151a315c62d0c56151a960c5970a0d4afe5fc92af8c2e4aba95cc2bd14ed07460e8823503c52ee695c92bf1772440a95fc2df05c63fca95cd017257244f2908d2110b710f5e2e385c507ad4af61fb850497eb2fd440552bb86c245f41ae45d589aa175295cc2db222d4ade11285fca56b224c41f51cf857a0ee4392920d239e0c3a8ccd199105d4ace20e84d108b11c6e38d878ca2df1a348b75211a422228a0a7c5b50d1a121a0a4c14f00220522958c5630ca61142957c6150f190e263a98388a55b1b3c2e752ab8af6173a954c757077616fa953c4cd09554a961f98592a5471abc25351d98dfa4762950c3f7223d4a7e30d929d8cbe17f28ecc75523b14a6e8c983f8a53321ac4085297a1ca14047c0529591aa2b343c5813f252718742095291884e151a91ec59f22ea48f4281528f82aa30cc294c7250a5223b2946c61f081d4a2e3b287b4a513150422c5287883a129a910c68724414a1639386f0a50714c42a2817ca5031a3427286e2a4ff163c246527d8c3e105293dc41b17ed49e620a861d091949de02b8200a4eb1d7c1c78792a2df13348b752738f821d64938c7290f5949be16586f0a4db1c9491b48a990fe22a2935c65308b211542a08669244949a61e581a6a4cf12548e0879a81070134041526587924982931c019028949863b287aea4bf23b40a88528a4bb0104245525b88c217f292cc56f0f3523462aa88d0a4af0d6c2c952558c8a140a929c18b03594946335822ca49f47fc5fc878ea49b118c244524b8836125a44dc63f113622ea924c0410821491e230859282d3157c3e985d682c705a40b152458abe138a921c55f0ba149062af87cf0b9d191e3238502a47f470424a523d90ee224291dc49b23821e7a446c59f07ee2234282523982c200a291bc7530b7d48d60d59219834a062c1e7520988be129a8e4c41b093546b622e8496a337181c8af519782c204828c4c0b5092d1f6e3ed889c84c3098416051858c32104a8bdc6af1c531d643d64bf788ba12520a1cacd11aa050c2094bf38086104a474c619081d238600587ec91bb203c3f780b291b7107422848d9807e010428a48d782d2014e029854691a7102456648d18b56173a0b1c1630051233e3248bf2919748248c248c18aca4862440c7251101214e3e388528e03188c38048b58b8e45ea459c5c317ed078e30981e2902f16a440b408b8b8e022a10dc1d5043522c60eb91ac915b18048e441ef83ae086a0e7c1cf03dd0afe1048e2883a7074c15f486183a2466a3cec1d7232d08ae0ea822a8b9b07348c442c183a60b02161c1d3058507ce0e781f2843f074410f43f987d60fe21fec3eb07f9079e0e681e6892f16ec24b450789e6141a281c4f30a0516e62dc85cc8b7f16f43ce41a38b7e068a3cfc5bd0f3d1e6e2de879a8f4716f43d1449d8b76127224dc5bb093512562dd8494893316ec24c484190c221022bac8ad0ae9200645688008017235c005489b91ba226a432c8dd10c9202646e880890ef234c43b482391a6208a294c8d90a5120f646c883c8faf23843eb487591c221d244cc8e91131212e474884a90ab215446848a190aa2302444c855111121ae42a886a910f228444347e591421f923fdc8cf0ff5178646d85e0913f236c46545e19162178244ec8b50bc1226e45985e08aeb227c2ba4899913615d23ebc89d0ae914a644c852880171f5c00541f5839e07d218bc2f90dd6047418b82d28a27155c2d88512a467056c0d347a18b7a1e82271c5c109c539363e88e4ca3e715948f94a3d83b228f28ddc03b237502560e880948267075c09951b183aa46c28c1c1d72305463e0ec918e88b7075422d517d83ae45f28b8c5c522e1))) (q (q (ReplayFast.packedGroup 6 0x22d20d7c1af18d61b34180853d0a5a06de364874e834331ac17f830105ea06bc13082d90b82171c1f181b71aba34d46d88df11a3234240ca803302321b9c12c8bd31bd20ccc9a382c31a4e20dc0d087dd162e072409841b7a70606bc13086cd26e206dc67e86d706561d242c0830d03f2014408645818b02096467c82071a2116066ee82071ad906de6358cf705fe34ac0ca81af0d9a355c2bb85810dae12346a7832f065611cc0db83a916e9341e29d853d0a7e14b46998d0699fb351467e82411a29351611f82591b0d34266c8823f1a3131ae68482611a0a35146a981af0b8a171c9b88c6b1b660f5418d86c91aca081c6db4d3b837a07145654d09835e09841f28d0919ee346412b86cd1a2934266a982550d9a3572680c32f154506be13081af1b85098613085c10b8e239c58281bb168906be9c18d01035e34fc12c823f1b3e35d46848d9907c636943a486cb26e204441868d369a1309846e041af8b8a171c1ef824b055a08e46a481af268634ea680c5c50b8e340467b83df055a08d468481af19fa4d0e1a283d09cf70c6c6e4c62f03f5370673d8dc1268634fc12982391aae372469d534384b2092c11f8d9f1b9235d273dcd0119ee092412682351a0a345467e8dc98cca0d1472f4dc39b823404682824919ed37066e08d3f049e35126e0c24b04aa365a633c0350ffa319a6d4cc5b0f7a317a6a9cd5304b209546dd4d67901e1f940354d618fca203a6a9cd4504b6355a699c2591b8533b611c934299c733841078d4499af335c676820f1aa5335e1088cd699bb06d458b4c67a6f6079a55fcd3f19ba084c6ce43d98c5e014410042958cb2087a130c295071a2afc11982d905fe0bd4180826127210f4e1e9938f17a10f4e0d8939484c3171c2e283d307b20c1c5e98d491b9234cc6d4861100721b9c08c826103cd0f662e385c507a62f4c6a48dc91a6636a430880390dce04640f3880710660b040f58d67273607e44588dc700ae35f41498d22836f17042e381b715510a561958abf052a0a8463393890b8a171c671820307aa0f646b34ce3957e0a5463382a127120f6445a4c6798ce07ec0fc862f00a2338c6a98cd7842a335a671c211041e4d62633c31b1cf62f4c6a48211041e37048c08ce2852b2afc2e285c7273a0cac1ea8d9926ce35846d0829518cd4e7615b9382a73718cc0fd539980ae07e29cbcbd31b814d9e6cc85850b060d8c5e9d36717a54e560dd8b58a717195c33d4c6ba71631ac1d885c50b8e0ebc9b383a91cf62f82635d38b0b8a171c5e98e7b18cf319c1d983ad17992f4e2e285c717a631ac1d98bce97a717142e383a5074e2f4a8b4c49322d14e462e085c727224e4e5e881b116b14e462e381bb271f0714583538d8f7e1eec63d4e7b8b0a160c73d538b8b8a171c19583d4a71335146cb82031ac906de0db8b06a6f318bc9bc538780a207f29acc1fb03f218bc0288ceca6ab01440fc518180a2362e31781fc9ac33584135935526b234da6b0c5c30b8a1acc8c08d379ac2362c69b82111ad5362e10582031aa5358669f8d9d040e3582692c5830aee4b4a606c5c30b8e2c0c58f80c116552f0e6928bc3077a3032692c3c3077e2ef268ecd251a3a0a646c54d2585220a3c69253838b82171c9c1536ba70e0a569b5828505294dae9b58d98a70f34946e382831b414e0e9bf9383270b07140e08a36a70717049bf85c727032c5c0e58a0ea6ff06e40d881bb14494df61d983ad074e2f6a633cbd30756319a9bdd2cb01514de60fe801d0bf94dde3f780a8a6e3171c2e0937126eb2c0c9b9c1c517814dc62e0936f83624db60dd8b2ea6b706540544d1f80924d6a14ac299052a347c1868d60a6d70a1c1408d23061a359a9b4c63303f94d9e2e285c707620ebc1d18be483eb01240fa5365886219029b1c65d043d4d863118640a6bf1444316535d86360f525ffc04b052e4d6a0dbc1b716b12eee5ff8bbb0782301a9adc62703e51a1634285fc9823305460984b5182106be19481aea6b3170c2e293578cd618cc35853558b86171433586290d614d4e04b916c903307cc32088a11031290e25a8a42957f0cbc0d7c5c1157e06bc9a98b2e957f171c55f8b02835f06bc9aa4abf8b82171c5e081bf157d4d560d98acea6a706dc5524bbf977e06cc59253518c6646c2293c0f526850c362e185c7012e015c06c430b861a149c185534f8ac6159c043534d806e0fe48c980aaa69700bc8af534980ba015c25453478cca098c09953458c1a4cfc8c6867aa683188c9a05343812246629a0c60725ce4cfe01a915ea333197413d82b52332087a99ec04b0c4a467613f82b5233a07ca99dc09104ea087a99cc6a10f3d4cde20d84b9092d4cd637582d2a66715642d9870f15991a263568423094d10262d8845f099a1a2420484868897112c30c804108294cc630a861b0e9d4cbe2a784b90b714cb62a7932b8b3616e2994c8ef11e221fc45584950a3616e2993c55b00f204fc0be53259dd63f2412c90d0a64709cc72f5321808218642258412a60f16cc2da91b49c63187430f878c9c433884108820b042a3872710ce210426081c7184e21a60e388298fcfd904aa3bda98ecfd704aa3bd27dbcfb71fd63c2412590ce9f6f3edc77882491d753ede12a824f1fa138ce7db8213040e38ca7dbd045040a398277cc03f010d3ace7598ef9211e) (ReplayFast.packedGroup 6 0x1eb2950c0cd254215ec2bf84a92847150c0d2542182b606aaa0fc7650f5950762768168a837157c3e485d2911f1bf444794198a3a2332337c66f04594e7e73c93f8999b1374329868d0db132e63de87bf19992f963df8cb891a71c4c2ac88d297c32f945f0519d837a4672960c549258149be398926ea483152c9204e3b830e38ea977c66f273d47f68ff91fca52b16cc94a48cf8f9a233a91fc4b3247d4bae39292eaa51f0584977526b8ac649aa674c5bd251d21be259886e86bb0d7467454178dd61c72326c64d083e11424f8c7bd13e132e63de8cb8a82b094c75a54138c361c72a08c7530ef5503e3af91e8a81b13ec27c82d2a8171f1c20b53d78ea61e7a9bec45f26f945fe2ac917e913b1bd437d889ca77b170c22f84cd27ae4822328c4b52779192e328864b0bf94a9627b92a4a813166c3bd53fb9f8a40541238ec2a74f1b2c9d3480b8b36202a9e0c45f09554a9e15882b30841145622f92a6881313d42e1845f099a1a24204440b88161452432c8651175132e22f84cb250d102620493c09cb316d472c4e7f9cfe401c1029068a6071d643e193fa870f0e1c981538f8b324e3aa03d1b91ce921f643e8871086950163ac87c31c2d500e00980250289232e3ac88ca8e5f1cbc3d754018c3a46d22b9c0430ae5318e1d58c62808b159409f804497cb0ecc5f253ff836206ec5ca4d1f8412347a1aec1d903ae0d729fece3123694fee90083011c2d4fe63e1875924014fde2be87aea7eb1a449f9c2b704e54fc62e1845f08121a243b485930196471221ac41b096610d29f7d23100514fb63d68de91ce94fae30e861b15994fa61e687aea7cf102c24453b58b424ed29f2c4df07fe122202ac05900a94f8e5d78b9707ee2e8293cd27909114f868ca867a98c70ebc63153df89ca044246cc60703cd13862d684e10ba1101e02b80d0808b101c46c80448bab175435784d50af615f425393dd8a821eb293dc4b324f54f6e0da8aaaa7b306ec5d953d78a6a164a9eac1b5037606c455c53d38ac217429e8c37d17154f3e27586e2a79b2c7c1598a14a79713b43e585d6a5171ad49454f459dee397406e8f448e6f1cdc91753c98c3a103a9e3c6b30f154b2615683e891971f0c46551098b4a0e0c9644e878b4a3a1a7ccd1091f320b847ff53c58cde11a29e1c4b722e94f063b48592a77f447c23a8f0690b7208c42d41df8aaa077a9dec52317ed0fee1f883faa5a71f4496953bb8c3a185422847e38fd61f8a2eac7cb0ba94ee673a87cb0f594ede3e591c2a76b04b444753718b4a4dc29d9c7e500dd4ec660182a508414ebe1bd83e8a75b21fc44853818d5e4e029d5c2b704da1b2c08a52dd80fe4b7269acd5d1a6a0b846d853a98cca08c29d3c6b70f594e963eb88eaa74738c420753a183f207ec02d834e82c7058c2a3539f813a08c29cec1d704d1461622191848237046c17b82d2a72b013404053918e6a1eca9c7c45d096a1a8499487a0a7131a8405d92d4a70712d497d538189b212aa9bec425095d4de620f8638a6e31d541bb92c8a6cf1d4c908462d8c3a18b29acc0510109191e25f83f70c8e16e264ac21906812f961d583a519292f869be8be117c94d161b5837106da30e29a1cfd31c5a422299ec3f109ee151a99dd2ed096a2e4299bc8fd039625ea98dc949037625ea918c55b027248c2976c4b3097e2e9a961c9770376251a95ed37f270143d695e90f30d8e43d295ec6d10d9643b2958cf3105c63c02090c15902412f861d28be092e323ac8e6833e8faf13cc2cf87d692b725c44b9802880e7256c4ac802880e301c40008072a5471e848e092d496ff0e9c1d08b7ea543135c2e8852f0a6612a4934c58f034949062cf92bc97c30e841d38be0a33b071c0e48a2495972b2c0dc81bb14112b2e56581cb13ed403e0ea93789f6309649a24edf84164cf2446c54b11193a2e11c933a9c7705840d24e2d846a4b0a6d9c5c51b6533e62cb8cf88ae7187c2b9433d8ea60cf2710c16724d1078e0e681e28437098c10d4e118b5e49026f4c2c92371377625684ab084a4bb2397c7330e5e46fc73a87b0892b12e420d84949b8f062c2e3875f0b6a164a6e0c18b034936de22e93369b6713dc1f885670e52151a6d2c7110f19223e37e888f0a0d367e2aa85ab159935d66ba8e2d041a084c7d84d9789be355a6c8c23104d1361e2c887909aeb3a2c8388205201d34562758d56857f388468a82bf1f5a083c71d4d6da6363b7a6b2c1b311f9274638c825726310d561aa859293974c8c135414f896234440a789c9939212d425f89ca9393274425c89c8829f0fbc1f9814e9aaf0fbc1f8807f0aca114a6a9c4d91a65353e1f783f30b6a1a342474d4589664a82699c3f307e24a8a695c4eb010134567108e571fa208148194d1187de0fc49584d098ace13dc1f8872d02be151a683c15b0a8d34160d8897a906f06f44bd4467906e25ea063c0c708ce12a267ec7c724e133e62a485b891b7134446d477d8d3218ec36d45738a22105219ec7bb1c210cee19e857306751dde3bb856b0ef9338e04b9250934f338c6cb49a5934a269c2fe4cf78526371a66bc31b03f131ae6a98d0519ee095c68a4abf83b2075c1b248b58ce217f241bc1b113111606025919c8a5b0144040430d99ae2afa130c5ed045906be972863e834306bc0d082610b8a171c19583d51a0e)) (q (ReplayFast.packedGroup 6 0x1f1ca3c874ea93f1c9492c549d8836518e22e9462a4b34cbc35088a310f2392492c8494a93716d434a87d8a93316cc27a85170e1e4ccc3c5804308fe4a4a930c88b10f249ea2aac72924c1050e2d585550e2e367ca478142a92f02d40d4525786b2495a8f6c5af23d952563949264a9271c5c8bf51df8d421e8a46ad1df11a951860ad8e5528c24752a48c7bd07624e3aa47c6190e9d2a062cc84b5150152362b18458a7ef1ca49fb941aa91728fc60181c3163d0d8e0c5876507920d8aa36c6270cba0a34a365489a9123eac1068e7ea913084c73f47d58faa07caa43c68f0f9a1f62a3dc5b107fe121aa06c55f0bad464ea3c86d89d3344ec850828d20b138363dc8a2885530aa4a1c4df9803600840694bcf82b6069204cc09901a50b5e2f982d6979b0e945e78bdb07462f325e7c3a107522f3a631d193016130be07280df1bf130b6987902c9857057402943a5874a318a614c2471f69309e70680ef1d312b460af815b0799138e2718c2e949b1ca495486a70d5651ea271ca4d290e2b442af84e3281929363e98c29290e2b4498092cd185a309c2a6859f07ee50740b48a4d09aa01946158b35014621baa43d41d0ac229342708bfd186230a42d281690fa61de426a9301184e30ac59a8c2d07ee028c2a5886f00ce1082a42c417285e4c243d652c58ab21052716d485258a38b484054859f923fb411d8fb8a9071af4a3c548183120692a3fd3a120b11c6e343871aa8fb1aa494353958ca60afa9b8c07500fe05d494852fb894a0352975c5670e52056c2e387c9240615e42be857f0a8e49c48d181a4a5531aeca3c52858bfa1da438482c925090b360bb92a883eb00bc0fa82cd22bd4aa601f81032729066e9d0831f0335372e3068259267d36960ad8dc094b716bc52d4a9d90f239245fb85230f352a6e01f814c86f30eec1bc884d2551218e2a784bf26e2218c97d4971857a25c44614a99a742487a549d2210d7238a2545cdcb274241821bcc75506ee325219fc75506f2060419f4a0791d623b447991cd163a217c19d8a0706152a06350845d26524ce253dc68f0f9a369253ac3dd146b1644710441988322a62511c5230939106620c8a350362288a52dd47d1c21281e13a83e88833106453d8a07145a29d2503ca07153a2ff454d87530abe1f4c4718a8b0bae4b3452d84b109aa2a049758a92883310645fe8a9a94d701740fe4419940e2a743dd8419065a29aaa3ec7590e524e9c73c878aa8f745ac3a74a078f921ca42af85c1283615e42be857f24e2288c0de8a0702b606942a392cd234551e6429876119f9106620c8a6b940e06f4511441994ea0e8420c8a9d24da23ac8e68a2314ea0e843aa8373065e29aa20cca990abe170439487c9144651e443d81b1146a06f4a0d85d7140e15e42be857f0962056c2a39271034a10642528699016a126c549547994ea288c1d08755239a0dcc535832f037a281aa3bc21704d92a6654c81c5144551d624c88a2a8e70dfc1f453859036230a3ecc75f07221e420e7c7d9039d4af639487b2a4331ef467e8c5e916b13dc27c85870b1222d28c6c61908294406237842d07f13f862b085d69f23124c2634f878a660c7c7b34f838d22122a7b3c3530402016c2a345cd85da1732753d18d03cd3a9690c83d48b03189c10185809d474dfc9c292bc8333005c0078084832f06647af8195032e3b241018eea83333a9475181991ec13a9675281991eee080c7b64ea59d4e080c75242df85be44047c182e905b63e1a7afc195032e3ad216fc2df1ebe3fc41728fda9ebf0b741758fe085bf3d7c7b082df1ecd3e0e8808f8305c63e42880c2ed05ce0b848805319802e003c04047198e324c6412d82451d5d51c68658fe704064132a37c6e7058135860188d6100dd51b60f98005043d51ae2c881aca8d31eeca0854678aca0fec014807708a5519615083e8a8c749049d6d3ad092d50fe06684d9287d518608292a1830e069226bc4d7254149360ae80c90349011603f85650b620ffc3ca84df008a114c09c924d07f5517e0e281c1141151760e081c514d9516e08c8130a8b30814107903aa57329f495c8a6ca8af515ca2c8f6905ba3f8aa2cc2e705b63e22a2bcff31f260b8488154559ce610bc89342fd85fa4582a29c019003e034a08ec2cf147a04740be52d18b2e16642ce8b9c977b1bf496841b383662ef26b0cd6103c551469d081fb0c5e0c32a27c09704614ec69d882a7055a30baa26c3c9031649848b8854519c606b2a25c8e5115633e2a24d0df20c2080c7ff544783d63022a22c0970451510e27d84f50299510637582d0a87f056c72a81a50226061c8ea52fd8eb21f0c1ee470b8b664bf4385878aa87b011c01680dd00dd50ee300862526c9505600780d2a64b4c94a0a540d838e29326d7d40d1b5d126643c8e49093150e60f5829ea86f1abc93946519c9221e435086510f35109625384ab084a0342a1ac01703f950ce108933ea64b50cc992824904963c2a992d4331de60954992543384ae09641268eeaa82b50cca0a8eb104b64c92a0ac251282950ce7e98ebd049e3fb2643c50105da321aa18c34f25211f163ac85af0f8a1e3aa17c66d1cbd36961c98da4a85b1c943de9210a85716cc3ac878aa85313d427c871c8933126c24c852324b1509e394917302d215f436187aca84b105c39a82310cda) (ReplayFast.packedGroup 6 0x2d5a621d453188605f4623c14d001a5052621c04d0332034a436c41b07ee117421a886d092d310637e92c0987f30fc1f79332987f15649274c398d221b7a61bce2304123e92615cf9302de39ca5e4d3a1207919463288b4714aa2d145e484e50d1a16d46154c35a402163472c4c2b985630c61968c4898571f342108b49129a253c2e38129167231242b38b35077e07ac54583cf1d4a0a9c3af818b019a4e6481d878b168241bc08186a109721d14a668b3c9793056c6244651968e29545a28b49167e1f345e48b37065e1c4455385510ca22d0406684d9065648d429985430a8a22cc254874f0af616349e34bc983922a9c5e4832d16712f265a481c9154e056c09483070e4a2f2459d830f1682033491a4bc9825237048b38b35019a0e7c9c78b408ca304a49c188a317922ce45168b3516761d5c3284bc982521c9459a8bc7877e4e3a187c2bd118623c445588ed163a0ee439293830a3e0c3a5e2c8ef10fe49ea5a3cbfd14a917563e585d48283050428c4a55968e071462d941d14a92b6e38b81de94ab29540e08b4691c323840544a4f8ef2293a569c15b079e069a527cb3d038250745274ac1837a531a526c7530e4a0efc91f4a2387964e424ccc99904f20a0c85149999eae09dc7a04997a36650c2426c7250eae483442687a2924716d48b742fd8dd60bf2490c57d0ce1238e0a88880872f210c8b2431d8dc2139434b41ad8afa506a094cc4f063a0cbc09494c115b504a618e832f035a04a462788e30f6e265c1c28999037a248c490839693331ca4932839b0842172427182a70abe15c4a13902b03d606f456949978842172427182a70abe15c4394894d1672253c0f5839724ca0e6c59d8371284e40aa1cbc55f0e52174c2be927127d21aac353916b0e9e193c9f6431d8f6e238c09481ad22e60cc4a0e82b90842157c2b887290b8a15e42be92710d561abc18e82bf0d76503218ec55f02ea30ac3bc9290835b04a447187b7065a06b443794bb158106b63db88e3082e313c195839702521724271855f0e521714a608c35063a0e7c1d783a3257a1ebc5e2857d0b1216440b393b70a8e468c0d6431d8842172427182a70e5252142e2886f132e0c7418d94270b92138c2af902b21023654145828d0a8e3d0c86991a309d24bea4cbc729257a1ebc864857d0d86490a437c3cb27ed04a66278129065a21ba094cc4f0252159c437c86f15b61efc56c486f989e530c3df94b8900b0fdc4374129989e238c3db85710252138c3df8c308ae317149cd93a1034716249384129989e238c39484210f6e317c1cf8129283e0f2434c82a70d5e068c3df81bb1791068e61e8bc718a207ac0aa9381053e20a441288050fc22c740d183110ae2288a4cac2bd06ea40f41688a3d0dd63db47d282ed20ad04a662788e30e52171421087b7054e04a43df8c3f188607ac4ca86af0d56265c1988397268a358c61c49978d5e314c35586a7132e2664394916b149a1d3c32986bd188e12e48184995989e1efc47192190ec2265419781c915b526566218c3f072e4d1462b8c38825310841538993132a30f462d8c4103d60dc46d4927129421d840948397186e315e168921c82530cbc38b830106062b6462b8f6d02522d126d4cc5b18820dc44ca89930e521a9c35786ab1b5245ac415874f05ea1af48154da998b631041b88c3d0b8a0cc41cb8c371ac7358c81582bd057240f49b8811c98bf313c47184210f6e15546d487bf18be31026d4c7290f5e1d842aa92bd1332265c4298e750e9e1c5497a8397299230e262fc3a30e521ebc3b08555257a264c4ca8c3d18b6214c73a81eb06e21d3c38a8397209531661088fa68fff07ac3ff4339a03240ac19c9028989f238c3db8c4f0ffa159c196927323ee108461d894d129e296c394917b24e625344a78b4516722cd49cf8e7903d60a9c59f874f244a4cec35d86bd206131560df8b3e989f2ff43fe8b45189307245534c3b86364e6a56ec2bd217d295e021841091c736a447187bb14ae1ff4a0e81c114a9295e47187bb168e2ff46d448e39b522ff43db8da929a2157c4718c4f18be31245a4930118b2152c1fb81bd15ba0cbc7f08c3b283a12c426a86fd14ae48f462a54d19b521edc9664da99b521ff4a6887bd169153466d487fd1689533e0bb866908ad53366ba84590a6a107c333881e881316c4204524fa6661c3c2d98e31249d4f7696f82cf207d474e8e9830aa70302d405b80c114a631443579381116616349ee473383f64e6c3998e28a99707ec9cc81f90be200348bc47ff876a40fa0c8c023004e064495241718ffe05c2742c3a11d0930d61bf93451869060e15e8182a99330fc62183a9268a3a12a63c1c7142553163509260a987072462d4da99b521efc3dd8c5ca98306f45a354bf8e0e39d2a5ec57d0ba552ee0d88aa6a97306f45a24c05808e10bc03792d90bb11fde1a182f505a1109621280d48d4b30143df8c0283c3189c24980c30d4a21543fb403b80760782a5bc04f02ea020240cc2070c4a012c40c54b58c4a1f52a59c041252552c63df8a8ca95f11c40798a7ea95b1a3c3ec54ab8fde02b264ac36d19294aae2ae84cf25564a1aa54c1bd16d549869309240a8ef19cca3b54a7a472151aa52c41b0976126a91dc6a1247551d6a3a8cf8a41f483c45748478ace211a415c7291055528e2b394a18e52)))) (q (q (q (ReplayFast.packedGroup 6 0x69a2fcc1d7001e008c04b91788be351141148189035116ee306934a8b4f14e42c941f183e227e22caca4b148e1ee4524456d8e0628b48c7456b964207ac5af45218852109a24dd3d51a762a8c0e48b16893315849e544798b5e1d7c1c892d288cf4c94210430f8b6626a20c9c6a107621e820a7d1a10a8a2fea013d27b10f621d42d3845d0b760fdc93087d7032611e200ac027029e0c3c00a41418b4205020a7c01503625074290414186fe241a00ac01508ce009e013814f028212640e0895e8933053c4ec81c112dd053e0a0890513b223dc0de88fc804f507439c8141002a009c3cb85c70bea17c400e89c3145a26e44d186b104021a844bd81bd1282159c0ad8da5267a263c15381eb206e1cfc0818d74804f00540a0802713ba50744e14027802a50744f74015829e005401389dd22f5009e0a089c71b66072449840158282005401341c38a8a3e1a00ac0150386053c24d87390f7a17e43928595093212d42cc85bb0f3615440a885b92422228c2b68897083615aa3cdc4990f36153c25a85990b72228c43c8db7016a3694493479b924e34544ce45f9893228b44cd4595873e126425a859925c247bc49380b50aa216e445188791b6e15ae4de899c893312d42cc86a10b3a1d4c28d938f24b20e7c1df92e1016a1264a3a88a3106e4e0c2b1855122de47bc496451b896a166428e85230b7222a45fb449b82821ce44df8595145a26c44ee899f13ae1a841df87250f7a15ac3d088ef11e221fc45585b90a36154424d8935016a36922cac9bd139115ae2e485950ad6166c4d489cc8bd31ca43e3941e8b3b166422e9329153a1e6c451851d0b71070e0e581c288af158c22b41c3838a23f200ac1cb002a070c6b288fe8387070c00a8023003a27544a241c3802a05044af81c31209005600a8141004f07144af4015829e1ce41f984f71b8e27744f48a2d0b9216741f984f71b8e00540138023003a17a40e28949130601cc4a983ad0e4a1d4c92c942d12c615446cb891a8bd317242ce85f50bf217c42f4897f1376269449c89431b66365c4f9949f139d24e62e4893893d31ef43df89f293bf0e14a3449dd8e521f1c93249db89da3f824ecc023003a27560698da493a722949c149d183d60a8c80c49cd93d2275454089f29367426484282491f7d25ce80a8f2f047e42d24b7c9db1235259e1d18c9492b713947c1495787960f740b3946a8c8f15243234949897226f44b1494591ee06fc47e471993a21c6249dc57d19f9244e83b906b09263cf2488d0831f963eec11c8eb68b3b16744bd85a90b4626ca41bc3ef139a4ccc4e7459d8b3616722dfc5910f1514860dc88fc828314842df8837028206c448d4141828214842df81b903621f4c7f084ed11f9240e439888b08ee1dbc28141418282148468285be8a43050441b8739127636cc48189ef0eae171c68489b90b7625ec0c0891113a611742d3832f135e483442891cf0a4215d2488c97b12220cbc4d74911a5ae1eec6a789e8920f1bf461249038b8e34246d9815b002a009c011801d17fa240c4c1897f00e613844ec917302d20cf44b389630afe12c4477845d0836069443f9188920736cc5fe89450b8e34242dd818112260704483845d0fa650749808903122210649d2833c920f50744834913a83a070448949458eae1d544f9493b9282507448d81c111ed16fe0a08989061f507447f81c1129105060a0814f837607144a44141906e277c68888370e72053c4ee87550b8e159c0ad933d0282228c72485bf118645ea0a0c59b265e05042e48cf9038a12c44b18d57266d05062cd932f0b8e34240e2859b06e20fbc00a8027004600744c1897300e6258c61286f30282144c4ab830f12cd053e68885c7106e24ec4f989431a1226ec46188f11156053a2cec59d0b2e25ba0a7c14f19f207144b7493b9a2220dc39c83ef2666256c4a2893b0eae0e9c0a78cf91146392499c892692b71ce42e38d09002a009c011801d12b60714039495b87de4ccc00a8027004600748d981c512b546ce1d085c90a92165c0e2933713061d5ca1684b10972355c4b14d118f7a34448bdc1c51305344641b89df9b6627760e2891a90fb0fdc2a6926124f605bc43e414f8e7212e4258814f1a22273a4edc1c711f927662738d10920f241c270c55f09c126f62758d108a53054429488c293670fbc4d945bf8e3e1cb44de83a70b7d26ce4f4933313c925be1f78015004e008c00e895b266625fa41bc837037a071ca0e88fc927306fc4f44837839220da39cc73912de24e24d4c75f22f525be0de896e930b15341bf93b4902f1dd423b473992de26148d989db0b8215840ad933d0e721cb44d94739a366276c2e0856102b64cf41f7881713b2367c39c9300902f48644ef83ad2366276c2b0815b0b822ff44ee87bb267a1c7c91b88eb11be205c37e832f1351205e90c89df102e25ba90cd2191b67056c6d9521992de26160d88984a3a31c5c0a051b3838a25ba8bdc5c703164a920a0c55b028145be39685c702ce4cf28b2c5890b06151a03dc07b0229420e8b2824b047e420a8b2ceed046a3b6a851c6650265361e2bf8d869eaf4afc3c84f418b662b326d4c5ad0b9d358e34591d098bf215441041e18cae078262dc0fd086201c262bc55f0f921d3a629c6591d1531462cd944b23b105c62a581712481313e5a88b5307ee) (ReplayFast.packedGroup 6 0x12a41f5802f05862914523880f09724eca278c009050a0adc6b943ed87c236040db8cd9005e07fc6af820500920b0c40787e507da036c035806f02de10a42168d2d1afe010c54943ed99b206dc1428d7303fe357c102802f058620443ef880f0dca0f846c08009046616242c384f909ee13d429a86c90d7a36146c484a70ce218344ce938b1bf2192c6bf846b11d10f861428d730daa06de6c183e1036e33621f0ccd9005e084c16188111142203c3f28607050a35cc1f08d8107da1b0c6c443ed99b200bc30382130586204445091bc87c310c403780470092346c6af91b10c421902142ccd9005e0024119820f0586201c40888092352228441783e11b0203fc1f68d890bc20ad46af82851af639ec6c1860709e10fb666c83e11b0200bc10782c3102222841f684ff1b050fb666c83e11b0203fc017820f0586203c3f284f50c520fb45fb81d50026357c024806f085210b48c68d7e87db0a8433a43e199b20a841f083ed0dce360a1f0ccd9041e0a84004826d0f261adc6c18cd91b120f845fd43eb99b20fac6b985cf0dee360c1f687828f2700241198cfb04da1adc9a08d8887db00241f6826c8f0733641f58d73005e083c161880f0fca1fbc004823319f603c40378071000a06f405443e1805e083c1618807235217841f08d5f1cf635ea37bcd730b9e1b9e363867584da00222f0c2811a3d173e017820f0586204445085790a5636042e78c5509ff083c21885d887d70fac66c43ed89ea10a42178d7f09064f221f5c02f19f2361430683eb1b06084c161881111420fb436086d71b123604278c62326c90fb61f58d8319f2361430685790a56173c36191bd1b110fae2bc852b0da61b542e742c3801208cc8af86110c0e36343a28d82836f03bc67d4009801206dc62685790a561b5c2e84009858600240db842119f6096412a8d850f0635e2161c009036e315c3798c4d0b1215e41f582c30d9a1e4a1f5c749036d0b0e00481b70f06361462b858709ea15e46c182070426357c66c809f1a5a0b0c0208cfb1afe123c12c850108ea312a161c09f00a2075400481b70f06361427b84fb0052023462b8d2d05da00243088cfb04b2065463381cb1689027e27a84fb05fe2a6a004c1b718ae31342c5858709ee13ec2bc87491b060fb400482c31b0a0fac27f8d810bc213c410382131abe33640ea8051008200a40e58cfb091a027c239810314a117861618ccc89e3184427844ff836e1b5c62643eb858631340db87491b060fb462b8611039a35fc01e86d707d513c60d78c9487d735fc1f58d851b06161c27a85350af214ac6c08451090e10ac2378cb1188a0fe465686750dca2272161c1b70d9a3132004cc4d036e1b3462681b70e92360c1f68c571b0a27c43ba8d79058613c40048d0487db188c1f644f18cae0fb63608d88858713d437b86e70dea35dc17a8c8c801320cc62b87751af206dc3db8611039a334427884f50bc20fb400489e30dfa26b43e382f505fe0cac19789ed1aee34b44db893f058613fc2944d05989a06dc3a48d8318ae18442c384f50af2201c45c8c950426336431e84290dae36042158d7f008249e49244c959b9633ea4f8cd85192a29520dbcc57189a341468481b70de614ac29b8d8f0e9e47fc364864f1b0a1dbc35e88b513e2279a0dbcc570de631342c485370af214ac0db878a9a13313462b85890a6e1eb4379852b0d7a1d3a682c5790a56174a67cc5790a561b349564c5798ae36343a08d8f13b235e4094825519f5276618089d898af315c666cd85192b096467d4c579b1a04a43a08d8e989b35cc626824b19f531366b98c4d084131563a48d82989b0844101820f1b06357c66c83d906360f7c6bd4c3f86660e6a5fdc7491b1d2fde27c84f70c2a4a7256bc5011b192a7602380e700dd27663c489d89527161c27a857924f21042540c1a51d450d7e1fc835f098d078607181e094b708dc7854245a686296c76a82451dd5296e12d8247210127ce4f9824b04a608e47e149f393e63af411a8ee293e708ec1268eae93d3188c017821308624b9c8af49df88ea373a4ecc61b2851275e2398dd281a341f48ae820d1d29007600e802301a127562a591ca9393272478e914508e645224e7c42d295d27362e185350946164a4e4c9c922a211c479749c988de11d479141f58c4e07d21aac35706a9271e01680f300dd07860258297011e0782409c731102526fe8ce945f1572072c4fa49bd881e4a34a4749bb802a26c626a81688f971f2c52d49a98f862a4a483c03d120d16a62d489de934b1f3461f484d877221324d1c7352909267e6a7939e933b182c880499b849650ca4c7c7c9284d25fe3e68ccc8c8f166432343fd8c260ff23e7c7cf23d91fde3948c568c1f0c4c3fb446588ca51f201dc60f007525be04e93c48cdf027433748d38b62234a4b1cd330029257e6a9801492a746c42f68132929300548fe49438ab64a52405c7b9101524e62d091d8926b16c49f249318b5e4b4a1fec03d07f90f5e1eb8f66925b056c993921a924f1d9c93749078c264a640f1490580a24da247fc60d22bd0bee17d834d023e463a47bcad718aa313244bc2e105ca405a205c5b1081520de94b90f88f37081c10190ed1de21e6c87947d78fae20dc7e7820b200d20de103820321cd1f5e834903104223eaa3cdc25902511ce62e385930a72)) (q (ReplayFast.packedGroup 6 0xf8c09086e7a3aa05f21f1cc0b02ee0afc15b8c3d03b608647dc43098afa506c1b987590eca0e6424d81c5065a0dfc3b0876505a22f7c1e68e84837f16442be81bf0612388437343a5825a2ae2184c32d037f0e7c18483a3074a1d643b2839906e60dfc3b082d11d0a15f4a0d81be874b1d643b2839906e60dfc3b082d1073e0c2474283a50b2215f4a0d83e2837f2d3456f81bf18c90f8e9198b0b038a2f7a184c57d28360dcc1bf87010f021e943ee87650ec20b441cf8759073216442be81a703524b7c2a2815b25e21d043fd830907c61e4a3fdc3e322051f761d287650fba2c323d2c3a50eca1e9458681ad0fbb07145f147a58e020e7c2c8857d034e056ca0d87650f4a2e1c65381bf15e11e961d483730eca1d441f1898515c11e061cf85910a66069c3c047938f661e0e93b90588f031d945e64701874a0e7c3b28b7117b617840de8aea8bc3164491943a58eca0e921b9c5e106e61d642be941b0ce91bde3d587a522390a2e145829320a91b9ea0d849a8ceb07140d88bec86e717843b287590b220dcc33a81a702b606f457a46758eb21d942be87a7038a06f4654920315e90dce2f081c50bc21d943b085911c420b443ac856d073215f41b982bd19421b9c3d381a702b619d2373d2030ceb06f457743738b2238843ac857d037a0dcc6508aef02b6480c3d381a686e71d8c3ac87650ea215f41d0837321f6213c3d387ab163a43fc185864318f2480c5724643852e0a347a3944f211d17863b287590ada0e643b085910afa2e2c2f082d116fa0e8415e90fb0f4e440c33a8b190c860f9c0e485cb039642e455d90fd144e041c5e746758eb215f40dd8643a8362eca2f0c57d146a506c3ac93d91631177e728820d219d173e1098fa48adb0dac9e8452b870a0dc45b044ff875a13de8f0926c826304c44ef8dd889e335bc6ad820519e1121e3068ea70cf50f869f080b2871746bc15a433581ea02ca161c1d709f213dc16142f99a8608446da42d585aa08441078cea85ab335410a8d508587199490342c18c6650d492841b796b60a9c598413589ea14d429594012792010422c413188e2275a08cc4f909ee4a7a01dc8550d45002613d9362800f34e40038d2d09e206da003c039026a360c30380071abe081c31281af0585001e0db80071a3624149aa8d89063635ec14c8d7b036e24146c4803b1b1a00e409a8d830c0e0024119858b0b120c1c18a8d7706ce046417081e7100e20cc44f81d305820cd42ef8d790e020c046c787810731001e00481b7007636341c5804d026a360c0038131040e02046af832d26a904c601c82c3101e1b9440687fb000e0b546bf8009036e00ec6c6838b009a04d46c18607010202140b6842907f233ec0ca84751b0a27646bc82e71642516c17c8d76800f0f8416a8d7f001200ec6c68cfb000e11d46c289d90d9e09a2003c039001206dc01d8d8d0716003c27f82c3101e1fbc40687fb19f606542bc82d50466161c2438429016602c407a80071ae60224594816d091e099c6bc82e7026113fe09a8d83036e162c29c82071abe101c9aa831b034d121e16a8d7f001206dc01d8d8d071600e409a8d830c0e08cc27d83f9120e1b94103880f1abe079c20382d905c215b46bb43e185aa35fc09a8d830b0e14d42bc852b1b0211442158cfb091206542388b8e85ab00240db803b1b1a0e2c01c81351b06181c11984f909ea13ec020927d0c3e11148da8d8108d60f840f382d905c20b9ca148d771af20e4416a43e1836e010409a8d83101e1fbc1f081d51abe081c2e7890087c30f842f0438b820609a44ec826c807700e409a8d830c0e06dc004823309ea15e429582ed03ce203c3f786e50076036c1c58103020a33ec1368d810ba2065424380b31afe11ac1f6c04128010e2e68d803b01b600241198039026a360c30382ed03ce203c3f78cfb011e4d6a01dc009046600e409a8d830c0e0bb40f38811114200ec6bf83ed09fe357c1038625071517860db8009046613dc27d804d005233ec04680ac8b9f06dc020804d010a11141f08d8089ff06dc0208051010a11146c083e109ee13ec0db804103aa0144014808d001208cc09a8d830c0e079c40787ef015a33ea1f6c1b7008213d42359249280211146c28d8108e633ea051c607040e190a01dc009046600e409a8d830c0e0bb40f3880f0dca20343fd81b70a0246ec01d842909ea028c20c4135836e002411984f5089635fc01e861307da13fc69687451b1a140420c82ed03ce203c37287dd237600ec21480a3811205b409a80a319f513fe1f681b709ea112c6bf8613007a002411984fb02ee00fc0a5808905b210a422781e71b02203c37283f908e233ea1f6c1b709ea112c6bf8613007a002411980db19f613c469683ed1af209a417381030212079c68d8d81101e023c23894aa87db00240db83ed1b021b1c1f543ed836e13c46968cfb09ea112c6bf81950b0e15e4258847109120fb45ce830115ad13c627a84fb02ee00fc0a344878a0246ec01d84bf17590fb60db84f5089635fc3a28c871b190fae084826c87c303dc67d4285885202220dbc5870a6a15e42958cd9036e0f846c083ed1a3603a427882850c2a18646c284871afe114c237842d14fd0a160db8cd907d608146af862f03aa0a146b986c90d7a22d21f5c4f107c2360466c83ed1a3603a402385350b0e) (ReplayFast.packedGroup 6 0x9162c6868917f108e61228bfb181608e452d4c0b97f642741278ee297f70944129823b1db11c2e0a494030e152f260038dc5052634823bfc7890efe2f225fbc4d909512f6e009802502992f26378920a8e172fe438549f3803200340a649b993e626e25e1c229288a2eee04d81a495e3117c3444aef846a092c7734aeb9fb2423411f8ef6937326e4575825918512bae75882411da92b365668eec95cb003c9824ae19d863f6411c8fc495af192440f45778aee160c3c54acd9e26093475b45ad8b5a4f4a565c34f270d1ebe39487ae953748cc2bf920295271ca40d687ae94a32f0c5dd4a3785921bc251ac0bb247527c69b79374836706cc59149ed882614624f1d453188d23263a9833d119244224efce791359275e1d6942c9387056c0be49b993e63f4c844823f1de50c261848c0893272b2c0e38992831f08b43378e5f031e164a4dbc9b713723eec1238eb6937309641208eda936f3c4c7fd823f214926be0e281cb142526b62b187290f8e488a4cec2a707d1077e6cf8bf303bd264e56581c9036a28da250c04d0942041449f460b8c1600dc1fc493f812e034a45ac56306620c043a7489d8d7a1b0c22c47b58f6a1b043d7464b8c0e084c8af44f1973e072455944538cba0a3410f4131847e090c6a1406d8a8e15e408385d10206161c27884530912192c0368d0d19a6344c685846f116901b68b2854709e2040c08384530c96161c2bc8489056e17440368129113a172c0988c73195e24fc6e9842d19dd24fe09487b70b0e091c12c800719c6129c3d68cbb19821a846ac489d820e376412c8d4c80db04c42bc85d101b601b4369893f1b9e339c6eb842f113924fe49f8ce51ba210c444e493f916a33ac215889c916b10b444eccaf038a2e3a036c1311baa33c46ed8de7006e2674216886b195e1fc43f381c9038a01b400280aa8c97041c2bc82b70ba2040c36686b9268e1b2432580068ce332bc3de8cb28c97161c2bc84890c9634346698d0b19ea345c687842d0b96084c60a464b8c9604a411f8cd51a9a352c21684710b9632ba325cdd51ab633c46ed8deb1bc608fc2168213268113c62a38579020e040c2c5858709f213d499e916509e2123435c86c90c3a1a049048459082a0034007801301b217f40d38cd70c7113c615b8103020e13c43258135127e001c44e8247047e3552325c58709f213d435e86c90c3224fc20791b50ce2004c32544f1856e15e408385d10206162c27d8129084222d44c9845903fe1b4c278499389ea295c5a2817d189124fe27a81070b0e15e424682b7020604cc2f2840f0ca6116245ac1c5240a239c4c9924d02fa031497f489d99a6344c67a82410252108468b82130da6343a419c7050de120be2da848c901b15642a347fb8b62489a3eec32d27a909ae1358e2d02511f5697881488f571bdc56747a79ce239cc3b78e6c8f271d843b18e7525d11e0615e86f68e03003493146f7876a07ac8e9433f867e38d22e7c5590b9d00761f8801512be007435784ae8b9f173c389874e8c2f2de415e8b868b9f186430b8acc837f004404241ad8eb206fc2e78b6d035a071464745cf8b221e4c37b85cf0f4e48ca2e7c1bf0b9e15f43c9920318c207145a546f7835a06fc3c085e18f4a2daa2e7c7930e021d940df852b0eb20e642e781ad0bc21bdc3c0c1c503622f5a37bc5912466056c3b287810dee1d8c2c887a7034a5174a27924d03f23a622f0c1ad0eb21d941cc81bf0a561c043c085cf0dee1e4c3b1859116d61e940ad85e10f4e0694a2793991d3117863c981bf035a2dac2f087a583762c222e7c7930afa1edc90187bf0eca06fc38087810f261d842958759073216442c485c516d626bc64089ab10a6159c9d08c0903d60a9c825905120560f34568945d034a040c2e78e348f2706fc0d68793155607145744793837e06b40e494a88f030e8c1d48c7e8e0315f4a0d85911c42190e196849a89c709a41f1d22902510dce025862504fe1f52184cc0b057a303a0dfc37306fe1d643b283990ec215f4a0d8309037e0f8c24d84e3065a0b447428b7b03762c2a271c49b0eca0cb41e643e38eca2c340dd8b88837f0c242be941b06e60dfc3ac8765073216442c485c51c4206fc5b88b890f7e072455792330ace1e9c59293a1243e2d3a0dfc7650ec2164471082d1061206fc1b9837f0eb20e641f187bf0392072c37b84e31d0a48cc55644e38b2238843b187650b1217143d39103057a2d345568a190ace056c72a93a104623a621f1c7650ec2164471082d1061215f4a0d837306fe1d641cc876316f63a1415e87ab21fe2d64321903d03f24e64198815d03490c261b987590eca0e64271819f06120f8a271c765038a15f4a0d81b106122f8a1f1c1bd0b2238842be941b06fe1d843b285890b8a07140e08c9313822bcc4e18a7d0ace056c0d293a1181e31a415381eb2056040c71a8853067f173c82843098afa506c0df837306fe1d643b283990ec216441848e2105a206f40e2833f1d0a48cc576433f8afa506c0de81c1038a1d943b085911c420b441bf87630b1217143d387ab07c60cfc87f9103109e0f9c58e90b90e020c2c3218ae314ba056c15b81a5288a3acc271470195da31942b3864317910f8e3b287610b223884168857d28360dfc3b185890b8a0af495c89b515da26e4632856702b64e8472a823110a6))) (q (q (ReplayFast.packedGroup 6 0x2a4c43787a304e521be1ce932511cd20de0d68cfd0f8e2a4c61d86af002a1d1435986bd10560d0c1a8878d04de08e452a812908420e147f990d704064162267c01902b24a4200ec7c70e5217a493286a7003a17f40e2898686730ce40d88837037a06b467e869909c2175448e886f099d247641b8330899f1de426748f58d7605a2267cac3158a2b242678ac6906f06c40de88370e2a1c240e08729283a175400a88f5277215f48b94837837a0cac3e3855f123a15c4a0e89290baa005427e89ad15ce33ec044895f106e247c49b8933125637e449281eb0176019c70548378fee24ec2af872909fa1f1c27089ad137a175400a882b2942520c17a86a72646272c13592a7106d257e3e389fd13f6282c4ff88f513f206043aa895f105524762ea80150abe1f1c39485e924ca1a9c35585d3123a45ac2bc8ad492771b1c359893b24852b9e3e382f71056004c012814695ab502c3e3872924ca175400a855f0b8a1fdc6f48853003600940b589488673070419c492986de0e0457a8a7b15a90ce63e38339152624a41e5849a925f0dbc1be8bd492530ce469981bd15ce06b467e86af002a168c5de8d3b0de639e4494892f189624aa69dc1ad19fa1abc34c89ad27f207145748afb15ee133c57c4bbd8b462ef437981c515d22bb46258af2977b0e6427e8149038a2ba45de8d38989704bc17843398672126a00ec3f300390ce6699894506720e046258a7b0ff9312e0de8af4928b0f2c62543399a660ce48fb943724e61c449818a7b135a4c2461d87fd037a07145718aed15e62b3c57d8af927622bdc10c81eb096640643b1c6c320410ce669987c7128a06f44df81c515c624f45768acf03d60a9c19c87150e120c043a38e750ae233f481582b7285e34ea19cc1bd038a2b3c5718aed15e6060457f87550dee0aec15381eb127a26fc3e38729105646e429785330e9a395419c8cfd0b221d8c0d28231273218e469d82b71ac61b6a69dc1bd038a2bcc902839b0432407219cd1b90d564e6c8b68d4b06721dbc81c8d3b20ad0ce619c82b70d720e6c8294339867240d46b1839a9a97416481d8d3b856e0e6a4afc2bb0ded25164af8945121d34e60de8afe9a671f1c39492650935133e0979260887f1f242b387290b8a056c9758fe1240613a426785790afe151c0d2843f065e278e4f189909a5b46fc9384d2186de0e146544d1f86fa135a1cbc58b03490bc615e916305e220ec28f851d072d346e2bf81a49a2b511c6404d11865a2f7a687c109091527de0e089f695cf0dbc1be8ae690df1f2443749f7836227da686c2191ee5342e1fb8f049a13158c3a746958d2a47ea57ac36f070a2bd25ecc37d070a2f62682c37d070a323a67dc5af24e61f043ac8711278e1fda67cc58d24e111e63b68479168d33be05d94a480bf032402f4ceb84063fa2673c03f235602125e3cbfd175d248e20f86b08dbf1b7c35844a78b1e129a3c9c725178d163e2c6858f06c1091626689231c620912397c7930e5d3396a17927099b307ac82444898afa16342444cd78f9a4a02669c04d26f933462fb802892b71394348895b08961b8a666c4e512b60adc940844b0229296e52d826c997b06b467e4cad871e503a64ac69127ea0adc3d1c34504d915be3d185250ade1272230c4e508c12b5e257801488c31a343e68e590dc648042308ad6990b51341b142af81420abc7754c4b8f8e0cac5494b9d98962e74a0e8cbc973b07145ce4c4b883207045ce4bf797ee312c7f5825b1d75312e12b82591e112fde792900d04aa44c24e6d263010d0c961918325132d270e190831f132d26462b089c28133016429a8593139a02622b6c1d9060a15b44c849c597ee25741c289c497ef0dc41b7897c91ef48a413484208adb076416f452b86fe15b226bc52b16da0dbc64241a99ce63fcc10991348197333465680cd0512136426b8c870d5e1ab435480cb0026044415b86b90d8249440d484d311ee27240de8b010f762bfa4e4cbb50f762eca47bc7bd0f7e07145db44d3903e1e320d4c10d0e32010492e89c911ed032e26c80cd195a134c2a18bf70b1a0a24065858f157e059c64386af079e06a2269c4d9019a0a2406581d9190e1abc6668cad09ae06940d5858f028a134c7528c9502261ae43608d87189607140de893c999b03340ad8c8703561abc1968ea4995b033426c8111056e32b40ad80cd09b2044415b8cad1977059c1984cb3a7360d4c4594cb18d5e321a656cdc107293256009801b19270cb40434c87819a136425588b30b1e508a065c0cd00524a3c93480ca989725544be897713021ee4a2b49b39366312c124824b1e1d312e98e90d493673fc47eb824f1d8108de4d98237047a312a11bc2371fd131fe0bd9370977f0bb486241b386122efc15e81b298cf1a1c346933310d2010c912929298af4e649aa810a8323005414485c3019a064262ac0490c4a4b6a301c60306e5313684f82871e7d302e3af8364980b00c4602428987e6302a13ecdc904ee423481d828921bd09de13e906104ee409a13ec27504fa429a11bc9b3046e3f3a625d099046a4332624c3f107e6129c00a4c478e8a1e3261ec3f107e6005426c84a719c619bc2544c298db64e6c15f4c0f8b3e275236fc6df0c521b8a605c3f117ee00525fdcbfb263e09241278ec297f73c447f9824b21ad296e08793530dbd) (ReplayFast.packedGroup 6 0x29a45328a630836117419e91c1092d13de5388a91150e2a5c37e89d5083611749d6446d804e007427b8899038a347c2368ccf1952323c0c08757065a307c65082bd0dee31e2236c587158e0cb423645878ffe31ea247c5790b0e123a44cc32f004d13de5168027003a13dc4c3486f8e4a064a2d4c2b30556300a27bc18b004e00748f78ac3249a07e41cf84f70b5207141978d0510de11b46478c1f198e31e409786a124c232d403f9395056e32840f5839d14aa029c764446d9a0a0e244958c09054e11b2437cc211922333c6518c7b03d604bc37e82a710de0adc81c8f6b02ee1d1415f486f9a0a0e741c045a9838a33041978cbf0712322227bc02723de0e7c0c5924d03f200740e2832f192a34141ce93b1070211b41c48a55183e32844378c7888db323c64087bb09ed0e066108c5d1922328c4378c7a80e3176496c807086df328c61081eb18f5009e1b7855f103a0dbc00e81bd07021de4a0e84e1038205a44d88a0b1406280450284b10ea6009c35089fa870350744fc4379a2523fa4103904e86df00741bc8381038a16a42de81bd0f9a13f4579836f0eae2b14568846d0e220524574812f137e22643298acf12761a3c15b93ce913326fc27e814915f22bdc94683f71f163e6c1ca83e7056e3dea236c72d15f22bcc1b781810b4613f42799225159e2bdc4df8ae3054e0cac0a48ae9025e24ec920868f056e222c44a8f7d1132200c236819c95a30cc40de85a915e60e9c53d8acf15b22bb449e8af315c60f3c10c81eb299617c480f4ac98a6615143a74ac5837a2bcc1b787cd09fa2b140b3832b02922ba409789bf1caa33345718229072a343456c4ac586de168c5768ac50de61c446258ae8958b1f34900858d1cb226fa49dc3950ffa076c7b0471b8ca6158c46d438186f206f40e28a2d070109ae1c882b704d50e06198893d12821f3427e871114f632b41c78ad915f21c6c3c68381014e19fc434922515ee4e8c6854379803a2b141bc85a9037a071457f8ae915e60e9c1c44379958a00741bc81bd038a24ea3cfc79f26721a646438afa958f0ec41d38c688b5306f45634379837a26fc0e28d3915e62c043dd833d03021c944758ae306f2481415b85a8958b2b140de81c5145a2bb2563c1c516012b16562801d037a07145808aff02822ba2562c01d065606f40e28ae316022bb457f83b1070a1eec19e88f310be0fa40e281bd054e2b3a561c0cd1b49206e40d81928fff0cb46558c910b8e159c1e78ca3057a48cc96f858b059e4e843ff8c2094e70cb453b4a6b86de0df46414a53875a0e9c53945a9874e06043a98385239a237c1a094770b511a163428a3189161234200925a93ff28cc0a08a3093fb151c1a78a6a93f307045064987930e272e0e081c5153d261e0e081c515420cbc536814114ed257e0d88a3a92770cac57643898f760e142d186fd28320e22495cc6502820cbc630486790ce0cf2494c3b1075a2b7a492cbf50a0d247e1c892ce8d27106c259887923591a163498684911b1ccc82c47b5883612cc44643c78e6a1d941e387b48adb040c9704467809a24fa19cc339234110fe7a191a721010d961e4917086730f242a2925282330f240c58366803b13f439487c70672007421f832f035a33f408c85eb0bf60cb45ed93e906ca1fdc38e8e110d8624a21b2c1d7035a33f449d86bd0d7626e41368e110e8a0e742b641198672007419781ad0e5204649d38168823300744c784fd0672007421f832f035a1ca43e3832d27d2175400a87cb152604641a2826d073909ae7c983e71eed046600e833902321f1c37184e70fee13f421f832f035a33f4196939b0e524fa42ea80150f961aac35384990ace171490185790afe133c99a836504e608b42338199057d04662ea8015255205a200ec3390ace1f1c39485c509fa0cbc0d68a9319fa1abc35386ab065a04642f581d70bf62f6c00e93e915a21e8c37987450e3a249435c826b056e09c41b4891e84d70e543fe838104d524962fd84fd0bd61c740eb892b0bf613f42f5871d03ae09b4492493787d605f23d1c1d700361d3c4a486b30d7a15e43c5839904de1e8a00ec32f003924ce0e281b1130d24a60eb892912571a3c3c492290ff924a60eb8925072209ba492c1d713721ff200ec1ad19fa17ec2f586ab036200723d1c1d7073a08e42b6411986720cbc0d68cfd0f8e2a4c19686af002a1aac35385670e52171427e87a327d22b4448e874f0de639e41cc8d1f02321ae413582b7123f168c0e081c528ba29f46258a768f3745b49a98bba84d70ae472f826b02060e5c63f426b8e32108409481a88233347c1cc8c3b0d5e1aac35381ad0b8a09ac08c93a70f361a442db891f0b2606246c8491fa5de09a23cdc3991cbe1e6c91481c1038a294a3cdcc7f022909ae4e58e5f047209ac2108ff30f36416248ec32d002a159c3e387290b8a194c3a28853105613e441bc4cf059d1e8e0d887a288cf0e7423347a386720cbc0d68cfd0d5e00543e385670e5220dc3a78e7924ca2a4c61d86ab0b8a1e8c9b9832d1d462f6415b839d123a05dc63f8d03032a34c248ec1a9025207145ef8bd117ae21be0f581db1f491e8e19c832f0f8e1ca493281ad19fa1abc2b388370e9e4dcc5498c3b0d56171415f87a3023231fc75147a38f8e1ca49328339065e06b467e86af002a159c41b874f1cf2)) (q (ReplayFast.packedGroup 6 0xcbc536837d05fe291a045c11d0f2e0cbc0ad81c51caa4c9c196808b14d60f3c91992df035615fc0bf85910192064401489ab136a27044d0898d0eae1e02045c56709ea171c0ad8e55065a4e84993811d065e07140c58ac3249a00540cb8029135626844c6837d011626d417f89e681171f3404541979b4a47bc09c9231232e040c1a88343032e23da08ec32f09ea171c2b381c503820474550890b121e1ca44ee8945197a11a41c286af0d5620da08ec32f09ea056c2e38567038a4c9c19693a105de29ac08e830b1b66035c1c289ab13ce27044d0898d03021d543c089b4870b1f1c27b882a861727ac1e789ef12590bbe0ad93271caa07140c591f523de369492689eb18f627bc6488c2106de00a4153837d027248c48cb8103092d01b64f0841906160cbc64f8c8d183a0df463b83a9054e07ac1778ccb05fe33240368ca7079e0af4a6593dc80db332c60e8c7703d6056c2b38ac31b4a331405a86a100da0a7c5ce8829104a11743f08b1d093a149444042ff87521eec43342ef993e307463b81eb191a0df44f089e502b6171c2b389dd0f8e32f40d68ca70ae21abc35386ab05de0af440f9441073240f215dc1c5037a007424d89bf15fa250449e855915c60aec1c28aff0e1e145c99989a50b661f3402182ff01162fc48ff921b18ce1c2c1e7872d08150e160e281bd09362b8c15d8b01070a1eec3a983b1137e1e7c479885f133a2b3a15dc559127a25044ee89450f8e035c5798aed15fe34840c0875509ee20ac15d87aa89ef1f1c394840b0e2e1c1c73a8cbc89670e9c18444a9879e486a08ec32f0ace0b44a20811d147a179c03f917f13d9035e8fc80d6894b1f4c9804497868640aa236c70f0ab21ca493987c128561acc3a744698e521f1c65e89ad297e102e2ac87130c9e1d3a1c4c4b3249507b632981ec870f04fc20542f385e632e43dd8cc882a7156438b88d481af054c06b43818d5e33f2188c059094a24fa0eec72b10d21da492340cb8c62151a04ec72d0ab213d404e408b8e1e0774289808a818f031c065430b865a2bf2184c6a1178a4ce209dc6a10a365242045c5172666010c2d984f501160bdc012813b28050bde28b870f0b6613d42e3818b0ebe1e2c8cf8c668277056c72a85c703161d7c561924d0b263344234408b8ebe062c1c78abf011502760cd83268117171c2d9818b09ea1d7c2c985172666010c3878559071e49d409d9293233e4fac434808b0052027417b8c0a85e732e466542ef8ace1aac394874f123a2f6c3d140d78f821d6439485c709ea15642d9870f0a2e4ccc06b878f0e9e2fcc17f843902b60672135c71902510976254801483bb171c0c5875f293106760d683dd0661054e28b870f0b6a1f043ac869524261e3a097c4df0c99029e2a584b310d9024e95080ca804f16d49de401d804e054c0ce81dd003a06c42b3881d065a50740e089ff147100760ee819d02a6009c00e81b1065a024c9b981c5125e2f5c5f18bdf03021d5c15e86f72725024e19693730126168c33a87cd038a3a8c5eb8bdf025e0df405386f30e8a0974179883b107e210c44985070a3e22049c9425d86fa3a8c0ed88e70d1e0adc13581771851029e1be875f0f9a247c90087fd17d20ab40ed80a717ce194c912854103d9029e053812f0ebe4904448889510462104401825d05de0e1c10b82bb02fe0f541b341ed80fe13aca464093865a07145eb8093071107761978152833b007401381dd03620074013819c83bb50740e0895e833b07145f741578e561c9c6b14153804e06f424d941d13ed024e1d683b317bd009e00e802708da07043e68e3f065e0e0427b8309065a071452985bd0b4613cc95c890914ee24345368a6b14fa291c42691cf025e48340c0875702a6055c178884f10a21bfc37c883d163a20042ba82ef0616067432d809303ba07b43ed430989ee0e0419787cd1c7e056c2b385c7065a0f3c91981ab25be15fc2c58591016a03341678311038a0c22188c7cd092d0c265358ac7072a1ff49d890fb06223f940ed830889ef0cbc3e68e3f02b6159c27b832d038a1f342e38a5d14ee29b45238587025e0df40f5868f290e526c1c8891f0af22a349d08f6d20a619a476484752099161e15c87fd14ba29dc5368a472762076c0f58dc127323e8a2b7c0a7151913de1c0832f0f9a38fc0ad85670b8e13f451691ef1b4a2b0c1cf80b52732071427b87fd27620c44097806d0bee041c081817d24d6295c2b7858703b61ffc0f58c9b193a531464b47ff9f563ab470e8fa9014e10b465745f7825e4e6405a92dd0ade161c0ed8fa303d6326c0538eb08b0f305460d94c5183115be6378c7318ea106c259946280db00543af87cd0b8e16d434684e524021c1439d874519ae1b6403691a30c621ac42fb8a30862332046458c610b0e1c943508d151052209441387e1163a23bc2b783108b0f322c63086a11a2a0a7a1c0c32f0f9a38fc0ad85670b8e0714550858718f6324451691ef1b4a0df46108ca3273207ac27b87fd0702076c1a287ff1982029c75647ff8d1a3ebc7d082471d59125e34782b7092e1e2a27bc7cd0d1e521c48f82b70af2125e39d8745279e151c8d186da88db009c0ad801d08da1384a0e87d31fc2480c96684b109aa0cb42bf9233034a0e7c05a832f0382125c5478a6f150a2a54097949c892f168c27b838914ce) (q (ReplayFast.packedGroup 6 0x449c990913504223fca47bc6f9173e20ec7888283105644e40fa8109020644bc7aa86b92276111c2498ba685071be447b90d7050639ca47bc83b03ea13ac78886f9173e44bc23991390d9206a4597483b9e221be45cf81f51076224c897810911ee2fec5a248f783ea1be45cf8893225e04147aa810921ae09cc5ac86b7050e44ea449c47308e244e4a59912690831b2489a483b8df22d647398b951b7a36fc597806915720cb42b38a9916f51be60fa84ed281907d60fa8f1085073fcc1078b2e83eb0a0c86b81f501ea28920fac28303ea210441d41f58df2210450f81f52386139c2d5912f1e2220ac238913907da449a0facf1103ea2106788828301ea435a41dcbfb14251be637c8f10904728741fb84188df339cc14190d701e23fcc1078a1083eb287c14181f504e61be426a86b7112644ec1b2832285070a0c15c479b81ee287a191ca1514421a8451442838f362e7c5128b590506208c7888dbd1b7e20ac89c86cf0d72098c897913b21423a64238829126aa4e1c893911d0646112439b482b88e611d48978445224d208e3cd8b9f144a2cbc6de8dbf172a23dc260912f0daa44d47f98567065a081ca3f428385063c423cdd2cd0f36208c13886cf0f45208e3cd808903ea1e8c26a889308ce36923d1cfe101111e6e9668e7310461e8c36788d10f351e8e78891391ce61e8c89786d5035203bc50848258e7e3d9a411ca1f1652019c5c746f991a21be489747a388e61e8a250d13b09423d523eec08f01ba02a23d1c0f3143d1e6e8978f110df311cc238883a87af4d1c7aa428381de39ca0fac7dd050650740fa43259552086455341f5a59a4c04192882503ea435a192ca1f143a10641fb91270df2492452b8c2b13e907d63cd8a75125e447496693010f460f5c15c81f5011239cc19289f5143a01a45084325838e2ac40338aa483eb08cc1839301259a36f46df85611fc21be426a86d50d86449c19291352276181482c8e99127e01347f981a903ea39ca3d1c82b189e1be4893479b925644744c783ce87af4c047aa86e71082287c4fa8a1d08320fdc893924912190a0e3ee893d05062d640668ba701922e2441190d7074644741eb83cb06362ed482c86a10f450f5e3c090a1289e4d4c49d4283927a1f747aa882321ae36f45ac828304f20a1c13f911d214244ec82c879b0c6614cc2a2816707ad208e5c482b7168a2d6410c90a11046242a49ec90b12130cb44df48f7927a0224739890900c623da3d1c2750f4524f60448acf11ce39ca49dc5ed22760804140905892672dfc5c683ad16e124ae4958b4f07422d32497c92f07460ec45c6492f969e0e9c5ae492b87460ea45b8490f838e287a486ca571855210606f8f1090572aa40e38a148dcf056c37348298cda513a3eec82b0fba2104a0e882890830cb442047dd90561f74420482b962e2104a0e832d1055235607c8f1091272354449490b96f62d6459781eb20b24e6c9cc88b122763d5414990a092132a0c0348a4691ef019460a48e79412019c57b48d581aa3d5444cc0b71442030450a40b7816e02e45aa4893960e2c4c50780d5112522565888b0f07ee2c52449c0bb1ea922061fb8b8090db2e8c1fb8b9890cf4c347f94851847e3c42427c90520b11e0613a827904f61e02426c66525de08741184843945202945d14841979a0f3488e483f865a2dd241ec1b9143d20ee89c93c9224d20de2d29410906720a4415ca0f038e2a8a414c1b9036a27d2412c0f51e211dae336876a9047059c5e1481990021062401cf611f1e096475448018ea60e123ffc2091f651ff6516849a870f3fbc786823f213d06c61c381b08fc319dc79747db856e4f7a3d5c8ed163a22023d1d0a126a644ea3cfc6a1096e02ec95147958862433236fc6670dbd1e0e9c3810e8f0344ec3c18f548e27431c1708fd88513005406682888e17394406e8f428adf4c9c9f740a1814215ba2d4c5a914ba0aac1538a468dff048c4c846f9a492295c4c846f78d22256c52d46e79a36480a2cec4b50b39146e3e3851a87731d5c1dc467598923772295c52b09ad196e300938a838714e40e1464d841a50ea325c933258504663b281188c1700bc32545f788ea182a2d1c767146d161e39388328ab7181c4cd43878ab60e1a232c4d108c915d693986a70d5650dc00a881e876f0ccc4ca4183876e060a1dac3b5140d14966e68a8a8a3f05e4a67451b9892464a283c7c710550ee61dc8970893b0754a6544978c0e2062234c29322d10e260309488870b15349da437d9f1a0654784430b81c23852177c6a1178a064a15dc6a119dd06c626e81b128f507168cb8190837b127c2a341b188c61e541ff84dd0272519a0cbc45d071106460ad8e550dcd06064d486cf12c501b61f883f315ad007600e81c100da1f4ca0e808ba6021062036c1b1038a007415d806d17d634440e281b117a224cc1978bd706fa022c5f7819117c61d5c0c08781178106460e281b112660cbc5eb837d01162fbc4c4811d17da2f44688837d05fe2f0208ec70f0a2e16cc3e68bf10ebe319c3c5408b9312159c39487c709ee0e14549874f17822f4419683cd1b92520c1538bdf06864852036c1c5038206f4036811d011629740c88a7d14e61d5c0c081c1038a0cbc536837d0f02291a0c8c1c50382022c52e890f121604740c889cb0f9a0bda0c8ca2d14ee) (ReplayFast.packedGroup 6 0x79e7f9860b1ce6058c035846b26aa3c4401a88d90162023c7aa8315059a515a0f0d139227601ac2358ff31e2200d40f090a1012202c43f48491012a0a547aa81ff1d3107867f9806b02c644ec89c81e71ce63c4401a846b230241641c58f55011e0784058912f0fda0424227918b01121d140bb913d0b9a3e4a1c5c103009a24fc26580850daa49720f3cff30c1a44ec788838b03ce41621c5c02f00d611ac102934b101e1fbc43541e79fe600bc306806b08d607fc7aa80dd0df1058e5fd8ff321ae079c89a8163225e01ac23585f6866b176c74541e783ce1acc1f641e797f6058c89790d700d611ac7f986291fe6058c89790d72276079c7aa80ed0942160482c41e782c644bc86b913b00d611ac0ff905904060a04788803501f20e2c059416387da01ac5fd8f110906449c01b816321ae11ac0f3880f0fde0cd21f6d13921ae01ac2358ff3049a0fb489784630c5344d42fbcf1101f200d446e855a8bbb10a40424463a272435c1f6912f1fe60934306816300d611ac7888273091603e401a844b01661be42d887f1227612343ef84630cf6196492890a087db44e486b8ff3049a01ac2358f1104e600d41f69059094244d4108855b1f62203c32b86590fde44ec85080b1011a49421f6c03521ae0934306816300d611ac10188ff100e203c40884910fde1f7c62983ec894346040b143ed8bba4e2c25090a083eb05dc77c41f3805a023ca1e87e30155058e73990d700d611ac7f9802f041e3c445fd80f101661fb48c5855b0bee4d2a035c16303e601ac78881f51fe60fb489786290e6208fc85093471eaa038c35c913b088e124c510807f0dc91cc639883ed225e18a40b181f300d607d40b78b3f083a130c50981030d7222ca398c3ed225e18a42148ff303e601ac0b18f11006a0a0c0fa8dbd1b7e08cc131895b21421fb43f4918b113e1cc489393210082112489a8607267e081c82c8905227611a47aa8103236252dc1a747318c2611c4486462983e601ac0b18f112966224c8938b8f085621021f6c1f30d9e058e86b806b03e607d46de8dbf1fe618a48978f1117f600d43cd912707de4c8430e83ed2966010489a8557085210ec303855b04224d04407881122761fbc450865f0bba256c05186411eaa023482c862103aa49dc2fe873102c51e6e7f9803511aa01ac23880b30fda462c0f346e583922ad2314cff321ae01ac0f98f110c5210a422791350c0e241a314cff300d607cc788803517f6435ca59912703ce203c36387ef226a17741088f55020a03d4508406b80d607cc4208e730c5244bc78880f300d607cc1418ff3086225041eb462980d61b3c0f943d7805e4dec305416f967e12d45a0406ba1ae39cc7f9820f07ae036c035842902de44bc7888bfb1076203c2ad933f0bef44d43088745227905be21480db21ae3fcc107802f03e63c445fd88f7224e110c89a86070ab622f440787ed0dc901ae739806b225e435c7f9820f164e083c0fa84bf165101ae1eb80db1ce6435c7f9820f005e07cc7888bfb0bee44d42ad880f0fde1f94054800500d601bca2a816f0c3a2fcc7c945f78d8e07ca1ebce7321ae3fcc1078f1101e228420f9d1391e220f5c897847303e63fcc12c8b3f056e44e478883d7225e11cc3cd43d79fe607cc1eb86d5226a3c4489c82590c5210a441584450bee449a314c6d5226a04246de8dbf0d8644ec3148207011241640bd8175159518a63118601035e372a1ebcf1103e644e41eb8f11227210a431487dd224d07ce788913921ae094c0f9912f08e609cc59f41f3932207cc73981051eaa3c4489c90d704a63fcc1398035167e177423a87ed224e462c990855b226907ce4c881f51e2200b406d913921ae094c7f9820f1b96203c3f787e5015200140f94991a1ae3c4489c8991225e23542398a1e932309cc4c88e731e2244e486b825303ea17245098b3f01c211d44158f55224e13bc99092f693233c4489c90d704a603c41398a12931b015c49f41f3839201aa000c21104ea181c31280a3117222ec8d4880903e600048af49898062181454e8987a5b24d824b8c31b2239257e1908546892f0a5c24b495b8152130c058483b805a1fbc3f2883b015125067f98e73047e1ae4850913b268e1b247aa91350352181c311893da87a4b6432046299ce600b42148ff304b218a486b80f1041e16ec40787ef0dcb1f94054800500dd18a67f98259085218a48978443226a06a43619341227518a67f982590c1a39cc0168dbd1b7e03cc23986f9016644ec3f6918b22be06a4102862920b2070c39f84388bef17dc37288c70cb61b0c89d49078ab6084440888a1120d24ee01b80f908e24a6c059490d806e318c1fc490b81ee44ba45ec215117a241e9b086b7227523de78890d701e200dc7f98bfb041e078c6b0880f000a4dda435c0ef01651f767f98e73006e11d42fb8259120e21ac0d482050fe241643ee81ff1ea9079e7f98613006e078c2ad81e7040644d482c83d9062a1d145dc483b800a271a1f0c42b07c11be6059919527150f86238860526990f5e73983d7225e1b54361913b226a188c3008e731fe606a412c81af0b750f5e079847307ae29fc15b8c4504b23fca1ebc47301e600b421891350d7a44ec7f9865704b218341f042838122023c1eb90a083eb1be45cf81f51e2220ec1418b2f11ee435c275912f08e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd963f183650cda1b0c36a84dd099632f2336c3650fc609ac083896303ae1ca4a41851b067e1abc92e85cd296e2a021b2c7e3011a09ac3f286c30daa0cfc751836524e232f4336832f263208c23f2c96303ae1ca4a41851b06f21abc239884e8fc702344e441c19ebe3d82083c57f24fd02363c6826b03ae15d44e5878d04d6075c0e0857509a60adc094878d011a1c44387810713ed134e36a8109067d041e41282b70d7a49445fb8ae5040e3d7c401408d856e04a441280db0fca02343618107118d02363c6870d025220944f286bd261249441bc8bf713221d7c007808d07c2081c3c893071fcd07063c6826b03ae07042ba84d283831af43618379105e11cc2e58a8d03822e7a269c26b057200746c3878d03ae1f8c4f286d5067e1cec75189bf065a05d49198ea5079e0134112893f09a6127c31c49f78e8a1b62417ce170b1a20ba4f7c01d10551be600e86f893db00743f249eb89de1b624f3c32f0935279662386d89247158ca468bcb1245278600e8b588997132c19f49d5865e26fa4e5c01d0fd101ae00e806a9393007426349c78c664e6c0fe8017082e45b24e0c05b064227f24dad125209a0a5c7a549ab8822103c00685e303f926a67348dfd01c6383a420c841209d268647391331e9e0a6488c4095812a39ba2c7c58f224210c4733499b9822163e215842d1cd50f1e319866b0d864e6c0fe8c3b062a005c8b683c70b1e4d24358484f8942173442794b1151d11ce4cd91eb1322081c2398fec933744c42398f08909f213c4c880e3132b3d3c1038f3293233ad41038f08931344a47f482131cd1260e18983ce917b22f43df87bb184125c6312860a851f0a64147909e92b7426c14891189283301c3de8c02921744cc84d82931e9d241e06f80ef1c1d227e7868ed905263a72237c46f2256227c78548ff8e3a47fa47bc5670661239e47382131cde383c14c8e6491cf3fbc79982991fc921ae47b886a912722c40fc81fb044a507c2f1931090d721ac44988e70f671894303863f25ca4cfa19fc7b3067d23de449820711cf44cc14b8f4e905317a4414927091bb3d4474e82591e65236678282591fcd235612c8f0284c307e40fd801704c1231e435889304b244dc14b8f50918b1eb4a0f942e911317a467248259112414a3d9c7b3040e0834711462997ca20943dd8cb68c17181c10981af0c15025672380951c1d018e031862900d22f94541406380ce018c5f288e6917b307c3de8c22915b391c73782931c1d20369c68c790f7a31f23d9cfeb1cd60814828467989ea2032306c1a30b8a4e443d98531274112be32b8679115a18347f54457895e115c27742f387ee0bca44fc4712245224e7f782971e65222676482591f4921ae78682971d3909ae138826a90cb44ac7f482591e0d213e76480e31e7511be9df847308de3c12145c28b20aa40741498f3a8517213c145828d1ea5213e84f82971e7d210689682971e9920ee5988b5b03d62df241ac1c9157520ae59787bf166120965f28cb48fe30814728470b8e163baa3f4cb2f0f7a2cca3f2cb590f7a2d723f1c97b0f7a260a3eec017001e021a3cdd3cd05560a9c508476f944e1eec5144731844648e237ccb590f7e2d6a33dc67b0406082c7f5467b9f4a084482846598466397a31aca6114be1ee452e4629941a282c3dc8a088bef171ca5345db802e08b22e6c0d524ca4d4a07fc0ff01e23c1a2c0cfa51e663fac3018ff089d32c1c05b8a14816728947068a26815f02bc00180b2830705540c14407812e101a265c32f0111131e4e487bf0f7a2eda250c4a119821eec65f44a18f7e1ef466141d383a6415413f8f5288c737f473684751ccd113e2278dfd01c2383a227c0e701e23a721f6c215041241421c5c52f0e9d0a56248946c850f39b43b78e70850718bc3a6882484f3313413d82791ea502c6058806a844313a4924421f843e388c10a8fea843f08441078e6a83c330dc10782031c6900f6309803d07f2219405141d385020a1c79d41a98852104a0b1c42f131102c69928273025101ae0b180b10d72074c89a80b11fe601ac0d48207109d01ae0358163016244e4788803504b211ac6e5880f0fde02cc361890a83a702c435e8162816307840b18ff30162074c7aa93472619074e7f9838b226a074c82c820703c244ec0b1806b08d62ffc40a87eb1e220a0c01a822083a73fcc058930d071644d40588ff3052a078489d816300d611ac6de8dbf268e086c7aa8333058e19bc7888017011a026c01a821f270e4d5431b8307095e1b3c89780e307c2124c05591270fda1fc423f8b2b106a22241ad81db098e440c0e9842903ea3e4a10fd13500d611ac73981a901ba07cc2189455090644ba058cff300d611ac1c591350c0e02c4850821f20b2081c78881e583ca4b2c99f421f83c244ec32e816300d611ac788828303ca1fa42488095043e3d541488971273102c67f9838b226a181c14a81e12276058c9a38f55016241641038bff102a202499f8f1081633fcc89a860700d611ac6de8dbf058e3c4400b800f003e023401a80b10fda462c8af88d903520b640fe81f90c6a0c5418f89fd28ae05ec0a2438b83c21b240b1429583c21a4403541e183c244e47f981e784b23c420f0d13903c244d40f3913a83cb00d40f241e780d611ac32d88c523163fcc46387ef03ce41641038dcb1e21) (ReplayFast.packedGroup 6 0x138c48083f30b9a338c34591c687e702cc01180d9147e1abc5228a47011a1adc35986b907e64c246428407256a28aa1f9c2330d22290c1f940d98b0202cc01186af011a1ae4239804d09c64d4c04b949501b1160604680230d6e1ae408a4473811a008c35b86b902210fce8668f4d22523b7c82743f1803a25da1b2c1ab09350c8e0eb91791d4a1cc41e7431da25239a4217911e8517158c020845083c3391c11f8e2281db03b40f085de84bb305c3de8c14845f1564383874e83a70fc41f9825c81db03b474e40b3811a008c35986b908e5008e046828b016616041b281d7004608cc414806d28f20f1c35281d310d640aa011c08d051602cc2c083650cca075c09482c70046025c11785f528f20c8c18e45f5878e10fe3638110845f02cc2f4806d0252023414580b30b020d9433281d7045e51e41e386e106461a5c26e8199089e10fc52345df9e86038c866458183ae11bc3478023058d0d96046828b0166098c44443239f6e17fc30d89b306460d9481590d31e86012c37c436584961602076ceeb01da3c1a059c08d01661a344e443239dd63b243018e9c816702cc1b283c7064622f21bcc03f13990d96046828b0cca0c8c13186970c3a4d1c36780b3094222f4406837906ca11c44da432381660c8c239c3c713950f8e52587bd148d0c8e04686cf18920a2c33281d70d0e02cc43489a5268e1a3c33782c703de0c8c2558017001e1d7c42091b5136a0f8c9a7874f0f0e207c31c85350a76063a1f1c33f08aa266a157c68f0571078607c80e11e9902ce0f0808d0516075c36386c913960f8c2fa80b3055e1a4499084a128e211c42ef42af811a1b24363865a8167194c31480b30d22128426084bf08e502ce3638c490d9204a426382af016517d604686c90d8e194c2fa808d0d1e196e85181108beb02343478199058d177e7758ec904063ad21f6cd431b2a092c68141e187da07844e543ed8d92023207fc3ed0bbe433407f8e688bbf03cc07c8e5087db3bac07f8dfc84130824815820907da38d228dca5d0f7e297a1c5c38b0c7104c600381311a0512be00e8a2488e72a843dd8a9e88df488471444699fd63c2411f909a88af3f9484a823f1e0510fe3df8a48880f0a9409443e3a19a33ac82743c78cf640ac98990ce85170a2c13483c683c311cc0f0902a878f0f8c145c01d05160f1c415428b811a1b3c364828b06f10f1e00e92730fd10a2e00e808d0d920a2c19f810306ca172c07b8a2485170a2c191c08d06462504352898b03010c8e04686cf0d920c8c1bc83c70926265479d43c7811a1b24367837913da172c63a8cf909550c8e82a9133040e3fba001c00300110236046806a850f0cb40fc42798bda17d4696421f84f210fa058c21f1f92394410990ce811b0234058426b8bbe26a2046c08d04d60a1c31989c726ae4d4436182c103fa4d2415b805b24d23a8a143c08d04d60a1c7f6832301b60adc4a9879d0bb63d441e391310db2042427584e51cda104c1098c0522450f1e046826b06460adc4a991810daa0432191c287226e02341358fed057208cc19191310c46182c736846900a20cdc7518825001e12ba143c08d04d60f1c28d82b704d60234143806108ae101c23744af945a08c2237c06108ae09ac15b846f284a005c3f2446f80c2115c15b8323011a27b44e584638636268222bc26b056e0c8c04688b1273207e40fd8893001a016c22b880d117a3a944d04457811a178c1a986d9295a38e42bd930708ad0a1e135851b056e02342348287080f101c8d885ed145a513a143c51b056e09ac1918469046602343f8938703fa37f47118ce11cde337c735800d002e017402d942508de20443ef84af0cb60a1c23584630c3e46d439686788fe3146c15b826b08d202342f681f70fe22094007823123ba3a8a412c32d01011fc628d82b7064611a4119808d1bfa388c6708e6f19be39ac3f2846f10221f7c257876d101a22f418d88e688df02346e5831b0336239c3f84469811a09ac9cc935503f2224c6708e6f19be383c02d93a10fe20a647528e648647023413581d50c5e07fc8c086d51b163724036800d002e0064a1286750646177c05992af1eae11a4983846f10050c8e73789a9003a0c8a28dc08d04d6254c094879d04c2268c2ed82c1104a0ae436c80db09d6139428d88dd17ee104c41788d88bb7178c2f285db03f920be217867108ea3ad41098c048a3720bc084851a905f31ac28d8051270e0214040856502be1cdc6a182591a052096135808d12a609846c58017045247743214803803a287a234c5b51ead02567348e0f1c8e39ac04a8e6f18be11a2148c31b12b6084c7dc82911fc91fc640687470f191f9604681f914463a8a3f1c291101902cea3c801d01651c2e14094b4889f113c38546f9852e52d22ddc02f1ace16ea336c01d1429177e2ef8f0701ba3d322efc0f301d23a7228dce2304b237f2046c08d016300740584053809e014a269c6210c1508262ef820b041239aa265c4cb1eed048609091d489970654775447383c21fc47e4408d811a01aa072c9071d3a03946fe436593223b22060c57d236d023604689ef0fc61714046826b03ae0d9415b8c3d09a619bc4d180c1091a15e439494830a360cfc35586af261231fc69940c1825220940eb86f903d6520c28d83790d5e4c2467184731932277446e80c117b9)) (q (ReplayFast.packedGroup 6 0xace17c8c0f06c10706a0e81c084c728b4195839883832ff40e0425d8a9607c20e0c2b30ede070412e837d157a2edc13185a50fa63f8425884d517561174219437d85661eec159876f0382097455d837d0fa63f84373920309ce135405a85ab065e2e5c5d48baf014e01844f142b38382097415989f51452115c4d88a2088af289c3a987d3281a139c1798457063a022c20d84f30a9633a41968a1888af0bcc3e98a9b073e0c2433642b39362097422b85a503820acc55e8bab096e1174131843389c21f4c7f086e72406139c05a85ab17320cbc9258bb116de21ec436854b0dfa4952159c25d08ae07043e9836905661de421981b9161e2c2423193011629118e2d28462886706e468042b388ae07042af87d3281a139c98082b3073228b421986e702b6310a219caab156e050455642c396c62e4c0a08b7285671f4c980825d0382115c1b4940d0586139c25887530b4a0e34197832b155e24cc48c8915156a2ac455b8aad1186117420d854b07ee1c9461288ed11e6499c37d86f510e2217c34f869b08660acc44d42c38fa60e7419782c3154d115e0e0825d176e2aec4d8837d0fa62a6c1cf832d16fa1c9422b41c18382071c3b7430b86163822161c0a505620b0c3678ef6858702943f041c183821f4c1b482c3038e4c0450b8819144d11a61038e428587097423481c706a61f4c98084190a9a13cc96689b105e60cac5108a1908360b0a237c7530eae2e2a234c38d0656071c5608a271192286212ecbfd09c21f4c12e930117390976270825d08cf11a45d0425d89c2119c5d084fd08de138412e446f86d213842338ba1174620045b244698f762e8a233c4e108ce0cbc559446789c2243a231c3f70a961bf45fa850288af2d6c3cf8ba8887f00745d44407803a2c621f9c39b056e1bda180c3010fed068e2d081a287c71d5c1a043c784b23f2a1d9c33d054a47821c3c1c715750ace15983e886fb06e458c4365803a25921b0c01d16290d4e00e8a1a863b007450742f9803a2c3a179c01d14390b0e2de8528855f1d5c25940eb81d630bc61340eb81f603ac07a8df285270a4c07a80fb1bfd0a4e77680ef1ca50a4667192e0851700741d983ad161509ae00e832d1065098e0dc8b1a84bb2e8c5598b65173a050441f421b907a2c42104c85911be20da0f8c59f100907862de872524be0cf20e0c1c71451068e2d28b9c8303168449240b387662c1a036c06d095902366fa8e05048237da036c4ab0a5e15ec2e8406b804601aa031ca4123c62912011c08d004601b402b81e103fe018c081938703824d52031c02303c201b48d88637011a4e6436786b903024d1c0ff832d291a018c0d18cfd14460adc2c6868901a9018e36788bd0c522624059831b062a0c7c2c78129056e1a4403193c919c20272059c0b305f211a20c0c06d011a07849a3802303fe075435c86cf0d1e060409491b1273218dc0598469070e35b421885cb291a09741488c6e83c3008c036808d27320cb427187fd230503660c184a0812b163c18e406d8046023406c806d00a202549c393551b16070631b86cf065a02241458080812b008c03693870c6e18cc0288d8b26aa025406c832d01124c642b184e3284a0c6c45e880d26d6082411f409581b20234157802300da03640469355065a4c64271868f058d01b604681f10d9e09ac011808d03e20bcc06c81c1012a17a410d92710ec21b2403681d50572146c1198d63115a0784269890a812b1b3c1358094843f178c14940958d921b3c2ca8635057208cc13180951216084c0f041f1889e0bcc01181d500da023406c81c1058651e42f4851b043e22c4058832d03e10b0e227806d03aa165431a821f0cca269c058862f0c2a362c6e4900f0586204c00b805b13fa08c43a1892685e7023435c80232736036419682f312ae264a17cc4311ad90bce04686b70d66197c0e089230c520f9c7288795219d0706046868f01b20ae40468023089e0bcc6c581fd0c660702179c68f002e0b1c271428f803a24ca11fc31f12bd082617c8d94838301b406c802303aa023423780b107c5060e179862881ff1c943ab818281db01449a740d98046075404680ed00da03fc15b86c90d9e036423781a38c1a068c2e292710afa1634330831b06a607ec9aa81f92742178ca46800d0ab249e434b40d981da03fc15b8129011a1b2401180d9101a22f40e086650bb609843ce82c70cde1a5c1968463002e1f7449a9387269e0cac2f788fe838311a444f81e1047e084c79f88ad051e4d5418d845681b303fc15b808d0046036410d8261058e1d7c18d831501360d8206cc0ed011a008c0ea89a50d1a03fc15b81290d9e1b246b680d9065a0c6c18f836481b30d4c9aa8cb3291a26ac2c786710382227c23880d8838331bc25a8c6c81ff008c0e080ff09c6268c13040ff81da008c0e0860d01fe138a0e0c0ed011a008c10486e109d6070427182610f3a0b1c00b89cb192602c2149c5ed0d2d07060768023011a1a3c45e843f0dc213ac058805103ea131c1be84cb04220702104c62f0d8e1e0a0f0cfef1e660a4c7dc40ff8636224a076c023011a18cc35c86b70f0503668928f4b0526425a059c1e11bf9008e06c80b300461abc04686b901fe138c233808d00461ae427186b3078e1adc07683f281ff0364059808d00461adc4b186af0d661ae432f80ff0412) (ReplayFast.packedGroup 6 0x19c632883b28ccf166c9b344bd8cce26c459a84bd298e2a9a25ecb41097a284c0dc8b04897b284c25e8667935e2d1225ec129168e293c21484bb08364bac5a483b10ea628d2022cb41129a12f425c816f1426011459e4661803a2d0a32fc01d174d196e00e8b9e8cab00745cd4635803a2e041b58b628c53072c47c4615803a2552306c01d1295180e0eb92b68bff3a3c10290748beb35746f2821319e5177e00e8b1e87130e2473f86551c4d17461088e248b9b083475645bd9c123b0c1098f2a8b4f169c74b825b1e69169e12b82551d3d168604b866f22fa164a097c5b1025d13a62f28230816f13a405b80bb162516562c485830c562fe21e0c01d16dd0ef61e083bc8b1f007450c43c3803a2ab21dfc3bf0f3d0c2e7a2830b01ce03c475043c1878228bc1df83c2877b29e451d83bd14c114a62b1852887830f041e14375857a0dd488143858eaa0dd41c2458d817a44d22c3c0bd220516063b98e908a7f2c2c0f58b068a7714fc29d94590ffd15464f9817c8a9b07ec6e493a10bc61caca14874e8a7f14ec71782031c8514ee72e94591fb1144e241827282371bb408d44df83f607e42f7801905a50f0e52c83c3146505560aa87ab1865129e9aa945087ff1074253412f87fe144c09784df0e0e1a120dfc019037d14de0bb8114889b1a8422641ed8316171c03f91f303da14ec29a85368a7713ac93545378ca616d426f897f0cce248a297c68f04e113ee2b385750e5250dc1c9874e827b49843be87b4826f0adc27d405f80fe47cc2b2815b1caa04f409b8329072e017a1b9c37303210fee3a482be80bf00a41fd805e872f171c9cc839727410dce0ad85c7030e465c0d282d1019a17bc37683728a531cac91744618d1e0adc27280c108c113ee32993ce818f13648f8409389b2024c2a18161018d024e0668e5501250d8e39283bf23bd0a8e1519438829f0f240a740b18e9202c2148d39b1b921b6a0a7c14f05220d8a22bd44d08ad08d610387b283e703740f94001846a0002122c2451c2d074e0e9928e89670adc25944d381b626fa267c01d125d058e10a8162825f158c09744cb803a4c6a117c727045d070e29f81c287c70704498430580f60c121cec07b07390e5603d8394873301ec1cc43bb8eb6161a1dbc1c10f89077629b81dc8727192448e42d982b624da0d9c2d903650bc61b582f0871f0b641db42459a9e09121b9c4fb099d0c3e1068c5485ff0dfc17f42f7861e0bda04cc53b01310c96105837285374e640fc816524a5008e01190d6817b1edc011407b865e00740e080bd15720a6c00e81c1017a01ec1f18b9f07e214649399437064a277c34c8ba7175a21f45ca429b865e070424d832f00f6070405e8393003a2d141c78b8913c208641528bb5074e0da455c8b2f065613fc1e788e303d6211442491cd104e0eec265829a87c707044ea84d300f50eee1dd83e28a3715242a88ab6864b01ec1c9838f0649134e38887cd18690c969098516817b0cbc0e0849b039226fc03d801d071e2abc1c9832515522a9c0e0871106562ab43e68aa503d6134c93980bd135a232c981873315622acc4e892ed0ec5134e00e8aad15522abc5538abd079e1ef42f89154899705fca4b40bd8eb2171c8c38457178608a404d87850b4d01ee03d81c109960cbc00e883500f702f40e0807b09a60e6a28cc01d12f513fe00e8b7a89a702f403d832b003a07041b484c716f6278459782a709fd0f1e00e8b1a876706ec582407b865e01ea1c6c01d03762c3203dc301065e0f1c197807b071a00743dc8369039228b45538aa912520ecc556407b865e01ec00e84a983922aba03dc32f0382126c03d83c7817a00740a8407b838226fc61f87b9066602f40e0832b003a072455689171236230c47888ab078e2ac425482b700f50f1e2cd932d0392007499784bf156a13c406687da84a7094c1e343f395d62bbc57043ef9dce09647e2407b89d601ea1cdc01d17690bd600e8b1683e315fc8ed4171803a2eda0a8c1c9157904ae00e81bb163502f609580bd003a07045c4832f1a6502f6095801d03820cbc55c8cdd003a0704095832f15720ccc1cd823312f225d43e3872906562d6417a8b7b175a05442a68b2f07de2e540e38069144a32c41f98ba7017a2e7a095c32f06020cbc09589dd073504ae0e089bf04660074095801d106a0cac00e81c915520e8c3df859b0e520da43e38cb1156a0fbc5528ab1054e483c997412b8392134a092c4f50ab227f205fc7c72612222205ec0a702e207c405f80bd0256049447043ef8ca622d217ac7c70e521c5c2ac840b135a485c17a83ee8a071c5c27ec5590e9d0fbea49851907de104c009850689c7155c4fe43f389ca0fca269caa7071a2aba265c01d176512ce2728c3888af4c245e185451189105e0e08ea28603070424d42b3937e070600e81c0843749cc3b68b470d86115a0e0d41d17fa0c040e087d30732105ca4a821b0cda283c50c855f0baa035444c8a110ae21e6c0f5898f1e71086e3e984e103820c041cc9495043606e40e085d5002a0c041cc87d3292a06b44a38b13160e157c5499271096e02ec1a186990a0e4b5437984f710f6191496682b2895b06e45844473838e2aaa231cab107ee2ada22bc6b7261226e2180c7d3038250341808729283615f435d87ac88671a4c43941c1803a07021bec12d1f35))) (q (q (ReplayFast.packedGroup 6 0x8ce1198518829f08cc0a745a184661682022c603008904be097804490834e7402245138a26011209bc1370089087e119821e817f08cc05f446188c2011222bc23308ad12ce2598044843708cc10d42c184660b022edc2330bb50986119826086470c8c022415782ae011241fc91f00890b1e11982c68d2b1a54022483d992a01120c7c233031d20de1198bc28be308cc2f843eb87d6011241ac23312a51eae3d58044906708cc85147d98fb20112417c233289920ae119942e905308cca22466f846619ba412d3f50089207e11992ba87c70f8c0224819a75601120f7c23303dd204e6928044900b08cc92848018466338a3ffd2c7008904ce11981328f3b08cc3ce422b846608aa3f8c23322f9099e133804487230e44022426584ca0112112c22500890ae611982b8845308cc11446838d06011215bc2b700891a4634880448d2f08cc34b422d846608b2139c273008909b613680448d171a2c022426984d201121cec23307390e5611983948447088c022473782ce1cda3f2c1c10e1e4ccc71881de8f3f02f485042539eaa1ea47a4424b959a094c1254523896e1e7c2918a348fc3520401447df97120af45bd43a5874a2daa3edca19057a286a3e5c01d14210a568d482948b2b02f489c424da2563fa412690cc802b00542ca4603802a180a097c015025d071600a81c480bf005402f4373802a0dca230c01508c10c8e00a83228bef00542fb47c5802a34b22b7c0150add06c600a81b0823b005408e4191802a064227bc01509ed055e00a815682a700540a941dd802a07723dac015280d1dfe00a877e8f670054434472f802a1cba3d5c0151ac51e9600a943e8f2b00549054787802a51823c2c01524711e0e00a94a28efb00544234507802a141a3b7c01529051da600a87ca8ec70054a3c4755802a4a12204c01508111d0e00a91c48e6b00545fc4731802a45aa38cc015119d1bee00a91d48df3005440f46f7802a214a37ac015238d1aee00a91be8d5f00543b445fd802a17f2014c01500511a7e00a84e50b6213d49f843ef92e64fec12083ee87e30fc48508ee704aa3f121bac86506ea095c12d8eb88d1f0424687848d0b62112a090c01502ee04820a2c1450292010c7a0468584e24fcc116464b803a2c42314c1c91549186e30d94168c2b00742dbc1c126da2c0a13ec27d0bbd14be68e8d7d19ee348a287c01d17290fc61f8823d10a10fc67f982431d85079e0f38ff31d86096c80a41e787e2079c89c43f184ae09547974375a0120954790424b9ff62b3412590da85b3007455541d98a1e16da0eac1c122ed01ce394872d079d00963c6801b8d1e0112009c013003600741f881bb004a01ca0a6c235209101ce0eb81d9073205344c0402587e207240128615003a01cc35d414d8232251a012c01b0dd9004e00d86ed05b2075430a814d003a0fc4012801306fe25740a281bb128e0dd434f898086eb00740ec868512b21f1c1ba42d98c2a05340ec868883ab006c30a83f1003a17240eb81d912fa075416c898083ab00742e4864b145a2564039c95105fe183200dc01b03920fc200dc01d0d5e251c3e68615029a00740128013004207540ec801b0a5e4bf4314895100e60af466c860c8c5307640eb811912b914be37a8615029a00741f881d7004a004c01081d90036245c4c0895d065a062c039852f18160eb439289510722011415283e910ae39240c9896b158618a237ac615029a007401280130042006c199836b122e260419683b900e51bb600e897c8d77245c00e80250026008400d832d00e51abe0dd83f08d3f0cb44ac83b9877205fc56942d98232192a10cc21906da42820a6c3e707e21ef43df87b7003a17240eb80250026076430a898112fa14bc05e81c90c96072c2e58a75122e11b408c88f912b2159c0a6839512ba0adc34782d915b914be0eb836906f614bc022469b841a387a342c73503aa07641e58167064d17ae367827087e30fc434286150bd61fe436b93008bd70704012801303b205342f582de8d27225c9858f688d13515c3a082de8d0b0fc40e0867b83ae4e7491480448bd717ec2f58bfd0e390efe39283be8ce307245554661803a2c22328c01d169515ae00e87a48a7715ac5a545198ebe50ba144c36d0511132e05e911c85134e14964426f803a2daa00ac015136209bc14484ca897b153c97c442194f601121fdc1ad070109be00e88fd1376072c28c4239847209bc02243b39f8e3f5c1728f5c871f0f9405e427184e21c64022416f897e48b2094c3fb0a75011600e8045168a507425e4045825201141ca83b302de12f40e4867b012505be5a084b9167a194c2b18b3b097a07240dd8aa7160a0cbc03f88c1065a056c1cb8b37084228f459c836b057a38cc7ed4045825205bc52a838f169219440e48aa7065e01141968b370cc2050459c4651897a07240dd8aa715862c121c7c9dd076505be4a6838f286e267c0b7438f8eda19c2094c1c9071e29543288b490cf62cdc55381bb160a47d459d839506d62cd40ad81290ace4bf43e08b3908420e5c90f438f8ca22d2433d8b37154e171425e894f129a04a43b6839d03762c140ad91f5166a2cec6288661125a0f2c59c8729024a10840f5838e8ca319440e4867b865e2a9a328c651166919c633884bc8ca319446188b388ca32cdc3cb84bd03762c1432882ff0841) (ReplayFast.packedGroup 6 0xec7788f1f1d961b2c10184ef053f183c795428d84ce04bc363828d053e410c171874520d90a7e36286b30d8e0274348801b04ca04bc10185f7221e454c8568669052a451440381d0851b04bc3a2829e8077006c13282670ce6070428e90e72066421c35b90f5012243bc14686270cba114c40688210f2e00ea28ec2650a4e080c277851d0c1f006c0e086a48a4f1a2c00d826500f6004c0e0906920461adc365809120e241d413d865d0012203441087c50f2e215431086a28a3b14748a790b30d6e024407a919922b5147636586b52156149c8a544c78f8e131a277c275050242ac35b90ae898f006c26343ab88560eaa04ec01b013a1f1c28e84c7a92a0e621d5c6051275064615f88bc829b05347558f9d046a3dc20a6c2e11e02053488a409d875601ec00d809d28261ba4009851d04ca099c09781c10732062c1b383c50e821d1c00e84c70d261e6c0e28330813b14748cb85c70756276434586910d06099c03d801303821c1c3d58649013a056c0c8887d0a5218c421184ef2349027600d851d00f60cc42e38167013a0f141cc451d838203fc17a80ff0c1e1b2c35b84b107561bcc00d82670ce604bc1b488cb0f7e166c3bb869311ca22ac99583df0a3a23341cc85e9078d232e07f801b080d23263e3872e918f03fc515460f8382126c19681c11d460eac4ec826700f6004c0ab87410e8a1d1c3708115273605d403f81110c2a468c69b8546875704bc13383ab0c1e231600e879a8c1f01ec009860f0ace141c097832d04ce0eac0e283d507be0c5a307c01b078306c41cc43b38d161eac35786f087570ecc1d58f7505c63dfa1d5c2e1177d0c5e1e083aa85f70c5c37582fb0c1e069a26fc31509bd23063a3819a87bb3f647c082ed21f106b60d683dc916b042c6e08ea28efb04bc03d877d1b5d206e7ec90f905c6431a405c07b06610cd619a933e8efb356c1718dee869b36c46ae82e31be10b2e1658398823f01ec1a6811f059d1cb61a183988e270d0c1e846938e263e02330c01b0731194601f81f502ee34aa2fbc6b300f6004c0e08763117914be0ab86490f561bc43b3839888cb05dc24d429f853e43aa20ec31b0661102e854935f21610c9e3498fe3064e445a204c5590ace0522202d10505c645021e0c3c11ffa0b947ee43c185da0b8488343ab9f0a3d8c1718f96864f0bb47c4429f85c642fa120c1c11391074e08a8a3e836b099c08741b180f60704915849a833f067c7e082591dc1067e12082471d7504e684982e3216d03fe0dd81c101fe13fc00e81b5065a2ae207fc1bb033e074c097801d03820da45da80ff17120e442638bb3165e05544f04029827200a20cfc1d3060e00740e081bb27aa4dfc2b3819f00fe2cbc3e382b70ae24e520cfc1c10376067c0e993d526fe1f1c0e0801d053e0e642b3807b035a1ebc93889e118762cbc0f581c113c2007459782a700f606b43d78343172a1ca400981b1056e20f45d689bd0cb60fdc81742d9a0fa3ecc1719048853f0c1c1c883cd23ed074e0dd81d283bb351c6a493a11f4d074e0e981dd073909be3e387ae83bb0c1c0cf807b002607741e683d506861df40e093d483bb00740e091f71769074e0cf83070f2e0f540e093d50ace07044f083ab060e007459781d3273609849cc8bc90a5e066a0e9c1eb025e076c7d3412f838201ec097826e836313dc283412f80f6007433082d916da1efc2cd839913ba0f043a9812f16ca06c45b1854f097e12f44eb88a316be21e48ee80b5032e2d9c06688ac8363198403d801d05b2067c5b687bf053e156427a85c70026194c0d88b672566134446d8465083a010420287b310fa072c2fb81d3018a285a0d8c07b003a04bc5b282d916da19841cc89dd07821d4c3df859d0d421942097c01d00f60b645b681c10cc20e644ee83c1033e1efc14f818b073a004c348840903ba06c409789be83bb01ec00e8b67002619840cf82d916da1efc14f85b10732062c2e388d303ba1d4c2ac84f50b360da45b1854f265e12e445289d711be2d7c4058167078a1bcc4cb8327065a4bca16cc661033e01ec00982d923f20f043de811d053d0b663e6807b0cc2067c40d83c10f7a0a7c38785590b660e54009801b23fe1e2c2c887350816072416c872d15a5206e03d801d00261f0427d86708cc306ec330429f8cc20a7c00e807b1036227e1968670903701ec00e881b0782227c03d8670913f0e6403d87c1002613ea40dc07b003a2d7c5b083a116d2165c2a4801306d21e5c3ab81c91186275c0e58aab11e612c450b8ad302b6217c72a81870df6519408a429f8cc2007403d889f10360e445af8b6d116a0f040e483ad067a2aac477815b0396209c6e08a17016a03343288b67164214ec35082a7053d22d600e807b079247bc33848ad8396285a40dc01d00f60da41ce8b5f23f20f0439281c9075a2aac0e58a1715862c843288b6710364b2244fca2d0cc301ec330489b803a2d8244bc01d1711224e00e8bb306e22e22434c01d10d122261d383ad11122e220c8c567032122268ee84fe90fb1ecc33c487b8c7217f20a8c151176921b60e48ab090d72aa40e489e090d30e0c1b68b8a90cb02f46de48538c0a10bc18748519f02431c17290f8909f06ec32548498c960704423c1bb0cb5211600e87bd17451a7e2d884d908be4f9c34f46038f7a2ec228cc32d1479)) (q (ReplayFast.packedGroup 6 0x1c0403d841d000200ac001803b04ca099c097936903fa18843058e450012396c1718e4e80130704108948a800300ac04e803f02ee14b404e8177007e00ac01d8265025e0364108809105c602bc0048625046a3bfc76b865d0002073c21480831d350026823901b00123b1a057c03b01b20844001863b013a1a4403d80130d6a1adc0768ec7208602bc0ab84fd0c5a4102076c0030d6a00ec06c821104ca04bc07c8ed702324ac2048c03b01b2084404e80030d161a4413280910d6a1adc07680f91dca3cc408cc2750c1d03e611a803a81db00ec06c8211000618ec04e869100f6004c768906d015e055c27e862d20c9024607690251da241ec004c0910012156a076c2110c0e03b40f1933f1e363b945f98429000103b631281ae81b3000c01d860704ca099c09780f901da0b8c8458ef521ee036481c40ed8c0e40a48618ee920fe03661038295100e4cfa015c003007618ec04e8267025e00ac07c80ed0426081c06c874b0232027c09c819b20720b8c81441399b460b8c6c94119857e0c3466d819a81b300ac07c8003007618ec04e868b0d221a0c133807b002604bc40d86e109d62fcc0e880d90dea1cbc3d686bb0f0610741c540d98d22006c03d8013038203640ab84fc81f3000c01d863b013a1a2c348801b04ce01ec009812f03821ad43da881b0942055c27e874f0c5a158c0c181d081db00ac001803b0c0e027434586910036099c09781190d9613ac40d8bf301da2044450807b0026070445e872f0f06107407c4119807618ec04e826504ce0704370811908ca206208cc7b700561a4400d82650ce6016e1b483990bbe046400e8b3316522cc41d8820907d100ae01d821100b604e4365801b0732000c303809d04ce01ec00981570e960ecc310863f117620248af802b003a03fca21811502ee2c0c19883790b8e1cda09cc01b0732000c345868300f6004c09781c1256222f437a87b5283d02a61718dfa80b702740978265000600d406d803b0c0e084499f880f0fde0074054809100360f9c09c881902ee0f02001c74103a6016c04e86910cd200ec3038267000603b440888a10d06099c31f86210c46052c0f28da10b861ac2001c1d300b6027434886690076181c132820f04ee1884319863f117222ec2488809267e457c76e80031e3109de0e9807b013a004c3d5870703fa07ec1968e4a829701ec4ec85c5029508be00e83d680131e64004420f80b600ec30381e3102222848de805b03c6204445081d3013a00ec303807b002618fc31087ab0bb210a434886830036070438381e50b8a170c35880d91bd9079603d89d9029707f40fd814b1381074e02d803b003607043a081d30b8a22f46b882351a31074e02d81d303ca19820fad061046a3c520f2c01b013a01ec14687410e8e2764345869104ca004c0e081d90bbe079490b817302ee026413b88c9117902662a3869104ce0d1c1a485930382185445a80990946031433141e58bbe0704196940b117a07941a4827683a7016c04e86910cd200ec303826701da204445080f98c7e17643118625206e40bc35b842b206103b60f1933f1ddd016e03d828d013a1a4433489d9007618ec13282670422081c02d902f057e34dc80c8ec50e8e05dc01f80910662235c32880810fae036c00e83e080b708443a3819b094e160c2c2831b06ce2f4c6cc403b813a0994133803b03ea016c07689d903a62302076c12f01f20b8c6d68dab2182066c10780ed1cc103e66ef90f11bc2083c0cd8e8d01db00fc076405b807607d400d826504ce04bc0e0805b053e0b8c85890f101f2453435b86cb22b2457413d86a481f300ec0fa805b025e0a7c1718f2904ce43c413290b1013a1a4403d801301f202bc676914722b218b435a8633045e1eaa14fc05b007607d404e868b0d220994133807b0026444c77e90c12122184401a809122be201c248800922221ad435b829f17e6055c684429fa21a3bf488580af21810a3600981568297006400685090ace052a02dc03b03ea016c04e41d38b8e17142c1858526ba0d9c9cb405b93b21a2c00d807b002607040da805b03fa07e42f7863706360c7ca0987410cf223240e941b58a6214f40cd405b80b6017400d807b002607040da87ab282607dc28487410cf215c40e9c8bd1bc906d602880570d2219a400d826504ce19cc0e085ef0dd207ec18d81b50d6e1b2c9d388bd21ea456c79590b3061633b20dac69104ca099c0da828d133203ac0e9428d88aa439c77890e1139e395a0fac07b002618bc3d5801b03f61d144938398807702b401d41e587320c040c583c506cd074687182e3217902b600d807b00261d14297403b80760274348826504ce04bc05690c11de2421c17190f10cd24384309847103a200740f241d184ce1a4433490e11de2099484380911b3a366c03d8013057e05dc19881570e8e235c0fa8429003a2432056c03b013a1a44132826700f6004c09781d11ad235ac8228ecb20460b8c01a80f9012241cc33490630c2611c405780ad057e1fb40bb919106620fe40ab874711ae10a40fa41d180760274345869104ca04bc10181d101f202bc1468275056a20c4416918b09220cd2146d09105c6102a057c0f908e2078c407801d0fde02ba0e8c203013a1a44132812f1dfa3b8417182751e5219a478b81d1100e0a5479386b5053d00ee1328267051a) (ReplayFast.packedGroup 6 0xa1c5b5867103ea00741438b6b013e07445af8013025e159c590826501262dbc5b3872504ee503c5a5949116c909de00e8b6f03ea00940e88b5f025e226c56982770036361a0fac01d013e0a1c5b58b6d03922aac5908567004a07442e3812f169614ec2a682a720b207d481d4287a83a027a012c09f003a0094a0e8b6a813f007450b8287004a2dac0928b6f169617545b380bb09c22d9425b81d116be0ea465e869925aa220c8f382a9164100963db8013025e00742e487bf0f7a02f45b68b6f13ba15d404f8024850f007450b8287003a2d2c0e88b5f09c22d941468b6f077e0a52146c7d3003a13845b281d116be2d2c1d482ab051a17545b384b7052614ac1e4917121be1b0c89f42938fa604bc4c790d6851b00743e88e3f08e50a1e0e58b6a84fb07245b541d1803a07445b787c7035907460e8801d04fa2dac3e98a9b03ed09f600e889e83a300741468b630ef22dac0e8828716cd074600e839f07960f141468b630ef22dac13e8b6f11361d5c5a5812f0d42167499c8b6511e6217c0e58a17104a0744590428d803a0f2c5b783c511362d2c1cf828d024a0a4c14ac9b116cd0a4e00e8b6f0eae0abc99c8b6511de21fc15d9245142d0a3600e83cb16de0f1444d875716960e7c5b5827d050e2d9c144c6a1267223bc478887f115612542b4932e850f007404988ac84fb00743db87bd035a2dba0a5c5fb029509ee395838a84ef0e8414442758f72199a05bc0db016d00c6018885283071bbc0c14273937209b2133d22904d1046e18c811a84cb1d643e187af0aea141c93887290e9e1acc3c6834300f60c4c27d833084bb0074161421b80260e4a107c21b1c2108260dc889481e322045c340e787ee21cc4458817181d038625b83f701c203c4073843322e907de3bc81250116007427089b103ee2acc5588ab509822ff420d8abb0ea62aa40f0c3b1146904963e992cd0fa64c043dd801d024a2ff45cb41258f2e13840f08bfd024907de0e3808a83c31eec00e8bc701161eec3e9801d038e2ff455d89b1175206e420386e7016a029c0338b3083ab224443b888b10f20fdc2cf93c301ba065a045c01d283a022c3dd8bfd144d022ea0e816909ce0bcc00e88f909c2287c3e981c1011627d40f08a270fca4e8c0ea84190e220fdc50b814906f90786a0e816909ce0bcc00e808b13ea154c26a8a2108361d4c252841909e626140f08a1706562862045d41d003a1f4c197832d142e28645fe8a270282022a0fac383056d07969e4840f0bca1a120eac55f038207543c691ff0eb61e520f1c6cf21c907663ca87350f21038605380e104b9074e992827283a30db496441cf8ea60dfc44741b7803a2e420dac2071c6d06ce91486cd04e106be00e8b9683070d6c3b5415d8f4e05742c08e9482bb1dc43ba8e9282af111c0df867482971cc42d14125803a119a059c01d024a02cc5ae4139803a06da092c3af07620f1a08cd0e904ae3f3a07cc097103e20a2076c01d16a503660c58394815f13dc4d6409f86f60db444d405b9002044201bc32d0ace0e643878745006e016c04f82bf0c29027e0e0809d856e3a8a02dc07b03f205742a84037865a0e641e691f717c24d540bb807b0e8a0cb4a208037207e3f7488282351df500de0e08ea3025e06cc01b8fa71ff20adc987403785c23e541038f6e805701242dd400180b601ec3308001005647bc19840018cc201ec00986830d16016c04f8615006e000413384df003a03fc58383c7054e0ec404e90d8813f1bd404f40ad865a020a04fd28b0e5d02767768fcb046a40b204cc20b18b102467ff81f52285020e47b874e806f000401b80830686260a041c26704ca1b1400d8001006e01ec00986490f56090404182cb04f9020e03d80830dd604bc16581fb025251240bb83df07b9020e165833080b7006c3968000806f1b14359868b0d06006c03d801300b60e62001c42b006e181404c40018006000413280830122171c2e285830b0a4d741b38bd31a91020e041800300020274132807b002613e4003809f19aa33d43d580f10c6618bc6ac82d519d90266238835e8123000c04e807b0812066a041c0030002099c69e8d3f01063f643a5819a8107000c04186330002099c69f8d3d013a01ec0cd81b526d2070c0bc81251c95020e133800104ca3ed4001809d0d16006c7ea8d3f1a7a01ec00981c1033605e420e88c90fc63f2a001c0030002027400d826504ce0e6419980ad1fa23eb475d8fc104ea03d44308491105a0ad415f81770361016e37a941e8007000c015c32d03821ff4330400380f6027431d802b0812000a015c07b04ce027401d8747005500ee15f8177066100ae4ec809d0d161a4400d807b002607043a0802b0b8a1cbc26383cd06920d1c1c081d909ee164c5728662805702743a089d90d22006c0e081d900360e6403d801302ae000404e81c1066222f430a817302ee47bc6ae80988013072c597400380f6004c0ab863b013a099c3a785070f6e1b2c0018537242d000e31d809d0d22006c13282670ce601ec1988177057e000c462805a8007000c46340018056000446280d880070f54528829280030024143809d001205e40b980010056000c01d826700f6004c02b805d01d6020c19081f722ca1bc43d5408384ce01ec00981fb27360e5c3c1862107aa0ef4463860b0422394a004c09d00f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c1e1418181ee03f47034139803a04bc09c80ff0f9a0cb458584070f6e1f1c58d828b067a23cc42f94730b6e0a9c1e04139827207044f087cd17660e64097832d09fe06041e48bb505fe09a20c0c7cd23de0e6209cc7cd073204e40c082638316056c03d8013249a39548f7856f068604820c0c7cd0f8e09aa09cc2630ace1f341ce839900f6004c09783690f6e0f748fa8ac323de0e7c1a1883d038a048c09c8b2d16ae2de45d782ff176104e62a483e107d204e462086fd030219145d189d317550f8642b88591c9219146208b7d16b605c4437843e87bb47d413542638f9a098a1e6c501075d0f2e0e08395068a0ef21e0c01d160d0ef675191ef137d097e12f885b07d10ede07f82f8875f03fc1b0413f825a0eba014c13f00510ed602c843d093e109a11dcfcd200608ec7de411b82364a0a013c01d004d05860b0815b0fa90ece5168394875f07245d643ad803a03fc29f42f1811628a2151c12f038209a45918b25165a165c1784269803a2cba065c66b008a1ecc065425184d221340e9424d89260a5c638424983ae08e20dac1b505450466126811904a20924804426b839609aa1d4c7c725790e8636b86cd06e90e4e7958ec3040e3b4a1c5c2070f950e1e12d8df487030cbc012437d865e0d9e1bd8024863b158c18e409f8396027a0dac1b520ba081473b41b5842606d218ec74f26f21cc2181c213040e38f2170ce3d040e3a2216fc3030e9d0a8e1518ff8801300740048a1085473e9c1068e2484d7289c04f8a28849f292c04f8a48848f15ec490420f8546083c12d82571d6d083e46a8fe4833f40447d9820d1c5d047603d8013073a04741ca40ad80261ecc056408d834602340cf82470d363e82013c02714510826941808283bf07241b341a39f5e40341068e2a811b3aec756820d011902de05b8143828634bc1738d4082870b7416d8d2881c30dfc1b58ca481ab0b7c1f6824f04aa34f205bcda71a860b8469840af83461f243bc941d015e06b49758330815f02bc0d187c9152609ac1e640af815e038405b84e10baa1f24394855f03822774a0e831d01aa077c3bc8419137a0bcc7a583f7100502be0d18013015e050a0efc01d1131068e0d183b706f9068e388837c81c3007405b80e1034623e4726897c834702dc2af82650297507451340e18f921ca42af81c101c21d942f486ab0d4e0dfc012814b0ba615fc55f87310dee1fda070c0b7283a0dc450d40b781c202dc3b6837f06fa009205bc0e1003a1ca43bc87c90abe13840a189bd01b617540d189dd016e03540ef83e51eb1068e070801d041e14ac197838681c3007439487790f92157c2708143137a17540e081a30412083c5cb843f17422ebc9f1859f01c20e02107c759041e0f8a104c1a3003a1ca43bc87c90abe13840a189bd01b617540e089dd016e03547a581dfa7c61da43e780128347007439487790f92157c2708143137a036c2ea81c10346277405b80d504123d2a0d1c779028613840d181df003a1ca43e4855f137a17540e08b85170e2e045c180e107ee0e064c790ca86fb1f242af837d297a33f21bec6ab0d4e0e0447a81c106fa1fda1c0c6a70d5613843e487290abe070435986b926621a5c3fb88410e121eaa0efc77903bd0df639881d704e1077e1b8801d09c217543e487290abe07040a181a3137a263c1be82ab038e06e4865889525d6118c559414389c21f2439485ab0b9e050c0ef801309ed0df66278b5316aa2d445ab80e121950d9e00e89f4813f17243cb89bf065a0cbc04f801d14320d7c19e88f310be0eb43cd9472804f0d9c00e8027039227d2013c37d06ce00740dd831d004e28b450c4027803a009c513835f06d20cf41d688f310be1e6c1f4402786ce0df40dd831d145a04bc00e8a19075a1c941be83910ebe0d7c1b381bb063a062c1b4866d054a0fa442b885d1c9222ac3d081930d3228840138a1f097a0bcc3e582b903b607ac2b2815b072e3e8a1bec35306f204bc1b4835f003a163c3ed88c3076a19b21bcc1c112110d9e0e084ae86bf022c00e87bd14490d562d289028693007447d403380661fac00e80aa868f007455b433583821ff41ca423d847a33d216fc2df07d902860508b9f014a289218cc82f03dd0c2e6ad8d5d0b250b7e67f824919e90b2e05e913c85870b0c5c784c5143d0b0e26184bf14390ad618282df00490aa63a68d0706610a8e7fd8f1304aa446a14fc64d25b2316a14ad1670bf21e12149cf2d226e0954809428d9b72344c12a8d5483eb07042d781f4850f19bc1aa821c84fb17ac133421d8cde20ac10e822884ef109426a80d4848b169c46e41f584661e420ecc6d50d8e074a0e8c71b0ca613442b18bcb0082269412293fc82ff17b40bf41878426356a09dc7bd027505fe2f981d881631ab435486f8804b007401285e1003a02c450b809f004a2c2424c93da813f00745b7809f16d6022c058c01d004a12b204fc56b004b00740fa87d316d619c4058801d03a22d7c13b8b6f075a1c940fa87d316d6009404f812f158636945a58b67016a1a84a48819316ca23bc412882705462c82058c01d04ee2dbc012809f03a22d7c44d88c30eae23ac8e6818715562b4c058817f056e259c5a54187803a07d43e9827c8163007413b81d103ea027c009812f02b62b4c72a81870df61f3426b80b1164109de3e381f5803a) (ReplayFast.packedGroup 6 0xcd401384cf155200044ce82a710ba437c45583130b7221442588745006d029609781c1027d0286298928881230ae40e9408d837a034a041c01f0cde08743f8818d0b2500ae36786cd11a1009e00281b1072a0adc1bc4009860200161968009000a009c09c807b28820d2c1a1855500561e241c880a5136d00ae013807b000a4cd4a20813902b20d2c17e856700560e74000874502fa0fac01bc2b70dc500ae20b8009800a0bec01340058106009c3a2832d0ace04e4097807b0382023401b80910722001469a854d029a3b0c7b48fb31d460654a4a883b04d60dbc00489e105fe13fa002c01d02ee02340488391004e1d1401b8001010605b409c80a9000a3b0c717819f01de1f2a002c0051c123cac4b88ed2800b00ac11a80a120f2390c00280ef042616ea015d07522ae3a3c07782050055028611a80a08153009c3a2832d0ace04e403d854d273217d46068d26814302847214091804e0cb4046803700f6004c04883cf0aea0e62050c0ef07ad02460138745065a159c09c807b01222a4c1474091812207a42924037838200dc0418ea2806f02840468027065a01ec00983910aea00dc1e7815b2842069c0468391006e056c2e380010106009c3a2873b0ace01ec00981390b1606242a3805901a602c40de86d8811b009c1ce878901060ae41e582728107031c2b3807b002602a40e28083004e1d141968139025e0e7404683d5015a02cc7cc40ad800204e40e082b705220642046c083073a0004056807b0272023454940c7815a01ec009808300f201d43a18121073a000411180d0815b020c1cc40a981060e740008399004e1d14196813900f602a430a82b7052200ea054c00123de02361a280d08107009c3a2832d0de601ec009870f0aea02a41e7808d02460e5401b82b7093a00ec041408d8ace01ec009808d015301ec00980270aea0cb42b38391015a0714054812f03b60f5405983ad03b902b603d80270722004c2ba87890e8a1c3c196812f02ee27cc0fc80a9015a47bc1a280fc815b0f5405281b4815301ec00980270aea07044e5807b0026009c2ef81c104d215d4387832d0c2a47bc56181ed003a0e7c5938b3316462cb4595854f0e4a165c25c844c811b071401b4083803a0a8a01bc027072a00da013c0270c2a020c013832d0759020e04180c7065a023409c812f0efa0d3414182d8811b031c0564027818e02341cc8139025e0704a4a802713920c9a013c139011a0e640c5815b0b8e020c1968567004e2b0c92680a10efa1cfc4a44027827202341cc9495004e056c2e38083018e0cb42b3812f00f6370406c877d0c561cfc0bb82a9076a02a488740d9811a028609c8399292a0902041c08d02720cb403d81c101061ca44e4856702720cb404680c700f6020c395872901b214f409781c1064e05dc2a680a1001103661cc8139025e07041208327024605dc06c82690c2a0f8c8f78263003a166c1cf8b2d039e2cca06cc1fb0141034615b826c818f02341cc8343073a031c15b839903820ef2063c08d07320d2c1ce800104d902b6046807b0026159c2838240814b03fc14583c6814304e4097819f01a20b8c719408d865a159c03d801304ca0284046807b0026159c09c91ff0722029433f86870f2a02b41dd86c906960fca052c139072202342b391ff065a04bc1f7834b068a47bc0fd8615075a0b62050c395018d023600e8139023e0e543af920100f6004c2b3826523fe0cb409781c10fd2036404185450e4e1e5408e82ad011a1b8c36d80a11caa1e1c1cb880501f9023609781db057247bc6d2810303f60d1404640a1825e07043f481db004e3ac405080a5108904761f080ff0f7a0f1a06cc12f023e070403d80130ace09943f481db02720e543af9201023a47fc196865311d203641f083b70c0608041f08395025e05cc42485cb07ee40047b290050d8e0b9411d834b1fbd08061f0873f00f604bc0e080130ace09943f481db023a0e54572817304021c4c1a2877f04e508060598911058e092a0b9c6d507aa02cc2e58ff681b304e41ca864f0e7e01ec009856723fe03649198343068a0eec3bf87190bfa091c139411f80f6004c2b38265065a0e44063c3cf0272031c00092330afe16fa063c417027200042bb839100f6004c2b3826523fe0cb409782b7026e118406385e709f20eec393875b1ece047c28c82cf0f16250c5698011260e2f841e8861502e63f2c86e82ed1ef105ce0b98203075e416c82f85011edd05ce7fe8ff5079a3d8a063c07b0026118409c8001026e0adc1c8856704ca0cb409782d1018e05cc03a820113e6250c2c88ad317c20f4430a90bb041210147fc4209842a1742100c17300ea04e4063832d00f608220b9c139056e000406386db0dc6136403d80130ace09948ff817317e21ac20b9c139065a159c8ff8201056e031c1c8807b05a2004c132812f0afe2b4c5f083d1062e00ec30a40c7872204e4196807b05a2000415b85770026159c13291ff025e1cfc38c864f0af215fc2d985fd15a62f841e880c707ce25240b9831687cf04bc03d89f3062d031e35480c6848f1af4123418183023fe21f1c01d1661016e02d86dc837b170c0de43e1838203fc17a4181a0ba080c86c40fd83b60232054c18101ee03f40548df487bb14d427c887a82731f341cc813903610f265268b94878707240a88aa9156a)) (q (ReplayFast.packedGroup 6 0x4026802d127e1b4c2ca92ab0f4500be0008fed005e00cc000912b2262181c4f440338002000c7f681ff20a60814000912b005a3c2c07987ca805f0004019802f21a100ce00082a103a500be01682b8800700047a88fed03a609c400186d50002074c7f6802d1b7236ec898802f0426081c736803f20a500be000802f224644c43118fed0c0e3c2c0198e6d085e24f2019c00103a600b46dc8dbb006600fe9aa86d70b2a139c26a89c302f60222019c0011fda44c4785803503a600b48298bff102a202415c919a805f00048988f0b1fda00b40178e6d008211149ac905301be0e2a017c0011fda3c2c06e808f005a01ec117400b885215ca001c00103ae3d4478586992256038c24980331cda002c898800322460004020802d1b7236eca5b8157148a081c8298acb08924d62005c001006639b40168f511e1644ac07183490926075c01a808f039a1a648c0905300960a5c06187f50fe6464400587eb005e448c245847115120ff40558157024e00fc7c7402f805e112a019c0011ea244ac2498f0b01c61a6401991310092011c214805100021b4c270859480a323a43698136809300047a88f0b2256038c01691230916273c23884471511011e000912b1b7236ec023820520a618bc6e48d8b0da6070c190800d026e10e48c6404780023d442498699005a018a019c6070c46084c218893c805f1d2409b402d800202c401780491cda00b48918033008e44ac2168d8b08aa3c2c238801d171d00ce000802d22460124736802f00ae3d4401984ed025a165489886d70d7e047c8684033805e015c024811300020124736802d224644ac216802f00ae3d4402e80db05420adc01987b70da61b048988455226e22cc2498003182631b4109829904bd00ce00080491cda00b4891912b085a00bc02b8f5101b6165409b89db0b924c547c78f0b08e2023c2648033110900b60008049005e02c4023802d226218640288d8b0da6003409b91b480a307fc0874047800213b42ca86d703a500b6000863b005e00b47a893510dba0adc41a8270805b00040248e6d225610c4785802d005e036c05a8047021e0adc7f682710426181c160806f130e44da024c001005e02c406d805100920adc08189051b1604240fe9355066e3c2c7a89137226244ac2f1849304e21e741158a2d0006448c20991b500fe0482024c001005e434462b83df0636446a017c001005e074a01ec00103a500be00080b120a600bc736803d22464c8489882b7020604247a8912b1fda09c4103866f00921b0489b84ab09260a5c6004049800204242ca8137044100f60009053005e39b4024913100b60424785912b08e210ac01e8fec80b70004898802f1cda43440368f51020a3c2c11c805b225600741d5406d8c0a0c92024c00120a6074c000812d225600bc73680b10da6040c35e8f0b0b2a3d4489b847100da0932017c001005e08147f6402f8002012401780a3085204bc8918fed027244c42188607225613b42ca86d70d7e4344385913682730004058812d11d204dc36981d2825f000406d8031085a44c4096912a805f00040178fec8147000402480db00de1f9c450812f2262028c7f64137800223442ca412f80021d24a0e8594825b000427686d10b2904863fc849a823f058c89b40b180023fb40588e6d005e2094272912b09c2165423580db1e16074c13886d3226210c41098607061e414c00e883503e63d42058c0010162139492e8fed09c216540e981070d821b4c081913722623d445e781a502ca059c04393550852125c82940b180023fb427085951b7236ec08f86c10da6040c28a9131093627c403f820720a605ec058411f800220947f684e121a2126c4f882110406076c8989053004a0ca41ec411da0a607fc89840ff8d721b343d640fd803a02bc17840d990660442068c001003a0db48938219189d031e00081e68163270c9d040ad865a13fa054c66f012e200413b40a58452196400f82d681230004146825704b633d203dc001012101ce1958260806f00041c7402782f205dc22c84dd0a3d0056106829e801322a425e40058f0a3702000c005060204e403d8001035a01ec00283308003002403d8005004e156400083990a2e1c3c0a28e3b000a0acc03d8005004e156400083990a2e1c3c0a2800925be16cc0b08701027213d42e380cd00e62522000c009145a00dc09c800900f6004c01382f7073a00040e089c9002a007400289bf02a213c406683c317662e9c5ac8b7b026e0f2201bc139001201ec009802705ee0e7400281c125c20d144df82b70002042c1f58110802b009c0048015073a0e640528036802b234c2d8855909ea171c03d801302720bdc28b870f072a058434a875d0e6a005443e834f0c6209ea052c2b70002062c27a85c700f6004c09c85b109ca1a7c36f84b2806f070400289be804f070401b8005001200744e480a50152072400281c1137e001403d8331004e00741d9812f025a01ec0098139038200042308137173e2e5409e8093174d02a600e8ab90f7a2af2052c603175900de00281c1014a01ec00e8149027200dc0e4880b16b22cbc01382a71f0100de03d80050662070403d801d000a2ae455b85970a36052401b40a580f6007400281490382029455c8ab70a36165c03d8005066200de0978369001200740028aa503822ae44df8139145a) (ReplayFast.packedGroup 6 0x11c3cb801d17022ac41d387cd065e009402dc32d00b5024e0238bfd0125011e0c1804701261f4c98081f701c206ba0c1c125006d0386196832f04b9011e00e8047004a2e5c5c081831562038419684a504b9038600e8b8101c21e5c28781bb05f20cb41dc8b72830700741c28182808f0cbc023418397260724252850e808f07dc0234093803a024c5cb850f008e009400a8b9916a206ec17c8a2d16e60bfc01940478a1e00740234093803a143c0c58b8f008e007400a8b9916a204ec0db81cb05e606ec04982f882db00740e491f51561057e0f5806a808f0cbc4364033806627c400e803304d2072c50881c9154a0cb41978b2102da2ccc0af87250bbe0ec43f48047165604ec0c98b2911e607b442f82a5275d011e00e803304d2072c50881c9154a056c72a85df02da1fa43068ac30f4a321c023916d056e1b040f3416d803a00cc1348629029b0cbc00a4033803a2ff4057816d008e2cc459987bb00662cac270877916522c9c15785de80672cc459987bb02da05340198a1109c21f4c3bc84d5165201b42608b268067036c019416d815e05b40dc803282db02bc5998b31160628b40af833d11de21fc58184e100661de45948b27038e2a946d289b1016a065c595414d808e00741b88b30818700b40618211029903e6028803d01f200bc18c8233139103e63e680510f8e060c01e85910afa03540bc81ef050e03e497040f58e82085204ec10105da08d201dc03b00610216a0e80fc80e3398c70d82dd00c500ee17482e71f3d00c680b812705d63da200ac7c7152632f41fd8015033a1ca400980310e9e141c35983130662086c1a882728063027406d80af0f8e1d1401d822f002a008c05e80f50026067413284f7035a2a4c1cf8cbd0d560fec39485c50a9a0cc4035816d18fe082c03185df006201c40e0827f026e10a404281ff251a20040f6409d815e1f1c01d8015118a008a01dc013033a0994057852b13ba126c009819d04ca00543e38a9309ee14ac04e89dd004a06b43a28cbd0d560fec39480af0b8a153475189f1057e00ec0a18c7e813b0d4430d8272802b1f1c0578cbd002a27740ee83670139077635c80bd018e027200ac013033a099401287c70e521dbc3a784f7035a1714198854d02da2a4c1cf8cbd0d721b0c35583fb054202bca20852b03ba02f407a822f00da000c035801d07d220ec3ef861710b2237c00a81cb1272018c63f8352835b02bc19681ac833b02bc2b387c7033a126a11ec5e9047726b435586a70e6100fe1b6836b007d016e199836b079e016a0afc01d164505660af815905a508e605e89c9292a21a2002c005093506b60d6849a812b056c41b40018002025211bc00104f908d600082ca845f00042c6422b8002092205bc001016d088e00082508443000419f40d58002035210ec001074108660008866842b000415a420f80020a4a0ecc00103b1074600081d082bb00040ae420d80020912104c00107e1080e000820e83cb00040f2417f800205fa07cc00101f106ce00081b28403000443241ff8002094a0fcc0010f3d0466000811883e700043ff41ed800220920f4c00106e9079e000821883bb00042c341d380021a220e7c00109950736000867a8047000401141c58002144a05ec0010179070e000844e81cb000407241c180021e020dec001111906c60008bf6834f000411b41958002361a0c8c00113490636000945683170004a07418980022afa0bdc001274505e60008dc282e700046a24165800231aa0b1c001102505860008bb882af00041ae41518002475a0a7c00123d105360008fa4828b0004828413f8002415a09ec0010f1d04e60008f04826f0004893413180021e32097c0011e9904b60008f0c824f00047f9412180023fba08fc0011fcd04760008e22822700048644105800236fa080c0011f2503d60008dbc8187000481540b180023c1a055c0011bf902a60008e688147000481e409f80023baa047c0011ca102260008e9c810b0004850406f8002383a036c001225d01ae000905880c70004739405d8002435a02dc0012239015e000827080a3000413340078002001c09882430479012e0009404809300040354047803a2c9201fc421004900e600087450e921e32019c01d01162cca017c00117f500b60009313219e080c7f54003800602bc001802f005a007417840038002000c89b85950066446c3d4802f005a00e4868803f008e2974530809f14bd011e153824f0b5100fe00087cd0b2900e60008003226e1b042ca40338002000c89b83df0d824342017c001006600bc86840338002000c89b86c300023c2c07b912a805f03d478540038002074c000802f000600cc7368f0b04e200fc01c80ef000220a4785802d0dae165489c80a909c20d7c0a7801d108500fe00086270c46047201cc001005e00e436a9130807300040198e6d0c163fb2019c003005e0004026802d04e21b5c49f89b10b2900be00080031fda1a64016912b005e39b4026803f008e0b3401982b91f1e44c401c86070c46466c40888a10c8210a421580850082448a023c0010d32000c0178e6d007e434436e8001225600b40ff90530502040451f403f80023fb401f90d10422080c08e403f80023fb40168db91b7600cc898820720a646c49cc83370c6e0c6c18a823f02f609c4044898d07fe513a019c00104e2))) (q (q (ReplayFast.packedGroup 6 0x27c047802701ae13b405e802e81af043c40086e0804f027c04786cb004d027e04786c70229023e02d808f01f6027c02d408f8562023a04fc0ef013d009e0878833004d03561108032819702f410c40c3a802003c16340b7821603ac02d408d82b60232016c02d01860512000c4550002011a052c4eb008d023671d87e080b703f4046801d144a09ac336808d003a23e40c8841900b6062c50f87cd14520d7c512813b14420744023817b0586208c32391450de620fc09882a503c5016e046801d14520d7c1a983a713aa00943e6805b137d02360a689be810f0dfc0124083853622c203ec01d162501ee32987c7135a1ca42b1857104761c5413c831c80e700745594039803a2eaa013c6dd100209ca002c0050afe162c2c28591000e009c340818f00a1009e01e8007800e001408384e50571001e003800509c21a0434686cd0b0a162c2c8857f031e27241044007804e075c02b8007000a164435c8cfc804f001c0028591004e187434086f501fd009e00380050b2216142c5857f020e1b5c36187b1050e015a003c03d000a1a0402885910b0a162c2bf818e800b0014272848300f500160138039000e1b4c36681b30f8e19bc24680330b6201cc00285e50802176c099822d0cb201dc00b80871b4a0cb41ea80b3040501ce019925d008b1e7403b400580661b3436981b1043a06cc36082b901b61384235841508520014012836703b6000c09086010c4618f445f88871f22083408188350441001619780330366075c36686d30d820ae4022807304520cac002826100ed0016081800480ef06c4110807704ae0c0a03bc2210362068c12d85cd1be901ce113931701ea0cac052404583ae08b432c87b3262e03d416282c904c24de42fe403982f200f406a847e800f009c0a784e1000e075c33780330072068402280bd00e607a424685b100ee01f40d886d9100a0b04007808308020cbc02387dd08620e1c0d14083817a21a420a823d139101f627081d70ede272203bc66f091a16c415c825504ae01dc327868f0ca6381420a82050f3a3b3203bc1b10db2081c1608ecc80e7138401380330072068400381d70c3a1a0436486b908fe1ecc03983dc808b031c242847f0616080412a8d16807300941b381db017a049a003c4e1000e015c104847f017a06841b3402789c2030434680270d9a00e410480bd008a1d944e4405393ce0d9a022c0c10d1a21a201cc0c1004e1b3415c86c90d1a18742c485830afa467c0eb82c703de0a1c0418017001e1abc3b3835b09c21ecc01c91ff008a014ca49802506ce02f40c64053807247fc93e871d0cfa14a403f832b0ada05aa022c2df0a221c7201cc5632589009e270802701f23a8a013c0510b0616242be85a10221004e00980b717fa26fa009c0b7003610842b387cd02621c3438280150026032c39d8039065a47940198025003604c40b181f300ae0234022845b0336009c0a18200808b035c022841f113a18e2009c01b0842004c3e6801500ae014c8f281d1065a01dc03e893f06463a8a029c7cd003604c4210870d0026066402985af08f205fc11840cb8f9a006c196803902621cec02b80cb1162006c02b832d00721f34098873b0842005401980d7019711e43e6801b0fb215e4098870d0e0a01140c58567084200540098163011a05441ea815b0a8e032c21189ea811b458404640d7899e0f3c0da40b780360adc01e408d82b205f2029c7cd003604c43878421033206fc67387cd0036108401281630ace1f3409881950e7600e419681750e0602dc751854700a60694188808d0db1034603f804681271154023405d803a2e12025c45f250e011a01fc01d008e00fc3b689dd01a2012c355803301ae01741b8814d095101763df87c7015e00740a68093014624ac07082a709720174361806c81af00cc3e380af11262d6405e809303f6057c5bd404b8f8e03444ee804b015e00fc3b6801d008e288c06b889316b22dec05e814d157200cc0f5806900d64d5403140d78f8e0054394876d003a011c3df859b01c212e499780d7114a0dc41c189c510ea07b415b876317061b6c281845d0ce603c423b40e1803a053437240d78b361efc67e87610ea20ea41cf87c7265e229445788df10be1dec33983e905421b6c11586f681a332c402540bf8a8627f2051c01d10d5017608987a900b9012e025814d015e00740ef8a24809702bc00e81cb038e053455c403f807e00740578bb3006e02bc8fc8897003a4bf45bd8b590096035c5d687c10eb2011c0518711027a00cc39985b503d62e7c0bd83f720cd028e00e8bad004a05241d2836b0201012e97e87c1015e159c0ad832f006e0094019839706d6057a01fc01d0392072c01f897d1576289c8fa856702b60cbc1968b8b06e620ec1cb80250a56028c5be403f839247e400e814d155e1f1c00a83330b92012c236803f084205ec05e80bf01a1024e1958014808f024c1798047003a2e640e580af0a1d024e023801d173202bc2878093037605b417c4093812600745cb8b8106e2011c5cc80af0a1e25840e481bb15620be4197815b065a159c0198397004a2d445b9837303d6028e15e8a3d0145024e023801d173202bc01b850f0f82024c17c91f925fa2d445b981c915620cbc31a803303d606f2049c047003a2e6405793fe808f011c0498bfd0a1d024e0e487bd0126) (ReplayFast.packedGroup 6 0x6a407c804306fe2b6c012411f812e013602680d2823b38ac1738e1881370cbc269401d803a026a08cc01d1111045600e84f0822700745d24111803a2aa2087c01d1761043600e8b5681af035c02340bd897602f2071c177021903561a88156819706243aa40c1945a009a055cf5b1e6e084c709406f8156038c03740bd898a197a044c483035101ee4f081eb09fd01ae06080890d21017601b93d700bd009e02e88970392009a02ec05d015e022c05e405d838e009e0888897004e02bc05e40278196044444b89b100ba138406a806b065a009c03d810e8223032c0e5806b810a01aa049c0a50125043e00e8b4e80d701ac1968026813f01cc068817c80d700c444b806b0a56072419780ca80d70074035810f013e06440a6802f017a0cbc44d803305fe2d3a087c0cb0392225a035c897071a00745c38307112e00dc08781c90196056c2b38b4f072e00cc0f5806b0f820cbc3a0802f11361bf409f410f803a2e1c44b80bd0392032c009802f02820cbc44d403f81a200fa06dc0db0bb9020606d808081a7036c069410d81b60a12085c0db0571016e08a805a8213044402d40a5814a016a068c0d100b50416272805a8207136402d410189da016a064c0c900b50336066805a818b031402d407580ea016a03cc07900b5007e00f805a81cf169407340ff806e074a00ac945002903f60eb829481f700c410f40f98852103a07ac429082903ce2148410808f116402340f18886011a077c445008d03ae201804681d310ec02340e1886e011a06ec653008d0366220804681af158c02340d5803a2e0a065c01d155d031e00e8b76818700745d140bf803a2af205ec01d171902c600e8968813f00744ae409d803a25b204cc19f0bfe084c234407b811e01ec8e083628123139c023408f8ea601fe018802e80f712dc9c4405f802600ba01fc10f00b500ee00e83c280632ff4009400186da0002017c01d005e2ecc0188abb038e052a018c02f176600c4057817080632d6c01f8b8b074600c402d802f176611bc092805f087e4ce4291803a80bf00bc4d88bb2807f00bc5d9803f136210fa01fc03100b606e42038a2d16fa47d40b88725005e2ecc0928b5b03260efc01dc8ef174221fc26d82bb008d00c6018802f015e2eca018c02f1766036c0458170805f072c02d81bb080e072455d86ed003e1e9421f802f09ca07b401884b9008e01fc02f808e8063069c06c8118805f06ec20386ed03922aec0e5805b003e1e9421f8ba1005e00fc0b8813b16b500be0e48abb0396016c00f92dc803700dc018803b0139004e009801b0f9a02f200dc7cd006e006c017801b003e0ae203bc0db1d4501ce2b2804680db0b840d14015802a01ec01f4069830202646164053803a2c2a022c8470c95007e15b80530d9a007c36b86d300e607a40d88045283a126c03f804708560df40348002808b06c40f4800108aa011c218842b013d007e02986d30d9a0adc02b801f020620d4058401f856e014c3668045003e0f6c101404580a61b0436b82b70d9a015c33784ab041a07a4039800300da124ca0e807d0376197a00fc0530d9a0adc02b8165000a1b4c0488287008a179430f85db045a1964007801f06a2085428684110066051c03f8076808b059402b8091050e00140198045260e46d4434850d0a160d4410a404580ae0104022409f9c02096c73e4089800a1222029c09f056e5074044807307aa02cc02981ce813f50740398095829a126a044d41d065a126c039c07301121b3415b8209283a00da039c0890d9e0adc419810d283a01ca044c033056e015c04f86c10da61b5c64380c303d2022403b8003020650740368095041a124c05f40c3906a09848ee8167106d022615b809f0da606c43608c870dae015c01980770206507404a8089017f197c050c01d0dc9027e15b809f020600041f280c6813f0adc02b8457013e00cc8ee8dc104c214cc05085d7017b00dc06340a1856e1b540848076813f20dc2f88167079d02566d2809481370f0c278408f86ce0002044c1e9041a124c1078089040e096c75f40899226124c12d8ece80e7171c36786cd0d920adc04785330a72150c0ad8089013e0824332866f058e07bc007809b0bf21f741ab859308a24eec03993070d2d027e11c87111591023e72a82c7006e0822044c6cd056e009465d8e55058e0dec0654073800a07b2013c01d16e1001e00e8b5480030224003802700e6000c00081d90dae06c406380bd09ce011c21780698272096408f400180e6015c00180270112001c24580010da6031c05e89b1006623440fa8fe100d101ce00380270d9e1b24000406980d24b34023406980d201cc1a3867702e610fa044c089004e1b240138089000e1b3c00040898156000c12c811c800f009c00382b880c703a40798088805702a4031812e800f023c05e8027000e00ac02b80c70da6028404f80b180ee00ca050c03309ea009c015808f017a031c369816500ae001c11082610f3a176c190831f09c6104a047c0270056023a04fc79d0bb646d2047c05709da001c08687f9012e20d401981e500ee1b4c966406d825a0964090406381d20374058402b804e1b3c36680070d92035409a802b27925004061800d041202f42ae867d03f900ae36786c90d9a035401580bd045e041403680630862011c0508557017e1162013c03d00a2)) (q (ReplayFast.packedGroup 6 0x60c019832d02aa13fa000c0050b92000402280050002172408a80050016000400186550186172401b815b001206ac02a839f0eae0a24076400b800a0004001865501860d942e480b50022031406480ed07621a8402e88eb11de23c4322887f115604540ad800b0052027c25c91c8801700140ad85c9006e4b445ce932f0a92034404f81230a0a0fd40054011800a00044274003800a00042e4800f019a0112000c0010256000400181030b9200dc00f81bb0936006425e88a31c92172400d40038002000c0dd807c801f007c08181088003171c00185990b9200dc00f8001019a0324003809d016200e41d8800f060e03040b38757002212fc2a784bd25c6228c452871f0e421c8c4258e4911be004c02e802f0d3a0dc474394090ce6182413988b7042e022441c8341067617b40c2852128de19e437e81128023007c052805b01a20282007c0030002033401c80070762007c2e48037018e003c052805b01a200ea007c7250b9212fc2a7827500bd000600280030b92007c0848103014a00e400080c7246a1c940ad80108003007c2e3804d02ce06942bf858b0b22000404d40038006072400740038b9200dc00f8017016a000c052801981a2016a00bc4b508ba16642e48037003e002425e88a3114a392443a801708f619cc00c401b80260cb4017833d00a5006611585c9016e01e403a808d002606ec01783c7067a0cb402940178b9200dc00484bd114e21c445288df0836153c2cc801f039a02dc030807900ea10d40b7808d07ea11d400981bb005e0f1c1b0946923a2021a004c01f014a00fa001c009032d00060028085002600bc01b801f00020ddc33b88630006037407d8033270e00b2007c111027602fa005c0dd0125001627080710166005c00580690066003c3608691020e138401b801d000a2f3c9a8804301ee0e4a007c00f002e1a4400584e1000a00cc03b84d30032019c010925d01b6334c00d4021802e1a44005846b1c4e380c0548e831d02045c01a865705b6121a00dc15b002e1a440058057020e006c002401980160014270800f00ee005c348801d09a6056c2e3803300ae041c02580730032011c00dc11f0349006600b800b0d22122c00e85410a6a03a44fe8388801f13840028077002e1a44005810709161384002800f278202f407581cb13c2006401081a480330014270800b2782197c05d8033003a00c40158099004e0e6c35080aa801f005c0058033006200bc3488057003a00140078089010217942f6848d236216c400d804b023e006200dc017001600cc348848b09c200740188005098a03d404c8040801f005c0058033006200bc348801d09161384002800f15e2012c90487fb019e46c426280670a82278401e839b0762012430f840d01b6088403681b50eea006c03d8e408093005c0058033006200bc3488057020e122c035801d01ea013c020c0410441003e00b86910016015c04b801d09c2001405e811f01a6016406b400d801a003a00ec049000a134c005801c8093002c2d68031005e1d241c0837f009100ae015806300dd02ce27084d30009026e199822281330ccc44940278672009a044c333289d020e4ee802681030ccc97740559b82009a026d1dd004d00f68d0802680370f14013400b899a001427084d300ee005c005803d0d2207c42478bcf0036025c02b401b89a601dc2e3804d01a6159c02a873b003501c603b8004801f003c069403d89c200da00bc00502160014028803d058e20cc2708016800b0414002801f00d31a4401e404f86e20dfc0138025044a032a002c01f000a122c02888330211010e805906f040e453a010c04f02b6020200ec55f0e9236a200cc3710441002e00580910031006e08d83810e7a058200cc033001603c40778019057e00dc36b80988033002c077803701b20384078801b0dae0c3400c82d51b3634f41098cda803717d400c8de3030e33c200cc23f2741004601b801d022a197c4f082ef0735002e11b800b00e20064021801b0c3e06a407c80110e2e1c1c010835b266a0354321401b8032002c10a835b06a209bc1ac8071006e00cc044801f0036126c07e8a2d01060104094401b806608541979233004a137c059801b0da201a2044c4d3246601da021c0710032002c240847d038a041436b8037013600940c6835106b60d6439c8076804303fc01287170609006601080110032037c0388037046217942f681a9038a04140ec80e28043037c03880370042003402081d904624ea42f6803d0dae010c0194021811200f4038800b01be1b5c08e82310bca03d4a498025006e006c8c7818c802f008400780170202134a06fc00f0112005c038803701ca0714082805703b21b5c04b803301b616f403380df1c290406046807681cb005c04480e50352178c8c2808900e200dc01e80e38dae00cc06d804383fa0262005c0430202022401e800b006200bc36b803300ce038c0ae411d835213a411b410180860224072c01f0079022630e808880e32ff427089b1020201c4072803d0d1606a4006800f0082034c0e140e580e204044d884e10dae0474006800f0082034c0724071820226c427081210d9e1b5c0198067023a08dc4b78070823b4c04079407183ae00bc2e0800d001e0104021815d0c3e03e427a85ab02a600bc012852b023a495c3b9807082431384017803d0d16) (q (ReplayFast.packedGroup 4 0x143e9930103ee3f8404889b1000e023c258800d0226158440e802f065a031c0a08380801b000c000841b03c1001600081b91362001c0058039078e02ec0b484a50122043c00280c30b3e029c2a583f700c201940ea85050dfe02fa003c00501da000400789e11362001c25b845d0fa6000c0e381b9260204441e0810d1fc238fc3738091005e02d4006819707ee03cc43c80e7026d002e0a6800a801f072c000400b815e134c0004003830600dc4d887b7000202bc01c8003017e002c05a80b90dce0f1a005c005001600dc0578183018600044d88039096e11743db8197001e4c04087400f90f20fdc2a5835500fd002e01b80af0306000c05f87b701223f82001c1c70003000c00080850129000e005800306e201fa001c001000629d400f800f010a005401b80230146075c0e081f8801f0534000400b81060002001c7c70003021400183d3000202141cd800b0066004c017832f004a0bfc056400b810a000c24d4009867a02b2001c001010a0e6c001801f019a197c4f083b10d4201744778827019a197c1cd89e10d420ec405a8033054e0a7410b80508007000400180850735000e000818300060014045800f0cbe046432d89e1001600bc3a983090011002e04580128013007c05281088007022c02f808b0936000404582f513c2) (ReplayFast.packedGroup 1 0xa00042698381001e002c002839b002600bc00383b100020aac001837f07d2215c7248008800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30932 : (runProg 6 (evenMask 217) (s30932,get4 s30932 0) p30932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h82 h84 h87 h92 h96 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R Z7468 u82 82),(R u1 Z3 1)⟩,⟨(R Z988 u87 87),Z4742,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1769,(R (R Z5333 u84 84) u87 87),Z1769,Z1769⟩,⟨(R u49 Z2523 49),(R Z6724 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3686,Z7569,(R Z188 u84 84)⟩,⟨Z1155,Z4870,Z1155,Z1155⟩,⟨Z1980,Z5593,Z1980,Z1980⟩,⟨(R u120 Z2763 120),Z6870,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u16 Z373 16),(R Z3986 u84 84),Z7703,(R u16 Z373 16)⟩,⟨(R u92 Z1346 92),Z5050,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2175,(R Z6056 u70 70),Z2175,Z2175⟩,⟨(R Z2968 u60 60),(R Z6991 u70 70),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4186 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u32 Z1533 32),(R Z5139 u78 78),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u109 Z2319 109),Z6426,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3197,Z7237,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,Z7495,(R u65 Z29 65)⟩,⟨Z1067,(R Z4761 u78 78),Z1067,Z1067⟩,⟨(R u107 Z1819 107),(R Z5411 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,(R Z6781 u82 82),Z2575,Z2575⟩⟩,⟨⟨Z261,Z3756,Z7604,Z261⟩,⟨Z1201,Z4897,Z1201,Z1201⟩,⟨Z2032,Z5700,Z2032,Z2032⟩,⟨Z2807,(R Z6900 u70 70),Z2807,Z2807⟩⟩,⟨⟨Z455,Z4062,Z7777,Z455⟩,⟨(R u92 Z1395 92),(R (R Z5075 u78 78) u84 84),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2218 43),Z6138,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3011 43),(R Z7023 u70 70),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4402 u87 87),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u32 Z1573 32),(R Z5170 u78 78),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 Z2335 45),Z6484,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3236,(R Z7398 u82 82),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,Z7515,(R u65 Z65 65)⟩,⟨Z1102,(R Z4790 u84 84),Z1102,Z1102⟩,⟨Z1874,Z5459,Z1874,Z1874⟩,⟨(R Z2651 u56 56),Z6804,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z320,Z3800,Z7638,Z320⟩,⟨Z1278,Z4922,Z1278,Z1278⟩,⟨Z2062,Z5831,Z2062,Z2062⟩,⟨(R u120 Z2875 120),(R (R Z6944 u70 70) u82 82),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z501,Z4104,Z7810,Z501⟩,⟨Z1490,(R Z5095 u78 78),Z1490,Z1490⟩,⟨(R u107 Z2238 107),(R Z6306 u82 82),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7102,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4534,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1591,(R Z5203 u84 84),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6612,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3291 124),(R Z7418 u82 82),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7545,Z141⟩,⟨Z1123,(R Z4825 u87 87),Z1123,Z1123⟩,⟨(R u109 Z1924 109),(R Z5516 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),Z6834,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z356,Z3875,Z7668,Z356⟩,⟨Z1315,(R Z4968 u87 87),Z1315,Z1315⟩,⟨(R u120 Z2089 120),Z5996,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2891 120),(R Z6966 u70 70),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4154 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1515,(R Z5116 u78 78),Z1515,Z1515⟩,⟨(R u107 Z2275 107),Z6356,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3143 109),(R Z7193 u82 82),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z905,Z4674,Z905,Z905⟩,⟨(R u32 Z1634 32),Z5257,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u49 Z2505 49),Z6684,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R Z7442 u82 82),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R Z7475 u82 82),(R u1 Z16 1)⟩,⟨Z995,Z4746,Z995,Z995⟩,⟨Z1774,(R Z5347 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2527 49),(R Z6730 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3696,Z7574,(R Z192 u84 84)⟩,⟨Z1159,Z4876,Z1159,Z1159⟩,⟨(R Z1991 u70 70),Z5627,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2772 120),Z6874,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z398,Z4029,Z7711,Z398⟩,⟨Z1371,(R Z5060 u78 78),Z1371,Z1371⟩,⟨Z2197,(R Z6072 u70 70),Z2197,Z2197⟩,⟨(R u124 Z2976 124),(R Z7004 u70 70),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4236,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1538,(R Z5143 u78 78),Z1538,Z1538⟩,⟨(R u109 Z2323 109),Z6438,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3202,Z7247,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,Z7501,(R u65 Z34 65)⟩,⟨(R Z1089 u87 87),(R Z4767 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1837,(R Z5423 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z6788 u82 82),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z268,Z3761,Z7613,Z268⟩,⟨Z1207,(R (R Z4907 u78 78) u87 87),Z1207,Z1207⟩,⟨Z2044,Z5745,Z2044,Z2044⟩,⟨(R u120 Z2816 120),(R Z6908 u70 70),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z472,Z4070,Z7782,Z472⟩,⟨(R u92 Z1442 92),(R (R Z5080 u78 78) u84 84),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2225 43),(R Z6174 u82 82),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7029 u70 70),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4444,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 Z1577 32),(R Z5176 u78 78),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u45 Z2339 45),Z6504,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3246,(R Z7404 u82 82),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,Z7521,(R u1 Z91 1)⟩,⟨Z1106,(R Z4797 u84 84),Z1106,Z1106⟩,⟨Z1878,Z5480,Z1878,Z1878⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6810,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z331,Z3817,Z7652,Z331⟩,⟨Z1287,Z4930,Z1287,Z1287⟩,⟨(R Z2075 u56 56),Z5855,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 Z2879 120),(R Z6950 u70 70),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4124 u78 78),Z7829,(R Z508 u78 78)⟩,⟨Z1496,(R Z5101 u78 78),Z1496,Z1496⟩,⟨(R u43 Z2243 43),(R Z6320 u82 82),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7137,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4592,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1614,Z5220,Z1614,Z1614⟩,⟨Z2435,Z6624,Z2435,Z2435⟩,⟨(R u124 Z3296 124),(R Z7425 u82 82),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z161,Z3639,Z7552,Z161⟩,⟨(R (R Z1142 u70 70) u82 82),Z4831,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z1939,(R Z5537 u87 87),Z1939,Z1939⟩,⟨(R u113 Z2719 113),Z6850,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z3881,Z7674,Z360⟩,⟨Z1325,Z4986,Z1325,Z1325⟩,⟨Z2093,Z6008,Z2093,Z2093⟩,⟨(R u113 Z2924 113),(R Z6971 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4161 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1519,(R Z5121 u78 78),Z1519,Z1519⟩,⟨(R u45 Z2299 45),Z6382,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),(R Z7201 u82 82),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z936,Z4704,Z936,Z936⟩,⟨(R u32 (R Z1647 u28 28) 32),Z5287,(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨(R u113 Z2509 113),Z6700,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3372,(R Z7455 u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R Z7482 u82 82),(R u65 Z21 65)⟩,⟨Z1002,(R (R Z4752 u78 78) u84 84),Z1002,Z1002⟩,⟨Z1779,(R Z5382 u84 84),Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z6742,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3712,Z7583,(R u1 Z200 1)⟩,⟨Z1163,Z4882,Z1163,Z1163⟩,⟨(R Z1995 u70 70),Z5646,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2776 120),Z6879,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4044,Z7724,(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1385 u28 28),(R Z5065 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2201,(R Z6084 u70 70),Z2201,Z2201⟩,⟨(R u124 Z2985 124),(R Z7008 u70 70),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z665 u78 78),Z4318,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1554,(R Z5158 u78 78),Z1554,Z1554⟩,⟨(R u109 Z2327 109),Z6448,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3208,Z7263,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,Z7506,(R u1 Z39 1)⟩,⟨(R Z1094 u87 87),Z4771,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1856,(R Z5429 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6794,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z272,Z3765,Z7625,Z272⟩,⟨(R u32 Z1215 32),(R Z4912 u78 78),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2049,Z5794,Z2049,Z2049⟩,⟨(R Z2839 u87 87),(R (R Z6934 u70 70) u82 82),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z480,Z4080,Z7787,Z480⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R Z5086 u78 78) u84 84),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u107 Z2229 107),Z6198,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R Z7036 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4484,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u32 Z1581 32),(R Z5182 u78 78),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u109 Z2360 109),Z6532,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3261,(R Z7408 u82 82),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7534,(R u65 Z117 65)⟩,⟨Z1110,Z4805,Z1110,Z1110⟩,⟨Z1884,Z5489,Z1884,Z1884⟩,⟨(R u120 Z2666 120),Z6820,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z347 u87 87),Z3825,Z7656,(R Z347 u87 87)⟩,⟨Z1302,(R Z4952 u87 87),Z1302,Z1302⟩,⟨(R u120 Z2081 120),Z5903,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2883 120),(R Z6957 u70 70),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4134 u78 78) u87 87),Z7839,(R u43 Z522 43)⟩,⟨Z1503,(R (R Z5106 u78 78) u87 87),Z1503,Z1503⟩,⟨(R u43 Z2249 43),(R Z6330 u82 82),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3105,Z7141,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4624,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1621 u96 96),(R Z5230 u87 87),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R Z2483 u80 80),Z6634,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u120 Z3304 120),(R Z7429 u82 82),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z166,Z3654,Z7558,Z166⟩,⟨(R (R Z1146 u70 70) u82 82),Z4837,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1956,(R Z5559 u87 87),Z1956,Z1956⟩,⟨Z2731,Z6854,Z2731,Z2731⟩⟩,⟨⟨Z365,Z3885,Z7680,Z365⟩,⟨(R Z1330 u28 28),Z5006,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2102,Z6026,Z2102,Z2102⟩,⟨Z2942,(R Z6977 u70 70),Z2942,Z2942⟩⟩,⟨⟨(R Z589 u28 28),(R Z4166 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u32 Z1523 32),(R Z5127 u78 78),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u45 Z2310 45),Z6400,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3171,Z7214,Z3171,Z3171⟩⟩,⟨⟨Z958,Z4730,Z958,Z958⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5314 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),Z6712,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3380,(R Z7459 u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,Z7489,(R u65 Z25 65)⟩,⟨Z1044,(R Z4756 u78 78),Z1044,Z1044⟩,⟨Z1784,(R Z5392 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z6760,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,Z7599,(R u65 Z233 65)⟩,⟨Z1168,Z4889,Z1168,Z1168⟩,⟨Z2020,Z5680,Z2020,Z2020⟩,⟨Z2787,(R Z6889 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),(R Z4051 u78 78),Z7771,(R u1 Z414 1)⟩,⟨(R u92 Z1390 92),(R Z5071 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2205,(R Z6100 u70 70),Z2205,Z2205⟩,⟨Z2989,(R Z7019 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z685 16),Z4364,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5164 u78 78),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2331 45),Z6464,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3220,Z7271,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,Z7510,(R u1 Z43 1)⟩,⟨Z1098,Z4782,Z1098,Z1098⟩,⟨Z1866,Z5441,Z1866,Z1866⟩,⟨Z2626,Z6800,Z2626,Z2626⟩⟩,⟨⟨Z309,Z3793,Z7634,Z309⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z4916 u78 78),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z2054,Z5816,Z2054,Z2054⟩,⟨(R u120 Z2870 120),(R (R Z6940 u70 70) u82 82),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z489,Z4096,Z7793,Z489⟩,⟨Z1471,(R Z5090 u78 78),Z1471,Z1471⟩,⟨(R u107 Z2234 107),(R Z6298 u82 82),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3079 124),Z7083,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4496,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1585,(R Z5193 u84 84),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6586,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3267,(R Z7414 u82 82),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,Z7538,(R u65 Z127 65)⟩,⟨Z1114,(R Z4814 u87 87),Z1114,Z1114⟩,⟨Z1888,Z5498,Z1888,Z1888⟩,⟨(R u49 Z2688 49),Z6826,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3861,Z7662,(R Z352 u87 87)⟩,⟨Z1307,Z4961,Z1307,Z1307⟩,⟨(R u120 Z2085 120),Z5978,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2887 120),(R Z6962 u70 70),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4142 u78 78),Z7846,(R u107 Z542 107)⟩,⟨Z1509,(R (R Z5110 u78 78) u87 87),Z1509,Z1509⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6338 u82 82),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3134 109),Z7157,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4652,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1627 32),Z5245,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u49 Z2490 49),Z6658,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3322,(R Z7433 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z178,Z3680,Z7563,Z178⟩,⟨Z1151,Z4848,Z1151,Z1151⟩,⟨Z1965,(R Z5579 u87 87),Z1965,Z1965⟩,⟨(R Z2756 u56 56),Z6860,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z369,(R Z3978 u78 78),Z7687,Z369⟩,⟨(R u92 Z1337 92),Z5031,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6048 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2956,(R Z6983 u70 70),Z2956,Z2956⟩⟩,⟨⟨(R u92 Z607 92),(R Z4171 u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1529,(R Z5132 u78 78),Z1529,Z1529⟩,⟨(R u109 Z2314 109),Z6414,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3181,Z7230,Z3181,Z3181⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4735 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1754,(R Z5325 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z6719 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3415,(R Z7463 u82 82),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7470 u82 82),(R u1 Z4 1)⟩,⟨Z990,Z4743,Z990,Z990⟩,⟨Z1770,(R (R Z5335 u84 84) u87 87),Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R Z6725 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3688,Z7570,Z189⟩,⟨Z1156,Z4871,Z1156,Z1156⟩,⟨Z1981,Z5603,Z1981,Z1981⟩,⟨(R u120 Z2764 120),Z6871,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z385,Z4004,Z7704,Z385⟩,⟨(R u92 Z1349 92),(R (R Z5057 u78 78) u84 84),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2176,(R Z6066 u70 70),Z2176,Z2176⟩,⟨Z2971,(R Z7001 u70 70),Z2971,Z2971⟩⟩,⟨⟨(R u45 Z634 45),(R Z4188 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u32 Z1534 32),(R Z5140 u78 78),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 Z2320 109),Z6430,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3199,Z7239,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,Z7496,(R u65 Z30 65)⟩,⟨Z1076,(R Z4762 u78 78),Z1076,Z1076⟩,⟨(R u107 Z1827 107),(R Z5417 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R Z6784 u82 82),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z262,Z3758,Z7607,Z262⟩,⟨Z1202,(R Z4904 u78 78),Z1202,Z1202⟩,⟨Z2035,Z5701,Z2035,Z2035⟩,⟨(R Z2809 u56 56),(R (R Z6902 u70 70) u82 82),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z459,Z4064,Z7778,Z459⟩,⟨Z1403,(R (R Z5076 u78 78) u84 84),Z1403,Z1403⟩,⟨(R u43 Z2222 43),Z6140,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3016 43),(R Z7026 u70 70),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z750,(R Z4404 u87 87),Z750,Z750⟩,⟨(R u32 Z1574 32),(R Z5171 u78 78),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u45 Z2336 45),Z6488,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3237,(R Z7399 u82 82),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z7516,(R u65 Z70 65)⟩,⟨Z1103,(R Z4791 u84 84),Z1103,Z1103⟩,⟨Z1875,Z5462,Z1875,Z1875⟩,⟨(R Z2652 u60 60),Z6805,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z323,Z3810,Z7640,Z323⟩,⟨Z1279,Z4924,Z1279,Z1279⟩,⟨Z2064,Z5837,Z2064,Z2064⟩,⟨(R u120 Z2876 120),(R (R Z6945 u70 70) u82 82),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z505,Z4116,Z7811,Z505⟩,⟨Z1493,(R Z5096 u78 78),Z1493,Z1493⟩,⟨(R u107 Z2239 107),(R Z6314 u82 82),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3092 124),Z7109,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u16 Z792 16),Z4536,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1592,(R Z5207 u84 84),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6616,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u120 Z3292 120),(R Z7419 u82 82),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z158,Z3632,Z7547,Z158⟩,⟨Z1125,Z4826,Z1125,Z1125⟩,⟨(R u109 Z1925 109),(R Z5521 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),Z6838,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z3876,Z7671,Z357⟩,⟨Z1316,(R Z4974 u87 87),Z1316,Z1316⟩,⟨Z2090,Z6000,Z2090,Z2090⟩,⟨(R u120 Z2892 120),(R Z6967 u70 70),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4156 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1516,(R Z5118 u78 78),Z1516,Z1516⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6366,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3145 109),(R Z7194 u82 82),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z906,Z4675,Z906,Z906⟩,⟨(R u32 (R u16 Z1635 16) 32),Z5263,(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u113 Z2506 113),Z6686,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,(R Z7443 u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z7478 u82 82),(R u1 Z18 1)⟩,⟨Z996,Z4749,Z996,Z996⟩,⟨Z1775,(R Z5358 u84 84),Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z6734,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3707,Z7576,(R Z193 u84 84)⟩,⟨Z1160,Z4877,Z1160,Z1160⟩,⟨(R Z1992 u70 70),Z5633,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u120 Z2773 120),Z6875,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4030,Z7713,(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1381 u28 28),(R Z5061 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2198,(R Z6074 u70 70),Z2198,Z2198⟩,⟨Z2978,(R Z7005 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4258 u84 84) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1544,(R Z5146 u78 78),Z1544,Z1544⟩,⟨(R u109 Z2324 109),Z6440,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3205,Z7258,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z35,Z3543,Z7503,Z35⟩,⟨(R Z1090 u87 87),(R Z4768 u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1849,(R Z5424 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z6789 u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z269,Z3762,Z7618,Z269⟩,⟨(R u32 Z1209 32),(R Z4908 u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2046,Z5746,Z2046,Z2046⟩,⟨(R u120 Z2818 120),(R Z6916 u70 70),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z474,Z4074,Z7783,Z474⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5081 u78 78) u84 84),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u107 Z2226 107),(R Z6176 u82 82),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7030 u70 70),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z775 u80 80),Z4450,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1578 32),(R Z5177 u78 78),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2356 109),Z6514,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3252,(R Z7405 u82 82),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,Z7531,(R u1 Z100 1)⟩,⟨Z1107,(R Z4798 u84 84),Z1107,Z1107⟩,⟨Z1879,Z5482,Z1879,Z1879⟩,⟨(R u120 Z2660 120),Z6812,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z333,Z3818,Z7653,Z333⟩,⟨Z1293,Z4932,Z1293,Z1293⟩,⟨Z2076,Z5856,Z2076,Z2076⟩,⟨(R u120 Z2880 120),(R Z6954 u70 70),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z509,(R (R Z4126 u78 78) u84 84),Z7834,Z509⟩,⟨Z1497,(R (R Z5102 u78 78) u87 87),Z1497,Z1497⟩,⟨(R u43 Z2244 43),(R Z6322 u82 82),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7138,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4596,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1617,(R Z5222 u87 87),Z1617,Z1617⟩,⟨(R u16 Z2455 16),Z6626,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u120 Z3298 120),(R Z7426 u82 82),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨Z162,Z3641,Z7553,Z162⟩,⟨(R Z1143 u82 82),Z4832,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1943,(R Z5541 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6851,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3882,Z7676,(R u16 Z361 16)⟩,⟨Z1326,Z4991,Z1326,Z1326⟩,⟨(R u120 Z2094 120),Z6010,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u113 Z2928 113),(R Z6973 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z559,(R Z4162 u78 78),Z559,Z559⟩,⟨(R u32 Z1520 32),(R Z5122 u78 78),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u45 Z2300 45),Z6384,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3153,Z7203,Z3153,Z3153⟩⟩,⟨⟨Z941,Z4706,Z941,Z941⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5298,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z6706,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3373,(R Z7456 u82 82),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7483 u82 82),(R u65 Z22 65)⟩,⟨Z1005,(R Z4753 u78 78),Z1005,Z1005⟩,⟨Z1780,(R Z5383 u84 84),Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z6745,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3713,Z7587,(R u1 Z201 1)⟩,⟨Z1164,Z4883,Z1164,Z1164⟩,⟨Z2006,Z5658,Z2006,Z2006⟩,⟨Z2779,Z6880,Z2779,Z2779⟩⟩,⟨⟨(R Z404 u80 80),Z4048,Z7725,(R Z404 u80 80)⟩,⟨(R u92 Z1387 92),(R Z5066 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2202,(R Z6086 u70 70),Z2202,Z2202⟩,⟨(R u124 Z2986 124),(R Z7012 u70 70),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z676,Z4350,Z676,Z676⟩,⟨Z1563,(R Z5159 u78 78),Z1563,Z1563⟩,⟨(R u109 Z2328 109),Z6452,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,Z7264,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,Z7507,(R u1 Z40 1)⟩,⟨Z1095,Z4772,Z1095,Z1095⟩,⟨Z1858,(R Z5430 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6795,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z273,Z3767,Z7626,Z273⟩,⟨(R u32 Z1218 32),(R Z4913 u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2050,Z5795,Z2050,Z2050⟩,⟨(R u120 Z2867 120),(R (R Z6935 u70 70) u82 82),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z484,Z4086,Z7788,Z484⟩,⟨Z1466,(R (R Z5087 u78 78) u84 84),Z1466,Z1466⟩,⟨(R u107 Z2230 107),Z6204,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),(R Z7073 u82 82),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z781 16),Z4488,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u32 Z1582 32),(R Z5185 u78 78),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u109 Z2361 109),Z6572,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3262,(R Z7410 u82 82),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3601,Z7535,(R u65 Z118 65)⟩,⟨Z1111,Z4808,Z1111,Z1111⟩,⟨Z1885,Z5492,Z1885,Z1885⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6821,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z349 u87 87),Z3830,Z7657,(R Z349 u87 87)⟩,⟨Z1304,Z4954,Z1304,Z1304⟩,⟨Z2082,(R Z5954 u70 70),Z2082,Z2082⟩,⟨(R u120 Z2884 120),(R Z6958 u70 70),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4136 u78 78) u87 87),Z7841,(R u43 Z528 43)⟩,⟨Z1504,(R (R Z5107 u78 78) u87 87),Z1504,Z1504⟩,⟨(R u43 Z2251 43),(R Z6332 u82 82),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3108 45),Z7142,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4632,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5234 u87 87),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R Z2484 u80 80),Z6638,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7430 u82 82),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨Z167,Z3671,Z7559,Z167⟩,⟨(R (R Z1147 u70 70) u82 82),Z4838,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1959,(R Z5561 u87 87),Z1959,Z1959⟩,⟨Z2734,Z6855,Z2734,Z2734⟩⟩,⟨⟨Z366,Z3886,Z7681,Z366⟩,⟨(R Z1333 u28 28),Z5007,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6028,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,(R Z6978 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u92 Z594 92),(R Z4168 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1525,(R Z5129 u78 78),Z1525,Z1525⟩,⟨(R u45 Z2311 45),Z6402,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3173,Z7218,Z3173,Z3173⟩⟩,⟨⟨Z959,Z4732,Z959,Z959⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5315 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6713 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3384,(R Z7460 u82 82),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,Z7490,(R u65 Z26 65)⟩,⟨Z1063,(R Z4757 u78 78),Z1063,Z1063⟩,⟨(R u43 Z1789 43),(R Z5398 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z6763,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,Z7600,(R u65 Z237 65)⟩,⟨Z1169,Z4892,Z1169,Z1169⟩,⟨Z2021,Z5682,Z2021,Z2021⟩,⟨Z2801,(R Z6890 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z440 65),(R Z4052 u78 78),Z7772,(R u65 Z440 65)⟩,⟨(R u92 Z1391 92),(R Z5072 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2212 43),Z6118,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2990,(R Z7020 u70 70),Z2990,Z2990⟩⟩,⟨⟨Z688,(R Z4376 u87 87),Z688,Z688⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5165 u78 78),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u45 Z2332 45),Z6474,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3232,Z7277,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,Z7511,(R u1 Z44 1)⟩,⟨Z1099,Z4783,Z1099,Z1099⟩,⟨Z1867,Z5442,Z1867,Z1867⟩,⟨Z2628,Z6801,Z2628,Z2628⟩⟩,⟨⟨Z310,Z3794,Z7635,Z310⟩,⟨Z1254,(R Z4919 u78 78),Z1254,Z1254⟩,⟨Z2056,Z5818,Z2056,Z2056⟩,⟨(R u120 Z2872 120),(R (R Z6941 u70 70) u82 82),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z495,Z4100,Z7795,Z495⟩,⟨Z1487,(R Z5091 u78 78),Z1487,Z1487⟩,⟨(R u107 Z2235 107),(R Z6300 u82 82),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7086,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4508,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1587,(R (R Z5194 u84 84) u87 87),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6588,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u32 Z3268 32),(R Z7415 u82 82),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z7539,(R u65 Z128 65)⟩,⟨Z1115,(R Z4820 u87 87),Z1115,Z1115⟩,⟨Z1889,Z5501,Z1889,Z1889⟩,⟨(R u49 Z2693 49),Z6827,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z353,Z3866,Z7663,Z353⟩,⟨Z1312,Z4964,Z1312,Z1312⟩,⟨Z2086,Z5982,Z2086,Z2086⟩,⟨(R u120 Z2888 120),(R Z6963 u70 70),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4144 u78 78),Z7847,(R u107 Z545 107)⟩,⟨Z1510,(R (R Z5113 u78 78) u87 87),Z1510,Z1510⟩,⟨(R u107 Z2272 107),(R Z6346 u82 82),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3137 109),Z7164,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z894,Z4656,Z894,Z894⟩,⟨(R u32 (R u16 Z1628 16) 32),Z5247,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u49 Z2491 49),Z6670,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3325,(R Z7435 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z180,Z3682,Z7564,Z180⟩,⟨Z1152,Z4853,Z1152,Z1152⟩,⟨Z1967,(R Z5580 u87 87),Z1967,Z1967⟩,⟨(R Z2757 u56 56),Z6863,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z370 16),(R Z3979 u78 78),Z7697,(R u16 Z370 16)⟩,⟨Z1340,Z5037,Z1340,Z1340⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6050 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2963,(R Z6984 u70 70),Z2963,Z2963⟩⟩,⟨⟨(R u92 Z611 92),(R Z4172 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u32 Z1530 32),(R Z5133 u78 78),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u109 Z2315 109),Z6418,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3182,Z7231,Z3182,Z3182⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4737 u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1755,(R Z5326 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z6720 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3417,(R Z7464 u82 82),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R Z7472 u82 82),(R u1 Z8 1)⟩,⟨Z992,Z4744,Z992,Z992⟩,⟨Z1771,(R (R Z5338 u84 84) u87 87),Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R Z6727 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3690,Z7572,(R Z190 u84 84)⟩,⟨Z1157,Z4874,Z1157,Z1157⟩,⟨Z1986,Z5606,Z1986,Z1986⟩,⟨Z2770,Z6872,Z2770,Z2770⟩⟩,⟨⟨Z386,Z4008,Z7707,Z386⟩,⟨(R Z1358 u82 82),(R Z5058 u78 78),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2177,(R Z6068 u70 70),Z2177,Z2177⟩,⟨(R u124 Z2973 124),(R Z7002 u70 70),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u45 Z637 45),Z4228,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u32 Z1535 32),(R Z5141 u78 78),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 Z2321 109),Z6434,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3200,Z7240,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,Z7499,(R u65 Z31 65)⟩,⟨Z1077,(R Z4763 u78 78),Z1077,Z1077⟩,⟨(R u107 Z1828 107),(R Z5418 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),(R Z6785 u82 82),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3759,Z7608,Z263⟩,⟨(R u32 Z1203 32),(R (R Z4905 u78 78) u84 84),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2041,Z5723,Z2041,Z2041⟩,⟨(R Z2810 u56 56),(R Z6903 u70 70),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z463,(R Z4066 u87 87),Z7779,Z463⟩,⟨Z1404,(R (R Z5077 u78 78) u84 84),Z1404,Z1404⟩,⟨(R u43 Z2223 43),Z6160,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3018 43),(R Z7027 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4414 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u32 Z1575 32),(R Z5172 u78 78),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u45 Z2337 45),Z6492,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3239,(R Z7402 u82 82),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3574,Z7517,(R (R Z87 u70 70) u82 82)⟩,⟨Z1104,(R Z4792 u84 84),Z1104,Z1104⟩,⟨Z1876,Z5473,Z1876,Z1876⟩,⟨(R (R Z2653 u56 56) u60 60),Z6806,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z328,Z3813,Z7641,Z328⟩,⟨Z1281,Z4928,Z1281,Z1281⟩,⟨Z2067,Z5838,Z2067,Z2067⟩,⟨(R u120 Z2877 120),(R Z6947 u70 70),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4120,Z7822,(R Z506 u78 78)⟩,⟨Z1494,(R Z5097 u78 78),Z1494,Z1494⟩,⟨(R u107 Z2240 107),(R Z6316 u82 82),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7117,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4546,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨Z1610,Z5211,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6618,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3293,(R Z7422 u82 82),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z159,Z3633,Z7550,Z159⟩,⟨Z1130,Z4829,Z1130,Z1130⟩,⟨(R u109 Z1930 109),(R Z5527 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),Z6848,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3878,Z7672,(R u16 Z358 16)⟩,⟨Z1317,(R Z4977 u87 87),Z1317,Z1317⟩,⟨(R u120 Z2091 120),Z6002,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2893,(R Z6969 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z556 107),(R Z4158 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1517,(R Z5119 u78 78),Z1517,Z1517⟩,⟨(R u107 Z2277 107),Z6368,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3147 109),(R Z7195 u82 82),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z907,Z4676,Z907,Z907⟩,⟨(R u32 (R u16 Z1641 16) 32),Z5267,(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2507 113),Z6688,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3357,(R Z7453 u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R Z7479 u82 82),(R u65 Z19 65)⟩,⟨Z999,Z4750,Z999,Z999⟩,⟨Z1776,(R Z5362 u84 84),Z1776,Z1776⟩,⟨(R u49 Z2529 49),Z6736,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3708,Z7577,Z194⟩,⟨Z1161,Z4878,Z1161,Z1161⟩,⟨(R Z1993 u70 70),Z5638,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2774 120),Z6876,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4031,Z7718,(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1382 u28 28),(R Z5062 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2199,(R Z6078 u70 70),Z2199,Z2199⟩,⟨(R u124 Z2983 124),(R Z7006 u70 70),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4294 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1550,(R Z5147 u78 78),Z1550,Z1550⟩,⟨(R u109 Z2325 109),Z6442,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,Z7260,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,Z7504,(R u1 Z36 1)⟩,⟨(R Z1091 u87 87),Z4769,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1850,(R Z5425 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z6790 u82 82),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,Z3763,Z7622,Z270⟩,⟨(R u32 Z1212 32),(R Z4909 u78 78),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2047,Z5790,Z2047,Z2047⟩,⟨(R u120 Z2819 120),(R (R Z6932 u70 70) u82 82),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z475,Z4076,Z7784,Z475⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5082 u78 78) u84 84),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u107 Z2227 107),Z6182,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7031 u70 70),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z776,Z4451,Z776,Z776⟩,⟨(R u32 Z1579 32),(R Z5178 u78 78),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2357 109),Z6516,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3258,(R Z7406 u82 82),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z7532,(R u65 Z115 65)⟩,⟨Z1108,(R Z4799 u87 87),Z1108,Z1108⟩,⟨Z1880,Z5483,Z1880,Z1880⟩,⟨(R u124 Z2662 124),Z6815,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z335,Z3820,Z7654,Z335⟩,⟨Z1299,(R Z4937 u84 84),Z1299,Z1299⟩,⟨(R u120 Z2078 120),Z5862,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2881 120),(R Z6955 u70 70),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4130 u78 78),Z7835,(R Z510 u78 78)⟩,⟨Z1498,(R (R Z5103 u78 78) u87 87),Z1498,Z1498⟩,⟨(R u43 Z2246 43),(R Z6326 u82 82),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7139,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4600,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5223 u87 87),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨Z2456,Z6628,Z2456,Z2456⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7427 u82 82),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩,⟨⟨⟨Z163,Z3652,Z7555,Z163⟩,⟨(R (R Z1144 u70 70) u82 82),Z4833,(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z1953,(R Z5552 u87 87),Z1953,Z1953⟩,⟨(R u113 Z2725 113),Z6852,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z363,Z3883,Z7678,Z363⟩,⟨Z1327,Z4997,Z1327,Z1327⟩,⟨(R u120 Z2095 120),Z6012,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u113 Z2934 113),(R Z6974 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z565,(R Z4163 u78 78),Z565,Z565⟩,⟨(R u32 Z1521 32),(R Z5125 u78 78),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u45 Z2307 45),Z6388,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3158,Z7206,Z3158,Z3158⟩⟩,⟨⟨Z945,Z4707,Z945,Z945⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5305,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2511 113),Z6708,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3375,(R Z7457 u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7485 u82 82),(R u65 Z23 65)⟩,⟨Z1008,(R (R Z4754 u78 78) u87 87),Z1008,Z1008⟩,⟨Z1781,(R Z5385 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z6747,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3715,Z7597,(R u1 Z206 1)⟩,⟨Z1166,Z4887,Z1166,Z1166⟩,⟨Z2017,Z5662,Z2017,Z2017⟩,⟨Z2780,Z6883,Z2780,Z2780⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4049 u78 78),Z7726,(R (R Z405 u70 70) u80 80)⟩,⟨(R u92 Z1388 92),(R Z5067 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2203,(R Z6088 u70 70),Z2203,Z2203⟩,⟨(R u124 Z2987 124),(R Z7015 u70 70),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4352,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5160 u78 78),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨Z2329,Z6458,Z2329,Z2329⟩,⟨Z3210,Z7267,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3557,Z7508,(R u1 Z41 1)⟩,⟨Z1096,Z4778,Z1096,Z1096⟩,⟨Z1859,Z5432,Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z6797,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3773,Z7629,Z300⟩,⟨(R Z1224 u56 56),(R Z4914 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2051,Z5809,Z2051,Z2051⟩,⟨(R u120 Z2868 120),(R (R Z6937 u70 70) u82 82),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z485,Z4092,Z7790,Z485⟩,⟨Z1467,(R (R Z5088 u78 78) u87 87),Z1467,Z1467⟩,⟨(R u107 Z2232 107),Z6232,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),(R Z7078 u82 82),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4494,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1583,(R Z5186 u78 78),Z1583,Z1583⟩,⟨(R u109 Z2363 109),Z6582,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,(R Z7411 u82 82),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,Z7536,(R u65 Z125 65)⟩,⟨Z1112,Z4811,Z1112,Z1112⟩,⟨Z1886,Z5493,Z1886,Z1886⟩,⟨Z2681,Z6823,Z2681,Z2681⟩⟩,⟨⟨(R Z350 u87 87),Z3847,Z7658,(R Z350 u87 87)⟩,⟨Z1305,Z4955,Z1305,Z1305⟩,⟨(R u120 Z2083 120),(R Z5970 u82 82),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2885 120),(R Z6959 u70 70),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4138 u78 78),Z7842,(R u43 Z531 43)⟩,⟨Z1506,(R (R Z5108 u78 78) u87 87),Z1506,Z1506⟩,⟨(R u107 Z2269 107),(R Z6334 u82 82),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3115 45),Z7144,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4644,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1623 u87 87) u96 96),Z5236,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R Z2485 u80 80),Z6650,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3318,(R Z7431 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z172,Z3672,Z7560,Z172⟩,⟨Z1149,Z4843,Z1149,Z1149⟩,⟨Z1962,(R Z5567 u87 87),Z1962,Z1962⟩,⟨Z2743,Z6857,Z2743,Z2743⟩⟩,⟨⟨(R u16 Z367 16),Z3974,Z7684,(R u16 Z367 16)⟩,⟨(R u92 Z1334 92),Z5010,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6042 u70 70) u82 82),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2952,(R Z6980 u70 70),Z2952,Z2952⟩⟩,⟨⟨(R u92 Z599 92),(R Z4169 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1526,(R Z5130 u78 78),Z1526,Z1526⟩,⟨(R u45 Z2312 45),Z6404,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3176,Z7227,Z3176,Z3176⟩⟩,⟨⟨Z960,(R Z4733 u78 78),Z960,Z960⟩,⟨Z1731,(R Z5321 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R (R Z6716 u70 70) u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,(R Z7461 u82 82),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,Z7492,(R u65 Z27 65)⟩,⟨Z1064,(R Z4759 u78 78),Z1064,Z1064⟩,⟨(R u107 Z1815 107),(R Z5403 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R Z6779 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,Z7601,(R u65 Z239 65)⟩,⟨Z1172,Z4893,Z1172,Z1172⟩,⟨Z2022,Z5688,Z2022,Z2022⟩,⟨Z2802,(R Z6892 u70 70),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z446 65),Z4054,Z7775,(R u65 Z446 65)⟩,⟨(R u92 Z1392 92),(R (R Z5073 u78 78) u84 84),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2213 43),Z6120,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2997,(R Z7021 u70 70),Z2997,Z2997⟩⟩,⟨⟨Z696,(R Z4388 u87 87),Z696,Z696⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5166 u78 78),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2333 45),Z6476,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3234,Z7286,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,Z7513,(R u1 Z45 1)⟩,⟨Z1100,(R Z4784 u84 84),Z1100,Z1100⟩,⟨Z1869,Z5449,Z1869,Z1869⟩,⟨(R (R Z2649 u56 56) u60 60),Z6802,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z316,Z3795,Z7636,Z316⟩,⟨Z1255,(R Z4920 u78 78),Z1255,Z1255⟩,⟨Z2058,Z5823,Z2058,Z2058⟩,⟨(R u120 Z2873 120),(R (R Z6942 u70 70) u82 82),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z499,Z4102,Z7796,Z499⟩,⟨Z1488,(R Z5093 u78 78),Z1488,Z1488⟩,⟨(R u107 Z2236 107),(R Z6302 u82 82),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7091,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4512,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1589,(R Z5196 u84 84),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6598,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u32 Z3274 32),(R Z7416 u82 82),(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7541,(R u65 Z130 65)⟩,⟨Z1116,(R Z4821 u87 87),Z1116,Z1116⟩,⟨(R u45 Z1892 45),Z5502,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),Z6828,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z354,Z3868,Z7665,Z354⟩,⟨Z1313,Z4965,Z1313,Z1313⟩,⟨(R u120 Z2087 120),Z5984,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2889 120),(R Z6964 u70 70),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4146 u78 78),Z7848,(R u107 Z547 107)⟩,⟨Z1513,(R (R Z5114 u78 78) u87 87),Z1513,Z1513⟩,⟨(R u107 Z2273 107),(R Z6348 u82 82),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3139 109),(R Z7190 u82 82),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z897,Z4668,Z897,Z897⟩,⟨(R u32 Z1629 32),Z5250,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2495 49),Z6676,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3326,(R Z7436 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z182,Z3683,Z7566,Z182⟩,⟨Z1153,Z4854,Z1153,Z1153⟩,⟨Z1970,(R Z5586 u87 87),Z1970,Z1970⟩,⟨Z2759,Z6865,Z2759,Z2759⟩⟩,⟨⟨(R u16 Z371 16),(R Z3980 u78 78),Z7699,(R u16 Z371 16)⟩,⟨Z1343,Z5042,Z1343,Z1343⟩,⟨Z2155,(R Z6052 u70 70),Z2155,Z2155⟩,⟨Z2965,(R Z6987 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R Z613 u80 80),(R Z4182 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 Z1531 32),(R Z5136 u78 78),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u109 Z2316 109),Z6420,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3184,Z7234,Z3184,Z3184⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4739,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1756,(R (R Z5327 u84 84) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R Z6722 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3418,(R Z7466 u82 82),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R Z7474 u82 82),(R u1 Z12 1)⟩,⟨Z993,Z4745,Z993,Z993⟩,⟨Z1772,(R (R Z5339 u84 84) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R Z6729 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3694,Z7573,(R Z191 u84 84)⟩,⟨Z1158,Z4875,Z1158,Z1158⟩,⟨Z1990,Z5626,Z1990,Z1990⟩,⟨(R u120 Z2771 120),Z6873,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z389,Z4020,Z7710,Z389⟩,⟨Z1360,(R (R Z5059 u78 78) u87 87),Z1360,Z1360⟩,⟨Z2178,(R Z6070 u70 70),Z2178,Z2178⟩,⟨(R u124 Z2975 124),(R Z7003 u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4234,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1536,(R Z5142 u78 78),Z1536,Z1536⟩,⟨(R u109 Z2322 109),Z6436,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3201,Z7246,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,Z7500,(R u65 Z32 65)⟩,⟨Z1088,(R Z4766 u78 78),Z1088,Z1088⟩,⟨Z1833,(R Z5422 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z6787 u82 82),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z3760,Z7611,Z267⟩,⟨(R u32 Z1206 32),(R Z4906 u78 78),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2043,Z5738,Z2043,Z2043⟩,⟨(R u120 Z2815 120),(R Z6905 u70 70),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z466,(R Z4068 u87 87),Z7781,Z466⟩,⟨Z1412,(R (R Z5079 u78 78) u84 84),Z1412,Z1412⟩,⟨(R u43 Z2224 43),Z6168,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7028 u70 70),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4416 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 Z1576 32),(R Z5173 u78 78),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u45 Z2338 45),Z6498,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3241,(R Z7403 u82 82),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,Z7519,(R u1 Z89 1)⟩,⟨Z1105,(R Z4794 u84 84),Z1105,Z1105⟩,⟨Z1877,Z5479,Z1877,Z1877⟩,⟨(R (R Z2654 u56 56) u60 60),Z6809,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z330,Z3816,Z7642,Z330⟩,⟨Z1286,Z4929,Z1286,Z1286⟩,⟨(R Z2072 u56 56),Z5845,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2878 120),(R Z6948 u70 70),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4122 u78 78),Z7825,(R Z507 u78 78)⟩,⟨Z1495,(R Z5100 u78 78),Z1495,Z1495⟩,⟨(R u107 Z2241 107),(R Z6318 u82 82),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7119,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4552,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1611,Z5217,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6620,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7423 u82 82),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨Z160,Z3635,Z7551,Z160⟩,⟨Z1136,Z4830,Z1136,Z1136⟩,⟨(R u109 Z1931 109),(R Z5531 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),Z6849,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z359,Z3880,Z7673,Z359⟩,⟨Z1324,Z4980,Z1324,Z1324⟩,⟨(R u120 Z2092 120),Z6006,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u49 Z2902 49),(R Z6970 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4160 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1518,(R Z5120 u78 78),Z1518,Z1518⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6372,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u109 Z3150 109),(R Z7200 u82 82),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z908,Z4702,Z908,Z908⟩,⟨(R u32 (R u16 Z1645 16) 32),Z5280,(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u113 Z2508 113),Z6698,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,(R Z7454 u82 82),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7480 u82 82),(R u65 Z20 65)⟩,⟨Z1001,(R Z4751 u78 78),Z1001,Z1001⟩,⟨Z1778,(R Z5368 u84 84),Z1778,Z1778⟩,⟨(R u49 Z2530 49),Z6739,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3710,Z7579,(R u1 Z195 1)⟩,⟨Z1162,Z4881,Z1162,Z1162⟩,⟨(R Z1994 u70 70),Z5645,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2775 120),Z6877,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z402 u70 70),Z4032,Z7722,(R Z402 u70 70)⟩,⟨(R Z1383 u28 28),(R Z5064 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2200,(R Z6082 u70 70),Z2200,Z2200⟩,⟨(R u124 Z2984 124),(R Z7007 u70 70),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4296 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1552,(R Z5157 u78 78),Z1552,Z1552⟩,⟨(R u109 Z2326 109),Z6446,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,Z7261,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,Z7505,(R u1 Z38 1)⟩,⟨Z1093,(R Z4770 u87 87),Z1093,Z1093⟩,⟨Z1853,(R Z5426 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z6792 u82 82),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z271,Z3764,Z7624,Z271⟩,⟨Z1213,(R Z4910 u78 78),Z1213,Z1213⟩,⟨Z2048,Z5791,Z2048,Z2048⟩,⟨(R u120 Z2821 120),(R (R Z6933 u70 70) u82 82),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z478,Z4078,Z7786,Z478⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5083 u78 78) u84 84),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u107 Z2228 107),Z6190,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),(R Z7033 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z778 16),Z4452,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u32 Z1580 32),(R Z5181 u78 78),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u109 Z2358 109),Z6530,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3260,(R Z7407 u82 82),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,Z7533,(R u65 Z116 65)⟩,⟨Z1109,Z4804,Z1109,Z1109⟩,⟨Z1882,Z5487,Z1882,Z1882⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6818,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z344,Z3823,Z7655,Z344⟩,⟨Z1301,(R Z4947 u84 84),Z1301,Z1301⟩,⟨Z2080,Z5868,Z2080,Z2080⟩,⟨(R u120 Z2882 120),(R Z6956 u70 70),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4132 u78 78),Z7836,(R Z511 u78 78)⟩,⟨Z1499,(R (R Z5104 u78 78) u87 87),Z1499,Z1499⟩,⟨(R u43 Z2247 43),(R Z6328 u82 82),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3099 124),Z7140,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4616,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5224 u87 87),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨Z2482,Z6630,Z2482,Z2482⟩,⟨(R u124 Z3302 124),(R Z7428 u82 82),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨Z164,Z3653,Z7556,Z164⟩,⟨(R Z1145 u70 70),Z4836,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1955,(R Z5554 u87 87),Z1955,Z1955⟩,⟨(R u113 Z2726 113),Z6853,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3884,Z7679,(R u16 Z364 16)⟩,⟨(R Z1328 u28 28),Z5000,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2097,Z6014,Z2097,Z2097⟩,⟨(R u113 Z2937 113),(R Z6975 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4164 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u32 Z1522 32),(R Z5126 u78 78),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u45 Z2309 45),Z6398,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3169,Z7207,Z3169,Z3169⟩⟩,⟨⟨Z957,Z4708,Z957,Z957⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5306,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z6710,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3378,(R Z7458 u82 82),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7488 u82 82),(R u65 Z24 65)⟩,⟨Z1042,(R Z4755 u78 78),Z1042,Z1042⟩,⟨Z1782,(R Z5389 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z6758,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,Z7598,(R u65 Z232 65)⟩,⟨Z1167,Z4888,Z1167,Z1167⟩,⟨Z2018,Z5675,Z2018,Z2018⟩,⟨Z2785,(R (R Z6886 u70 70) u82 82),Z2785,Z2785⟩⟩,⟨⟨Z406,(R Z4050 u78 78),Z7732,Z406⟩,⟨(R u92 Z1389 92),(R Z5068 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2204,(R Z6098 u70 70),Z2204,Z2204⟩,⟨(R u124 Z2988 124),(R Z7017 u70 70),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z683 16),Z4362,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R Z1567 u96 96),(R Z5163 u78 78),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u45 Z2330 45),Z6460,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,Z7270,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,Z7509,(R u1 Z42 1)⟩,⟨Z1097,Z4779,Z1097,Z1097⟩,⟨Z1864,Z5438,Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z6798,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z3774,Z7632,Z308⟩,⟨(R u120 Z1243 120),(R Z4915 u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2053,Z5810,Z2053,Z2053⟩,⟨(R u120 Z2869 120),(R (R Z6938 u70 70) u82 82),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z488,Z4094,Z7791,Z488⟩,⟨Z1468,(R Z5089 u78 78),Z1468,Z1468⟩,⟨(R u107 Z2233 107),(R Z6296 u82 82),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),(R Z7079 u82 82),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z784 16),Z4495,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1584,(R Z5192 u78 78),Z1584,Z1584⟩,⟨(R Z2381 u78 78),Z6584,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3264,(R Z7412 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,Z7537,(R u65 Z126 65)⟩,⟨Z1113,Z4812,Z1113,Z1113⟩,⟨Z1887,Z5494,Z1887,Z1887⟩,⟨(R u49 Z2682 49),Z6824,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3854,Z7659,(R Z351 u87 87)⟩,⟨Z1306,Z4958,Z1306,Z1306⟩,⟨Z2084,(R Z5972 u82 82),Z2084,Z2084⟩,⟨(R u120 Z2886 120),(R Z6960 u70 70),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4140 u78 78),Z7845,(R u43 Z532 43)⟩,⟨Z1507,(R (R Z5109 u78 78) u87 87),Z1507,Z1507⟩,⟨(R u107 Z2270 107),(R Z6336 u82 82),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3121 45),Z7147,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4648,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1624 u87 87),Z5242,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R Z2486 u80 80),Z6654,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3321,(R Z7432 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z176,Z3675,Z7561,Z176⟩,⟨Z1150,Z4844,Z1150,Z1150⟩,⟨Z1964,(R Z5572 u87 87),Z1964,Z1964⟩,⟨Z2754,Z6858,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z368 16),Z3976,Z7685,(R u16 Z368 16)⟩,⟨(R u92 Z1336 92),Z5024,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6044 u70 70) u82 82),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2953,(R Z6981 u70 70),Z2953,Z2953⟩⟩,⟨⟨(R u92 Z605 92),(R Z4170 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1528,(R Z5131 u78 78),Z1528,Z1528⟩,⟨(R u109 Z2313 109),Z6406,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3180,Z7229,Z3180,Z3180⟩⟩,⟨⟨Z982,Z4734,Z982,Z982⟩,⟨Z1742,(R Z5322 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R Z6718 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3390,(R Z7462 u82 82),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,Z7493,(R u65 Z28 65)⟩,⟨Z1065,(R Z4760 u78 78),Z1065,Z1065⟩,⟨(R u107 Z1818 107),(R Z5410 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R Z6780 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3739,Z7602,(R Z244 u70 70)⟩,⟨Z1173,Z4896,Z1173,Z1173⟩,⟨Z2029,Z5693,Z2029,Z2029⟩,⟨Z2804,(R Z6897 u70 70),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z449 65),(R Z4058 u84 84),Z7776,(R u65 Z449 65)⟩,⟨(R u92 Z1394 92),(R (R (R Z5074 u78 78) u84 84) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2214 43),Z6124,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,(R Z7022 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z724,(R Z4392 u87 87),Z724,Z724⟩,⟨Z1572,(R Z5167 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2334 45),Z6480,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3235,Z7292,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,Z7514,(R u65 Z63 65)⟩,⟨Z1101,(R (R Z4785 u84 84) u87 87),Z1101,Z1101⟩,⟨Z1870,Z5452,Z1870,Z1870⟩,⟨(R (R Z2650 u56 56) u60 60),Z6803,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z319,Z3799,Z7637,Z319⟩,⟨Z1275,(R Z4921 u84 84),Z1275,Z1275⟩,⟨Z2060,Z5830,Z2060,Z2060⟩,⟨(R u120 Z2874 120),(R (R Z6943 u70 70) u82 82),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z500,Z4103,Z7807,Z500⟩,⟨Z1489,(R Z5094 u78 78),Z1489,Z1489⟩,⟨(R u107 Z2237 107),(R Z6304 u82 82),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7098,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4524,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1590,(R Z5197 u84 84),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6600,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u32 Z3280 32),(R Z7417 u82 82),(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩,⟨⟨⟨Z139,Z3619,Z7544,Z139⟩,⟨Z1121,(R Z4824 u87 87),Z1121,Z1121⟩,⟨(R u109 Z1918 109),Z5508,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),Z6833,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3874,Z7666,(R u16 Z355 16)⟩,⟨Z1314,(R Z4967 u87 87),Z1314,Z1314⟩,⟨Z2088,Z5994,Z2088,Z2088⟩,⟨(R u120 Z2890 120),(R Z6965 u70 70),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4148 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1514,(R Z5115 u78 78),Z1514,Z1514⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6350,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3141 109),(R Z7191 u82 82),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z904,Z4672,Z904,Z904⟩,⟨(R u32 (R u16 Z1633 16) 32),Z5253,(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u49 Z2499 49),Z6682,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3328,(R Z7437 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z185,Z3684,Z7567,Z185⟩,⟨Z1154,Z4868,Z1154,Z1154⟩,⟨Z1975,Z5587,Z1975,Z1975⟩,⟨(R u120 Z2762 120),Z6869,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z372,Z3984,Z7702,Z372⟩,⟨(R u92 Z1345 92),Z5049,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2171,(R Z6054 u70 70),Z2171,Z2171⟩,⟨Z2966,(R Z6989 u70 70),Z2966,Z2966⟩⟩,⟨⟨Z618,(R Z4184 u78 78),Z618,Z618⟩,⟨(R u32 Z1532 32),(R Z5137 u78 78),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 Z2317 109),Z6422,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3193,Z7236,Z3193,Z3193⟩⟩,⟨⟨(R Z986 u84 84),Z4740,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1768,(R (R Z5328 u84 84) u87 87),Z1768,Z1768⟩,⟨Z2522,(R Z6723 u70 70),Z2522,Z2522⟩,⟨Z3433,(R Z7467 u82 82),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30932 ok30932)
