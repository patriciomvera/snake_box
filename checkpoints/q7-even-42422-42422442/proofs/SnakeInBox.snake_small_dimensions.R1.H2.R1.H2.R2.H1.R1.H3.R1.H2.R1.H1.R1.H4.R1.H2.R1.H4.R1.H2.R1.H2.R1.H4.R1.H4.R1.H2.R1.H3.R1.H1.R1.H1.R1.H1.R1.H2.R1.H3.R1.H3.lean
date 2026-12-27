import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s40534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816755) (lf 6272631652368769122316) (lf 57349)) (node (lf 105014031999119) (lf 136352529055772) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691405495) (lf 136349643374616) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 8855274919476792344620) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432583) (lf 3178773) (lf 765702107344224292) (lf 84122371432583)) (node (lf 92919941079177) (lf 107215270101056) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035269) (lf 1144006672784883740) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 136353669906516) (lf 1908841) (lf 1908841))) (node (node (lf 927820697673220230) (lf 3293509) (lf 855787294702420010) (lf 927820697673220230)) (node (lf 1450033) (lf 9663905808) (lf 1450033) (lf 1450033)) (node (lf 1513262256791076880) (lf 7084306415907579953182) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15906676909) (lf 9150666026733141884986) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 12819292339) (lf 9371810759746200797200) (lf 12819292339) (lf 12819292339)) (node (lf 2023623) (lf 94569274638376) (lf 2023623) (lf 2023623)) (node (lf 68727597867123) (lf 1826976) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1335443) (lf 1139548161054703804) (lf 936852085981970444) (lf 1335443)) (node (lf 864779649745617040) (lf 1116999920575774750) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 175926223028272) (lf 9150422813661565763608) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 9150593961442522431532) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399558) (lf 3408159) (lf 1062946279820984368) (lf 7379454317793767399558)) (node (lf 128104984289417) (lf 1080971125435793466) (lf 128104984289417) (lf 128104984289417)) (node (lf 12175328513094792527882) (lf 17046683676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803241) (lf 1008908583326974010) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10035389090457605750792) (lf 3359063) (lf 1071960077219250224) (lf 10035389090457605750792)) (node (lf 91882494649641645356941328) (lf 9297870661063897497616) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 15101206673) (lf 102265185058846) (lf 15101206673) (lf 15101206673)) (node (lf 140203773485263) (lf 9298086860234290741312) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1253401) (lf 734170311808974864) (lf 1253401) (lf 1253401)) (node (lf 16711606441) (lf 774702701744455704) (lf 16711606441) (lf 16711606441)) (node (lf 16711950553) (lf 1008906383364194344) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028069) (lf 1062972120357503038) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 13221568645) (lf 1148553160883421374) (lf 90169483231246) (lf 13221568645)) (node (lf 10773348923201055662114) (lf 109962706837548) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 869299194305052832) (lf 1144024266716463128) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047258181) (lf 17047142526) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3522857) (lf 15570567272) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 131954818703472) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906611397) (lf 1116994970222805020) (lf 15906611397) (lf 15906611397)) (node (lf 16040960235) (lf 131954818596976) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559501) (lf 3260771) (lf 12617924658) (lf 114910844559501)) (node (lf 8855301943827363070096) (lf 9150359758868735950864) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 102762974726248130400632900) (lf 1135007172259708958) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695729) (lf 1008922878186094676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14563877001) (lf 878288798956634136) (lf 14563877001) (lf 14563877001)) (node (lf 105016045559979) (lf 7084261376612771282968) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056413) (lf 954873083440300072) (lf 2056413) (lf 2056413)) (node (lf 16712130803) (lf 103364831543304) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11208351879) (lf 3326217) (lf 738678309751390228) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 14228414548) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369674949) (lf 9372062965723380514840) (lf 15369674949) (lf 15369674949)) (node (lf 16443547813) (lf 138551351017536) (lf 16443547813) (lf 16443547813))) (node (node (lf 11611021453) (lf 3359035) (lf 936852087592583204) (lf 11611021453)) (node (lf 130304812884139) (lf 1135043458626453624) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929432590) (lf 139651399532572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144620) (lf 7822284280641524072506) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 15944596496403) (lf 3342703) (lf 15973449838) (lf 15944596496403)) (node (lf 1466533) (lf 954863186225037328) (lf 1466533) (lf 1466533)) (node (lf 778263) (lf 1080973872335814686) (lf 778263) (lf 778263)) (node (lf 132507057660081) (lf 14161084424) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1279038238836817932) (lf 1135014318682636312) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557187757) (lf 900814493674995736) (lf 106115557187757) (lf 106115557187757)) (node (lf 6241820701) (lf 116559775957036) (lf 6241820701) (lf 6241820701)) (node (lf 1693419988130267224) (lf 12617580552) (lf 1693419988130267224) (lf 1693419988130267224))))) (node (node (node (node (lf 1106053) (lf 16846250171) (lf 8707601870102859120652) (lf 1106053)) (node (lf 8191210140627843072142) (lf 756694358199435294) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200686117047) (lf 864791194214334488) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315920) (lf 954873083708735532) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432581) (lf 3375385) (lf 882795697656070180) (lf 84122371432581)) (node (lf 128104984289447) (lf 123158390030432) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595131529) (lf 1080958476085461020) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040680) (lf 136354475212896) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1187857) (lf 3342667) (lf 1062952877561839658) (lf 1187857)) (node (lf 35737416605713) (lf 109960826683408) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174948559) (lf 9371702681051725103134) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574827) (lf 9372062984415078187066) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2080563219) (lf 3473789) (lf 2080563219) (lf 2080563219)) (node (lf 12819292311) (lf 1135017066924834832) (lf 12819292311) (lf 12819292311)) (node (lf 1777753) (lf 13423149096) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 14161313828) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1409359877) (lf 1139544861982818492) (lf 1098981672567603212) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 13087604776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 175926223028272) (lf 7822284261949826400280) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 9372026947921477763116) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3522847) (lf 11946688562) (lf 2885787659)) (node (lf 10994520700901422022666) (lf 1144021520219095098) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15772278987) (lf 113261912113180) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063144) (lf 1144016572148334650) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697059469) (lf 3490139) (lf 107763951239216) (lf 114908697059469)) (node (lf 106114751766673) (lf 6862945479326081286160) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178546321) (lf 123155906297886) (lf 132505178546321) (lf 132505178546321)) (node (lf 1080995317913796814) (lf 9298113881832055013440) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1261056275853262856) (lf 13087408144) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 2040001) (lf 864774695634042904) (lf 2040001) (lf 2040001)) (node (lf 16711884953) (lf 7084387486198430908456) (lf 16711884953) (lf 16711884953)) (node (lf 16712114405) (lf 15571083368) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11074183301) (lf 3227907) (lf 846773496498749454) (lf 11074183301)) (node (lf 11611218085) (lf 1116999921515298860) (lf 11611218085) (lf 11611218085)) (node (lf 614467) (lf 9298086838244058185752) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 116560715481146) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559941) (lf 3309867) (lf 6494001601647080685604) (lf 15944059559941)) (node (lf 26941055082509) (lf 1080980471888609364) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472298791108) (lf 927847081589604380) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16846282987) (lf 1008922876978135124) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844690577) (lf 3211625) (lf 1062957276816310340) (lf 114910844690577)) (node (lf 1378164161560985618) (lf 102264245534736) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 119311307415701) (lf 7822257243650597011486) (lf 119311307415701) (lf 119311307415701)) (node (lf 111225344864161882050265136) (lf 1144037464077221984) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1946378259) (lf 10201096216) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393259) (lf 8855148807692109463576) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728715) (lf 1144024267790204968) (lf 1728715) (lf 1728715)) (node (lf 17114783987) (lf 846766899026231304) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7305658333200028598407) (lf 3293453) (lf 855771900063236116) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 16107724912) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 837756396002066460) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 16107765872) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789811215) (lf 3350935) (lf 114360215797796) (lf 43432789811215)) (node (lf 130304007577765) (lf 819738704729014288) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 1144027563506122780) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177963) (lf 9298023806540972556346) (lf 16175177963) (lf 16175177963))) (node (node (lf 46731190509573) (lf 3277173) (lf 8707908152260916215888) (lf 46731190509573)) (node (lf 12013838485) (lf 1144014370574942224) (lf 12013838485) (lf 12013838485)) (node (lf 103367511432038938879508502) (lf 9150512888952648220702) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8892402629997261095088) (lf 14966423564) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10478164980977407000588) (lf 1335324) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139100906021037) (lf 8855211858086892765208) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980386013) (lf 138550008840236) (lf 16980386013) (lf 16980386013)) (node (lf 16712016089) (lf 6493893502061884063756) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 1597573) (lf 14020088513050675347548) (lf 846770197829599244) (lf 1597573)) (node (lf 123705863954585) (lf 13087522846) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200551866527) (lf 1116992773347541016) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976714764448) (lf 1144024268058640428) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 92919001391241) (lf 3522841) (lf 103365234393126) (lf 92919001391241)) (node (lf 11879653541) (lf 138550680248444) (lf 11879653541) (lf 11879653541)) (node (lf 128107668906121) (lf 12885426204) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 138554572243056) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 26939175854089) (lf 3244369) (lf 129753781469226) (lf 26939175854089)) (node (lf 62126769446953) (lf 1143993478645252112) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858284177) (lf 7084324430306089467934) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826438324303) (lf 1008916280579457088) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268893319) (lf 3383707) (lf 10268893319) (lf 10268893319)) (node (lf 1581239) (lf 9371954874934276915216) (lf 1581239) (lf 1581239)) (node (lf 8120967257) (lf 131952670539816) (lf 8120967257) (lf 8120967257)) (node (lf 13724936101522781798484) (lf 1004407182319927344) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2483134469) (lf 14093884496544365527102) (lf 114358605185036) (lf 2483134469)) (node (lf 352291) (lf 1080956277062393896) (lf 352291) (lf 352291)) (node (lf 106115691421857) (lf 9298023787849274884120) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990891) (lf 12886392896) (lf 1990891) (lf 1990891))) (node (node (lf 5033517067) (lf 3260709) (lf 129754989854828) (lf 5033517067)) (node (lf 837764100167843978) (lf 1008913531800387648) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13624713357) (lf 138550679928860) (lf 13624713357) (lf 13624713357)) (node (lf 9150666052578913616040) (lf 1008911881861857344) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 97317584773263) (lf 3440993) (lf 114361021104176) (lf 97317584773263)) (node (lf 132504104607913) (lf 9150341744470226436112) (lf 132504104607913) (lf 132504104607913)) (node (lf 680003) (lf 139648580960286) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 9371954901322555981888) (lf 1974385) (lf 1974385))) (node (node (lf 88520954929289) (lf 109964250185744) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711688361) (lf 1080947480969052184) (lf 16711688361) (lf 16711688361)) (node (lf 679963) (lf 900825489865179176) (lf 679963) (lf 679963)) (node (lf 16443547861) (lf 6493884492663606050824) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1062952875682791438) (lf 1006706695)) (node (lf 15369347237) (lf 1597622) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 9150539907251877609496) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 138550948364346) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887652990688889487364) (lf 3244337) (lf 846770199440212004) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 1080987068958376032) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970471896088716) (lf 1135012667535654940) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15772246187) (lf 1117015865104990304) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638256168252850316) (lf 3178861) (lf 1071971073140834384) (lf 7674638256168252850316)) (node (lf 16308953267) (lf 123154966773776) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 9297996769550045495326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 1135043458961997944) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080595979) (lf 878304192119652376) (lf 2080595979) (lf 2080595979)) (node (lf 138001260109995) (lf 92369177608216) (lf 138001260109995) (lf 138001260109995)) (node (lf 1663131) (lf 9298167911833444024360) (lf 1663131) (lf 1663131)) (node (lf 16577781943) (lf 846767998537875464) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13745036271621) (lf 3244303) (lf 93468420816916) (lf 13745036271621)) (node (lf 57727112241161) (lf 16912769148) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 1144001175226662940) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 116562057658446) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365067) (lf 3473729) (lf 8560081975002093977638) (lf 87420906365067)) (node (lf 130303739076749) (lf 7822104113566684741648) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297806) (lf 1117015860944044060) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 1008916280176803898) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268876947) (lf 3408249) (lf 129756331606096) (lf 10268876947)) (node (lf 2007229) (lf 9150422809263519252496) (lf 2007229) (lf 2007229)) (node (lf 2023641) (lf 9150593953745941037086) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 14966489108) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960982613777399830) (lf 107214866432028) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091053) (lf 12215058456) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 1008906383632629804) (lf 794719) (lf 794719)) (node (lf 8389615731) (lf 81373255860236) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 1597575) (lf 14020088513050675347548) (lf 8707655913298387664908) (lf 1597575)) (node (lf 106113677861009) (lf 954870333990141982) (lf 106113677861009) (lf 106113677861009)) (node (lf 9371810785588751548574) (lf 900822190256504856) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 876645) (lf 8855392013067104190508) (lf 876645) (lf 876645))) (node (node (lf 6198790635083801870468) (lf 3473693) (lf 1062942981286101034) (lf 6198790635083801870468)) (node (lf 15637749925) (lf 109964250529850) (lf 15637749925) (lf 15637749925)) (node (lf 8560262138234951729288) (lf 15033171996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 139654889193596) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44531361882121) (lf 3391829) (lf 882808892869345328) (lf 44531361882121)) (node (lf 11216124835161333661736) (lf 6862900443329807499280) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101206729) (lf 9150359766565317345310) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735787) (lf 1144024269400817728) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546503) (lf 3506559) (lf 10671546503) (lf 10671546503)) (node (lf 12953510057) (lf 9298275985030361579536) (lf 12953510057) (lf 12953510057)) (node (lf 14564368585) (lf 837769597523804200) (lf 14564368585) (lf 14564368585)) (node (lf 16712114419) (lf 1540179) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 4630814725) (lf 140204310388927) (lf 103364831592462) (lf 4630814725)) (node (lf 1400995) (lf 13087637548) (lf 1400995) (lf 1400995)) (node (lf 12953559217) (lf 1008916277895102488) (lf 12953559217) (lf 12953559217)) (node (lf 1990819) (lf 15033876576) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3211559) (lf 882809991307231294) (lf 13624254603)) (node (lf 1053944578863022218) (lf 1116998268757762112) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14027366541) (lf 927843783054671900) (lf 14027366541) (lf 14027366541)) (node (lf 7449960523) (lf 1144019870683217984) (lf 7449960523) (lf 7449960523))) (node (node (lf 97316510998665) (lf 3539297) (lf 8781713125362212110384) (lf 97316510998665)) (node (lf 1080969475564863656) (lf 900814493138124816) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1990867) (lf 927841589400289310) (lf 1990867) (lf 1990867)) (node (lf 62129856913489) (lf 9372062987713613070400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268876937) (lf 1135014318145765392) (lf 10268876937) (lf 10268876937)) (node (lf 34638576115755) (lf 6346391613663047041048) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 8855301938875533361192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523817079) (lf 846754804398145544) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 10134560903) (lf 3178761) (lf 107761669537806) (lf 10134560903)) (node (lf 100616656707719) (lf 13087752250) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295834821) (lf 9371954879332323426328) (lf 14295834821) (lf 14295834821)) (node (lf 16443613413) (lf 116561118134336) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3227955) (lf 8560081973902582349860) (lf 95117487743115)) (node (lf 103915460059301) (lf 1144037463741677664) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197556295) (lf 123158724870172) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792478765) (lf 1135043457754038392) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 15570796648) (lf 82814444134824463330082835)) (node (lf 133603213631667) (lf 139647641436176) (lf 133603213631667) (lf 133603213631667)) (node (lf 729111) (lf 9150449838557864919070) (lf 729111) (lf 729111)) (node (lf 132507192074417) (lf 9150666047623862812768) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550660251) (lf 1008895936929988632) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150619963546) (lf 9297915701458217795608) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321749) (lf 102266124582956) (lf 6510321749) (lf 6510321749)) (node (lf 1693419988264583272) (lf 8560081958509419560968) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 9740061023700435124228) (lf 3408145) (lf 1062952876085444628) (lf 9740061023700435124228)) (node (lf 57727649128457) (lf 17046683715) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 864783491727163420) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 138552290541646) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124972175) (lf 3178821) (lf 130853024677926) (lf 113810124972175)) (node (lf 8707655931444491223180) (lf 9297843639466133225488) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192783) (lf 1144050653250650140) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091565) (lf 9371873833230728282170) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108257235077) (lf 3506553) (lf 134156391448686) (lf 117108257235077)) (node (lf 12684927125) (lf 8265006115321614434320) (lf 12684927125) (lf 12684927125)) (node (lf 1728663) (lf 9372026940224896368670) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 122608298491966) (lf 16577880243) (lf 16577880243))) (node (node (lf 88521357615247) (lf 116559171977244) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956091) (lf 113259898847256) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843423) (lf 1144014372453990444) (lf 1843423) (lf 1843423)) (node (lf 17114833147) (lf 103364831576076) (lf 17114833147) (lf 17114833147)))))) (node (node (node (node (node (lf 90117) (lf 17114816747) (lf 6493992581253686394892) (lf 90117)) (node (lf 8191075032088930599054) (lf 138551552344092) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691405471) (lf 138548666662936) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 9150422824656682041388) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92918464454791) (lf 3227925) (lf 792723705108496420) (lf 92918464454791)) (node (lf 128104447402149) (lf 13423370422) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455598217) (lf 11543085084) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500754985) (lf 138552693194836) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 927828394321764490) (lf 3342661) (lf 882808892466692138) (lf 927828394321764490)) (node (lf 35737416605737) (lf 100065222033424) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513271052884099088) (lf 900812295054360606) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980484269) (lf 9298239979323086733370) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910035) (lf 3391869) (lf 1677910035) (lf 1677910035)) (node (lf 12282388647) (lf 927851484065415184) (lf 12282388647) (lf 12282388647)) (node (lf 1630359) (lf 12215189544) (lf 1630359) (lf 1630359)) (node (lf 66528306159701) (lf 116011094540324) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1597587) (lf 1139548161054572732) (lf 1044938477039058956) (lf 1597587)) (node (lf 1008894837821472912) (lf 1134996726899245086) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 175926223028272) (lf 9297996766251510611992) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 9298167914032467279916) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399556) (lf 3440927) (lf 11812470832) (lf 7379454317793767399556)) (node (lf 15637749897) (lf 1135009369000722467) (lf 15637749897) (lf 15637749897)) (node (lf 1695947) (lf 102266795671580) (lf 1695947) (lf 1695947)) (node (lf 132506789159081) (lf 1080966177365033018) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 79724190736521) (lf 3424599) (lf 1098981674983522352) (lf 79724190736521)) (node (lf 106114751766697) (lf 9371657637358869921808) (lf 106114751766697) (lf 106114751766697)) (node (lf 16174948497) (lf 105563719991326) (lf 16174948497) (lf 16174948497)) (node (lf 140203773452495) (lf 9371873836529263165504) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261021641035644936) (lf 878285499884830736) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16711606425) (lf 10200776728) (lf 16711606425) (lf 16711606425)) (node (lf 15101272217) (lf 1116992774421282856) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028053) (lf 1099000917376532542) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 10000375941) (lf 9408965512754617893054) (lf 846767998940528654) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 109964250415148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 7822347312344609701912) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 105565599039546) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3162411) (lf 15839002732) (lf 1155085)) (node (lf 24741897609229) (lf 138551888470140) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832672909) (lf 1135009369000722460) (lf 14832672909) (lf 14832672909)) (node (lf 16846266603) (lf 136352865108088) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773257) (lf 3309923) (lf 936853188714823742) (lf 97317584773257)) (node (lf 1466419) (lf 9297933711458680799248) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 1144014371514466334) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722499121) (lf 1080980472224153684) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7969714099905612644488) (lf 774708756306296856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105016045559963) (lf 900806797093486616) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810587) (lf 1080973873006903336) (lf 1810587) (lf 1810587)) (node (lf 17114800375) (lf 10738532360) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 13355835527) (lf 3178765) (lf 765699907515662356) (lf 13355835527)) (node (lf 1035927981061849222) (lf 14228676692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295801989) (lf 9372080980121890029592) (lf 14295801989) (lf 14295801989)) (node (lf 15369543845) (lf 139650862661696) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988677) (lf 3391803) (lf 1044938478649671716) (lf 11610988677)) (node (lf 130303739125901) (lf 1144050657881211000) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 954876376337989660) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788191944845590572) (lf 8265006138411358617658) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46731190509587) (lf 3457393) (lf 16376103028) (lf 46731190509587)) (node (lf 1466517) (lf 1008906381753581584) (lf 1466517) (lf 1466517)) (node (lf 974919) (lf 1117002669354844190) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 14966390792) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478164980977407000588) (lf 1144021517937393688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139101174472891) (lf 7600833261072361553944) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389369885) (lf 123156845821996) (lf 8389369885) (lf 8389369885)) (node (lf 16712130793) (lf 104462731952136) (lf 16712130793) (lf 16712130793))))) (node (node (node (node (lf 1138821) (lf 9372081034555501134010) (lf 846767998806310924) (lf 1138821)) (node (lf 8191210140077751713934) (lf 10603487262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117023) (lf 109963377836056) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709622460577) (lf 1008916279237279788) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 92918464454789) (lf 3408153) (lf 1062939682751217700) (lf 92918464454789)) (node (lf 11342766217) (lf 131954483052656) (lf 11342766217) (lf 11342766217)) (node (lf 128107668971721) (lf 1144008871808172060) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803303) (lf 138553498501216) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9346855575561) (lf 3359055) (lf 1098981674580869162) (lf 9346855575561)) (node (lf 62126769446957) (lf 1008885487810871312) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448465) (lf 94568603549726) (lf 14027448465) (lf 14027448465)) (node (lf 69826572574823) (lf 9372080998813587701818) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080563207) (lf 3506557) (lf 2080563207) (lf 2080563207)) (node (lf 12282290327) (lf 1144024266179592208) (lf 12282290327) (lf 12282290327)) (node (lf 6510288981) (lf 113260972589096) (lf 6510288981) (lf 6510288981)) (node (lf 66528306045013) (lf 14966620196) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 2483101701) (lf 2089087) (lf 12617613324) (lf 2483101701)) (node (lf 1008911880453030032) (lf 107214598897704) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 21475369008) (lf 8265006119719660945432) (lf 21475369008) (lf 21475369008)) (node (lf 1990887) (lf 9298276000423524368428) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 3178789) (lf 104466222415934) (lf 5033271307)) (node (lf 10994736873683535806474) (lf 109964049014848) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893197963) (lf 116560447045660) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 109964049170496) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 88520417992841) (lf 3318163) (lf 8560226095687728234544) (lf 88520417992841)) (node (lf 132504104607917) (lf 7084306408210998558736) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353681) (lf 131951999451166) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788374734) (lf 9371900858127027437632) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1261056275853246472) (lf 107214598701072) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1384601) (lf 109961363554328) (lf 1384601) (lf 1384601)) (node (lf 761931) (lf 900822191330246696) (lf 761931) (lf 761931)) (node (lf 16712114389) (lf 15839518828) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 7674638246268285353998) (lf 13221798021)) (node (lf 11342749829) (lf 1490979) (lf 11342749829) (lf 11342749829)) (node (lf 1614019) (lf 9371873814539030609944) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 123157785346106) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 3326251) (lf 846768000416923684) (lf 24740957921293)) (node (lf 59926672416805) (lf 1117009268907638868) (lf 59926672416805) (lf 59926672416805)) (node (lf 990906280788394124) (lf 954868679756480540) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040943819) (lf 1080980471016194132) (lf 16040943819) (lf 16040943819))) (node (node (lf 6493974569610265067656) (lf 3228009) (lf 13154877508) (lf 6493974569610265067656)) (node (lf 11289920815357025861650) (lf 105562780467216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002018649834406084) (lf 8264979101420431556638) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510795824) (lf 1117024662405972080) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1946378251) (lf 13087473688) (lf 1946378251) (lf 1946378251)) (node (lf 105015911211163) (lf 9150296712871999160344) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 8855364989270316662824) (lf 2056403) (lf 2056403)) (node (lf 16577880247) (lf 7231862342004387381256) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1122313) (lf 3326221) (lf 1071944682177413140) (lf 1122313)) (node (lf 57727112241189) (lf 16644333688) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 864777994168942620) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 16644636792) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789794827) (lf 3375425) (lf 130852890460196) (lf 43432789794827)) (node (lf 103915728511117) (lf 6862873421732043227152) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405532684431) (lf 1008922871206674460) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484331) (lf 9371810782835944980538) (lf 16980484331) (lf 16980484331))) (node (node (lf 10182728842672787832836) (lf 3342709) (lf 8781695128555888640080) (lf 10182728842672787832836)) (node (lf 16443138213) (lf 7084387473004291375120) (lf 16443138213) (lf 16443138213)) (node (lf 1777875) (lf 9298113863140357341214) (lf 1777875) (lf 1777875)) (node (lf 1085498367919390896) (lf 14161133582) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1279072873654419468) (lf 1597468) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953559213) (lf 9150359763266782461976) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 139649520484396) (lf 1810645) (lf 1810645)) (node (lf 1121531563521933528) (lf 846754804666581004) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1138823) (lf 1711436586065756268) (lf 8707628891700623392780) (lf 1138823)) (node (lf 106113677910161) (lf 837759151492251678) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200551833759) (lf 1135007171857055768) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714698912) (lf 7822347323339725979692) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 110511187435657) (lf 3375389) (lf 11141382182) (lf 110511187435657)) (node (lf 97318121808009) (lf 138551552819324) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769540) (lf 1638428) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 139654083887216) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898505) (lf 3293521) (lf 130853293113386) (lf 44531361898505)) (node (lf 62125695639569) (lf 6346391609265000529936) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353743) (lf 900814494077648926) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438291535) (lf 1080973874617516096) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282175639) (lf 3408255) (lf 12282175639) (lf 12282175639)) (node (lf 1499305) (lf 9150666003643397701648) (lf 1499305) (lf 1499305)) (node (lf 6510288921) (lf 136350717116456) (lf 6510288921) (lf 6510288921)) (node (lf 13724936103172250566740) (lf 14966718512) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 4630618117) (lf 14093884494345342271550) (lf 130851279847436) (lf 4630618117)) (node (lf 417827) (lf 1135014319756378152) (lf 417827) (lf 417827)) (node (lf 12953575601) (lf 9371810764144247308312) (lf 12953575601) (lf 12953575601)) (node (lf 1925315) (lf 1638582) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3309861) (lf 130854501482606) (lf 9597722763)) (node (lf 1053944578930204834) (lf 1080969471201927232) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15906463885) (lf 139650191573020) (lf 15906463885) (lf 15906463885)) (node (lf 7449976939) (lf 1080969475899916352) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817679) (lf 3473761) (lf 8707908134668730171440) (lf 114909770817679)) (node (lf 132503030800529) (lf 94567664025616) (lf 132503030800529) (lf 132503030800529)) (node (lf 679955) (lf 837769596852715550) (lf 679955) (lf 679955)) (node (lf 62129856946281) (lf 9298239982621621616704) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805780631) (lf 1008913528579162128) (lf 10805780631) (lf 10805780631)) (node (lf 16711688345) (lf 1134990677302804504) (lf 16711688345) (lf 16711688345)) (node (lf 1007691) (lf 7600923341861002149928) (lf 1007691) (lf 1007691)) (node (lf 9298276040563618513108) (lf 846753704886501384) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 1098981672701820942) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 12482723875) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1459212463387459588) (lf 8855446045267516456984) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16443580645) (lf 139650460008506) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997286160605194) (lf 3309873) (lf 8707628904894762926116) (lf 9887652997286160605194)) (node (lf 103915728511147) (lf 1117015865977405536) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062970472298741900) (lf 1144019866924613660) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 9224444023324234301610) (lf 1135030263614505056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7674638256168252850312) (lf 3195245) (lf 13960183888) (lf 7674638256168252850312)) (node (lf 12550824083) (lf 131951059927056) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 9371783745845017919518) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 1144052857240010876) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959676955) (lf 878307490654584856) (lf 3959676955) (lf 3959676955)) (node (lf 7010609527555859234970) (lf 900812294651707416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056347) (lf 9150666016837537234984) (lf 2056347) (lf 2056347)) (node (lf 9372063017957968363702) (lf 8560036922513145774088) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 22541666230281) (lf 3293455) (lf 846773496901402644) (lf 22541666230281)) (node (lf 26940786647049) (lf 16913031292) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503777927) (lf 11274616860) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 123159127523406) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431691) (lf 3506497) (lf 882808892198256678) (lf 113809185431691)) (node (lf 130304812884109) (lf 8264825971336519286800) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125265038) (lf 1144037459110920220) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177957) (lf 1080973874214862906) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108257235091) (lf 3424633) (lf 130855843250256) (lf 117108257235091)) (node (lf 1351829) (lf 9297996761853464100880) (lf 1351829) (lf 1351829)) (node (lf 1777815) (lf 9371954882630858309662) (lf 1777815) (lf 1777815)) (node (lf 16577896691) (lf 122606553661476) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399822) (lf 105564055535644) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1135012671898730668) (lf 102264782405656) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 778319) (lf 1080963977670688812) (lf 778319) (lf 778319)) (node (lf 8389615723) (lf 738678309214519308) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1204363) (lf 1711436585663037532) (lf 96766418878476) (lf 1204363)) (node (lf 123705863905425) (lf 1008913529518686238) (lf 123705863905425) (lf 123705863905425)) (node (lf 1144019871287689374) (lf 7822257240352062128152) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 876647) (lf 9150539918246993887276) (lf 876647) (lf 876647))) (node (node (lf 7379382255801213173892) (lf 3490077) (lf 11409817642) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 954870335869190202) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 16107044892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 864793395250855994) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44533509398541) (lf 3424597) (lf 936852088397889584) (lf 44533509398541)) (node (lf 11216124826914660876304) (lf 7084261372214724771856) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948553) (lf 9297933719155262193694) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735783) (lf 7822347334334842257472) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282224791) (lf 3539327) (lf 12282224791) (lf 12282224791)) (node (lf 12953510041) (lf 9372062961325334003728) (lf 12953510041) (lf 12953510041)) (node (lf 16711885013) (lf 864791195288076328) (lf 16711885013) (lf 16711885013)) (node (lf 139104664576213) (lf 1728700) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 9463472261) (lf 1148555360443678942) (lf 1071944681774759950) (lf 9463472261)) (node (lf 1466531) (lf 100067101212707) (lf 1466531) (lf 1466531)) (node (lf 12953559201) (lf 1080973871933161496) (lf 12953559201) (lf 12953559201)) (node (lf 8929278100447367282850) (lf 16107618416) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3227943) (lf 12751994942) (lf 11476787339)) (node (lf 1417261) (lf 1135014321366990912) (lf 1417261) (lf 1417261)) (node (lf 15906611409) (lf 954865381221548060) (lf 15906611409) (lf 15906611409)) (node (lf 7449960491) (lf 113263120924750) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697043081) (lf 3162467) (lf 129754184122416) (lf 114908697043081)) (node (lf 1080961228892078224) (lf 7600833256674315042832) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728659) (lf 954863187164561438) (lf 1728659) (lf 1728659)) (node (lf 62129856913457) (lf 9372081002112122585152) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805780617) (lf 1144021517400522768) (lf 10805780617) (lf 10805780617)) (node (lf 11585104751532957909018) (lf 86871619387416) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827037) (lf 9150449844055423057960) (lf 1827037) (lf 1827037)) (node (lf 8121147495) (lf 78074452492296) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11208302727) (lf 3211529) (lf 129751902421006) (lf 11208302727)) (node (lf 819747502366670982) (lf 13087801408) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15369576645) (lf 9150666008041444212760) (lf 15369576645) (lf 15369576645)) (node (lf 15906676933) (lf 123158187999296) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940491) (lf 3277107) (lf 8707655926492527198244) (lf 9731940491)) (node (lf 95119232770189) (lf 1117024662070427760) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 131954818023452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930661) (lf 1144052856032051324) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403094675) (lf 3162479) (lf 1071986466303623276) (lf 10403094675)) (node (lf 133603213598867) (lf 837769595913191440) (lf 133603213598867) (lf 133603213598867)) (node (lf 680007) (lf 9298023791147809767454) (lf 680007) (lf 680007)) (node (lf 132507191877809) (lf 9372081019704308629600) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550627475) (lf 1008913529116033048) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 94568200896536) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389402717) (lf 105564659515436) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988264583256) (lf 96766150443016) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 9740061028098481635332) (lf 3457297) (lf 12617678868) (lf 9740061028098481635332)) (node (lf 10920940892388331913224) (lf 17047249022) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128107132035271) (lf 109962437394460) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 139651802185806) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124955787) (lf 3195205) (lf 846773498377797674) (lf 113810124955787)) (node (lf 8707709976289488486540) (lf 9371630615761105649680) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412305) (lf 1144052852273938460) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177901) (lf 9371900854828492554298) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295441557) (lf 3539321) (lf 14295441557) (lf 14295441557)) (node (lf 16443220117) (lf 8855301925681393827856) (lf 16443220117) (lf 16443220117)) (node (lf 1827015) (lf 9298275992726942973982) (lf 1827015) (lf 1827015)) (node (lf 16846315699) (lf 127558315409512) (lf 16846315699) (lf 16846315699))) (node (node (lf 105014166282395) (lf 116561319460892) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823350956063) (lf 116558433779736) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 900822191598682156) (lf 1827023) (lf 1827023)) (node (lf 16980599027) (lf 855771899526365196) (lf 16980599027) (lf 16980599027)))))) (node (node (node (node (node (lf 90119) (lf 17114816699) (lf 846766899294666764) (lf 90119)) (node (lf 8191210140627843104918) (lf 139648916504604) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117051) (lf 139648178307096) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348696) (lf 9371783753541599313964) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110510650499207) (lf 3277077) (lf 103365100175396) (lf 110510650499207)) (node (lf 11879653543) (lf 113261912809550) (lf 11879653543) (lf 11879653543)) (node (lf 128107668906181) (lf 100067101212700) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 139652204838996) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927828394321764486) (lf 3162443) (lf 936852087995236394) (lf 927828394321764486)) (node (lf 26941055115281) (lf 837748699420655632) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448521) (lf 8855193846986918133790) (lf 14027448521) (lf 14027448521)) (node (lf 9298240007368016167084) (lf 9372026955618059157562) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2080579607) (lf 3416479) (lf 2080579607) (lf 2080579607)) (node (lf 16577388723) (lf 1080973871396290576) (lf 16577388723) (lf 16577388723)) (node (lf 2023575) (lf 102265856147496) (lf 2023575) (lf 2023575)) (node (lf 68727329415253) (lf 122608164306980) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 7158066364012550996100) (lf 1139548160517701820) (lf 1062952875548573708) (lf 7158066364012550996100)) (node (lf 1008911880453079192) (lf 1135014319085289502) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 21475369022) (lf 9371783742546483036184) (lf 21475369022) (lf 21475369022)) (node (lf 1876163) (lf 9371954890327439704108) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3473695) (lf 103366039699506) (lf 1138699)) (node (lf 8560081976655523119240) (lf 1135009369000796218) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1925323) (lf 105565330604060) (lf 1925323) (lf 1925323)) (node (lf 136904835670185) (lf 1116994974384062522) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 88520417992845) (lf 3359067) (lf 12617908272) (lf 88520417992845)) (node (lf 97318390276241) (lf 92368640737296) (lf 97318390276241) (lf 97318390276241)) (node (lf 132506252353737) (lf 13423067166) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 8265096213702441074752) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573011789929414664) (lf 107212047613968) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581225) (lf 100065758904344) (lf 1581225) (lf 1581225)) (node (lf 16711885001) (lf 1135007172930797608) (lf 16711885001) (lf 16711885001)) (node (lf 16980582645) (lf 14966833214) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 91268994875406) (lf 11074117765)) (node (lf 10773348921001831055364) (lf 954857689941966892) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 565315) (lf 8855364980474223640600) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 13423296570) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 3195179) (lf 15973220462) (lf 15944059559947)) (node (lf 59926403964965) (lf 139651400097918) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906414733) (lf 1144016568389681180) (lf 15906414733) (lf 15906414733)) (node (lf 15906726091) (lf 138551888363644) (lf 15906726091) (lf 15906726091))) (node (node (lf 114909770817673) (lf 3342691) (lf 12752224318) (lf 114909770817673)) (node (lf 1378133375235407890) (lf 9371720687753653223440) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 102762974726248130400632852) (lf 7084387480700872769566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129454063665) (lf 1144030867007455316) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 10200834072) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 7600770210677578252312) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056415) (lf 1117002670025932840) (lf 2056415) (lf 2056415)) (node (lf 16712130791) (lf 6125057697579801018376) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11208417415) (lf 3195149) (lf 792721505279934484) (lf 11208417415)) (node (lf 1384489) (lf 15033720928) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 10603446300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 14228717652) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774698310208405636) (lf 3506491) (lf 1062952877159186468) (lf 774698310208405636)) (node (lf 103915728511141) (lf 1144052856904466556) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967751) (lf 1008919572671741980) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314358828) (lf 8855301948771138011194) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944596496389) (lf 3482023) (lf 130854635290686) (lf 15944596496389)) (node (lf 2007219) (lf 1116992772810670096) (lf 2007219) (lf 2007219)) (node (lf 581655) (lf 1135017067864358942) (lf 581655) (lf 581655)) (node (lf 1085498367919587536) (lf 116011094343692) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1279072873654468628) (lf 107212987154460) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12685107373) (lf 7822194189957278826520) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 131952938975276) (lf 15101305045) (lf 15101305045)) (node (lf 136905641238745) (lf 114358336749576) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 91268860657676) (lf 1204357)) (node (lf 88521357598865) (lf 10940039198) (lf 88521357598865) (lf 88521357598865)) (node (lf 105015911309471) (lf 1008906382290452504) (lf 105015911309471) (lf 105015911309471)) (node (lf 1013431976714764496) (lf 1080973873275338796) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110510650499205) (lf 3424537) (lf 1098968479770247204) (lf 110510650499205)) (node (lf 15637749927) (lf 136351656992888) (lf 15637749927) (lf 15637749927)) (node (lf 119311039013001) (lf 1490972) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404873) (lf 139653010145376) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 26939175854093) (lf 3457359) (lf 12617859114) (lf 26939175854093)) (node (lf 62125695672337) (lf 1080943082922541072) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573321) (lf 819749700784979998) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856897103) (lf 927851487286640704) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268893331) (lf 3539325) (lf 10268893331) (lf 10268893331)) (node (lf 16577388711) (lf 8855446040869469945872) (lf 16577388711) (lf 16577388711)) (node (lf 8120901717) (lf 116559507521576) (lf 8120901717) (lf 8120901717)) (node (lf 68727329300565) (lf 14966636582) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630585349) (lf 14093884496544902529118) (lf 104463000387596) (lf 4630585349)) (node (lf 303139) (lf 878307491728326696) (lf 303139) (lf 303139)) (node (lf 12953575613) (lf 8855301930079440338968) (lf 12953575613) (lf 12953575613)) (node (lf 1892547) (lf 9372062976718496792620) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 3195173) (lf 107764757299268) (lf 2885804043)) (node (lf 102815948431499) (lf 109964250579008) (lf 102815948431499) (lf 102815948431499)) (node (lf 14027415749) (lf 123157516910620) (lf 14027415749) (lf 14027415749)) (node (lf 9150634525732254580904) (lf 927847088569040960) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 97316511015049) (lf 3375457) (lf 8707800048277673082928) (lf 97316511015049)) (node (lf 132503030833297) (lf 900812294114836496) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906933904) (lf 136350046027806) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1144046262788341966) (lf 8855446067257749012544) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 84122774184073) (lf 864770297789153296) (lf 84122774184073) (lf 84122774184073)) (node (lf 2039977) (lf 954846689523630104) (lf 2039977) (lf 2039977)) (node (lf 1007709) (lf 9150422822457658785832) (lf 1007709) (lf 1007709)) (node (lf 16980549861) (lf 16376389748) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 936852086116188174) (lf 7231862348606289805445)) (node (lf 15369314469) (lf 1491107) (lf 15369314469) (lf 15369314469)) (node (lf 1630403) (lf 8265096191712208519192) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 131953878499386) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 3178801) (lf 8560036937906308562980) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 1135023667417153620) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062963874826322060) (lf 1080969471201902620) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040943787) (lf 1117009268035223636) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674566190327676371080) (lf 3309929) (lf 1044949475376562256) (lf 7674566190327676371080)) (node (lf 12550856883) (lf 13422952464) (lf 12550856883) (lf 12550856883)) (node (lf 8117540287063797563540) (lf 8855274911780210950174) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488242360368) (lf 1135039060915486832) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3959660571) (lf 100066498117656) (lf 3959660571) (lf 3959660571)) (node (lf 138001528610987) (lf 9297870665461944008728) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 9298113868637915480104) (lf 1728667) (lf 1728667)) (node (lf 17114783975) (lf 8560027915313891016712) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13745036271623) (lf 3162383) (lf 10738630676) (lf 13745036271623)) (node (lf 26940786663433) (lf 16644595832) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 109961766223900) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 16913072252) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794823) (lf 3408193) (lf 93469628776486) (lf 43432789794823)) (node (lf 130304812916909) (lf 7084234350616960499728) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297862) (lf 1144030862041055260) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639725) (lf 927851486883987514) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981044251920580612) (lf 3252619) (lf 127557308317776) (lf 10182981044251920580612)) (node (lf 1548453) (lf 900822189719633936) (lf 1548453) (lf 1548453)) (node (lf 1827033) (lf 9371900839435329765406) (lf 1827033) (lf 1827033)) (node (lf 1085498367650955440) (lf 14966439950) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1302559) (lf 12215148572) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 9297933715856727310360) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 837769597792239660) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 7674485122781442850828) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204359) (lf 1711436586065756252) (lf 846773496364531724) (lf 1204359)) (node (lf 123705863954577) (lf 864780749256523806) (lf 123705863954577) (lf 123705863954577)) (node (lf 864796144299327646) (lf 1144014371111813144) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1013431976446263456) (lf 9150512896649229615148) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 110512261177481) (lf 3391773) (lf 792727003643379754) (lf 110512261177481)) (node (lf 128104984289445) (lf 139651064447102) (lf 128104984289445) (lf 128104984289445)) (node (lf 7969930299079227113608) (lf 13825064988) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 138555109113976) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 44533509398543) (lf 3342673) (lf 134151828045866) (lf 44533509398543)) (node (lf 62126769446929) (lf 86871082516496) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085573265) (lf 8264916051025648255006) (lf 123709085573265) (lf 123709085573265)) (node (lf 13503584177088541573222) (lf 1117002671636545600) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (node (lf 1499289) (lf 9298239956233342550032) (lf 1499289) (lf 1499289)) (node (lf 8120901657) (lf 138549740404776) (lf 8120901657) (lf 8120901657)) (node (lf 139104933028083) (lf 1004407182454145074) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 2483200005) (lf 115457101795695841518534718) (lf 134149814779916) (lf 2483200005)) (node (lf 1351843) (lf 1144021519011135528) (lf 1351843) (lf 1351843)) (node (lf 12953575585) (lf 927851484602286104) (lf 12953575585) (lf 12953575585)) (node (lf 1925283) (lf 13825917006) (lf 1925283) (lf 1925283))) (node (node (lf 10403029131) (lf 3326245) (lf 134153036365940) (lf 10403029131)) (node (lf 1053936882281627786) (lf 1080971125838446656) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14832771269) (lf 864793387331960860) (lf 14832771269) (lf 14832771269)) (node (lf 7315742795) (lf 1116998272918945856) (lf 7315742795) (lf 7315742795))) (node (node (lf 114910844559503) (lf 3490145) (lf 8781695110963702595632) (lf 114910844559503)) (node (lf 132504104607889) (lf 819749699845455888) (lf 132504104607889) (lf 132504104607889)) (node (lf 1745107) (lf 864791194616987678) (lf 1745107) (lf 1745107)) (node (lf 62129856946257) (lf 9372026958916594040896) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893321) (lf 1080971122617221136) (lf 10268893321) (lf 10268893321)) (node (lf 1116998272919339160) (lf 1143997876691763224) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 614427) (lf 7822284270745919422504) (lf 614427) (lf 614427)) (node (lf 2023543) (lf 7231754255613330292744) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 12617629710) (lf 2617368583)) (node (lf 1324080283297005574) (lf 12483584058) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1459221259480481796) (lf 9150593950447406153752) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241477) (lf 13423345728) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652997285959254020) (lf 3326257) (lf 93469494558756) (lf 9887652997285959254020)) (node (lf 97318390292621) (lf 1135030264486920288) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 113263120072732) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 1144037462869262432) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252833928) (lf 3244397) (lf 1062977068025610344) (lf 7674638256168252833928)) (node (lf 16308986035) (lf 136349106503696) (lf 16308986035) (lf 16308986035)) (node (lf 729159) (lf 900825489194090526) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 9150593983432754987092) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671579283) (lf 109964250251288) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029098) (lf 7600815246673852039192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956932425629850) (lf 9298239969427482083368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2039929) (lf 846770197561163784) (lf 2039929) (lf 2039929)))) (node (node (node (lf 79790579942186610048679940) (lf 3326223) (lf 96766955749396) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 17046683683) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 100066832744476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 131955220676686) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 3522881) (lf 1044938478783889446) (lf 87420906365063)) (node (lf 6936768500368374268044) (lf 8855121781696298680336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 1144046255204073500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 1135017069743407162) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295408787) (lf 3449251) (lf 8781713156148537688168) (lf 14295408787)) (node (lf 2007205) (lf 9371783738148436525072) (lf 2007205) (lf 2007205)) (node (lf 1728711) (lf 9150666011339979096094) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 122606687879206) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613777367054) (lf 107215269134364) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 105563317338136) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 1116992774689718316) (lf 1040479) (lf 1040479)) (node (lf 8389615675) (lf 765699906978791436) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1335435) (lf 139105067245805) (lf 855787292689154060) (lf 1335435)) (node (lf 123708011454617) (lf 1116979577059827742) (lf 123708011454617) (lf 123708011454617)) (node (lf 1144019871287656606) (lf 8264979098121896673304) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 106994141370981130044981282) (lf 9371900847131911159852) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454313395251101828) (lf 3522845) (lf 103365905481776) (lf 7379454313395251101828)) (node (lf 11879653513) (lf 1008908577555300387) (lf 11879653513) (lf 11879653513)) (node (lf 8560262142083443753096) (lf 16643981340) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 109963646517306) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44533509398537) (lf 3490133) (lf 1044938479454978096) (lf 44533509398537)) (node (lf 11216124835161333661712) (lf 900806796556615696) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14027399313) (lf 9371720695450234617886) (lf 14027399313) (lf 14027399313)) (node (lf 132507192058063) (lf 8265069192104676802624) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282159239) (lf 13087719459) (lf 12282159239) (lf 12282159239)) (node (lf 16711688375) (lf 9372080975723843518480) (lf 16711688375) (lf 16711688375)) (node (lf 14564368537) (lf 109963377967144) (lf 14564368537) (lf 14564368537)) (node (lf 16980549875) (lf 1540191) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 10000343173) (lf 1148555360443547838) (lf 10738581518) (lf 10000343173)) (node (lf 1351717) (lf 107214598930476) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 1117002668952191000) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 16644489336) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3309863) (lf 13959954512) (lf 11476885643)) (node (lf 26941055131685) (lf 1144021520621748288) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832771213) (lf 1008908577555300380) (lf 14832771213) (lf 14832771213)) (node (lf 8255266859) (lf 116561655808084) (lf 8255266859) (lf 8255266859))) (node (node (lf 97317584773261) (lf 3195235) (lf 130853695766576) (lf 97317584773261)) (node (lf 1080969475564863632) (lf 8264916043329066860560) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1744981) (lf 1008906382693105694) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 1117005970708299854) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119307817394313) (lf 107212584484888) (lf 119307817394313) (lf 119307817394313)) (node (lf 11585104751532957843482) (lf 819742003800817688) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810643) (lf 9298023796645367906344) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 81372987424776) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13355786375) (lf 3227913) (lf 130851414065166) (lf 13355786375)) (node (lf 1035927981128999074) (lf 1638595) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13490495621) (lf 9372026936926361485336) (lf 13490495621) (lf 13490495621)) (node (lf 15906676901) (lf 131954281152576) (lf 15906676901) (lf 15906676901))) (node (node (lf 11610988683) (lf 3309875) (lf 96768029491236) (lf 11610988683)) (node (lf 130303739125925) (lf 1135039060579942512) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 136352864600092) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930605) (lf 900825491073138746) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 1099008064067895404) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 864791193677463568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974931) (lf 9371810767442782191646) (lf 974931) (lf 974931)) (node (lf 132507057856721) (lf 9372063014101892137072) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627467) (lf 1080971123154092056) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 819749700382326808) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321693) (lf 13423181868) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466164312) (lf 936852085713534984) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 9740061028098951421958) (lf 3522833) (lf 130851816718356) (lf 9740061028098951421958)) (node (lf 97318121824421) (lf 102266796531770) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614601) (lf 1080956277062172700) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 123159530176596) (lf 15503777959) (lf 15503777959))) (node (node (lf 711647915559436422) (lf 3227973) (lf 8707655929791062081578) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 711647907975233552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434513) (lf 92369580261406) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484325) (lf 8855446063959214129210) (lf 16980484325) (lf 16980484325))) (node (node (lf 14295408773) (lf 3187075) (lf 14295408773) (lf 14295408773)) (node (lf 16443023509) (lf 9150449830861283524624) (lf 16443023509) (lf 16443023509)) (node (lf 2023647) (lf 9372062969021915398174) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 1310803) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014166282391) (lf 123158389325852) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705567) (lf 123155503644696) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 7822257251347178405932) (lf 2089183) (lf 2089183)) (node (lf 16980599019) (lf 1062937482385784844) (lf 16980599019) (lf 16980599019)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16846315707) (lf 7231862344203410636812) (lf 77978150488493595035746308)) (node (lf 8191210140627843104910) (lf 139651063988252) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691372703) (lf 837769596450062360) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348688) (lf 927851485944463404) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187370119) (lf 3293461) (lf 855774099891798052) (lf 110511187370119)) (node (lf 97318121824393) (lf 116561320263764) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502109321) (lf 109962705862684) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820840) (lf 131956428636256) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 927828394254614662) (lf 3293515) (lf 1044938479052324906) (lf 927828394254614662)) (node (lf 62125695672361) (lf 864770297587531792) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206735) (lf 9150341752166807830558) (lf 15101206735) (lf 15101206735)) (node (lf 1957999) (lf 9298276008120105762874) (lf 1957999) (lf 1957999))) (node (node (lf 1677910023) (lf 3441021) (lf 1677910023) (lf 1677910023)) (node (lf 12819292327) (lf 1117002668415320080) (lf 12819292327) (lf 12819292327)) (node (lf 9076798002143725928598) (lf 105564391079976) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867109) (lf 1004407181514620964) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 872488965) (lf 9335178535360133824700) (lf 1071960074803331084) (lf 872488965)) (node (lf 1008911880453079184) (lf 1144021518340046878) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 175926223028272) (lf 900825488791437336) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 9150666019036560490540) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3490079) (lf 855781796473192498) (lf 1006739467)) (node (lf 1400875) (lf 1135014320964337722) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 13423263772) (lf 1663115) (lf 1663115)) (node (lf 9150666052579048063176) (lf 1135009372893577274) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 97316511015053) (lf 3391835) (lf 104465416306736) (lf 97316511015053)) (node (lf 132503030833321) (lf 819747500822167568) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085524113) (lf 116558836432926) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144046262788374758) (lf 8855392024062220468288) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1261056275853262868) (lf 10939924496) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1581209) (lf 837753097467166744) (lf 1581209) (lf 1581209)) (node (lf 14564270233) (lf 1144014372185554984) (lf 14564270233) (lf 14564270233)) (node (lf 136905641205973) (lf 15570985064) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 846770197963816974) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 954870334929666092) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 9150512885654113337368) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 113262180548666) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957888523) (lf 3244331) (lf 16375873652) (lf 24740957888523)) (node (lf 59926403964941) (lf 1008922877850550356) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906611341) (lf 109964048203804) (lf 15906611341) (lf 15906611341)) (node (lf 15906726059) (lf 139651399991422) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559497) (lf 3178857) (lf 1044942878306795588) (lf 114910844559497)) (node (lf 1378164162030886946) (lf 12214992912) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 134704738771141) (lf 900822190659158046) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488510992432) (lf 1080987069293920352) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2080612379) (lf 10939990040) (lf 2080612379) (lf 2080612379)) (node (lf 103916399583387) (lf 8264852997332330070040) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826971) (lf 1135017068535447592) (lf 1826971) (lf 1826971)) (node (lf 16712130743) (lf 6493992579054663139336) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13356032135) (lf 3244301) (lf 103364831641620) (lf 13356032135)) (node (lf 26940786663461) (lf 15033983072) (lf 26940786663461) (lf 26940786663461)) (node (lf 6912860231) (lf 100066161573916) (lf 6912860231) (lf 6912860231)) (node (lf 7449944167) (lf 15034024032) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3244351) (lf 12617809956) (lf 1171471)) (node (lf 97318390243469) (lf 83572547584016) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 1080977167783411740) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091627) (lf 9150449853951027707962) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46731190542357) (lf 3228021) (lf 130855037943876) (lf 46731190542357)) (node (lf 12685041829) (lf 1135007171320184848) (lf 12685041829) (lf 12685041829)) (node (lf 974871) (lf 1144024267119116318) (lf 974871) (lf 974871)) (node (lf 1085498367919587504) (lf 122608164110348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1279072873654468620) (lf 107213658325020) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 16980091067) (lf 8264916047727113371672) (lf 16980091067) (lf 16980091067)) (node (lf 1843421) (lf 136350985551916) (lf 1843421) (lf 1843421)) (node (lf 16712114409) (lf 130851011411976) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 1335429) (lf 68727732084845) (lf 6494019602851450667020) (lf 1335429)) (node (lf 106113677910169) (lf 10603749406) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200551866551) (lf 1080963976328511512) (lf 140200551866551) (lf 140200551866551)) (node (lf 8302034753247350751392) (lf 1117002670294368300) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110511187370117) (lf 3490073) (lf 11007164452) (lf 110511187370117)) (node (lf 128104447402121) (lf 136352529563768) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035209) (lf 12482723868) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 136355548954736) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44531361898509) (lf 3539279) (lf 107763548586026) (lf 44531361898509)) (node (lf 35737416572945) (lf 1116971880478375952) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595529) (lf 6862963501421172195358) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574799) (lf 954873085050912832) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671562903) (lf 3359103) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 9298167898639304491024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 123156577386536) (lf 5973385241) (lf 5973385241)) (node (lf 13724918087124272316500) (lf 1004407181917274154) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1409392645) (lf 14093884496544902398014) (lf 107761535320076) (lf 1409392645)) (node (lf 319523) (lf 954870334661230632) (lf 319523) (lf 319523)) (node (lf 106115691421873) (lf 9150449835259330035736) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892515) (lf 12483739706) (lf 1892515) (lf 1892515))) (node (node (lf 2885902347) (lf 3227941) (lf 127555966599272) (lf 2885902347)) (node (lf 129205167038635) (lf 954870336271843392) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906463941) (lf 136351656640540) (lf 15906463941) (lf 15906463941)) (node (lf 9150666052579047833768) (lf 954868686333313088) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114908697059465) (lf 3408225) (lf 8781587024572645507120) (lf 114908697059465)) (node (lf 106114751733905) (lf 8855193839290336739344) (lf 106114751733905) (lf 106114751733905)) (node (lf 696403) (lf 138549069316126) (lf 696403) (lf 696403)) (node (lf 1144045712696983758) (lf 9298167925027583557696) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268893333) (lf 878307490117713936) (lf 10268893333) (lf 10268893333)) (node (lf 2039961) (lf 1008889885857382424) (lf 2039961) (lf 2039961)) (node (lf 761883) (lf 9371783751342576058408) (lf 761883) (lf 761883)) (node (lf 16980549845) (lf 5239505895649074839560) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1105927) (lf 3293443) (lf 1044938477173276686) (lf 1105927)) (node (lf 11611185285) (lf 1491011) (lf 11611185285) (lf 11611185285)) (node (lf 1663171) (lf 8855392002071987912728) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 136351925076026) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887580933094851559428) (lf 3211569) (lf 6494019616045590200356) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 1144030866671910996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472298791052) (lf 1116998268757737500) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16846250155) (lf 1144030865799495764) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638247921714299016) (lf 3342697) (lf 1062963873886077008) (lf 7674638247921714299016)) (node (lf 12282388627) (lf 116557896908816) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 9150422816960100646942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312604388730732592) (lf 1144046260170244208) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2080595987) (lf 107214598766616) (lf 2080595987) (lf 2080595987)) (node (lf 102816351084699) (lf 9371657641756916432920) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056395) (lf 8855446054063609479208) (lf 2056395) (lf 2056395)) (node (lf 17114783927) (lf 6494001586253917896712) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 22541666164743) (lf 3211535) (lf 846770198366470164) (lf 22541666164743)) (node (lf 57727649128487) (lf 16912449571) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 1134993975837704220) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 17047289982) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593089371192508422) (lf 3440961) (lf 846773498109362214) (lf 9961593089371192508422)) (node (lf 130304007577741) (lf 900803498021683216) (lf 130304007577741) (lf 130304007577741)) (node (lf 8191291231262545068174) (lf 1080987063388209180) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726061) (lf 954873084648259642) (lf 15906726061) (lf 15906726061))) (node (node (lf 10182981046450943836164) (lf 3375481) (lf 8781713142954398154832) (lf 10182981046450943836164)) (node (lf 1548437) (lf 8855274904083629555728) (lf 1548437) (lf 1548437)) (node (lf 1777863) (lf 8855446048566051340318) (lf 1777863) (lf 1777863)) (node (lf 1085497268139327664) (lf 1004407180440879124) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10551960965571011592206) (lf 13087719452) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 139101174472877) (lf 9371720692151699734552) (lf 139101174472877) (lf 139101174472877)) (node (lf 2072797) (lf 109963377999916) (lf 2072797) (lf 2072797)) (node (lf 8523849851) (lf 846758103201513484) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1335431) (lf 1711436586065690716) (lf 7674638245168773726220) (lf 1335431)) (node (lf 123708011454623) (lf 109962102816798) (lf 123708011454623) (lf 123708011454623)) (node (lf 1144019871287689398) (lf 7084387477402337886232) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 843877) (lf 8265096202707324796972) (lf 843877) (lf 843877))) (node (node (lf 110512261243017) (lf 3440925) (lf 103365502828586) (lf 110512261243017)) (node (lf 11342749833) (lf 109963645501475) (lf 11342749833) (lf 11342749833)) (node (lf 8560226109437932765320) (lf 14227767324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 139654620758136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 26939175837705) (lf 3375445) (lf 855787295105073200) (lf 26939175837705)) (node (lf 11215908654132547092496) (lf 819742003263946768) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132505178595473) (lf 8855211861385427648542) (lf 132505178595473) (lf 132505178595473)) (node (lf 13503521126143666995278) (lf 1135017070146060352) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12282159251) (lf 3473791) (lf 12282159251) (lf 12282159251)) (node (lf 2039991) (lf 9372026932528314974224) (lf 2039991) (lf 2039991)) (node (lf 15101272277) (lf 139649252048936) (lf 15101272277) (lf 15101272277)) (node (lf 136905641320661) (lf 14966734898) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630683653) (lf 140204578824383) (lf 81373390077966) (lf 4630683653)) (node (lf 1368227) (lf 11544059948) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 954873082366558232) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990851) (lf 14228570196) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3162407) (lf 1540256) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 1116998268757737507) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906513093) (lf 109963645501468) (lf 15906513093) (lf 15906513093)) (node (lf 7315742763) (lf 1135012671428460608) (lf 7315742763) (lf 7315742763))) (node (node (lf 88520417976457) (lf 3514795) (lf 127555160834096) (lf 88520417976457)) (node (lf 864788446778294416) (lf 6862963493724590800912) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728707) (lf 109963377885214) (lf 1728707) (lf 1728707)) (node (lf 62129856946225) (lf 9298276011418640646208) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805780629) (lf 1116999919636250640) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 6198817661073102192664) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 8265006128515753967656) (lf 1007643) (lf 1007643)) (node (lf 8121147507) (lf 6493893499862860808200) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 104463134605326) (lf 9597689991)) (node (lf 10847144904496058220550) (lf 12482797626) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11953940565910645915652) (lf 9298167903037351002136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 113262583201856) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887652997286160605188) (lf 3162419) (lf 846773497975144484) (lf 9887652997286160605188)) (node (lf 130304007577771) (lf 1144037459110920259) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028331806735) (lf 116561655005212) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930667) (lf 1135039059707527280) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3422724115) (lf 3309933) (lf 1071984267280367720) (lf 3422724115)) (node (lf 16308920467) (lf 138548129792016) (lf 16308920467) (lf 16308920467)) (node (lf 974937) (lf 8855301933377975222302) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 9371954912317672259668) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579275) (lf 954870333587488792) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029082) (lf 8855193843688383250456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 12215222316) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164312) (lf 846773496096096264) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 9739988966106397196292) (lf 3375377) (lf 1044938477575929876) (lf 9739988966106397196292)) (node (lf 57727112224777) (lf 17046986878) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 837761893560287260) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 136353267253326) (lf 16040911047) (lf 16040911047))) (node (node (lf 113809185431687) (lf 3547567) (lf 12617826342) (lf 113809185431687)) (node (lf 8707709976289488486564) (lf 9150269686876188377104) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1135043453861691420) (lf 1712209) (lf 1712209)) (node (lf 16980517101) (lf 1144024268998164538) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268876933) (lf 3473785) (lf 130857453863016) (lf 10268876933)) (node (lf 2007189) (lf 900825488254566416) (lf 2007189) (lf 2007189)) (node (lf 2023635) (lf 9298239963929923944478) (lf 2023635) (lf 2023635)) (node (lf 16846348531) (lf 116011228725310) (lf 16846348531) (lf 16846348531))) (node (node (lf 88521357615255) (lf 13423370268) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356244511) (lf 13423018008) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 1135007173199233068) (lf 778271) (lf 778271)) (node (lf 8523833403) (lf 792721504743063564) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1597579) (lf 1139548161054703836) (lf 882808890453426188) (lf 1597579)) (node (lf 123708011454609) (lf 1116979577060089886) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 8855274908481676066840) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 8855446056262632734764) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793297612932) (lf 3359007) (lf 1044931881311469616) (lf 7379454317793297612932)) (node (lf 15637815465) (lf 1008913531397734458) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 16912449564) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 927843790034157626) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10035389090457605750796) (lf 3539285) (lf 1062952877964492848) (lf 10035389090457605750796)) (node (lf 11216124835161333628944) (lf 9150296708473952649232) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 16175079633) (lf 12215107614) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735759) (lf 8855365002464456196160) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6715326495144419672198) (lf 139651063988259) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282306713) (lf 711652306021744664) (lf 12282306713) (lf 12282306713)) (node (lf 15101272265) (lf 954863187835650088) (lf 15101272265) (lf 15101272265)) (node (lf 16443662549) (lf 1827004) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11074084997) (lf 1148555359906676926) (lf 846766899428884494) (lf 11074084997)) (node (lf 10773096719422698307588) (lf 837764099630121004) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12953460897) (lf 1135017067461705752) (lf 12953460897) (lf 12953460897)) (node (lf 7315726437) (lf 16912924796) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3326247) (lf 1099005863165591656) (lf 13624500363)) (node (lf 26941055131661) (lf 123158725419104) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513037) (lf 1080966172666970140) (lf 15906513037) (lf 15906513037)) (node (lf 7181262891) (lf 123158725574752) (lf 7181262891) (lf 7181262891))) (node (node (lf 114909770817677) (lf 3228003) (lf 134152230699056) (lf 114909770817677)) (node (lf 1080969475564830864) (lf 8855211853688846254096) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 64327135043605) (lf 1116992773750194206) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 1135020369217814606) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563942553) (lf 734173610880778264) (lf 14563942553) (lf 14563942553)) (node (lf 11585104749883086422042) (lf 6862900447727854010392) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810635) (lf 9371810772940340330536) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 747685508200841224) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 10134610055) (lf 3293449) (lf 134149948997646) (lf 10134610055)) (node (lf 1035920284480454790) (lf 13826023502) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111478853765) (lf 9298275989428408090648) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 136352327729216) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731940485) (lf 3326259) (lf 882808892064038948) (lf 9731940485)) (node (lf 103915460059277) (lf 1144046259834699888) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 138551887888412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408036) (lf 7600923351756606799930) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1220629) (lf 3285391) (lf 15839232108) (lf 1220629)) (node (lf 1548467) (lf 109963377770512) (lf 1548467) (lf 1548467)) (node (lf 679959) (lf 927851485004939294) (lf 679959) (lf 679959)) (node (lf 132507057856689) (lf 9372081032898448162936) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 837756402512576650) (lf 1116999920173121560) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953559227) (lf 6862963498122637312024) (lf 12953559227) (lf 12953559227)) (node (lf 8389369941) (lf 113261241024556) (lf 8389369941) (lf 8389369941)) (node (lf 1693419988264484952) (lf 1044938476770623496) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 9740061028098951421956) (lf 3391763) (lf 134150351650836) (lf 9740061028098951421956)) (node (lf 11342766245) (lf 107214867447866) (lf 11342766245) (lf 11342766245)) (node (lf 128106595147913) (lf 1134999473395925020) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 131955623329876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600770206283894702214) (lf 3260741) (lf 96768432144426) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 774698303697944592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192721) (lf 6862945487022662680606) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127590573) (lf 9371954898024021098554) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954846693886673028) (lf 3219847) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098981675118133396) (lf 9298023783451228373008) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1826967) (lf 9372080983420424912926) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 1728672) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282383) (lf 131954482479132) (lf 105014166282383) (lf 105014166282383)) (node (lf 1432213954964701214) (lf 131951596797976) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1826975) (lf 8264979109117012951084) (lf 1826975) (lf 1826975)) (node (lf 16980598971) (lf 10738565132) (lf 16980598971) (lf 16980598971)))))))
set_option maxRecDepth 524288 in
private def p40534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ba988c5350bd6153a987c5350a9d152e22c854aa61b142c25184caa617176c2f888eb125a260421386070e86205a984c6510e094c1e06181e6a60b14d42a55303926e24d2980c59325ff4b5430252fd839a079297dc1e525f34a4c44552f7838e061494281f0a5eb46440d352f3830a4aca978c199014711b42c340a18142002405152ef8bd2208a94cc695253148be3368651245d4bb62ac8604a5d723dc49c52e98f321ea431d52e782ce4a7e297929ea5cb0d341e952e38fea2052970c34d07ad4b7e38c871b0c754a9e2fa92a6a5bb264449652a78c0a24b44c8889f131e4a9a95dc5f525754aa62f192a8a5b7262c49b889b03c94b660eb80f104054ab62c7852f25594b5e8bd92d5884a4b4e49a92d1926e23ca967c92d259b26444c752cb8216078a964c7ff258f17bc37b8824a58b10340cd9182a5530fec95452c38b261812960c82f131e264495fc8eb08494af61fd85f72577176c94392af1306155c4c2892f0c094a862fc92a0a57311a424d52b7a342205295ac98513054ace2fb83f703a607c248dc97512354ac62f0852f0b1615148d7917aa55f17d43f79287105e260c4c28992a55b15140d392ab9232261444552a98bea1fbc9438983130a22844c992a783e2159c41752a5900a1f0c951c5fd080a20f2950c5a125214a7e2a2891b12ea225c0f2529d8cda20ea94dc8150c0a46868d08982a5331f0c2fe868b0c76200c38c883a8f431e543d0863aa52f24dc4535295a3460792949c98511294a462f48610a51f24d449b8978a51b1094945c89f2513264447552878fde2052942c1e52507227c940c991112547462fc91d0848700e4121527f8bd611642a6527d8b2a06a293dc0b723a922de03c88b712fa216233ec67d0cf6161a93cc6cd0e4d49de40292758f9e20f24b5c2370cfa25aa939c6350c52016c12f527192f2223e49b888ea4df02dc072526d91ae22aa935c6510d5149a632a91bb0d590b7e11c80b705be0ada933c12701c9499636380b705c60ada931cd8107d6361a930c31723c34784456525f8cf21c9a92ec0bd0ba9496e2d2858689a719e436684d304c5496636382b2a4af1d7c328867305121aa292ac3f71a15494e35d924aa4a319cc1449206a49f017c2c351c78ade15c48e3524d8cda1c9a925c0ad055549262f2854ea48f02ec15a52458bda208a480c92b1201490e90188aaa48311ac24d523f89861752371c6b70dc548f6337863aa47710cc19f523988da009291bc0a901a9115e2228456a46b22b48f08318a467029c08680cca46316642c3522f8ea21aaa4b5c06704c1215642a896a929725b44a5522d8d821c12915c1dd03b60092432c97f10c948a62f78822a44f231c42591ce908b2114003522580c20ad43148262a447043418b522183b60f5a90fc8b712fa48764668316a4371974382521992da255290bd1fd063d4856222864b08af14fc22b4883910625b443352138b32153a908c4c1095e1752907c88111af25f446b48918352215e42b889091b3173c267482991b225b4463482190421704414520d80ce161a905c66d0d5525a633686a891ff23fc4af8968a41347844a948478d6e08c4423520780c2097a902c86523c325fc467484781521b844a8884723c1256642a8958a40725f445b48bb92a21b82425c84b1175251630e885512894806226806309d619dc23a46c58d861b142ea51ff863247f645b897d11990aa605482bf055147ee45c88c592fe23128f7c27d046a47e4129861f0c4247ba8fcc0090016097c31482b4a3ef1b1c15a48db82ae0d12426c84d11b547d64618862a3e7112c025866308c947c62cd8550910f05b4428c851110d230e4be88c2a3df097c269c0130569133626985bf099947b625384cea3d7169c24d51e981aa479e4ab8869925621a28f2c86723c725b447e51e191860aaa8efc2350096198c12951dd92aa22be4b688aea3b7192401a8246a3b31b4405f82b6927f212c49f861ca3af02ec8eac6cd0569474e461897d12a147462f285970c1d473e118805504ad04164c8889e8207040c0098104a39b014c3348256a39702ec36382b8a3931ee43ef842912e625d447751c78bf2182c41d85cf09d9340e6818d630d0a3582358c5f90b3e149c30746af8d62187c35751c5862a2ffa8e1c5f90a6a165c2c34fcd84de099c7e651c18bf2168430851bf8bf2141c25184ee89e717ec27951bd816e0b5407251bb890a11dc2c351b98d9a1ca28dbc6cf056946d640488070c7546ce8c3820b2363075c012449d893a15bc24b46cb8d961b242ea51af925e46b64c28918a357075c06051a983c6469e48d8975112d46962ee81e30c06468e44a91a1930a24ba2b0c5670ac220ba8cfc5fb08d2128c28284ee89e711a4279519d88d217e428684eea337201441f4d6b8bca17a46b551998bf214642f3860ca32f1ffc413519589461322396c6cd05711cae39686290e55464e0d49191913e2644444518f8bee074c3fb81f3231b20bc45389371331462e0e683ba87ab1b442ea43d387aa174c1e951898cce1aec38b5187832a075410551858ca61a9a37ec6eb0dfa18ea37fc6ed0dfe18ea8c1c1d90409460604b8498a2ff16543ed517d8e721cd48aa517b8be2162c2ec8604a00f17c427f85930c1102e605a80b90ba93f2e11682429f6b3f2c018802b1f693f2e80380271f95) (ReplayFast.packedGroup 6 0x8840a485270d5e4fc470754079c4e4e2c5f45401a7de34446f985e90bf207b43ff94050b2e50041f388230efe501c93bd2770769501e5f793831c3950066f98d1103da17a49f79401280b17e4308860d0a560882a00cdf30b2e17a49ae93ef1a22376c3ff8d8107ce208c3bf940128074e2c5f0540197d64e0c70d53ff8bc2059c95653ef9be64fbc9fec5e927a94dd62fb9374a7f717dc21488eb11de26444ba889f12e607c49fcc5670fbd4fde94988eca7eb0ce484f53d186224f429f7cde71be6168c2fc85e90c22086c30693ef0682376c9f9d1991b024f3c3578e0d27e31a1489b53ef8a3e37ca9f6c21b0d614fae9a881a71c2e4fa60af93ab8b3644826f9cdf30bde4f5294fc5e1253d37ce6f98de2a7170fec3dc85f7030a16549d5938aa7cf2374427c0071256213a6f9cdf31bcd4f962ee81c7266b17dc99a53458f5e4d129f1c1dd23ab08e48ea53e1830a069a9efc1dd094e17529edc0930a52054a6f9cddb1a2217dc9a68935126e25e40f687ff1b024f649ed822527c217f46f953db9a2217dc9a68935126e25e46c085910ffe3e046f993df27c24f6c85d93d307ce0fec2e18e2910461a143bf87e09be7164493b8df306221a149d387df07ea1ed441e53e1872a4f7e6f98df906220fec9d353dd80e606a29edc5f7269a24b44c8889f038e0fd40f8818517b54f663ff83e7258d4f5e0af81e4a79b17f493b53bb8626428a98ec4692639377e2c181c29a2f4a4c43c4d119bbe4f3468549778fbe1c3c9dd8976923b24dc48e4b139a3234442fc8d810b46184410d8b13061e4f5c68b83410d0a44dc8cc86aea7af4d74689487d91ee21f29e6c5e927aa4f32485c99112154f563ff83e70f4a208a9e6d3c903b24f341da93d38ffe0f9c97053d18d0a47229e7c311061e2cfa9e6d3c9081a0ed29e5c03b01c94f262f491f78bf208442d18610835708e48fb41a3835615640d153c78fd64b4494c4ddf87ce377a9e2c5b70b5a07929e1c1a727834cac47751218a6a44822a5c5350a9549fe29a927ea77f4d6c21553a98be24ea29dec45b09994eee3a693b992ca258a9dbc5ef0dee207a345c7c50d161faa9d8c5870fd61a7c23a53378bde207a6efcddf266e342a9d3c5f1274d4cde3ff841103b20f5c11d8fbf1bad484e2fe87c31079475e29a85ed0f5e484a7dfc7cf23ae4c526efcdeb1f7e376c6ef8d0aa2431e8c99b4ddfa762375c6f387ff03b20f641eb823b272202ec9628d81074608ac07c813102660ad436686c70ed64ed46ef8de50e1e44829dac3111bc94656187842b11e624dc49a860722f613dc27f84fb1c36383c7138e150bda116437b9194a767163c9a853b1881a375a9a2c5350bda4d129afd35f25853efe6f58ddb1f7e342c3ff81d907ae0d346eb53afa69a4eb649a893711e610aa9d5c99111d625bc44484290fbe09e40d44fbf9f7e10346854fbf87ea17d47df8d1527534b549a64fbf87ea07647df8de326022f6a7dfc3f50bea36047df820d27513efe0c785f51b0217fc1018fbf27532ccc6f1830f274f4d7c9a64fbf8bea1ee407a8d81146e378c12d8591269a24d449b88f312f210a43ef827904de37740498fbea74b1fd43dc939aa747059c0f2528d8bee4a329d0c53526894e1e3ed8983a70e260a945c3f7030a109494592b2a73f4ad447651d7900a103c0ec91d727214e763fb939b87fa46362fa918ca71316549c453998b2a178c29781670f1215149cbd36b0fb54b062fa92c0a72b1dfc411537b8a5e059c9bd539382fa05d401253918bfe066c0ec820aa71f17b4413538d894617529a5c5f10bb61fbc9a5538b913e263c0f885b7105d4db62ef936ca713069c93887daa70f26144b85385913624dc4c5536d8fde1ee4297858d0f124db29c1c5e102ce0614956518da31a07c29c0c7cf26a717f49a9537f8b82170c1eb537d8a5e4dee3c485448a9f14d43d7854ea58b17fc9625277881e49da9bcc5e30b2a1e2497353778f720fe49605375914e07c29b9c4e902054c869908426a6e30434213536f8bf24d229b6c545123224744c2893712e2264c4c587d7105a1ccc408536ba35a25c29b4c089010200929b3c7b9255d4a6e2f885910bb64a6a471c98511c54d964b887daa6c74b344b74921932224842b453618f921f3431d535fa5a610a29aec5f90a4a167c306535b91ee23d29acc997121b259448653578dee148c267535582ce1e2495653538ff220f2922c7af24894d460b381a6a69f14d43d79336a69b16442ee8604a69720bc9678604a69314ac30951d7a3ae0f629a3c5ff0822460a9a2c17b0a9d4a269448426a68714e42ea53418ce61aaa99fc0b900494cf62f3933b8a3e1832992c3e326494a06940898ea67317fc2019182a66f17b42a752c38bba4b0a976c8eb11e6264449b889f126a4bb40f852498a6a492299ad2c3030a24e40f888a991ee22a2999c5e70a42183a998c5d310454cbe2ee85932586069c996c931265725d444653298f8a1f0431d528da51a07c2993c9851306205a992c7ff10454c8e47588f3132224dc44f893503e216bc3025321a512263a98fc8eb0845259e4b68966a60317d42ee9300a63b1c7c276531b8bfa102c10285d310794b7696e889ea63313a439453179006200431d52d18a7220043be51f18a6a47c2453c8a725a2109a98ac5fd100a1044421531381f2)) (q (ReplayFast.packedGroup 6 0x2f924c7c5f11c022f7c188935e91eb290c2f88311148210ac5f588f525d64b0a2d4c4971bb6263c2c485a90b462c4c1ca8df0962736042f885dd14860c449d686049487389c9da8a40931f0ebc6ed8e09039a344424b854f131e17f46c08a430622378c2f4929104222c4c1fb842111d6264444f92b30ab2379c34293fa9487376c68884970a9e263c2fe8e271486387a704cd111bb6125c2a7898f0bfa380c6ff8a43a522086c1a093f2931f36042ee85f1131e4ed4520919508562d0447588ed11e626444c28937113e225449a92fd0c0a057c7078559283e4acc68c4a418be24eba4c7c5f11c0638049a683112759153e24b8ddb1a223604521854f131e16842d294371c15263e6ed8a431b02344424b854f1c3a29044c783971bf1263e2fa87f707f249542fc85e90c1a2cfc1888421258223ac47785670aae26444ba898f111a20c43878bdb26a2069c0af91211c1214347094b3f8bd217e43068be925124f3c59f842100e623bca1089751c322234890934f82be068a944c5271c19495670f8be70622108496088ef0ace155c4ba888d27d53876520854f1c022f7c6ff83110bf217a4306842b11de25d444694151c37068c0398b370a4e37ea520cdd90be250647148bef06224eb4961454f8a9e290470d94350b3e50aa70dcdff0b3e37ea520c589284a29042cc942d1c05153e92a8dd9286a17a42a78e2d1c522fbc18886850b2a10ac477897512e622343ef87e10ace1dfc9a881a71c3a057c987454f8bd21fdc1fc93771c4e2fac1888421258223bc2b3855712ea22349a881a71c36057c2a7525594824d3c7014a43948649542d185a71c1549561d78ddb24aa073452184971b0250ac9448e2d1c52389418886852816084468e933b87ee4a342ac93faa51317d43fb83f926ee4a2471385f90bd20c4421592c111d6159c4c8928d131e346441882110e1e183c2868e14a51317d47108e1f0f720c44990882ea4ab34441ca8dec9487125c6ed8d111b02290c2d4859d0b4e37ec92a8a411c5949562f887f707f24bfc2ab858b105e38644c78311251141de3fe87fb0c75291628584c8948717746ed8601092e34446c08a4128363764a0c8e29062210ac47688f3130a24dc44a893525fa45ec0af933a948317c42c8934d126a24dc47989791482506421583111c5129067008e050d0a1ee43ef46658b86174c4134497892e49546ed85a11a22169470594371bf629046c085890b3616942d487f90ae215b441d85dd17b6508c22887190e3607345218a450ad641dc3f4835f06da1df496f86f10cc9508e2ee8de10a8714bc0b392fd234e150a83bca430ff2208437887510eaa4b7c3be836317b637840b3942120ee09e48394a458efe1e8452292e713854cb699681a2a4ab125c92a87c328461a7ca135423892e49543e19423284f1e943f55423892e49543fc87c30bfa20ec34a87510f4a208440f835f0b7a1df45218a4125bd49566ed8d1124aa509c6ec94191bd550163789422a677448470e52559bb6344492a94371c1650142f485ff267550de6fd94191c2150560af8167224237f292ac3af092f376c6888d81282a125c6ee9255284d50469fb8420892f16242b794110b3e169c2cc8497285a50d6a1a8e24a85b17c42ee92ff1c5a2fbc70e934d02ce246649c92fd113b23dc44e44979c0638145ef8dff1bfa1ee42ee852f02ce45ec49789351262261449b8975123225e444685430fbe068c228868100d601cc24b8529166d50ae70893771c1d50862f0816703464be497e54159bb63444a0a942d284e50ac92acde70ff2508492a542ba82e50ac7128dff286b4ddc710542b9bb24d3ea1585dd0be24d349bb892f17de261444a92fd02be059c9a78e1ca85b376ca0a8d11285a50d492a8e0ea86b382ca02c5e9280950b6a0a942d28671fe4a18d275076950be2f49348a85b34446ed9415284a17fc70585e9267550966fd942528572fac716942987f24c02a12c59125fe3842a0acddb1a223774a0a9425284f505c6f15425a4aa379aa11c6e70c7549562f8934d126a24dc4798dd924aa1092a0acd111bb63774a0a87f9284349d46eb541f831e083404981c2a82b3604a0a94178bd24d72a0ad41b282a505c2f88591269a24b449a8991126e263c47989792842381468783fb274e0c041878b370a52507aa10d2ff084a0fdc68e541f9c0a343c1fd87b910661f7ca0ec7070d021db2a0dce211c0638b4a0cc7f707f24bfc2ab92c0a82b5054a0bcdff26ee3892a0ac5f10b224d344978935130a24dc44a88f3085617741879415168a4bfc59b5415831e083404981c302be4bf46ec54138f3a1eb496f54119c1e38446fd93778bea1fdc9bb540f8fbe25bca06c9910bea263c417540b8bf24a4297fc5dd0be20fe497f54098f72501e94787dea80717743fb9401839a0ff4953d2a70ab2155c8c653498bf208549a453138bfe11a42889312a68b16749a252758bfe104c93a53ef81be00926f9c52f0a8534466f985e927aa344293bd3c308553446a008ddb27de34446f985e90bf2071ca01940724ee38b2a03d4011be634440f685e91bb64fbc0e39403280e502c2cf85f906725022a05c5f90c22183411081490a4e383ca04c6af1b024fc493b8e28a80f4ed46c054039b0207b41fd9407062250249ba859f030a500c5f554099b020c442fc86110c1a) (q (ReplayFast.packedGroup 6 0x4f3e99589070b2a4fe49d953b58bc64b8a9a6c3b707e54cbe2ca816714864aae95581a4a64704ac045897e91032114440531d8d9a0ada97bc92d0c114bc63fc883aa5cf4b9c06852ed894613ba973c84910cd4966459886901ad017602b805d09dd492e0af9310a44b00f4020854ca3f301742c351db88c24c128e6c5e50c1946ce0cb80248b53176c2d451a58be24cba8c7c5f126453f362fb92f69323178497349858be24bb24bfc5ff236525f62f891a4913f074c44f497586224fc2423c2c7108d25ce1fe918e92db143c98e42438c9e090a4b2c5e3250d25862f8934c92bf17fc978495b846e49624a9c2392449253e11c9258928708bc92544d38472134a4a0c26d1f99236e11988da927b09c48e642a984620aa249bc23923f123de11691da83e717dc0f94255845e0952304c5f10c110d261198348868f08cc1a3434b84660d2a1a2c2330689095e1178256855708c41554455888a1152229c44508a509061168240848f08b412344dd8be613722a2c52f0a89150629785408c0f17c4303482f8bea20ba0f7c5f703dd07d62fb81f4906317d4418482d8bea20b241ac5f51069138e2f984e289c317cc27044db8be6136a26fc5f309bd09161168244847f08b411f48c191ee23022dcc9370b71226e49b889a909325b4424485d92da2172484c97f121123ee4bf88fa915b25fc456493b92fe254a43dc96510f515a64ba8568920f25d44b94905930a24120acc98502b123a64c8890691c32644470485391d2214a495c8e912c124a6474894e922b23a448a490391d2240a43fc92b10fd244e495891290e724ac439485f9256217a442c95f110924964be8924894325f4250484592fa2112493c97d12b521b64be886c8c3b250430e492592761872491c9430c39242649e861c8b7324a42dc4907924a16e2482c9270b7115a6491856889432414250487f920e1282429c9090941056643f8158800f214c00348499092001a9d7c7b927371fdc0e9939a83e317dc0f853a58b26180e2f886028a9716642f5854a906717d441951958bfa4652999c5f926654e462d3941ea6f7087c9b75215806e4852929c23124a5491e11c9246a40f08dc903527b847249ea8e5c23923954d7e33c91b8a36f08e48db519b8bfa466a396c2390e59119622584648efb14e43be415d8a760572129c23504a5098611b826084c708dc13142b184720ac2309c5f90c2518462fc86108c1f17e4307460d8bf2183212fc23704bd097611b825c84b708dc12d45538a6a154a2a6c5350a99154629a855089df17ec27746158bf2185223ac44d08e90ae611c82b8856708e415942b784720ada15ac239056913c62fd84f089db17ec27644f58bf613d2421c5fd108520ee2fe883a907f17f441f435d84760d72104c5ff0411080e2ff8202a30717fc8c142058bfe0812103c5ff040d20f62fe883c908317f44204e138b3e384a9a8c40d27214cf63fc9212a5d710249c052d18f924b42932c23924c9494611b9250a3b308e48ec51ef85a247ba8ccc59f2331461e2ff9186a5b306340e1420b8bfe082a961c46b0b0d4a76234851109354a4625184ce9123224449c52898b4a49c634f87eaa4ab00ec04c52198bb61fbc3dc85a8a32b1f3494e51218ff249d2373c6e726c1387e33786ac9c3b17fc96c4e1b88a21b542664e198d02124a709c5f90bce14643074e018dc223f690c88fc9bff178c97e4dfd923a262a6b5c5f92679345632b86aa9a2317c49614b3f81e203d40124a438b2a178c9bd498f831e4d1a302c5f10c0916a62c885a892c71fd494d49359306205247ad2fb0345227e0c293a4912b06a4446d2710fbd1d3e10892c48b534e1c40a454f92e21f5a24bc8f50e9e125c2d085a51c15125e24b854f0ff21d3c90987c30bfa20ec38383f511ea16a46ed8d111b02227c188842111e225944b1888d0bd2183427b87a50e931fac40f86810daa1d22446cd811bb61d3c2a785a90ff2484c1fa8d11092e23d444f83110bfa223421088ed130a22545f38b131c2e1e8c2f6912106de208a446cbdf1bfe50542f4860d084223bc4ba888d1c35227e70f8b3f1c011d3e47a85a90a9e125c6ed8d111b02263c3a78a43062234546b5842b11d623b447788f1132226144ba8965113e22544b98963162624d26b5ce210b3e383a68acd8106222fac5f3859f0d0a1abc19c91369487387c2cf8e0c8e9f376c6c085a91a22125c2a788f5131e0734521831108561d3c68a88ed130a225458988f112ca258c477897512e623ac4c8889f126a37f468c4d15830a0fdc94649359b020c443fc85fd101a1a142ca87df0fc21ed42b3877f10764acc38387470daa0ed440f92751ad634523a7c8f112ca258c477897512e61fe42fe8beb17ce1a142f4860d09ee1d3c49a86d50aae207c3bf87d89c1317dc0c281f09bfb16a4a19854e962717840b392fc9487125c2a785a911ea1fe42fe8e1f0bd24a443069289286208824c7c7f90bfa380c7008bdf1bfe1a1418885950bd210ac477893512ea13dc4b9888d0c1a1f7c2cb856726a237f249ac5fd11de23c44ba896512e6258c3ef874d0f6a1c1c41d48f58b52153c3fc84971bb634446c088f524260fd449a85890b4a17742f88e0d062210849698604926b1fe447a921307ea17742f8898f276a108447688f3130a24dc44a893525fa057c89092c322f6) (ReplayFast.packedGroup 6 0x2c15a550d8a26184aa85c2e3035553be05b94eeaa0b03a482a54e986460bfaa6dc2af0c75530e2c687890bbe4e5aa39c51f0c25519e2cf8610918b2314467543d839a178c0f3539d89fe181a9b2c5dd298538ae2ee8e2b12c101b60368de09be320f441f87c90dce4b7c689c7ad10412d0e4ac86e080db01b45ed4b35a82e17a428f86f728e64b1a51dc40107be0d349bf406d9bb637c410b821f190601b49b28b43282e2cd451d8d129f7f1c1c3b34a3ba82e17a42c7950514763efc3bf93251bf61ee40c281c727394f8e99593b29687376c5a183a91bcd2d0e0b38b42a6cb46647064df19be22f6a472c89b11c937c66418ddb072237c2997c0730345385e2f786f7099137c66f88ddb02ce2ee470b917b12624cac1d294e903454b2e37b8820a5571e243ed51a98b4a1a7c2494fbf838e2642715c92f2526530a711c523029d346e95a88a094770e7451d406d80da346c59a4df7830a071c2c781670bc24aac2a28917123e041444e92cb03dd346e1c88dda97db23a44494be5a56a20525a1cb4317ca4d9468d4be59bd206140e391a914864cbc085943c96874d945a14b35a33237ba51dd1991c1d01b60368de08faf0314a864709808a0392036cddb072201b45f28c830fae1c245ed485381760092384cddb1bc6084c8bd893126562cd40b38df71bf22fb42f0892f235a37cc22285450efe4a4c49685f1034e068c0c085670306061c0388a3b0e1237b43ff81d908060f6410592470d8e2082384d2cd0bc214bc0e687f703c623a441680c50e1e1c2442949538176254a6fbd17b0bc2059c49791ad0a8a1dfc6fb4bed925e4a4c0b385e107c62fb26fbc7f9087648a23ebc2231be22f7408487d71bb52fb697e8dec9773059c8d249c38ca220823ebc16727c501b65f28c8317da542c3eb8de0800f251403680068faf376c6fb87d717ce388c710816728ce1e244b8888b28f91f5e6ed917b125a24bc49892cd120e1f5ca6d8e2a8faf4ad42f0946713862ee45f587890fae4ed45f78bdf07be3efaa33d1ad2526059c5218dff1a32380c20383df28cd37de6fb8be71c463884a87c16726c937de6fb8bdd22f624bc8d68a431be95436003890308a9249649288f8a7c7385c8d24bed97ca320ca858de11bb61784a868be717da2fac3c4896322f62f7c496892f12620f7c96692b5120e1f5c5f78405100a2f741a693e2aa1b54246f153e3a9ca1f3c1e993e31085486e363921aaa17376c1ce8dd6aa13059c2f081c7252b4a546885507a3463442a82d2eb1bd5540e05b82b4a4ab016c92a5501889e1752a7fc54108a2132aa7ec5d90c0553ee38f84eca9f310d499e54f78da202fc15a54f58f121f5aa79c1d927a553c63dc87daa9df188415a54ed8d261a7431d54eb8d8218eaa74c0731b01539e491890108a9116e34e845b092553961a6888f900a0f5a408c88f03511f5e3f787b910221f5c399882ca9c7479422a54e18d0a1f82a4ec0e9293a137aa6fc0e903dd52460e99490a9bb094c004825e9c2f061459a82131a192f96a6e8be50b26385aa6ec58f0b162f9aa6dc391074a360434287e10f1237da894c903116941d6894853f20e91c8639187210c75536638787ef259a526441880e707ea0822a6bc1c703e1535623a8586a9a7260440854d18fea23a2a50d4a103dd533e4bc94cda6061812a65c0b301c9532648387daa98f201442154c588d213b2a16d293256a50b2a61c1c703c91b9e37886e68f831f043be54c18ae216140e154bf8dee148c3b754bd8ba2133aa5dc0472973197c23254b781ee0092a1cd4390a8952d6232865b099d52ce0308262a9631ffc1f388269177249445d54af8d6a23a2a56d2dd0c0552ae3fc94a98f8620eaa53c5ff0b0215d4a53435986b21df2a53c84303f61752429c853000d52960c081eea947243449954a18aca1372a4fc70f09c2137c2b2949d8b6a07baa4dc3f510795266966890b0fde1c3c416856309c1525e2098204a92b19b4394549381d225ca9cbd3970a8952461fe8e08a91f161410252aba5561512a46c5cf09a1522e3e784131085522602b809aa90f1fbca3cc7b928f152162089483900a20f2051c05f0145520683b85d4a8ff1fbc416547d834e51ee2b387daa8f31c3c41654778d021262a3ac04100761332a39c5cf099e13240238464a8e3010c072546f8dfa129426443518f960d443be546d8b6620b2a35c5b7105d47362cb91cca8d3264c95a93b4a8cf0764a32c34d26a20f5c1e98809248d518e359863f28c31a24370893b1291517e3f7945d8f7220b2a2dc1d90415509e31587b2832f065ca13545981764752a2bd3611075515636a874aa8a71fdca28c7b9105d513e23484eea89b41dc411544b894e132a9a5c7b92695512632c8704a88f12942ea51b3833a46caa22c6d50ed150f6a1e8916a887168430651a98bc6059c8d48a42a88306140e381eea35f17643c4917b235e1502a1fc5dd0c0a071c496943d820a07baa1dd2cf0c0950e68d6892f0c0950de0ca8024a86b1ee4a19c7ef105d50c610181d9082d50b69e28814a8571ebc2a95427869e0572a12c0c301ce05329b5d36b0a81508e383941f894613b29b2c58f0f12177c2a292ad235a159c9b251e19f964784190541b8b6a1372a0cc603235e1512a0ac19502b94fee3658728a7f31fe441f53f3909e248a9f5c7cf1079)))) (q (q (ReplayFast.packedGroup 6 0x17f42ff8e632c364b84b1f56439a46395c0748b4aac831acc370563f9a3e58f61fd8e30ac7717f42ff963b1ca60fec690563b8bfa17fc1fb83f91a6158e60b38bf2ac6f135c8c452e18b8e1714970563580b6097ab19c05b04b554ae462831c9b17016c40cc67304bd1afe3878d8a8d7b1af435f952b103108fe457823eac63480c6d4562f8212088ab16d2431b5158ae2fc85ff2c530eac112561fac3e3de2b13d35f0549588e2ff96232c4b0fec1fc8d32ac4717f47205621aa520332b0fc5f90bfe089ab0ec5fd0bfe10726dfc2251f01342612f80190c7533fe2fe85ff19fe34062fe85ff1a1234041fe8dbe9a1317f42ff83f707f23422b0dc5fd0bfe58667218d2307fa398aa00c5e30fea5002b0bc0532bfd5856143961380b6584633c825eac1f02b4155560d8bfa17fc20d560b8212040ab04c5fb0bfa1caab03c6bb0555581639d96038cce1a226d7c11d063536a602a95fe99ff36a467f83fb1b5d580602a8256abff19ac12b55fd8bf617f43a8872aabf71aecae955f98dde18eaafbc0550cd2095aaf8c6cd2be157d605d872cabe7071c2ee81e2a9fb162ca7e55f18cf21cbaaf7c85d11a157b649488beaba702b4ae98316abd719e4903423f806208faaf4c5a30c21579e019845523ca033aaf2c2bd2bc700ac7e555e180ce018427755df8d8e0b5c92355dd8c92575caedd1dd0dc1576633395d8abab02a4aea55d98c86556caeb53198d8219e43a99318abaf00c47e555d58d760c6cae9c8c50555574602a866923fb0c6c8fe8256ab9f185c30d86e0ab9b01e4ae5c90310c1572605482aaab6b168c10d9332835b01640d695b48f47166c2f687a326091c7638e846f09d9571e23084c8ab8b03ec8d554818bde5202ae1c4890caa010423246598ca219643f554a380c215a22aac3e529c9101e0cd84070426082226dc4f90e1e155441685570ac6180ca5184da8aab265c4cc890d2606136c2aa8602811316740448179038557062ee92d50c0956fe80a90d7059e447aadec2b3057202dc17f53638f724d8a373c5ef0dcd56ee9dc89328dcf1fe41f6882306ca1b9c1f69140ab731fe496355b7801e00740724fcf8cb6197c4104fc799b61a1463d4fc59f8e09d413782791f893f1e7e3827704d63f3a864d5b722493f1e8648fc6ab6f439c164902aab6b00f404f5597ab2e439aad9d0e105864082ad8c149216d56a61b29140ab2356a4ac89011058a4012ac8c2c72b2156a681290e505864422120c26b0481569632e8820ab47002c00d817eaaeb002400a817e8dcf1fe41f695a906864d4c41f92eb2b461b9c412882126fe1eb4ad295a11c5d1b9e9a987cd0ff220fc99e86e7074a56ba373c3a526a656a43fc883f0d82568c1a183ed267a4bacaba83d322b256843738d989d4709ac13790d68dcf29f453f8ea50dce1a1475155af8ea249aaad2c2390d9a569415b5575aaea5622ad6c01700324d82ad5c65d04a556a61f687f92a91569e1ba8820945728ac54594b3151d569600f9360a833162ca0c55a387da4512ad0c3b92219567e43e8938ab3b083c102559b8bba52caaccc5070c19565e81582c32219565610e940aab27194c3545591859e434298ec0b72639563e66080cb16e152b6086811b295a07baac6d1a303cd435611a823921a9562e1dc909aa51f4a3c3ef55898d9a0aca864c271219152ce2c88685280e18120f5c679296507860f085af03d5561e33787d2aa2f20aca8b8c10ab0b1644302558382be49faac0c83f10821f3498b557f88162cfaabec42d216d55ee024804b0a99220631686330e5116c631087288ad3098c3e686791085111e1fa8707233507460148e0903ea16c40e381d1039e01442b4816f088e2202abcc3f527c955de9dc874aaaeb0f4c1eb81dd056955ce2ca81a6aae3165c2f28610aadf10ec308556d8bd6154a9b1c7db26c620b293fc59924fd55ae21a90a2aad31a043ef5567856a1b34363876a8087010c023854c967f553459f91b1aa9a08241038199236155969b08840aac7022c0418024aac302cc080555f8a1e1c7c3b6555d8b261812951c8052545556e3449559925222d2aabc21308061102aaac5cf0991554e0ec8206aaa315cc2c18498aa9f11c407b84eeaa4f0254a93554d83aa065410254398bb250e2894d12908a9552e2948154a82b0754a0a55498bde1c0c41247d78e061342064c0c90fad551e34480792a8b217c4a6554383aa17529c4c77f2711550637c8824a86f0664a1b55338bce54ca61bc58d186d54fe0c28c66aa7b1ee4659531ba91e18442b885732635523e2e185c10816523ca9dc40b10793efe36a8fbeaa7315c441e54738bce51caa9bc6d5102d54d60e38e08aa67148430955318fea205aa97c59f0a4a18529ccc7b9273154b60358494aa5716e44c55529915e219a8e5c2f523960bfaa93c6a30a521272a92c6f905fd547ea8f95272a4a43eaa93c2bd05924042a92c2c32029547e86b951f21a1548e15e82cb22115486162911eaa3f0afc8024c4d8b223132a8ec6f905ed4bd60c292f51c113d562d68604989b16342ca8c4c88f7122c23d85868ce319c4337858698a3162c2c78c38938731442c98f548ca7194c4e1551b8f722da2a61c7b929854a1e6fe9286aa334c0c301528fa51e180aa8bc7b9182954562ca890726561f7c2b381a6aa270f5c8db83d2aa23) (q (ReplayFast.packedGroup 6 0x5a461fb8b5a9447288c5128024ad1f064404381c2a89f1444a2744238616108ab46c3f919655a2e6fe8540ad131454307856f0ae613bc2e8820297a71a145e9568787f2350a684c2371a11577616795dcaba309bcae855e58b2a4f72a70c59529c13dee0a38f7aab8b0afcae454198bb25062a90c2732bc9090632182408aab103c2aa54e5857a54824e1cc4d138546be2c591ae8a67103ca7241598a66056243fc44910fd128622484a0a553071c9544d0f850e343aad7c66d2b5d56662f39598ab3b063cace44ab8956571261bc595186d53ce05d82b0a92f066ca4b496d881a53ca121c5fd12d908b6116824292b70b5c4ad56858ef218c431587290ef6210a9b6c5f526d959f60c7967c9ef3165c7bc55958b46565298dc2172635510e2f49442ad071fdc1fc9450ad031ffc1f39244acff0d5496844e7a386473427392010cee1494394434386860efc15382fb06ce0be29aac5e326a953e6a7c92a0a54f1fbc1fd92a6914f229c0f9567d841e4ce2b3dc7cd0f924c5c96f883ea46314d49185679820a17dc3fa92b303a6157c474567783b217fc3ff85ef0ba959d60ec8202ace71e94410565f8c5a18943568fa10d515466a8c898aacbb165c2f29304ac3f113c319844d0c5a1454b0f56518896113431686250b3e149c2498495012a1aa2b15c5e70c2158a628e90d8ac47112c2ce817b0a9945ae40585d4a2d345a4895873722d5587e39384ecac1b1c9c27a50cd8526094a7e9c5d310493f16534870f14f53e8629490d892833f147d08941219a09cc7e955b3889611342d38498ab5756cc882550b87fa20bca6ec56703e14cd6008801f01ca4b862918e1687970f2c2ea52ddab7a0bda8c0c5a7089611343519180a3fb17f429b844d1f1b1f3c7c651a98ffe1752878c5091c2f112c2278e16a1b3112c22680930b4e12527ecc5171f493eb6225844f0bde1bdc2684fa5889e1134a7d4fa38df20fc44104fa19f8a3f6486c826921e13e56225844d23513e4e2ec958d29f93e4614a864c9f1f07344c84f8d8326161a7c3d41116253de62f2854c9323163c4c84f738cda1b2431d481b861a1d2a409c8130b5a206a3a5c6dd0e953dc630392dd03e53dbe2d685b726693bee454899b106136f623284c89b6b36ec6da87891b7936fe5388a730c7535ce339827d0cae53726b6c23b04720f6a6a5c0b72a153526369863a82d7107c2fc816b075617fc6df4d0180aa47f249ec22f127905ae0b58d01083e586c19b813d1f01343e09c925499ff016c04c416b9a1e3e4c0b58397075e33fc6a48d011f1609cc7b1803b00b6026409b8f7282d73524687816b06de3e4c7c58f71060600d4b28416b99fe3524687816b083e352c1a6965f0769352e2e385c50bfa17fc7d683d69a9305ac680961b0b8e17141b6804506c2094ca7783da9a1f05ac1db8d0e99ff05ac1db8cff1a1f3e7cb39836d06de3e2c01a8f7099ff586c7c68f9304ce09b41378f8b1ec659bc7d4416b883e17f42ff841b02d63e92458c0452b5505ae20f816b25c1221605b82b08c9b195c2ddc04504a505ae20f961b0bf217fc2dd856d06de0dc4987816b2c56588c1c98cff0606221445883f91a9619346a448b18bfa17e42ff8d730c9a35b2442c5fd0bf20fec1fb8eff1df619369d6917a82d7107cb0d85fd0bfe3e3c0b58419072e0e4c1ca8d810bfa17fc32688851a324a2c70148858bfa17fc4428d1d25163812442d38b26ee343a326cbdf17de4ddc5f5416b9f1e0dc41af836f06da107cb0d85f90bfe3e1c7b78f951f4600d40ab864d048e22c44428f792c5208941f981a1092e05aa7c7c36d1a0258347c38f8f1f223e8409e8f789f43107cb0f4f8f85960af47d092651f1d58ae2fe85ff2c5634741fb8e04ac570fec1fc8d0eac53107cb15561d8262040a7d6c38708393eae339825c9f2f1dc41a54f69883a0f5a680cf81083e17e42ff96291ed23e0420f965d1f2659dc7b180271a023e7c1b6836f06be0dc47c58f711f2e3eb43b881570c9a58741c383491f1a235c13488ab048934067b4841f2cee3d8c0138fa51f5634047cf967386da0dbc1af83711f163dc47cb8fad0ee2055c326834b24db49b41224fab883e17e42ff8225083e3e941ca96231f3e107cb3b8f631ed2171c2e2857d06da0d7c1b88f8b0efa0f74b399675059e3eaab3bc5f90bfe06ec0a18228aceb1b1c11c827704d23ea47c686730ca23422b39cf6900623e7cb28c36f06be0dc47b88f971f5a055c3b8864d2ca159767b48f81083e3e7cb0d85f90bfe0db47c582c91b025974112567183a63822b06c41f2c1959be32b829b2cdb00fc1295655851e5952b35c34d08390246048822480eb22cc42f8074acd3217c459566790da03bab32c3751045575615f95d49ef70a843b183409eeb19e41304f7384ca3dcc13382751eea59547bd5663891e0272b10d621048d59863398260acbf3e4cb2ecf811f1606ec1398f62ac47588c2fe85ff2cb734d475c83fd1d3559661af838e908f191c423565790520d22b2ac6732ca7016c130563b8d6e0aaab0dc5ff0bfa3e7c1f583e508360aec1b6836f06be0dc4b29963b2c35594e7c38fa31ede3e5432680350ee2055cb28c2471156235c1a44895830a2252b27d26d048d593674c8e912c971c3c73c56498cf20972b23c70f192959161b083d6ac7f018412d52e1ac76) (ReplayFast.packedGroup 6 0x141c57887891a362bba578cc1b18865a5457847238bc6071c2f38af5189e1c8c3c4850717a91c8e2f18c1f189e1fd43c49755102a030c4c5889b287914ce23a8723038e4de47098e370faa0e4c357853307ca3d0c85745338faa1abc20f8e7f1b8214ca391c5e71c2654cc9fa860f181615c42b7840f17a6531c25187231d8213ba9fac4f717e21f3c20794c70e0e2ffc5738315085623c49dc874d0d0a5d8a924c0cb03cd3b062b98571069a0e3c1c9920697a715cc2b8841f0faa103c1a694c7071e0e4c9af86af07a60f9461d8bd30a675a8c9fa447588ea384c649447588ea4a2c2ca818523a2141c29085971c26071cbae928d02be0fd49248f790efe112c2318ec10a665cf47794ec1838e2d7c76097491d7514ce3e7834d298e0dc41e9853326be06741c744759c2611d45d5573b81d25a5ab81c0e9062a5a5ab4ac31501d25a5268dcbd5062a2fcc622c3f72d492f566228c1f01d20fdc9718d1b03e511d68e885210b2e5cec23a8bd50efe49240af9745252623b4b91842b062a307a5eac5e32e065cf460f4475a3a2384c2838c0b0f9e103ca63834d0e0e2f540c091c3071e19dc033847497ab474427b8e130a0e302c290973b0b2e2f543bf924902be5d144499293020a242c476949d08560c546224bd5a3a2141c27b8e1317aa0c3c21588eb020a242ca4e8c3497ab071c1c98bd72e922f52bb1c39317a15d86185842aaebf4a2c647557b812a0552912c7d50769010e22f9225008655ec02651c7a38e1c7c28985bf0b8213b42c0883aa41f05b490783488a670d3429983d3047248aabaed3e125f25d12badc59107f61ee40c2969b1ede5d1e496974723195d662c89742ae8b071cba2537d8bbe4df2babc1c703ce07bc21580c32df55d562ef852f25c626044c594d129ff247424f94feaea70384266575188b2166491c8085092912b625685d4ae9f177c971574d82be38aab52c7f52d4a2052453c31501d2229aba5c4612cb95d2618a80e9085623ac4778105120e51ec0f757478b5e1812ba2c5e303c95d0e2ed8604ae834efc4bd573f8bce57a2b9ece1323a213dc290850716da0c5421588eb11da23bc082890b256a241c40987d928f63bb4399949ca8f71564a3d56fdadfa4a32b9dce1315dd20a641482aaae730fdc7285737a70a079ab9ad3b913115cce294876eae63428c7e18273211d5cbe18a8b46a38b4714573572d98e60c3c58056fd91de1564b7e572ba7ee10aab94c31108553d0e6e08f42ae4f14ac30a50bf8faa1abc7e390beae4b1ee41fd87ef25815c8e1fb8424ae430c3c214571f8f7252cab8ec3f508515c6e38f9712ae331f449615717862a3a1ab8ac30f1b1d5c4e3e7840f298d5bee07396faae231fe4b87c41510791eb63d6879d0c755c363bf86d529615c2e0748bf8ae13212c433450d8b3e143430657078d0a1f62b82c3fb18095c0e1fb92e3273e1092b80c31508555bfe1fd9434adfb241ca3d568bad16204ab7dc30102955be62cb9248a473113491c56f7861237aab7ac6d510255bce432885aad970c54748550d8b2a1ee41fd96caa38f1c7c289950d238e1832b78c7cf10755bbe3bf965caddb1a8c3b456eb857a439ab74c3110d0a4ceab73c3fb1da95b9649e8053116d5b8e743830b1bc55b8674383111b1d5b7e1249524adbb0c0c215566b8f1220524b7c3fb1d1907461ed966b07b1069e0c285950bee1ee41fd87ef105e59c44ca899912de222494b87db24fa069c3c481d0ace30414966967088f711ec35656db8ff25502771d6db1dc60fec77f56db87ee0ff479856d99cb65b5e1fb8e4a85f3188437a82b905f15b5633e8260ada7189431686a88fa718b431b87d32cbd45ae31b8633089e45aab06c62d089a18cc227960c8c5f189c31786a8a72f16349cb56cf81665b3ab68c2932d715b3e02b80fcaa97024caa556cd8ea620eaac9d1952b255b2e3ed896f020a4b34a358e08912b01cc44a56c9891e1abab63c25b04ba019433e40bf817e0ae2b62c6c7056d5b0e11a823905e95b069669450ad531014b5486109b831a146e054e9849253a29bec58d26f95afe02b8098ad7b10249f556bb8c4218c43d956b98cc20b9c2dd56b7830a537ab5ac7cf1081534e3fa94d129a515b62b685d4a9a317dca6854b781e652da254c71f095111c623884f4aabf0bdc3fe95bca8af1ee49cd44a98486557c2e784a90d2e515ab59cf5329223bd2b58d1a125c55abe15e908ead5b11ac33f545387fa514ab55c0f9040d5aa62b89482ad4f1984413498393061f629cdc18527352cb63428b2cac4b0fdc75449edac4a27b46a956a5a73e109ab4ec009001603f295cc59f0a1a4ae28e4c3fb2d3a15648e4533b83a64ceab51c31106163602b50c3fb257e5a6e08292cd2d355a7e0e983f726e95a763dc83fb08524dd447585b728195a6e1fd9671a8a216dc704532187f24c84b41519187ee0614b38919124f95a662ca87de912b165444a569783a65a561fb88a6ad271a3c34c9316ad0f1ee475c565f889a14dc2c352d98b3a05cc96c536b8b1a4daaad9c35302bb06340ae5119832201a2839d119224614fc8394ddf8ade377a4fcc0932cbe56ca4f6c3f72d0d25de02b803b013921364fc89fb00491f864f789ed004918763dc897680ff213430e407d80fa000403f47d98fb2155c3f0536ba6d61f82a68c1d329a1))) (q (ReplayFast.packedGroup 6 0x332c2c885db038e5d0c496892f126204149498907260e464c7938f0f2b6a3c942c8851d0126169c85e814d09f2039c78d81ef253a159cab4519382de493cada94b519963c942c897431e1e24bc94985a727b6464aa5ac16f1caa05ec93f54ad8df60cb417f54a580c2098296cd2d900494fd641d967f25bd4f6e0af9364a49f4dc49275193925e4a4c49681050bc6071c04991930386039ca52537182de4dc4730490f921e22a40f753719f8e071c9bc816f1cb255c40b793711cb54bb628592eca6e305bc7e381c70bba34444979293260e0614496810503de039c498932b0b2a06a4035814d2677147472a52aba806398a94bc06b035149b60b78e60a49f05bc5fa51938a524c1c0a650bf8efe15427a2c7cf081e3d127e3c16f19213d1696f94c69e87541ca1e4eef8c521c12765c6d508a25a2a75ec98b26065d626e8c185232607ba6e6c78912c533b628e8459099531fe031924e8f3f1e7c1a84c77a9a2127c2674bd98b4e147424d4b618a46055203fc07f0691222621393f703cd05be0b78b6088eb0614609416f872605bc5b041a783b656ca0b7c39508ea069c0b78c03030a1654a86938b2d361dfc44493e102be31fc9d996f91b9911d60d3816f072a11d46e8975b17b111d69c58c02834f31dc1d58ebd19da11d40d3816f267636943428ed72a5e3b1275ecc77075631dc1808ced08ea0fdc0e9816f084a23ac0828da503e60c4418780e71dae2d9c9ed8ec49cf352d42654d9fad962d5a68dc16f180533b61ca8c7788ea05bc9458c02989f16ac0f3447596c211d40b78c43a79a3a625d8c52123a1069e0b781a71d152ebe0b78e8a834f069c5b0c16f1c7d069e1ca81a69107036c0a641a782de069c74c816f180625844968105030a4acc9e684748a6739e40748b5688eb05bc72841a7993e05be20f81ed08ea05bc41583fb217614cc0d3841c8a675bfc4cd935b13324a5c4c992b525261fbc1fd81c72552178c0f397450a6607c470481f3084e1e2440b802f014e0b340c4816d110603420d3c395034d2b5e2ef8a9d8f124b8a0d3d6ff13324c0cbac8a9d069a42a411981a7175d2a76b7f899926065d6454e928b175d2a7654e81a718391ad629184cc868b5bf4212416f88ea05bc1a28e3882df05bc2c8974312724d6c1a286b515ae3aa485b83e51bf20eacb6e8da695af176c64681c70b225d0c497929303ce030c7158ad70d6a24e49ad8931120e109421583f51762520c18087b50fb60eac3c48d9f06220c3c7658b612a963af25d8c02f034214f429a859d17620eac0b58d832d8e0c0c6eb83e5214a42441b0826721092ec646d888782ae221a56bc6b51c5d0d161ca816f88ea05bc71c834502de2fc42f181c70b225d0c497929303ce24e49ad8931265624b40828185085649f4a56806b2eae2d1a1a2cc8d02df0d145d88ad72ebe4a2c2ca81850e620d3462197431262241c99593e1035200a4854815711b6237446f8851125205bc3c491af218e1f643ed864106ea1eec84782770d11310e23a8c9895af2ec49458595030a071c2f18ad718865d0c496892f126224e4082929326564d6c0f781e7035210ac086806b2eae2d22621c475083e06140e396d925192b5e23a834d25164f3456b90a8986f1ec42308552981f1e7c3be4bb1976211d46078baf174e1ad62c8974312724d6c49792b5125a238408285db03a61ad2607cc0f0b222fcc60dc3f72b81303e23a8bfc97630d1423a834d279a42a462c8bb50b225d0c49792b52526176c1db81c71c56079c85b815711b6030c01783e511ba2fbc42880cb02da2bec3c491af0a46386c409434588ea303c5d88c1b25160d149458ca298372e946038c0d07ee4ea25d8ceef181e11d4621839318362ec49458595186e32f463b97430d0a24c468d8cb698374a2c2ca841f2eba42dc1f982bb1835310e5d18c0f083e11d485b83f3057642dc5fe85912e8638ac49c935b2e46306a607c475189e3bbc6078c43195616540c28c992e8624c4995957302be49fc6534c439746303e1db90b707ca303c1a2d0b7083e1f542ca975d076a0dc41af836d02ca058413290c72152423c1a2878724d9303e6068bdd1886303a627c475189e33b4777c7891d83431c6e0c371216d33ce321824699db4f3467a8bb5072633b42ca8cf319025d0c342893119c2346eac19514989f0d3485493cd076e42dc1f28c4f15af42dc2f181c7046606142ca975d06e2306c1b6816502c2236c863908f11ba235c3c388ab048a0c0c21588eb11da23bc479810525264cac98181ef03ce06a4bac8051014e2b5c4274c4f98b22fbc62e8c438b225d0c18593ac986f2eb49458cba976332fc9458bb098370dc41af836d218e42a4847878711b600d4b274c0b86de42da414c58d25551ad61fb87f525c659e495983bd03e6109c1dd88170f021ad40c480ad06920b044144bd5862a109a307c5e70a3e183a23ad73f08e92f4e1f290b695e30ab41ed4887910e237223ad72508e91c8e18484268a67071c2f181e726e207ca23ad4730bce384c23a95712a66184c2838533030a1c8c1c98f4526aa329a391c0a11f8637240398b8a8a6707b457d8c4b01d2040c81e44758a6611d47098ca70faa0e4c7e386af192e1e2485f8371215d14ce23a8e13038e14cc391928b26f23bba391c53308ea54cc70985e70c2630dc39185e3038e) (q (ReplayFast.packedGroup 6 0x4e2693f854b02be4e229cad19f0d4d3ace7599394a8271a2422a892391f62522428c85112454e5627d949ca6af03a476b440988122fc29a1c70728a93b5ea4e8eb38aca13824a2c7811289377e25185052989366e31d91b5268530b607494a09753128c28494fa8487128c12148839b4a1a1476b462f8bde4d5a0d7c62f035e30b4375462fa99e071c37594ed01260e5428e8ba9035e1f542c885dd0c0a24b44978105252618bc0af95f30186053407381ef0ace366c759462f8126169c9ca851d2c520eacb4781c31bbe060424d849503de18bc22e80e7110600925d4c6eb28de2ea437b95b5035e533c78d8e5b035e5a1c5d485ef0b221774a098605296224c43bf94c89e371fe478d533f8af2064499f55b38ce21aa2a37c3950dd5366e1d594b31b3550961ca8e30a8273ae4a018e9aa72b06340b881c2a3271c3c6644f258ff23f1ca09883a8dd751bca9981af1cb6464c5d485ef299e06bc6888f250ffe0f9c37593951a2224bc8d685dd0b2a3cac75746eb97520f9c3ff94cf27ca0fd42f7834d27a60f4c0ee88250e061bac15a4f2b82ce1512792c9312656464c79294cf0b2a06140d78f2b2b66059c28e81a500d65092b12c0c303c1464e7928185035e2ea43d7854b2d0256ca792d4cf035e464c72a851d1e4a02540d79625284a344472d5625835e3962792c1af299e2ea43fc91931e4950960b385e1030a071c496892f020a4a4c0f7942503c5464e0d78ba923263952446c5950d0a22349d954ed835e3952a37c1af17e94faea9c930ea44b1dfca784f259e4a0fd49f592249e4b06140e38e0927ca228c9f18f248f3717bc28e80950a9611643cd849d0d2651bca7653afacf620f2795cf2b275e3b82ad9cf19275e3b72a68c2c5212d533e0d78c90a127423c1339092a98f534421254c1830a4a32a07c92b117d4e3e1fd84249d7f5334479497d8f7225f43ef85ad299d25f63dc940e881f323c9458ba2835f06bcada840e83e33f0c84782692125069e0b881a6835f06bc20783951c7106be9c7840f035e332c75f94c112c224b408281c70b22169c04993a703e607c418080e70302054c0a581c309ee030c0af897ca9830fec7204ebf8b4e024c0c9974d0385332e1ca8c8c835f103c9c78ebf2b662ea41f393cd0ffe4b1c1d58961125a041449993b91262241c0e385fd0b4e024c5d481af02ee53040e1818103e20fd4a638d831c761c1c2f78cca835f1f544fc8ba907ce2584496810512724d6c49792930bba071c2d380930ffe58940af8171035e0d8caf980c32c9e4e9cb7d81f2ac9f0fd41eb8d83149a38ec2e681dd296648e43da8586ac4b0f9c0e385a70ffe069cb4781c3030207c41fa8a4d1c7648ac012976107b20ab424b55b39d7e55a69e68c8caaa3169c0bc8042a71f4e3c73353d7a7ae4c3a9c7d55119264e3c9d455519c664f3475f53ff847608dc1c74ebf881e3afc9ff955101260e5465683f703a6169c9468425030223b447781c32526241c0af92fd28f617843bf854b1d9155461ca8ea0aa9710943dc92c129a323b494993c4a7ff4ffc75f54b587ee074c4c29722a7ff103c5d493ff29a216449a28c1b07ee074c65585d9296953461ca840ea7ff103c9ff8e2ea96b261421253ff8b4e024c0c981c302be38ac64753db87f658928e4c3110d0a472275fc40f1c8a4f6c1ca8ebea7b7164460d8c92a6e35abc84d440f9752103c2f486b126e22fda9b7c5e926dd4dc65d4938b26e14e3e1fd8e6ea7170f9c85b53719752103c2f486b11de14cee3d796f899771dfcb7c440f881e32ec5fe529d872607aa65dc40f19763a3499d938b1b1d32ee65d8ba9081e06149ec929d26e24dd40e38c98a6e35b8499dc3931c714a761f387ff07ea38e464c834d27a61f3c1e9937f03ba531c36682b5253a4c1e3818826a53b06143bf87af27fe39f2936c3932dc132ee2078cbb17f9493e1f890b69977103cb6c8185251632ec9464cbd84da585a65dc1c71979103e2078cbb1e825c149d48ba29e834f345f84ccb8d0a0c443ec970d0e8d32ee207859117e6306c5d14c39847608e41e9440f987232ecbad81851752103c8c98ca117723a12207cba927b2103c4b0917b2326325a207c1850b2224b44988105120e4cac9f081a902be01ac8eb8f41081e38dc5dc8c8c881f475c1f387ff030a0d343e7840f27a60f4c42181c50ba2077411c81ef01ce513c9af91b911020e3c3368393236655440258ccb0efe53846398bb91b193d060c28e7f1772326a65dd28b17523d044b0917b1976464e3d7854a9e8306142c88ba912624cac9f0815f23ae323c5dc8e489e4f1ebc9c74f1ba76e0dc49634ef1a516391261ccc391cce2fdc8bd8931265606149d98c9298732ea478d8c391de23d0278dce651e4e2ea4b408f1b1836306474e975b27ca3bdc1fa93809f8f1fe49db4f278b22165461c4ef1ad024a2c7784f1b97563ac69458cb699970d341f3837e975349b40b78ba92b6a332c75883951751332e7e381c719961e242ef816f22f646bc497845125264ad498388130daa4cec2664c2dab6a396a615c7f50bbe2f925d4d53302de4dc45d48c2d199616343c48c2b2e86258c4978c17256a42dc40983e50dba376a5d4cccb26e205bc5d49473038e148c2c687890bbe30acba191af125e114494992b5260e5bd42664ccb82de493cada94b51e4a) (ReplayFast.packedGroup 6 0x1872bf1c15f2df1007600b801d02015f8635b80a901aa5f7e8fa82aaafbb08ec11c83dcafb70c0c6c854cfa99e347ab10d1e501a93e362fe8f8ca10706448fc4ff79fee420a867c2cf0c92588284ac2c7219d3bbe30f8eee9fef42541618ff6a8935aeca24533f831a4cfaa91c3fb038e1fbc96085672519378e8ad8de2912b1a1444a54e58bce183292dc3772cb945f62f487ff07ce208a8add1991bb9455e9e68c2d2b1220ea337c66f0ce246ec232859b0d5d454635586a90f8e496a872d0e522fa4534399914ea1cb45448ab873f22b5435e09e812704054346868952329ca43ea868d0d721ca0b04868440781f2101a6fec789276a37f49be55938ff2564abecd5df1041344e20286e68de31bc4689535789fa4d5a3e0c20d131d1e6631d86a9236a1e641aa87c0ac3b07fcb0e57d7837e06cc2c3403d837200f414e812d2d7d5f5632482cf2bad52862f194a0a3171fd48c557d38df2243a9a5c59126953afe75f8426a99b155ca6657d187f21092be7c3f12db55f36a23863aaf7f0e4cbdf57cb80ce097aa35d75d125950ee2c8943b2d053d564758f55130a4b342ab946aaf931ee49604b35a2be439c162910c8cbf147c37b85e9104a208459a85cf0cbd5f1e3ff83e910495f1642788c8af871bcc31d57c181ba038c01257bf89c21f3caf5838ea9cf1114a7357bd863223444258da8a44f489c4a157bb8f862102bdcc4c50aa5583e33992069a9314dc29c85c90b96352222bc64b08ad23fe32a84648f271adcb0746158b46185222bc53f08ae23fc3c957b78a7e115c47f878ea1571cd426b8502a12f15cc1c58260877342ac1dc9096af6b24ac38b57b38df61332130c96b04c201942c351dda3ba091ab16c4892f2d0916b168244af6319ac1338d00af5f004c005809caf5b0b74b3757aba10a42741339090af53004c0058098af4f1cdcb2057a58e6a5902bd1c1c109220282245c7e909161ababd0c77106915e7e45f88cb2f3b095c00282aaaf37174c105579987f63f32bcbc6550d595e5629397938b3e1832af4c21b2bd15e462d39239004a021c24a578f88161b9abc6c0572ac15e2e0ea8202af130874af444e38a2a138aaa8c191041a03d4101544b8126169c2f5845924fe1474aa8849502e648e406d944aab1742ecac590a88dc70b143715787802a006c080578583d619e408188810e561ca493a8621262d5e0e17b8827232e1ff415c528f8b224a3abc0d293125e181a88cd6c722315dfe2c8943e9ee3071c7b846b1842a1ac2bbec5e726b9567eacf811eaef7363c1818de2aef310440ec948323361614a2c820aab97572c22a5777a34637fa8b6d16d226e1ce4898516d8e7a1cec8b6577580a2009c0858078aee718fc334873f0d115dc6320893d2edf1154bb6c8fb11715dae14e976983760262a51c0bb057142260058100a00b422480245698ad2528c0cc820aa74316749d040438b32010a15bc6cf056d5d9ebaf92cf2d0550363f783fb038e4dd4213856728195d961ca8220aebf1644304575d92164b3426f56738f125432adfc5e325264ad46ff8cbb25c5535644989811bfe4ed465dc15f197551b68ea94318026097a9acc2752bad4bbe05380d0a11b016c140809ea1134224adf82c92049422616782cb2029401687290052b7d418684690610a7e4222964c67d29a94ae63fc92ee985b1b3c159490f87e259ca41ac90b020a30b22d7c5ed0ff2207a2b2c211031e50c4bae4563812e4ae22adc41f035d13662ad84d9120913863e7884289bf138426f856328d9138e07c92c9042a16fc2e184ef0b06080a0fac4fb26ae24b42d7890e83e707d40f985650ace16d42db84e326b220d2baec18f04220822babc80510755d561c3827f04b55d3608496871e215d2618a93ada75a4e7297bc6c7248d38261fb81d30b224644704969b020a047497b57478bba1812ba2c78925355cf60b38fccae4b074c1fb81f28d371a6c3489316ae475c8c1fe83f71e455c8e76f83fb1df14d5e485810526ad243e30386090b56243a76bc0e9020a242ca0d83f510821c1c76b570d925e4ad4b44c5db2991476e3d3859b23b527b69ed89eca5930854b44497787c64b221acc7cb06b11b460918976817f1b4405f53b18d164ec235ec6b70d7951f62ca947ca54f176c95357058eda12dc3b356fd894a1b4ab7dc5db2d625d0aa85c1d3259a04143fb950aadeb0fec387918eadb303a473b56cb8cf249e2487c559121d16be2d78606921f03a448784de9d6703a427d96cb0c0e0fd44968843020a242c3838eb2ad9713ec303941b12595376348846b09252f965f288eca81b5034475518f820a4b3441888330b6e53727aac3fb11d623cc8c792cd26063d542b05005859a4012825c7ef102d3fb67f6811720954ef628e93bc88e3128c23856718b364c4232fc65f0991506e485810501d207d40f9856528354fce2c997429edf3dbc0c285910f7259c4ba340eb81d61c4c9f956af8d2e5aba7f1c10b1fc55abe346863aad47129c060569f862a3932a80c5372a015a6e0c2969ead1f13fc304568b915e575ab43cb7709fe3c4ab3dc6f70a361322b3cc50b2c9f128c2785629830a55caa7dc7f50bb65d0ca76d1a1102d533e1fb8e2ea9931fd4a50c6dd102d527e2518509099d52763518492a71b17ec9c6446388c61532a37c0e9293d515605086af1281))))) (q (q (q (ReplayFast.packedGroup 6 0x1764c4f4a23b12e288c52f516b8b4235aa54ac7f70e1e20c2511d28b13d6288c8b58a952fa261f4a1492baafa3112c56787a315c94aee22598a0952b2c4c949892f1a2247c456c8a950336623a8f8cb13252623b4be84a23a2d6112c0088023003e00644f28a2714460fe43d18a1916264a4c4768424a2d745ac8f889e53132286449798951a22286a8f8c5ff30fa47c40cd988914c547c60088023003e00643f0844b0bc6604c5438a89152a057c1fc91f1257561f62d0989530fa2a1a8b5c9eb00220684011853d02fe1fd42ef8637076e18cc406880b1626059c4499293113a4b34476892f131a344440b86d5314645acbe88ad8a2d71fd4c5285ff101a0edc225844f0a6e1684c3d8a950bce13241fc883122d6147c383987eb14b1ed43e38a9507f220bac3fc5a130fe61ec0fb8e3b152a1c3c83558a3943605ac2f381deb12f107c1db87c3312e4a2c4f298a3144a62644978d11143661fcc4a818130922862c4cc44b25264ad45898dff276a626450c58a393ca17f40d0844b0022008c3fc87a303be28640bf85e902ce089483658a195aa1e8c563589f88960044011801f003221343d18a02b1374bcc082892d3036626ac4cc15f23e31dfc8f85897b12e6264c4f98a11626059c2f09293302624bc209917b267a2b52c50c0110046007c00c87e11406104c99e589fb132625c2c789eb16264a4c497974314cd6276981889b1626626e8bd89fcb1331f0cc3f81810b4261ecc4b80110046007c00c98490fc1625ec4b8a62b0270044011801f00322a24c0987e0b12f1f0c2cd85fd2cbe112c2cd87c30f564c142a8836f0b8242dc0fe883cb12b112c3d5965cb1271dfca3e5891a5f64f82c47c7c730fd62363ff9500b1171cdc82558898b361f1cb2f5887844a05ba70bc51f1c2d30ae4148789185625c2c42d2c526a2083408055018bfe0764a80580f8b22603ac41c5e52c45620698d87f903bd61fe2fc85a12cbd43368669084afb3084cbec587d8f8e61ee2ff819b2cbd02360468154b0f31e249c14fd38b863f4ac3ac7ff30e961de1fb8f04b0eb4dfc41258738bd21832495c6b3125561c63629308b0df16843f551a58bba52cc2b391a4b0db0b44840586b8d6e5712c34c3eb216d619e27f88a4b0cb16442c68e7cb0c7261c4838828b0c30dd43f5508980124222c2fcfc31b1201cc5fb557d886a55f2a34d4350f1251a2c2ed7430aae50cac2dc70f218956961ba95a504a5616634284f9251d5f660ec87ff08060f8c10383d707b25f64aab546b89f21c3ca3549ed883227b485d43518f3a0d42b14c15f2c5161369a881d92e262014c2658578ba21322c2ad1a303c1614e0bd9806b0a318142ac92b283e713f40f9584f838e4a32c26d459069a0f720f9c3fb0e1e137c07481f2a487490caf1536d82ce4db2b5ac4132d69550e2f39788a59317849d1520da41a4b2229dc53b2a850f561ea83dcb0970a3c6c557c5af8a0aaa97cd2f9034948a63fd9228b0932c4cc23d2f927655fc601697f08da71c6436945af8f5e16bac22c0190046067cb2f58438a3a133ac20c5fd2c925b1c2e594a8b07f0e1cb2457d986ca5f62c1ec25d2c921f34978553b8412081c2c285d32a7560ee12e963f04b618b400491b083bf007c01181df2a0160e621a86e69ba301cc0e98dd0b06f147c8e6573d8bc25cf2c1ac82506e2207ac19c8af045960c632887510e0960be2c3838d2da957b633495ecb05b199c3448947240624f2af6c6892bda473a495c7350cd6135c0778717125621d2a68d0b706da5342b6cd6d91a595346a68908eaee300b4bb8582b80b206d404c409b8136004c07257ed8cd20154bf6534185124d027cbc1571f2d499e0599266a9a30b1484d50cda9a242c2852c6692fd9420601f90cc9feb426c161908e87730ee48524ff3a1023fd415e8ff2a1030b2415f9080b053428c15f909a989f03a40e380cb0612047c43b8879106a4a4c6275827843606bac12d72b03c1608e2cd930ea31f085496248a987f6463a452c5dd039a2286065958d0c0d137e454899b114a2434074870f09bd15864c988a10fee1584959407180c20402003c071000d60861f79540b03f525c2e9948ab03b08ac113818f28b5606e2f0816707ee3f32c0cd4370b0d4c7e1fd950b263d51aea3594fca78f1f0c9e3581789f65d9a1a8c7fb06a15f1e2f797c69be7059c6f946eb844a1baac0ac3fb27c9604ea8392fcb02301440c381a4b01f1e24a1c580d8f86520ac05c15f300d3cae2f08f2ab01310ac9e0d3c10345010e0be8042b00f1eacb3841e38bc2059c0f15805842e502ac01c7c329092fb62fa85e10a5e073458987f717d960062f685d4afff071c95357fda70a2592bfdc89325264b34497882f0aae1812bfcc1d9031e083410257f78daa412abe3c7032f8d5d463d593a0ae9f19c4355559fab3e181a676c0e7021a5c7410545b98fea14bc3c485b913165d3a0add7f70ba2170c28e927f19da056c06d975127255fde2e885c30a3a117406f84caafeb17bc3eb57f389d21caaad9c6572b655fc63208454afdf0764402841107b15e7633586bb2f3915ee90188c3239e186c4a145758af615bc2c185750ce20a8423f86aaafdb095caf6868690671ee44194fb5805a3ed2bf5c6f92f8d5fa62f5845909915f9ea8f82f51bb54cb69968604afcb4b54688461d89fa) (q (ReplayFast.packedGroup 6 0x25f64be8a67136627ac4e092e113ca27842ee81cd089637344b1975913ae1dfc497929313f207924f2c9e51a2127f60af816724fe2b324f2c92f0bba4a4c0e6844b089e148c0f380c30d6a132c36a85eb256a4a4c0e681e502ce54c456649c1935226cc4e58a5f13d617742c884fb0c0624bc8d689c114e6290c4f289fb8bba1644301892f2526112c4b18dff0efe27e60af956c93cb4e9456649c193d6177452f84fb0b22180c452892f235a149452e89df13821dfc7d18391147927062c88f2b14c526deabe820893670e9c292497d8a4a625c48cc21f2a652206567878915c92136564878915b91f5e7e2903a8a4b246452e8a5b1446297c440852512fa26cc4db81cd12c21774497929303ca057c4e0884d150e3e843eb49c1889615342a885ed0efe258c54949b78022008c00f80190fc126ce2928a890a4a54dca4e83b492fb169c2cf8599151221360088023003e00643f08961125e4a4c4e78b13150d14964fc852512fa16644e5884d12c224bc9498b1314c5213630080110046007c00c89bd109a1764c4d989d287627944c58a0722422a74501497d8c0226dc4de897d0f9e61ec11289e51c1206bc4d2497d8b22112c2268a0713660fe44be85291c3126de22581cd12c21774496892f126250ec0829293120e07940af89c1136e4a2c508987b0f6a1f3c8bf90bf159d27064f185fd0f9e597cc3d818125662702292c44b089a27ec0e689fd0bfa1f3c29285291436167c9ae965f30f612542e085e5107a060403583f5144e4a344e04a27b092464450c4a1b93fa1f3c0e68a1a8a4b27ec4fe87cf039a149450dc9db144e1664563981b26f2629c50d4a27b0f64a2c50d45258896004422680190b3e527429298a493fb112c008844d0032289c2cf949d0a4a27f4c524a27a6ee2b624fec529089611342cf9417092a4abc0359377284246445678a270bca1ac24fdc44b0022113400c89fd137a167ca4e8525092a026494589e5042a5c9a4fcc537089a169c7c6937723023e844fc989715b127e64d985dd287626ec51a830f148126ce4d29817140d220648c8a5d14b6288c52f80110a6e008c226801f003226cc4fd89f913fe13e43f08881137a169c7c69767140d2206008802314be288c52d8a5d123226cc4fd89f9003e00644ff84f90fc2164422686092ece24b44978a07020a4ad42fe87cf25e627940cd9231109a176454e8a030ff222024fcc961125e4a4c5248b1315a6273c1d589f895a7272c510c39f13f127ee5118a5d1366594453349b78896113456949b39232297452d8a2314be26dc4fd8a21233226ca569cb1302ce508444b951500d651da510ca2115a62b4418a8ad52642276c56c85a723fa2a22569cad3151d2b5658993f72e0128864fe89a515a627fa4fdc9b7144227ecb7789fc944326dc52e8a5b1446297c5108b4f15922b1c569c31509fa0bce2cf844b0022113c226801f0bce14642658493092a132407296d305420bcc88d4a21936e297451096ef15aa2b2e50095832c452a3e8cc8ad0944329744efc59913bd26de48c8a5d136e2884524c5dd12c224bc94992fd02be49fc5314a218b2227ec4ff89a50b325a3c49792b513be280c2ed92e314031dfc2a549df889662d24dbc91914b6297452f80110046007c00c85d90fae27fc4d284f92876181c503892f256a2a7450187f90fc21f3c52f85d91d662794440c88129151f5e2ec8537089a07344b0943b1b9a24bc9498b1303ce1f5c4d189bb140226aa3ebc0c309f622944db8a211472112c22789df0fad288629b844d15ca2784500c5a71f19277e2f78a72936f112c2278a932fea28f248cca5d14b6288c52f89191596288456985d9140226dc56d84f90c0e24b449792cd2526604c5898ae313be169c8fe8a8e936f073448c8acb0896541c4db84fb1f26030c0658a490a365ecaa83cfa113be2b86a838b129443288c52f8a5b14ba2b844ef953714422b6aa9bcfa1312d288650081cd0e6259444db8e1304225a545104ae194ba167c5118a5f14b624645658ae1282e2b6c5008b133036224c51092cd151e61ec3e7981315c52b865118a5d12322b2c5708a010bbe1fd4225844f162622744c685e70a3254dc2644919889624645698f792cba057c3bf98ad15c22804b11c5e31bfe22744c692e29233588c4ef859908965ac40af8919316b17b43d793049233164c57085db2e86246450056b18b32112c2a685511402175c2f6877f1a225ac457058b38f12298ac58c36f0aa5628e1f8915aaddf112c92dd25b1ef1502ec51940aa8d303a482f52af93be27842f1844b13c627841fc87b928d24abcb7789d6b15f0854a9958ad88961ebcb2e58aba21a4494160915eb153148c07097b2ac4717acb1158a7a2422b52c52c099092937462ca8dd0b14715c444092f09bfb059c6fe58a1842a2ec2c4fcf7906fa5972c4cc6010449153e40a92b50a9d5276225844d0b3e1494a4e589788960044227801f0bce35ac8cc851f0b2e39e426486fb01c95e6e209927503365e6ac4ac10104155636065958ca74b176c9d2892f252637fcc47c16714c5288e51183a914b55f460e996b6a5775f444fe85e30bc24aeabe8c5db2fa15cfe108973eb1131fd42f1943d1bfe205c01780a930ff034499ad1f52c753eb699a8facb0fb1fdc3fa8ae4b0270fe454a4a2394460ebc4e557d18bba) (ReplayFast.packedGroup 6 0x119c39284dd0be61824c2d8a068c13279400381ed13fa297c00f80190c12565455e870f035e03fc4d780e9207518260088023315a05fc3048abd13a62abc387816720d51826c5685e9264a1dfcc2d89e327062b3a2f9cab507222a2a26ec6330c5a1c9400381ed13fa297c00f801909ba156c07f89b501d21f5a26ec00713fa297c8cc841f035e2b140f989b088cf502c1e1c9e5000e27f452f84dd08ce0f0c9e68a67151627bc2f989ab09fa313cbe3915a8be71f54b288a8287870f0c26e8a8f15810f0e319862d0e4a119c26e89e5000e297c1e1870f0be50f0e1e185f395b2466456243c387f6299c8b289fb07864582233c4dd08ce27e455844dd89ba27942ebca7b0a4b4f3452844dd88ce001c4fe859114be137427c8609125a5bd452d44dd90562ad44ff8961125a3f14454446793fa119c26e89eb0bba1ee43ea83a5072228aa26ec9e51a2629ea24cc0cb023d119e319862d13ca344c39283e30ffe001c24c846715b217a4aca821f140e208cc5689e313761dfc6fb8ace89332b442f49595043e208cc5689dd13fe26d43bf8df71591119e00381ed14be0044011801f00321c3c5339595043e62b407f817f20ba41f407489a3134a059c5a743078d0a0c1c3a640078a4a12640038a9f0be6119ca0b8a9888cf27f424c852514be28442338007153e137455487b913a227c42f998ad1536059c2f093970efe0044011817f089618cc3168aa10e4a1c3c2eb45f3893214944fe846713e227443ea80110c6e008c3128aa70be62a6c3d9817f0f12059c83f45f38a4a12644fe8a1108ce001c54f84dd155227c44e88595089659743bf8a2289bb27c44e8844b09ba2a9ca87925b153513763fc927514fd126626e8a11003e006452892c509324d422ebd179148e459a2a6c5852909126610a810088cf28442ff89fd0faa063c233849909ba168c3a787d289bb001c5334499942228cc233ca11000e1494b9f8a9e800f2844003852508ce59f452c446794ba27f44f284670806084caa993390ae612643ea862d0c4a0f7c1d286a9066a555a24cc44b089a124c097849888cf119c3bf854b13ca119c4d989fd144a2a1c3c48a9289b314fc7f8446793ca119c1ef85990806112c26c83770a9a0d949bf44d987be112c2a8930506c64dfa233c9e513fa272c233821309b226cc54344d993fa164422189b313dd119e2c892c5150e27bc221c1672871001e50889e5146a29ec26e85d7146a27f42ff87d514be007c00c8a5d0b32001c0c798850fa5001e003892d2eb225845014007889611340038a51258a289c9a84007a59a1ee430087d50b2217fc2f9822b258a3df43e9818112422a4c23385910be6110c0088023003e00642ed87ef2e86517c49789310e221f844d5899d139e4ad426c932b12ca49f40e481cb0f021e1c00345d78bda623226ec4dd2a021fb4c468a7314c65d144fe44dd8bae28d40ec89fd14be289426e8a730fde62cc94d44dd8c6e1f5431287b3157a267c5678ae51102281c524818f218e137410689ba94932b3c5728a072a1e278a523c53f20f928f6c0e9552946b4f344f78a3514c620142f59500946b2014a8085d713fa1644302892f235a28949e68a3514862a4a51ac9cf146710440ec801f0032063c3e09894945f1e244094a27826604ac24a4a25889e14dcb3b4a238f724e1c4b24a1b8f121ee4c31896494334f8c45149fd94da0e5c52849fb8bf2113c29b85e92351137e27e84de93f3466455649f7842a4cca4ebc5e7042a4702485c7c32ead1fc60b381e08b6705fc4eb44dd8b1613ec303893926b624bc95a91ad125a242c2a09419102a204c01b85b70b661fcc3f886471f2633b426e846729cd27962928a5893af1c3c835988f13952706225859b0bd61eac98249b98fde53b24d9c01f003204049a8452594461494536497d843e55c2292c9eb14be14944dc8591039a17744e084f90c0624b449792cd252627544d9897d1396177422589e103ca275c0af85ed285527862ee93a293af2b3c9758a8692fb26cc4dc85dd14be14944be8591138213e4301892f256a4a4c511862d0c4a27944f087f529924ed43c48817148e1b541f5943d018653a435489d70d0a45624f0c5dd039a27849d18acc93cb297c4dc89c1136617742c884f90c0624bc94981cd13f627840f289fd1585275e5198dcd145d27563fb9478938325f453449b994ce25f44dc8525137b0e4471d49b993ca297c29289c112fa550c4de86330c5a26e439289d5159e1ee4387939b218a085c50c49d59372275452f85251382550c4de859508965974c56877f15ca61f438793629373275452f852513820edc225801f00324c6c4fb8a25159a3de4b2e957106f6087c4dc80ff2a0927564e0844b13aa14941c88a8693ab3de4b2e815f0efe588a4dec44b13ae26f47bc965d315a07340af877f13c24ed42f192da938327044fc919913a927e64fc8dfd13c927e6008853d004627040bf897d0a4a288c4f289f913c2059c50d96511585286e52f801f003226e450d931b144a03fc07490369437297c319862d0e4a2b94387907c93f3004429e8023138205fc4be8525076e297c319862d13ee1c948cc89f902ce27524fcd07d0e1e2b124fbc5e90bf262024f2d19913ed270629289c12b2a18cc31b862d0c4a36fa4e0c53d0c6e288c31285252b2a1ecc3c4821d218d))) (q (ReplayFast.packedGroup 6 0x9c47aa4f79815209a416183cc9ee317bc2674f55804e5b92795c1272ac13c962cd84649d6753447fe90990586422a70cc5eb2521385e32b82950d55382632b82950d5137de14195ea918b0b040888a21118a0c6a6f9c5dd2f020782626c40b04265aaa4e1c9c3189a162c2c78c549b7f173c2e095c69b7b07342f197372769344e21f90b6959f2b3c8a24ced9002200c96f956497cb532c0049560976300e48f049c7938e4a62572c6fb01c2133a566d689311124fe5668fd0907319f41c744f5889a001c4e888390e3e13d2386c58110811ae611981cd0bb617c494988e3256a241492483bd102a205c22486b901620aac3b88645118e2324465893f10fe256438686e0910f055c01788872f412b8e11290b695bf07f420a48e59bfe23948c54acd959a43d256ecbbb07ee2fca56dcbe52e012b66bca822095a70c3c6ca4acfab424502566c27721952b2639b8a3a958f1fdc1fc8425258253344794ac58c9247743704ac38c92576c47b42e185c2253a560c11701ad2af6902831a957704346804ab584de57da558c27f307d2abe13797092bed2a8655088aa870f0e1cb1f4aad850258d2554c1ff04492a9e33c929d240d2a86461963a953f00fc14b9768953b24044ab894d2b9e1a2254dc9230d112a660b38c22951f217c4698316951704acb5f4a898c8609ac3348688950f19443ae86aa8a6f19b429c85370ca253aa53dc75514e71b043944a6d80a2044403c4a69850e362a533c5c90a6a16f473c456d8ad615b2488c113122124ae087892a94bb19ac6d4940f0e2d296e45e887301dd284688f9015058e43ea164ca1105920b3415f90d29423284480482bd2025284616082cb2001272e30f86210e4d20e600c801f01f917ee2fd81ff086e587409882270442144c51445fb942207fc098961d0bf610dc11082271396168c30685bf0b8220e441d84eb2fad20e62c0883909d928a61d5833e942307fc21b8131044207fc21b8395083927ae20a96f10835272e2e585770b7a10dc09881ff0442089c2d1883b26e618321e6c6bb2c2e47ec15543cb879a0f2a4d4c027023201e2495c0551255244651391e3122242aa495c0a712551f2e3e5923c92675c5c5a8488f9fe63fda176c2ed067921f60ec888e8c0f11041cd82228243001c09086070a1e2972303c12113a629ec003844d089e13b4383860714ce29747ca8a6d0b22273c5399743259e517a090c1210c0f466452e41218242001c227860714224c4c52e46078242299c52e8007089e1444a2790d901ce272c2c98185287e27aa24cc30d0931048652e8a5b14d226a40908313074a28a2090ca67135229a427f8007089611344998a6d0b4a2a1c07392bb0c0e24e443e81210a0a54b2499ca6714d226a427f800708965d7c49c893310fa4ee454380e7023e030c2828ddf26861332543d19f000d296e5348a671352296c4f585dd2e91181e3038a6680e302cc09484e900e12a0e1fd8f5488af00dc22b4a638b0a425a52fd4cf1c61296601890ce94a3084cabf4a49846e5e12523c9cf1e49213601c884c8887162c2214a3b8bc6412a51cc1ed31311b4e40186d2946b102ca9d4a338b1e37ca515c7cf22ad289e3238454944b050cbb546e38c921b8a511c2c926b128861608792940f0b7490d4a038f8661ba4ffc6c1306127f60358fb493f7048cb6749f98b1e3caa4f8c2a32f4527be01f908c82df20340b749e5ac1a001a4f1d61f000d277e1738f9091630bc445849dd8bd6476a4e9cfa5000d27467ec8006939f43c40034711a40e18a492340eb8e2203aa4ddc007276126d640293f48193111406449b389fa51ba4d8c0e1295926962f7967a933f164c9f0499d8bd255024b2c28f2c6924860e39248915300eca654359900e0d62440c03b016e04ec072484d8c9e44a411647e1aafa105a3ebc6491f951f4e3e995292fa91f4e018810f01a1118e2f584628e9f41d489f452dac5614b2392c64b2f6d18b611c800b003e02ec8d84609a9e61822312c6492bc5182610381d7056117ce8189171059e43a22ebcfcb0c2e58022d9cbb10bce384c6de42f38bba3dc20fad3470b0a4c52011c40301f2554a003c6250c5a18dc31980231b7e001c4f581f505e6279452d97ff0bad14961818a4085e7008c31986370c5a18946df82f303ea296a179c9fd000e008c4f582f313ca14942d993cd2a4629222d9c9cf2a1e2a1a292c9fd000e27ac2f1802303ea0bcc29281c713ca112c7bc965d02be1dfc0f292a9112e241c995947d139e4f344f1452583da621c55842f385e60e5454442f394be27f4003802313d607d40f687d50c6e007c312801931061eccc1380ff05e62aec55789af0f1251a2179d82705e60e544d542f3b04e1494c4185a3312e0bcc71d884d23fa4aa456f42f3b04e625c07486370faa1894c4187b30b4607cc27e831505e62a0c8fe888120bd14962d18537089a625c56e81f315ca3e3454941f587222942011c9e5004607d42928a5b14721ffcc108a3b14a1149601182bb1f5913762f497ea88cf17a430998730787168c11041f583ea385c01141f583ea299c4fe800714f65d6c5288395139507d629289e48047279401186330c5a1ca4b898a50804729a452f89fd000e0f0c23386330c5a1c944f58a7b14ce1c3c3ea8011004607d452889a914ba28844ef85b288cf0f0c52f86330c5a) (q (ReplayFast.packedGroup 6 0x4249e289e103c252840e5803329c60342976c0f925d952b6163988894332864a4ec39717e1522e56683bca8fb1684a3bc52129c9286650c946f872e347a50cc7c3030a5424a3485a1143254d41fa883d0b8214843065469872e38e2a31c1c70bc2163c0b398908da74d8415786d29be30f9c6f8544f87e25b7a7dfd45f1f7e28eaa1cc1c707ee2222a16c0f500d150ae0e681e6947b104451e4ad995b2519a471c1d90bd217e42089353233615c42bb87cd2b324fea390c5e32539116e6ef846908b61c82443c8e3110d509e0f6822102dd508610a939aa8170e4c19f539fa73e5d82993c6d5264d4fde884872ea7eb0d8417b53ef87c242da9f1c21f30d14c762e785d107ad436611190b691ff44243b588ff09464362732d31d233239929d7c60929a123fe3b784c911fe133a676cced275d4ef6a50973510354ec695a94a0a74b1fd49d1c5e329424e14924531d9cfa291c64b52d3a5a65d62523d31d148d4e7619e9124a737525c2e99274a717468c5fd53878bba4e729b1c0cb061222224c2c5c10b9e132a179c1cd0bba0fdc4c2842726c6079c08d810d05e54d8e4499293020a24bcc2852bb87e256e286cc4a50e5d3a0628584cc9cff148c37d98a91c93570c3b74e37a0ee4b1a5fdc1cd2491291e71b8a4725762fec688893926b6396473f839308560c446c64de1841604cc1154a61925a24bc4709293110f4ad44434a479c6e39240e685dd0c020e4474087cf17f63444496892f127204144709293256a4d6c72c8a6102424bcc52381e71a4e3a0c21580c30336104c3fa881706020b3436a8de106860e3c1c990d9045639949de841319da49d2740c3971cb23a049bb8e84a6b30fe493853438f4a3f1a999c35f2b154cb610692c49c934c7472453258dd25f0a98ec3951c6d4c563bf90cf87d2433a973c227216d4b868648d4b22ad228627f88a09ce3146cb764e49992e392495d8bfb1c6e180496d92e11a2224b449792cd256a4b9c0cd92c526a21034115813101f204cc9838e831d023a147388a3b28be521c36a87070ed639fa983c34d100a5efa973c601044a39646938e8302de3a02970ce3712da4aec300822527154b6e1cb8e36a59f13e4bae52bb872238da959c0db27dd4abe15292a986da591294ed2490b6e528294cc4b905fd008e1098022a4fb032c0f0454d8a9a4d1a8c5c6811405221e8c593b51bfe221ca1e520f82ae483a938c59325aa5d0a4cdd45f277e266a926c3eb25b948f6b258e98a443168c108818f038508a611490a2a437179c9c65205aa3e0bd46c051fd9fc2439c13b9158a3f740ac8af82c72219476e09f83332ac6054a8d8c593265946463ff93250c5f170c1ed4011874e0cd400883ef0c5e547437c95a680230fb40085181874a22c2831d2172bed00460088335297d418602986692a8d40463ff83da827f113c83040118c5e0cd4329813f20c608d4b379181042646448bf8299029e2844129875107520dd4004800b0022041c80888230b7e1c74a6286aca3534494812d0252219464619a813f20c6460420f806d0bda0a641b991df06ea154a8c0d66f22fe0552439c0ef10e6234a8abd10d2dd64492831c6f720c54196226844f09da001a831c13f0c5e0e4419a882121a21dac1d2841f1b021ebc036964920c504fe31783350eba455c09f813b22fe0e948689064a2ff0a6432651578eba2084294862f066a28448bf83751042194c1d291571b0219cc831517f866a1d743178a111042107c3d7806ca2f30d4c9105129816e499415b882492ef1ffc616462fa2520cd44bb85230dee47643b5931d0c5d45c6a888252a2cf1a3c31d5157874a1f9c356512987de1be441083751361448e1ba92dca217253c6168824a2131dac336876ea0c311348308006910b401444290d0a143071c0c2984703c542668919029057e442a849d5f50ed5409615f902aa023173c38e9076942328448089093057e4092849d10920230b3416090109edf363c6cb8d9317a23dbc67e508b8a6a6002832d7311b01418e84990a2a0c3145c27742bd82ce418483282bd20c50b26a68908b05924282845d4d121310b2615e908a83930b240e4511f856253cc87ec0bd040543ee2f68552a12b0ff4b9e500fa1f64372801c6c10ea249320e4c1c920060b3c84a5003a0060b148074aa181522a84bea50fba1fe0b0c80d48ff808e23fa878c301023a04447f650e98c3e509a86dd0c3087a44ea202c40508814366c0f95eb0411434e02b81030202075cace97a8a19f1ffc85fc5ef260d425e4c5889b03c1423627f9518a0ff10e485b507d874e0e94050507586aa1df245dc645117514462888728a0d738fc99e8e40a0bf0cd45b0503b8ba2170c06f850b01f2132c020814c948b128c5225037842a4a82818c7f3295e205a7ecc54b24fe1dfc0af8fd8921f1c0c4875019872a38ba809c5e325f655ca804c30b2fb5072616490db21fa0b0c80c406f83c207940d1802703960724039806f25cd24d62ef87ef0f721e2449a8828a003109c47588f31ffb4b34981985c9d9b3b448bd8ecc9fef0c441878b929fe70ad4a7b82b303ba17523e9c2cf0fa53fc62d287c324e13f662f1942c9fa310ec851487d882221f27e2c05709d204bc7d04fb58e6659027d6c647006611527d2c73328c53e8605d81009f2b16941b887ea9f23190c13b8fca9eab) (ReplayFast.packedGroup 6 0x2ef426d8d1d0d3616842f089f72f32354234dc69b0b42548c4fb8bba8d371fbc2fa81090bc214bc0b3858f0a8a1e146bf81cd16260fe45f6869b11264a4c44e88e50892238496688ed131a08cc1de9433084e28ec81882c10f7e22ea6bfc5e102ce5e642d089f71a41347626d85a1177a01bc68e8f0b18c6606c4fb8d7e9a3b136c2d08bbd00de34747828c5d303627dc6bc4d1d977a136c03785a1180a17842c78e5330361fd45898543113a11444c694c9102e1b544fb8d1d0b6b1484ba944db977a37c426d8c031d1645ec49792931626394226dc1090bc21fbc26d8e870b1645ec496892f11c24a4c95a85b5183e07341fc942b077a4e1475f45b5a852393226dc10909b616d48bd892d125e238494992b517e61fbc0e683f929152b2632a86aa8b6b2ff426dc7ef021217840b3869b1c9645ec4979293235a4ad44f081e1146628ec2da80c308a21b5426d8e811c8d1a6e3f785e116260fe4449889d0d364b344c68ac9106137c60378bbd15e33a346028ae11ca506760ce91b324562bc26bdd73d18052ef61cb8bbc8a8b4a1c2a24d6d8ca24d025dece3f177a107c6b68d7b2c7a5034b9e8e3b0622374e6c183ab17e135ee2d089f71a3d35b60378e409a0f4e7ca504bbd80de341c5de8397083e178420e8e4107f645141f28d6d15065ffc71d84231bd135b6b71940d1da52ef61d78d07083e089485b8397083e08945de816706de41b2683c397075e341c2f08d6d03ca059c5f84d6da52624bc8bd8e389a0f38ec2db85e11a0e35b42db85b50bc238e471a84db1c8135b607c92ed0946142c8cf856f0b0211bc27887eb13960eb43554d078efe341c4c588151da6110c6094d07a60624748bd89f9181901be03783952ac131460829724943f0fc4aa4498f8e0257e23cec211131d1b4e3ce83f10ff213d4b6d86f90de216fc6b692df0da65d5a3cec79d2cfd222e3fa942b059a205a2aacdf118a24fe2114cb55061e364a0d1cb550612379a037c2291802558411493cd0aaa5584766806f24ea17049ae82291cd501beab08229034601bc4458d7b27020fd450ed73d1a59222e9e6956080df068c114806f0aab34b4c0d8e4e80df55840d18167045217842aa8185072635d450e8a1f1a0e52bc21588ed11de4a4c95a932b278a5284037455582ce08a42f093b311164cac94992b511de4f140f081e50856205c0e281c7059a155468c41a3aac24c1c11495570726068a6d6c19b08261f3c1b1838e8347059cab28dd3085623b4477929326562c4c0d180731b59374e18a8ff71ba555965b88b3116263fdcb955557aac25084766530788264c1a390d293256a1c82a9bc507252135ee6bd981b1e0d525e3e78413033620f42e994972a6e082a766cecd2aad37c64028df09d9b08a4ab2841108263b32ab2c229180208a429e89c32ac24c1c2f08e890c0a24bc9498b131c9d4c1e0cd930726a155861148e3caaaf08a46008d2d2a123a22aa3c22b27353b36752853d1d9a3042aa0c143025a554aa9dc0f90f9a46e2766cb13252624bc7665537826208aaa98c54d045654b60989336a0cf419c856853f21695446115854caa0f19b42d88968a97f0f94bf753438822466a99bd48508221614a2d50fd882207641ee4229875e08a26b6cfd31ad93a9e39695f521f9271e0dd90b6845308a48b589c69b830bcc5f949c7938e08a41d6841f021208ac6e0841f021208ac7f881091bc30284c2f49c7938e0e5c0f68ea7299e3782753c7c329060fd46f0d73d25ae2ff24e3c9c7072e378227ac44f09e93786a8394cf266d271e1cb89c698a31c7c00349c784524d0ca839511138e1dfc3d48c5117fa4b5c1fa89cd19d931462c7952d1322073475349c79fe23b147f88c512a221f0c20f85e1297e2ff4ba192d7125e24e41fa92b526b620f421587ed0ba6200418088170daa271c3f5876f0ae6378410254bf98a238e4a5f9742a56f4adcba1552d932227e40e691ad125e5d0c750551193a226aaa83c7c3290a520c1fa9336aa0b242c38f8007100a1f0c1f387a527aa1bc42e18d6d13694cde96b8d288c5718ac99b54af862233f2a55d31729514e1615f9888a67b1734101518b8b86080a605d1950b9619c2114c3af045128669c288128e9b0fdc34dc7f5039a109c47588ed11c24a4c95a83bd29926222114ca1904521a6ca4e4749867e449234dc41f02ce1a6c1108c0a8d370e5c71d85a10f861a6c3fc933d2956510c2f483f50e0e13dc5a3831517aa23b447891ad277227e43bf87488d37600c34d83f5168e2f54a5788ec8d3716843e185e1108220f438385c10c1a13dca8283150e9a1f0c41e88030fda210453f869b1d4e19b4501877f15b51d3658981cd113226449dc877f23161d3234dc7c3107a29f49748a030d363a72a82cb5b16264a4c47683ad08560c4459354cd977a0bcc6034229845228645fe858b0bc2181449c935b12674714215422994320e5c11494cd2a12347a114c933299a107c11494e9875a0cfaa66c41f04564e6c3e1948529992866a3e8a189817302c83653378c621ca2835c703266d286650c906b29d254148358bfeaa0b162c2f0860512724d6c2158311075a2f42a75c0f92cf153a650c8bfd20d70e5c83594cd9c723444a5fc92f295f4a4c5898e2ea0d70e5c415841128d238ec83584430bc2344449791ad1466192c0b392b52526)))) (q (q (ReplayFast.packedGroup 6 0x460c0c083ad27ba360a3ded097083e08ac9628e388d730ebc3de89c11bc239dc1cb86b9182939de4e08e8d1bc308a473b83af1bc13a163ad91529bc3107c11595471d0a37845a34e859c765cbc5a38e3b0bba4eb26f0c7ab075a3fc46f04e778452425c20f95471c71270603792da89d7018c2758fa08f7b01bc3de89c09b4314d44ee85eb1b2746d4be647bdb0061ef262fc7c5265246d4a23445f88be15424ebca471d912706c018e848453275c11489c0946f0fe42ee87f72ff64bf2443cbf30fde17741fc8a612ff66174443899293830ebca4e422980de08a44e08a36952b344449792930bba4eac0af8a94946f0e5c51b8bbda85238ba578c5c3038a4f5a51bc497146e4eac0af88e5105d28de1cb849707433b4c35f87ef30160e824e0c06f04522704a34455787ce155a4e0c3971a2224e49ad84970b3614d42ff83ad2d8e270471d9301146e293409083f50302516c07a80f12726601a51bcd1112724d6c498932b0b2606a42158d8304f20c0c1368e331bae1a7c1f290f493835ca46c1482fa98e0e823d1d31106e626c22abc7ab03b214d42ff87ff0bda1e8c908919687434b0421285670aae4f0a12cc4ef000d08a64eb806f04b20e8411487bd872e1eac2a58ec68743125c2cd89d10f86601c3d587eb06e60dbc1b189b1278e28dc11c90e722ae44343af82c522bd09661d783a104b230141d08259072e1ef212cc82f04b21eac2a58bf684b320bc4e08258943b1474a6e42598b3614d43e198070f56057c2a58a1d038a075c12c8e390bba4a5212cc5350bfe066c20993ff1b5a4e4c12c8e46943b057c3e18a1d1c721774688892f25262a5697e8e2e943b17fc0cd84131b5a082c07c920c905f01bc24b47bd80de08a476a86b98bba3444497929330164bf475443a1b00630147208e8d1a2224e49ad8e932e520e822a1c6c50e09125e5238e7c8453291c7ab406f8a863d2424b8c0100de042424b822902ce01bc5de84970beb0e4c6c9406f80de150e24b83951c79138e10d818f1c3a138c00386b880df2bc424b806f07f65cf4600406f892e300424b806f16a908a61c9822880df20bc24b8a951a5a01bc2958497285e3a542c78af10bea01bc24b85e10a5e393c0e68b130a86224c44e8451131a1ef2417c49716aa125c54a8c0115e201bc24b882f09c640dc50e482f892e3a3c57884971c9e20bc73b4a9580de125c71e918f1a591ef62f387bc905f0fe4589928115291ef63fa881711d21b5424f84c88d734da401281772441068e2e1933080df2bc46d0849700de459496b406f95e23d246d086b9034601ba35cd17b125e4a4c49692cd11c2162c2f081cd0fee0fe4a1583bd07764bf441788311d7e02a435d82bf0556058c3de9656834725b424b8e4e80df2bc46d0858b092e01bc2f0841f18be1ae411390b722ca3afc85d81a307ca106a35ccc5f1b422bc48bd892d259a238449784970a5e4a247278b550d723a52944cf4918be107c962839504551c4e389882c98bf125c6d08af118be34b4bff8e94a2cb0fec696503787f20fec6a74e1b838e07346a74c5f8212125c6d08af122f624bc95a9293125a23842c58f490bc2317c72781cd0fee0fe4a1583bd1d7e4e1474a4c5fa2f624bc9498497265a4b149a88133024a386c2db87ef13c2317a70dd17b125e4ad48d684970bc2300474a8a331c36205a7a4c4971c79368624b8e888e930f941c9874895e3125c0378e968f8f0c3c6cb46bf87f23a8235cc7ef039a0fe41dd86b91061125e1d784968a2b048401244dbadee2d6224bc4db22d6136c037851515e2125c35f87c7072e162c97f8c068f8f125c5fe46bf980a125e2f08167092e4ac48bd877f125e4a4c8d68a3308a217bc37b87c7276d125e35f8397092d1f1e2e7962509a1125e20f97d3075a125c7508da107f22c4c18194108d7f3bfc0e689911daa1dfc3e386be95e3136c9ec85148d7f4a247a4469b81861ad228ac4db00de0e5c71f83971c822fc41cb85e102ce163ca349743125e4a4c8d692b503c228cc51d84510daa030c266851b1c65136e98684db15e201bc34d83af28864a8420f82210a2a1cac9509443083e08840a485150bd22b641cb93fd083a533c737912722ca0c441d686be87430e846cb469b95e2136c1cb9037279201bc34d8b4695e32bc4986c3971c7547c64b68e4ca12f0e8c71c4ff7875633f2578c3af293a2bc40378ff7212e5424a37509782ce1784bcc8d289fef3a34a848d3095e34c34578806f072e425a578c06f261a2bc48f8917b125e4a4c5898e2f22f624bc9498b1312724d6cb948ff6a3e347c47255363ae321bfa986c4db12da38e48bd893926b65ca45f652dfa8ee088295fc1c707f63b32943c4fd09321c3cbae88768d37178434d92bf27fa0e5c60381cd07f24a1a95fc39718294a1e4878ecc8d37059c1cb85e11afe4a1c95f92fd07f21a6a95fd3fd072e0eb46cc52879afe0eb46d350978bc230346038ac7182941b62f7930c9fef0e846c24ecda6c6456a740c507283d391e2c3867d2f9537c6476970089b70ebc1cb84da9aff01cc9e097009a3b49f48ad44db9c76136c5a3831517e2059c5de8bed875a360a5eac0cb212e52825dec073301127de1fc8e5091cb0fe4725469ba52623b45ea44db875e347426d85a1177a1a6c4728c2307f227dc5e6950b257d239668e91f102ce) (q (ReplayFast.packedGroup 6 0x8a611487d1107115660ee84a71b35047ec1b811e89cf0fec0f8954b084a613c0af88ef0ab25be44839224823f047c20f84e702f628da273c21104365d9208fc11f0e42139c0f88e4d26ee3a4a390c4e7023e1c8460181f1137653549669683180926ee8cc8c188e43139c08f872103e2466477a93771ea5266e56c8d668e43165ca3b919913360c54b80872111da56fc77b499b83e22db49bb8b5889cf26ec20f899b021208842738e3a93772774601811f13ba266c4dd970111da3f6460c49dd83e2107c4cd810904422774b80874911de241c9958ae51d8a49fc2a5815f31252b962cb85f90a6a1f3c0cd83931c8e371c6d6927e93bb07c44cd8315085623b4adf8749023e27746d583931d392afe1c98cfc8e931a14b94874911dd266e4cd821513ba2d324cdc99b1806047c54ace51251634ba4cdc11f13362fcc5658bf6933727747788d248e93241ca8a8cbb0fb1155e1c98d84823f107c54a81090442155c08f472183e21ee42f1842b133623b447792b5120e412c3999698823f047c748811f0b2e56648cc8315083e0424762872b247a502c89e411f8e4238ec20f9199239a13dc084935101ce2afc21588f110f61d2408f80cb1c192afe18783931b211c8618a81f1083e165cacc9199239a13dc084842b11d623b49668721157e3b1ca438eba957f4d443a480e71c0e52647084a958aae28ec8cc8b8916a6165c0f895992332473455f842b06022a5425b925a957f23ac9668b8b290e2e0a54ad1cd157e2a5425c925a957f2afc3f78d0716652afe26d8b450dba44ea54ac3e505fe0dcc1ba96f89477165ca3b4557883e28ec2ab8220947708549e68e3f17e207c468f81c7030a404c0af8a37a4fe38ca2d7d1cd0f5e16bc25b965c93db07643ff85350bf21ebc1f38f27242259724eec45924b5155e0ec85e50a6a2014208938d0aae17e42f2853503b220142ea84a5094e1044bee95010b2e05f4a1b802528b6018c8e195ad0f625d2a4e6c353282905f60be846283e307c400b91991cd526eeadf8df0936b391c1c744e783361f3c20992752d6a174c40184e7041506763ff819d26c5221e0af933a82e7146c0b997e88f7b148c8f64173894e49fc22c851b02e65e420f8c9cd002e07c460045f58e0e1daa0f8c5f5002e1ef444387bd0bea005c6b881c703e1221ec0a8d2c8f7b26d44dd45f5802e300400b85f5136a1ef44dd94291c9d17d6443841f258a10340ec9351045603e409981310f7a25b4688892f256a26d42fa8017069a270474b86d5002e28ec74a49c1a2121dac39786cd10120f724dac9dd0f7a27044da49dd883e221ca4b87bd2242066c20987cf0bba17f403780171cca3a546008d11125a24bc49c9293256a4d6c9838e4f039a50ac21587f5102e1b5406188e10a6a0b346f38343071e0e4c72385991cd5275e208880503b25f744e883e5297e21f415682af06a60d54ab197dd255e1a648b345f58bea27361ca8886936b26d400b8d11125a04144e692f31c9d273600b8d2c93834f3444345f58f7a005c44385f5180126ee00b8e96936b005c60045f5802e3a3c688893926b6005cb9485f492170fc437f8f26910f005c71e47bd802e3a2234ad5231d05125e18a8b5887ab0e24ba74229a36a0f5431d4017802e270411485e52ea108a64e080170452168420f92df2ae10e861f89144802f08a400b89dd07420e5c9a2841f044a107cb4089ed0f865414b8841f187f6530200bc3970452242c0378497075e005c41581f113ae1eac51b882b152907c669d87ab1a7600862a58d36802f07c44eb87bd0bba005c5f68eda802f1eac2cd853502d6107c3e198450d2a1a2c4da80170042067c4dd871f29525eec2e083f5261e057c7e689cc8f7b1ef47ad8c592dce178cc058fcc8f7b1eac2cd816b083e1f0c7f898450d2a1a2c55f89b483e3107c1138d271a861eac2cd853502d6107c3e18ff1308a1a541d6868b014209840f889b4892f0ebc037849713ae221c71c47a7a99a2ba224bc2290f7a125a34ac59b0f4e1a543f54a838a462b92504c3fb15061092485c397075e0e8411489dd1216282468f87ab146f152c5f68a37187d2fb6bff8e40941308a41d089dd12162a5469e490b883e27443e185fd0b3614d43d583970fd61a2c1d78695136a005c010819f13761c7c48584152f7507c611a81f1141126d698b89b52e1d05e60bc8462952b3b4ca918ed493bb0ebc4ee4a37b02a3b6a4eec3a1045251a43de8397110f2fc43d5859b1a2224bc949924b26c91ef61d68bbb1a2224e49ad842b0f2f52bc6954497845234a21d0c06f072e275a114c3a100de08a424b46bf862a38ea24bd2db0bca47dc24b46b9a6ba39b224bd16b092d155ebc39186892f4b6c1cb8bf10f565be40af83970f2e38ec6bf8bec874301bc35c85570742125c3de86bf07464eac0af8a371c5d1ef624b86bf2756057c51b8397152a301a35fca47092f125c9a28e7c892f39f49d5839702be1afc4178c0c8743155c35c806f0742125cc2983971c7e221c9ac8e2e8f2f0e5c5a343a180de1ae42ab8497075e0e5c1d08c0c8aaf01bc3cb8557092d1e5e03784970f7a1e5c1d18a4c8f2f04840c783a30bd627742cd853503b217fc62f85871c66152c23587971b411ef6114841f04564b1471f8229083e08ac96287bd168e2fc496285931a2224c4995927107ea) (ReplayFast.packedGroup 6 0x47c7328bf115aa38ea176c42101460bb42f4841f22422b646a342edad3e047c73280a30ff217a420f84e30efe4ae440f83f105da456c065901b06de13143a744e389ba301a210c11f1cca028c20f8421039a138c8e380070ff217a489096f108ce1c6c38c8753103e1dfc4c889bf0f59138e05194171c65108605187f90bd25f3c8ad830909c610841fa9353107e15c4c3987533069138e08f8e6511da4a4cb1c8d1c892f125c05193c91a61125e24b8b5909b6456c08f8e650196138a24bc49716b1138e60281673049125e2718497023e39946028a750191138e05183f1023e197a26ec5e10c6207c21f4c0a309c6139c26e83e9092e1e744dd8b1489cf456c26d830906162c544d38b53082215521f4c4e309ce178405181f109ba0fa48e281671c561dfc95c8497892e3a4a271c545072a138a2a2c4e31c821e7468f44e38146107c27183e727b24e72271c4e70146137427181f101460fa43ff81670bc205a471544e3980a238c5dd41698efe42fa055c1f10f72138c2b040a3814602ac1fd85452e7a05a4a9183951805151608f80a30d2a02aa271c97325260434a15418b8b1a1e242a240ab814620ac20f80ab031617dc10d8d2f14e20e542b280f509c616e4aa645f7831602ac20f85f71b3e34bc1088a29214517de0c580ab1a5e168c108860e8b73069c20b418b831602ac0518d2f042a2fb472892c51c7d062e08f8e65015605a45ab8a6f180603241c98ad282d338fc055c0a3023e286c73240a381460e540b440a389ce02ac0c580a32e7235ea051cdc902d2028c05594211a5d062e0558c4302d302ac71f416383e216340b393e08147028c5ab80ab83e21afc20f80ab304e028c0b781ed2eca2d1a055c4e701461afc0f8858d038e1e2494f816302d217dc65d85e10a5e1e2c40089c513922ffc5f9874d0fea0fdc56b85b91b7a0c2c4c080ab020a2384a6b83bd03161af4be2480183e216342f087891976071c20f94270bee047c2958bf30b7236f424f80c30bce5df44008e788f171afc27380a31cfa1e2a40ac31110291e2e0f8841f1072340a35fc4e701461afc1ca84e70146379c35f8cbb0f1650845dd480181be132c76584ce8f1732ec57346bf9cee56d45a3445b884a2d6469883f52ff1028e35f80a308b607b4084841f1d32367c8e381030a6640f448e82208d7f028c22d84e710021afc71f8c4514de03243c54c45821207c46228e911ca25ba46ca4c4583da107c8e381030a665d9481e48018146200435f4adb89fa313a400d3cd1c7d1afe74c80a388b6042427381f1083e509c2d188010d7e028c56d8d6b2d3d2b6e0518315279a2b6c71d40a38146107c08481f1072a509a051c0a3100238ba051d3cd0145286636e8a191241028e20f810903e2509c3c481ed0c0229340908adb1c7620546c180a3020638d427e80e9189e378c1f2905495b7107c08481f1284e24762d18d6a8d7f1afc22d480183e21e242f08ad7188a36f44c0810d18a11afe20f810903e2509c1ca8e408d27129c73c445b89ce116c69786930d7e2b4a3c5c3ab18051afe1c98e3e8d271a4c1088e131cd91a760fc93fa8d27300c53780c88c63059c7154563883e0ed222dcdf109ce116c2b183951001158e40085a31ad61afc400878b03e21e242f08d33299e5a9222dc4e71be220043c5891c8147179c2d181090bf2141c2518e330ac6116c8ce86930d3a14e431887c92d3a366c051922a923b4f3468f478b83e21e243c54801997620045dd4815ae825c1a400c80119762ffc40a81f10f1217843fa8ada902b32ec73e8bf2900307c43c485e10b1a17e48e380071cee066c3e7927508264e6cb5a85c10b961fb42e785d310024ffc38d935d102a082c900898b0b0e2474305854108a23a0e99284c89cfb4f3473bccbb17e138ae9568567272d37c674c8de79b92139c0f887891a621e2e1088ec0819307c40b385e10b1a49dc21585670306061c4769397252646b43c581e1019228ca6e4c4e71d32340e65d8c0489cf399408fc11f268a139a4f6c3f527025a4241cd82716b11d263578d0322b1139e08f87af0a9627b42738bed1c8916be39d969889cf047c2d787af0a963b1c0f8883909ce1d241c98dc893db5a0408f4839b06e139c6f388391a56379c5f6811f306e27b47264de7823e60dc2d78e9289cf139c6f88de69c0f47145318bf29be32fb45f944e79bce139c5dd89ed023d379e08f85af18093786a6d83d89b8f2fb47264dad8cd61c5a392c0370e491ef606d87bc9b5718fc7da4da188723f42550c2c51541244601689109437286c0f847d3814e1f4a6bfc7392c6d290652081f094c74c840f845798af2298a6b8c2712ee534f69d381f09a77201487e4d2780563e42683c80720e922a609188a89977543c0f84beda6ee07c2519c5e11465289e0168a2697070184baa4a238c86288a5a6d3a903e105e62ce8178968b25840f840178faa005a599c71b0e321c7c003863a81db04d49b940eb81da03aa572c40d309919be30f866e8b6714842d94a5d86da5692517c271305915fe2bf933e80df28bc03748e591ca3a3251bc237307515861fe856093ef199c7d249218bc624824eece2b03e1047e08f957093770c54695439f88560e7c3e3437ba4fe0dec2a5479f900e1e7a41cc1f10b2a071ca8683fb0efe5f8c97a47d193ee3a62390c4d714b9))) (q (ReplayFast.packedGroup 6 0x104c3e792752d6a4e6c2e988030456082c09280f90262528c39486790cda0e3c1c9897506c20d7c90243e981c62d1449c935b0e6224ca1d0c0a3083e03243988c0507ca2b8c179c54d266e52149a194bf2a7608aa064c0c907420fa417983f703da028c20f81f1044a06bc3d387cf0ff220f41fa8b4c87ef1fe405189d913b6314c1fb96f10e361c643d68fa287ef028c60642f38146107c0f6822503e2309462c82f3035e2bea1f4cf4118090e860f880a3083e07b41128d1a81930324051841f0742089492743a18742305495d8e3a874344846024345865a03845b040c981922fc460280e31776104c3e7819b0146107ca4b8bf3180607340f88961125e4ad4949892d11c21774b0d87f51b9a50f440b8e6501861b5429a8343071e0e4c723859917ed058e2ae87bb206222ea071c0a317f903260b180c902c60d341f280e3014607c45e78c5d18c6316485b81d9081a4d4419685e312c20f5c07c8133125e1fb499389c082c7038c60281631792077e99b9485268652fc07c87cd055e1ca20b1cbbb065a201400b841f023f0764208856913ae0ed2071c0a3083e08ac5e940c9a60e2eea055ca3d268e07d40cc871f1f41028e07181f1083e032405185e90156609cbca8bf681c7047c0648e650bc2071c0b392fb02c502ae07180c9023e02ac5a783fb2e7a2d1c1ca8ae68157077c1c980c901c602ac0f891c907f6047c732973d03be0e545e841df81c603240f880ab023e39941fd973d2392374a055c0c9038e07c407181ed0146047c20f83a11cca178495f80ab1c9a0fec867877f068902ae0558a6281c703240f680a3083e0fdc23387f903be1cc42f484192de2038c1f890b71f362094110860b1f1a1bb433b84e50e51038e05183f70ff21064b788707019207b420f846709ee0fa407189ed03be1cc408f8e650bc2071c8ad833d14560c2c21190ff111223c4163957688330fa45a343f787d2047c73280e301922dd4c0d8afb072a2da21f4c0c903da028c20f83e908ce1fe40ef811f1cca178407181c70a0e287c8ad8ecd15b60fd41fb93811d3d0fa620c81df062a047c73285e101c603240e3842107d23b32210c5e10192028c2f487032a6e030ca1c8e528833077c0718e7b0192071c45383e987ee394a0efc1df07d246645c241df83be106406481ed0146107c23387f90f9e108427b80c90146287c283915b189e39d2210c0a30ff217a4b66983488333a4c1f4c0c903da028c20f83a18a3e119a0efc0e3019207b405185e90bf2107c1d087f908ce077c27b83e922b6313c71d97110a261f343e48a85280a60d21f4c0a3074217a4be78e3a8743032407193db038e0fa42f08ecd083e03240f6841927b60e8405143e9823e3b3a071c3e901c64f345ac43e9968e038e05187ff019207b42f4841f07ce119c41280e322b6032c176c4bf2055038ebe380a281930bb406483e901c6028c2f4842127da139a210c2ed01922c5417680c90842138c071c2ed03e210841f4811f1cca163406487b901c6456cbb088ef120e1f7c3428ff681c70fa40d380a307ce0bb40f887ff023e39942f080c90242349450685e90a32038a1f4c2ed01920fa45f68d2087d314ac051915b07d2108408f8e650bc207c417680c92ec223ac47692cd252646b45dd8167105e28cc0f293c503c20fd422881c528f2030c9e9906d1a7114ae17680c908421cc41f4882b13c634945dd80a30bd2108408f8e6503e20bb426e877f2962167c2c680c90f7217e45068d1f06a20e4c37f8cfd111a4f440c083f52e3217349e944e3862a298c69043e985da032458a842105da032408f8e6503e22eec0b383e9157e347a071c58d217e1c0c3bf94f112e246b42a084510992133425380e32f211086210891d05da0324695442185da0324051842109ce505c27144e797da351a210c2ed019234ac08f8e6505da0324051941708422f0a271cbed1a9910868be877f09b9032605193c9014617a45f680c90d62391405185e901921ac48c78e3287d31ee4997868510ae25ecb4c40c989c6047c732842107d22fb45298b49062a0322271c0a3023e399421083e912da2d1c18a8a4b0191108605185e908421ac45fb44218842028c4b68bf087d30fa46e383e9014625b471d4497ad8223aa210ce0707d3028ca178bed0146505c08f8e65084213743bf8fa322fa456c5b68a9707d11086051941727b230621f4c30901910bb605185e905da57a41f484e3039a028c24b811f1cca1084589899125261dfc47692b92ec2628a210c0a30bd20bb4bca842117850fa605185e905da5e541f484211ac1138e21080a30bd20bb4bca811f1cca2eec26e877f22fa351a24bcd31084362bc17643e985da028c2f4841f0a5650bca0b98730ae210841db83e90ff2274497897110e361c641a88a170f5a501440f442185da028c29598730ae250bc1f489d125e21c6c38c8d21282e45f450b87ac87d30bb4051936f043650bc2f4841f13350bb605183e9092e0bb49e48b150146125c3fc84e3039a10849c083f5023e39942f080a3143e3b32210c11f07d2125c27181cd1cca178405182ed2792107c20a94cf0841138e24b83e901460bb49e48d2085db0bb427180a30bd2107c8908ad91639138e1768b468843028c1d08ecc85db0bb4210811f1cca028c2f4841f09c64e0489083f513762b647c38bc289c7) (q (ReplayFast.packedGroup 6 0x1bc0d08cbb1cca0624051841f02d6156c729442383e201bc5a2893926b610ac1808931120e24bc95a892d259a1ee424b86812d310fde1fb81890846158c037928b014634a40c4806f0342028c0f8841f2d6a104c0cd92752736174c401822b041603e409887290cda3a1c1c9845a8ac7028c9e68e4a88470fdc0c4806f0342028c21185619c962fb47464423883e0f9485b822b044a0e4c9a896e1026244921fbc3f708460edc0c4806f0342028c20f928b1a520be63e796b50826066c93a949727361c7c9ff85d30456001c676820b024a094407882f889c7066c20987cf2cb10fde2118bed07ed108e03780a309c6028c211818900de06840b5841f1c96156e1f28ae3033614d41a683e503b24d44962840d07ae08ac0988c3926fe4b944038513026603e407a80f1025604944e093930dea0b740cb822906fe00942a3804c89c7399465d8e8a884707c4051806f0342107c211822509c5108e0518189260e392a0c4c06f031210642ee8b45125e4a4c58992fd1cca057c2118e3f23ae38ca211c06f031210645a2892f25262c4c7328acb1c65058e3c092b502c6205a1ffc06f04831dfc3d784431cc90626120806f03e20684051841f03121fe4187855b0bba2d144978931235a38bc71d83ff1cca2ee4a848167279e28cc0c08d1f236246943408451082201ac211455b848201bc0518e4b07fe14ae732931509b9108e0ec934728b615a41158133026212749578d9c87ff1ebc867430f8ff20fc40378fa3248a1dfc26e8e648313090440682bb00de07c42ca8419168a24c44838e411c5e0624a78424188322d1449c935b1262241c187806f03e206840518017083e5f9421583011c7e38bc21183ff04820bca1ffc41f044a05bc68f4241849238bc1f28a4d02420fd441582bb0342107c0f6887d0a56156c1ff83550456239c2ae9085215e22bc120455faa722bc2045c06b0116020c0d48b3f03024c8a2aec6810aba1ed4b4c455b900a0f940ec852b0ad208ac848452b900a10440ec856913ad108e0d08562861f01bc0f884190bba2d14496892f126224e496692b5120e4d6c2158e410f725a6471f86810602412ca2f86d50e821c1c3b38e3a81931dfc3c493a11cc901be06483ab00dd05b68ef86b480df03241ca8423168a156c49c935b1262241c0f88591061e360c2928c1b1c5e01bc0b68e3b2e0e06263bf852a82db38fc6eb86d3271e3902037c1f108462d14496855b1496071c4988907125e4ad494985dd0be227740f3802f02da14bc414878900de46bc81887bb0f6e1f6431f94e682db108c5a2892d0ab6360c52083111c76071c0f88591125e4a4c2ee81e713ba0c0401780c3061e028c20f816f044e293c5258931120e4ad42f880c903761584073977f0abe159c0c4947b20621f7c0b687810f0e1a0c4284561829e14a4719455dad261a6459988428ab703241ca830f1a3d15160518d2889c72ebc694439f81462ebc0f8430f81920e7c1878422892f3efc0f8430f861e07c42ee943b20310c3e1878b4d07ea5fe41ca8b46861f2904187849712da138a24bc1f1168a24c4483859129e21dfc3dc84968a5738fc8678dd68a27001c07c813f13c90d3e0b8834f2829139e3358257281e1c5222dc9751b1d022604492d8873f0324211839f072a2d1449792930bba032480c92fd02be116c5a393911c65116e22d839509c5116e1878a40873f108c064845b279a0e7c9968b58873f2d1449c935b073d116e21180c908b6139c3e08b4689cf290418784e38756360a24bc3ab1b2a20a46c684678b3a05ec988445b8192108c5a2893926b607b4520845b07561f1a211c0c9072a1062210c00b0d2510660518e3887ef028c74640e3ae2a2d42064c41f0146032411280e3084607c21f4c7ef294103260f880c901460fa42338bfc87d3032407180a3076e2fc4962935101f204c40998bfd0bba2d14496892f09ce4ad45ff840d03b220ac4b6834d07ed03265f88c052242032405183e917fa2d1449792b52526177420c8bf31116300a20cc0a314822ff2064c0c917e22b9460243a1aa5a1532071c0e308320e845738b45125e4a4c2ee842088330e840f880a301922f9c5798bc701960c240e383fb11121c8c2d68496874310640f840e38742038c2718ae7168a24bc94985dd07d22fec6e08bbe89c72fc427193cd15f5138e0718b45125e4a4c2ee83a108430fa492481c717750fa60648bda87432fc4051841f045603241d085dd168a24bc94983e927362bea1f4c0a3083e08ac96280c927362fbc5fd8c248743107c11592c518b22f9c5799121292e0c241f9909c8193028c0f8841f0192089421083e9074103260f880c90742038c5a2892d0bba50ec2718bf109cf2fcc9a880e701f22fe4272c70f259d138e0f880c90833038c2ee943b0146107c1158bf1258a2fca1d0c3a1083207c406484678bba50ec5f94419874203240518bed18390e86051841f074208940f88419084706bc5dd441981c62d1449c935b07422fc40648bbb15ce0fecb90976287430764064882b01c617745a2892f256a0e845f8840d258a4d4407c813102662ffc1a693d307ef300cbfb89c08743028c20f822b258a2fc2064c3a10192038c1fb80a3083e08940f884190843156c5dd44198e6247142ee81f10b222b7475f43f78146107c0648731180a0e840f88bf10336) (ReplayFast.packedGroup 6 0x37a40378b45125e4a4c5898e65002e2b2c6ee40e3811607c4071852502c60e4c6c28bed1b2d058e0378bbd1c81038e04580171bb22fb46f5408b968a24e49ad806f03b2038cbb097e507ea05a440293072fba38ec2aa8169100a01bc0f880e32fca0fd40ec93070ad25f745a2893926b610ac090830906021494498932b120e16545a38d831c7e022c65d92af02c639920b4c0e3168a24e49ad806f03e210ac18097e507ea07644988907125e4ad449692cd0bba005c0d080a3083e05a44b6834d26a24b1411580f1026603e40c183932011060e4e095670daa0f743f688171d321ee4416941d2d3105a65a2893926b601bc0f8842b06125f941fa97610a4a24bc8d6816b002e05a43ff83e707b253dc8458e65146638ec5a38d8308a2549c7194169968a24e49ad97611c8238ec2118e3e81c7005c07193071bad058e2ae87c906aa303a071cb4512724d6c4988907125e4ad42ee801700de07c46f587b92d32375c4b68de90856412c21187411bc9010e05180e31c72448405180431c9601bc7458cbb1cca2b2c73340e38086028c2b04043802e01bc0d080a3083e076420c840d069a4d44962822b024a03c409895131bc6010c1c9977a8087406c1b6900f21ba06ac167913a802f010c5a28931265607c40b1806f0b2a005c60d9509133e39940af91d701c60be472240e380de010c0f880172a1239942ca8c1b302a058cb408e52802f010c5a2893926b610ac00b8163061e05a41a18188802f05a400b8d2117da34c200bc0170146058c0f8804307fe0fc40d18b45126217740b4818900de0684b40839327a639941fa8167279e34f48d882791edd010e037818302c60fc40b580a30312038c1fa896f2dae4f4c61c87f90242170c2e68e670a560d341a883f11e4e010c2cc819c81c7060c0f8841f014601bc0d08169044a06bc0c281c703124dd41c980e2830715140b4c18902c601bc4b681690bba2d144979293030e060c188855716264bf4732815f23ae0e4c6c4418380de06240b1818302d22d1449792930bba47c458992fd1cca057c8eb8e68830f29040b4c1890306028c936818702c61fe41f8806f039639940b484dc839706240518183030e5ad40b181f103361fe420983f11e4e1b5438387cf27fe0d4421588f12772072c3a386850726363a0e5c7f90bfe2b44485867724623d1a0c3c1890146060c9368163031225b405188e500de10a44769293030e39945898e4a830f058c1f887af0e0620820c1c1630df206240cd806f03e225b41f88187168a24c41ff89070cca060c3dc96990d02072c19682a707ea0814105813301e204943b4872d05f50a9e03781f1168a24c448387b92d321a045f6892d259a20cc38387690a5239120e5c06f03e2061c5a28931120e060c3dc969917da058c1f886f907fe19944979293125a4b342ee818912da066c0d080a3083e08ac10283f51a7a514418085b70fda3c9c732816703c646c4061811704f2513c594418382c60fc437c818703e20ffc3328b4512724d6c49792930bba0624890819b00de16540d080a3083e072cae092fd28562c4c215812114ee0fd40af80c31cca0c04102820b032e43eca92822b01e203d40c141cb82c606244b691211ca5061e0b1818912da448405188e5030e2fb4725418782c60fc437c873100de028c77f81cd084a23ac47688e125262c4c7328f270fda0eec1de82a7030e0cb407082fa830f058c03781a11cca1ebc1f8880d0576028c20f822b216242d432286e50ee225544b3879082c706241fb81cb02c607c403781871d324f3454a41638312066c0e580a3083e058c1fb806f03420bcc5a683f50fa21f3c420883d2736174c401822b0416528c09880f9024a1ca433c84e3071e0d8417a42f38312058c0e580a3083e01bc0d082f307ca4d44962822b01f21cacb2691608397028c20f816307ee2d1449c935b03e2062403781a10856072c112816f06870e4c3cb41cb8312066c0f883f700de5f941fa8b45034232ec73280a3083e058c49792b50bba072c1a187cf107a4e6c2e087ed0b9e174c115881704161b540998125099d0d0e0f8806f07ee2d1449c935b0856058c4988907125a4b340c4834317da3a4cb9483931b2d0d0e7268e530f7216bca2f41cb85e60d341f281d926a24b149bf83d707a630e411587ed055a144c07a929b27261dfc0cb855306fe060e025802482c7058c03781cb08b62a520b1c1f107ee01bcbf283f5168a24e49ad842b0602068465d8e6503061cc4498932b120e24bc95a9293125a23842ee85f103120aec051841f039608940b7845b092e07343fa943d276a205c5078a0b0186058c36a83432d320e4c29a87cf0bfa165467e82791a4a06a42cc81811369125e0f880a300de068420f822502de348222dc18305f34f340c441cb80de06840c481830146107c98382f8830f5d6c697418383120fdc22d816b0146107c5a2892f235a4a4c0f885dd00de0684bf287d1076e0d341f2855b228239941198bb902ce13743c189e11466060c0c391b10696072c222802d27cd116e05183f7168a24e49ad8931120e24bc95a9293125a07c42ee818900de10acbf2830107ea108c22d81cd287a4ed495a87f5102e1b54061928b076e1cc447085f10576068420f8d3114f229d40cd834302c65a643408767092e08ac753958a892f5ccc737445b8846)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112c366866d0c76012c1418fab286246cc3e582b91c8e49a43f28d069227454c8af91612f4a19141ba916292230b3434e9161022e20d48ac874104f20c6a486c6790d9a13a4afa81eb279a1cba41ac7570cda163482a8051106643dc1368254906719b432b935f0506467c355469daf4e32f46d586470c8a43dc8ac914b22c619cc141804b09025e5c3d594b880f7457c11f912500f60aecc55927b1fc220cc8a9811d22c21a748ef826522fe456431f87c9128e25349018913197a42ac87b90550726254a419c4b9106a1a768a586471fc245fc8ac8279097b5fc449187c880f7320c8928fe100f6454c08e80e1160101ee8af823f1fc2449425c914b0c8e01ec8bf91590e8209e454e97f080f712e48a58647047e3f8489282db221a1adc03d91590e823804bf8407b847e03848928fe10f16458425c914b097a2c043368757047e3f840168647224a3e6c7cf8111216e41546fb84e921ee014c136883323321154481886100f6068434e8222906708fc33687570cae0a64355478b8972452c32397a712a2255490188c323c632f4bf890f722b219cc141864d05b64434510878a847f3f8489290e7005609cc48688332056432408b80d7047e219a419d12521ce09cc01584c52296193c42684550576455c481886114da20ca486cfe1224a439c139802b22be0b2c3eb88b310d22434560902a921b44948af90e705963f8401582730fae22b4467890d22a61d0c6d7490da24a457c873864905963f8401582730fae22cc48084b908aa452a485c7310eae1b84359916091e30a5c12948ed90ce22bc37f48e7837608aa22bc80d052a382412991df0faa1e94024914b22c6115c83d48e5a5ee409235ec73b0d79238e09890b6914f271c050488d859e5762445c4d50e2d1b3e3ab86ce911304cc85b48799222452a43bc64322a641548b0873909ae46244ae894b2c0609944e397a890a31d1483148438c8619a454489471292480c456825700023f2a420d60700063f2a41ccfe1229600b43208a6d2a8a581241ad27b22c120ce97b9054905f0e342c3482b953e42da01bc455006e41ea23ed82b013a11f4246982e903f00ec09d966290031cfc8a947d18cd21a24494979e8f931cccb0146bf8d7e1b823e3c027019a5bcc53647b781521adc83d86e1005e47a23cbc11b00661edc06b86190c82218c8ac88c32f5a572488647878c8e3eb4166878712021edc3ce810d12ae454c05490550f2e44323e0c65d05d242023d3c0a70f4d1eee16894588f6f00cc08d94e301ad1e9e08786988f3b00ccb1084548f2f123c7e291590f2336ac8b0478ba40e41523c3c033059a3eb48f280d68e9b0464af34747814e2ad402a8a5a8e4704bc04e4715a21a02a4b0346ffa1ce193c01982468ddb051485b46d38502584a367c66d0536345235fc6b722191af613c81172baa443436386412c0a25244a688ad10be288cbba90e720aa0b7492346b181ae479cbd246998c82579a2d5c0a9014e16ac8864695824a42da349c143216d1a0e09b90b68ccb135c67346318906452a307c2e923f9182e4578cf28bf73de487b45f79fc2439c8fe82690ca24d0487b45ed8ef2561a2f2c7e304c116e68b08fc520a90336053810b019916be6a588b122ad16aeaef90548b1b13a48dc45698bf642da2b2d5d121ed158e1348d808ac3464c669455d994a5a34651455b9922155e64783f919411556b238ca08a8b1b3ca51452b960214960748c9489bf0b0c81544ddac2a43da26dcccf0f12399224bc7891305116e14490f6884b116c21298771e69116e6ab8d7907f23532212c3fb07fa3b92211d1f52c0d0b7e8ec84c9099e011c232862105bd0bce77381af1a890a9e00b82f3054d07a62f0937d123e246c44e898703d216dcb35441998521e2461743ff9dc23b9c3c48ee887ef0aec8cb8827056e43421ddd4d121610e7e15d833c813700ec04d43518bca165cab74179affa24820b9c17902e50d0e0e380e9093221dc43c8835252616ac924430fa50a510217ccd1322490bce1fe8e42854f06140e380171f9a16b48c687b91cbd0816a8594d483e3137c38794df1366159c486899728fd072e5bb80731b61068e72e870f1cad06768da8de08313057c0b396711cc9061e3f787f51e11060e10b957082d3005c73041638a0e508a071c0171cb9028e00b8e5a8117178c9b3406f802e348a021cbf5002f01bc021808b01c65f94a8489dd07ea39940af85ed002e1fe43d793ea802f07c4037804301c62d1449c935b0856107c05181a103da08940d79815002e136a071c0e301161fe420c87cf00de010c0c281c729364a32071c08b014601bc0d0841f008607b41128185038e005c0f88595035e4a341fd8ee31c4a2e440658309214249dc732815f0bda0f9c3d794b12f723fe2045c1f10086028c03781a1083e07b4112816f038e005c6f4808b0bba2d1449781af252649245ab408b8146010c03781a1083e07b4112839e8087038c5a2893926b6022c02180170856342c1818abe81c7010c2a2408b9a3e010e021808b01c6058c0b491210116038c0b1816903e22d1449c935b0856149449785dd002e5e6ca798017083e0fcc18092930aae50ac06191a882d32d1449c935b2ec205a41ff8e3b1f8e05a65a2893926b610ac49792b525261774717888b1c7d058e07180171bae448400b808b1bb2) (ReplayFast.packedGroup 6 0x352358c0ff097e40ac25b914b219223b4358916101fe12fc864902b096e452c019807b224a48cc06a905501523f1488646b181fe12fc86490e7096e452c89286bd01fe12fc86490e7205612dc8a5803300f6449437f88ab1166480c434923301aa415400284eb21ee099caff44eb851e583a07fc07b224a457c275882b22b21d043c391530ede03fc81582cd02361ac48b086d321ee574482a8b0d127304ac85b46b18c7e36ac358895700061f9643480d281ff1e1c8a9915f1056456431f91250e8213ac03d80ff0da643dc137866912de24cc49c9055221a0b6ca2c40ff90561e1c3b79153224a457c8ac874109d601ec8b086b301fe0aecc5587e521ee09bc4a9c721122722a482a47e5a2c2454c14087110fc903fe8af91610f0e4194415876f224a45643a0807b09d600fc11a89130166048c02b802501fe254c87b40ff80ae00fc7cd8f9f05020274b5f8ddf0b4e063407f834f2da91e1e8af882b22b218fc892874109d601ec01b902b059a1e1c8b086d321ee09bc3348939221a3f1482a88d5821a57423c3d15f00f613ac415803720561e1c89282cd22b21d0435986671b5625444ab89592406230c493886911aa259c87b826f156a5e746d6831b04ae415488684d50212013c7d04967807e016c1408723013a415408480a701a51e1e03d91250f0e18c201bd15f22b212e401b896712df0aec93d98aa92cf18fc89287410da643dc137866912724434440c2db24f500de8a5915f22b244948b0803721ee22044a9c26f13ed00de09d803f22be016c1408099006e220615d8881315500de31f8dab12aa478c0dc8036905713ac03d829b1056254c33686cf099a570cb16895d86e6601a4a9c82b09d601ec14d8657007e3e6c7cf916112a61dac26695c309121aac357866f035a601a4a9d15f224a20ac815807b09d659bc15d829b007e123c3919055014e0434069886b12b2242e1ba97a70c8a458a391c0570e4520ae03d84eb2cde0aec8af912501c20b6c88686b710561b3c8a9874306ea0dcc4f89163262241ec32295c30dc2452c4aa91e324291b3e24786ce90574494275807b2cde0b6c14d80e10576457c8b0873712161dac48980571055242e89291610e6e443403d848f09721b448a590551936191c92991d3121516e608d803124b2288a275d12509d616e43b7915f22a61d0c64d49398d6e2d0cbcf491d8cf21b3493d92dd04c64f3439344eba2be44942dc91530e86439c165864900f613ac81582ff099a046c01895c301ae1ac42f5886b22c2133c4ac84a70dc21adc8ea910c89d7457c89285b922a61d0c03d947521ce0b2c324891121ee099c48e916112664154275910d0d6e1b844a88955118622bcb1d80030fad13ae275945892671d0c08a8d0106364824ae744eb81c21b3405b8239224a099c03d8f9b1f3e015c27589fb054660ac4f889e718fa1b44b5f8587004a5abc0dc87792829247613382cb0c925e944a88955240622bcaff80010fad244e8b091530fcb4154b2786648b73457c89290e705961f9481582ff006216e487b891122b21d0413a8a232bba22cc35986b710d2458488680d5014a47522dcc031224a0b2c324807b04ce1f5c45588b3116a230c434895930d616e2488d84b00f516e691997a70b7244323f2d15f224a439c165807b0972452c15c86bda2b209d442642b9a1ce457c89282cb047e43dc133884c847f016c147881e80f744947f0823f00f60ae415d86bd22a604743e3902b204a1b1c3f2915904f220cc92390549067009c05397752de6033a3f2cfe1224a08fc03d82b905761af48a987c72056009c812811d0fca43dc029826d10664584a2c9055014e033c45bc86710ba26a2419c7c72056009c08e8cbd1172219406780a503551f96363865d050645c23e3c11d098a22c48a58265005a45fc8ac87450c82418413f90f68d7b0aec25b84bf229640ac812802d022e1b1c35e91610ea6516482a8051014e033c433886323c621b4bf891590cda03bc38ac4d50e511af625f902b022e12dc8a5802d09761af48ac875d0e2a43dc029826d116e32f238ac6c7261219cc141926b28624f54b6242b980f608fc7f091250572454c08e87e52056009c06b886710c6217446187151066456413c89a90f8e014c82a90f704fe57aa419c23f00f644947f082b90fca40ac0139153023a035c433884b10c6230c38a8833221a572430d891121ee014c136825692231d4433686c11bee0a0c9178835a33e1ca2419c07b047e44947f082b90fca40ac0139153023a035c43188c30e2a1d4416e945920aa20cc87b826d0f8d1c5681591610e2a45848928fe122a6047416e92f720aa053cb2784d716751f967f082b922a6047426282f11162452c3f2849d190d1f960168265050643dc029807910b2216c90188fb08aa185c12b42b9896e12fc8a5902b005a045c06b886710c6212c8f188c32fe2456415c90f700a609b465e9161106a4434ae4861b04ad0ae63ae84bf205612dc8a582350ce60a0c543926b0a0a115400386190c9657248b1910d0d8e4ba203dc23f1fc244948af807b2056009c166811701ae219c431886b10d2252c42588c312b2234cc35910d1222454c26687432b9e244c15c91590c7e09e434442b9a0560b34013811701ae218c433885d118661ac8868f9b1f3e0ae487b805304da01e215cc2350cc6)) (q (ReplayFast.packedGroup 6 0x45648b191df0c7a199c332914a88e30aec8af86b308e20a4cb37908123de477c8ac863d0cc243dc8a5866722c608bc332c4450baf0dcc1b085d720f518ce11787330cce1accaff90a5117224ec48487810dbd11c68af90e7059e0aa4815415781fe0aec8b0915f0d6600047f0847102ae443411882c72056277c8ac863f0cce1ccc319914b097a00b4a7382652d72458c1b08771228118ce4ef915923be09f451790f682af3f848af800123de43dc0ab91590c7e09c425e91df052200020abc00123de43dc029822f13be195c14a902b04a6477c01380492296133483d84450ec618cc82a810b014e033c43391e3109248540ab95a922c518ce09a833a88e33f8407f82bb22c2457c359800121ce1924167902b08e243dc134863322b21ccc2dcc4bd097216e48a9872120a918ce1348001053e31ca2dcc04724cd11c68af80ff21ce0b1488682cf2056192415d9161000211c48ac91fd0e6616e482a84bd0972454cb2787650cc912f67f084bd229516e681580b7056a18a4142920688e303fc15d915f058a4434167902b016e000415a86330c52188411c91611f363e7c92882891f56415449b825f236611c403391510ec6454c26b8c9481ff45848af86b3000203fc8ac86670e6636ac4a889551186249c8f185b90da63f843a3910d24a6581c38b90550152135402b8f2b20551d1ec3686610cc6458c8a5921506e641ea369c5b922c236ac4ab886912aa478c4a892032fe2452c369893d21ed1b4e000827d23de477c88682e7205602a401380d48b7345846d5895710d2255445789511186480c00090e71a4e3f842dc910d24a6415435e902b0d6243dc135979c8d7b00c491b46b1850e015c7958ddf0da116e66d58955115e439c6938fe112a2480c00085b921ee09acbea8da92056415416a88a88b73439c6938fe100020a1c939837d205600c4679437d85aa540a07fd15f22c2000407f89df0cae0a5481585b91fc261b488680a92c0e232443480d501a600bc019810920f6452c1be95c3091217ac9d080a08b7300044ef902b22c2009c2dc82950cae1acc8f782d121ee094c8ef822f0cd601248a5907b088a191c1ba836122c6175e8a081b9a42a1dc449240ffa2be458400090e701fe3f84275902b006206e42dcd7e12219159699a80d48373439c000916122be03fc7f084eb205600c41508a6921ee159482a80a7125603548a98867028e123c45780a1037223dc83d4565854204b402b8fa11bbe027405094750ec65b241d9833e89d70a8487386490d663e6c7cf813905524434275905524a6232c4ac89f12f4a1b848a98731091e207cb6480a10fc6420a275c64900ae1b4440f848922a6452c18dd7a5007223f422a42a9827200ec8de40ffa1ce19248b080ff20560aa487b90e70002494482a80a70216296207fc64922c2000403d910d01fe43dc154c05304d219ac921825681ff00ac324925120aa494c46388af048d01ee00082d51905000603d80ff09d600fc32e8001057623c2000d1250d62454c2dc91590e8a13ac35e80ff00f60004815811b0aca443405480d310c621a446188d305520c6c132826f21ee016c7ba8ab107062b3a2b2c65d007e0b74a2c825320aa0a042b24001a24a1d1426288b122960994140864121ee19a434489471292480c47d8257000211522dcc4eb0d7a1ac48a980ff00f64494b37829b05760bc4917902b09121e5c8a544eb81fe4b84873912509d6456413a86b122a616e407f44eba1ce03fc35e86c10d6219b43a884eb057643248ab89ff28b212cc263926504721ffc3948823233e13bc8c2844d0f4113ae892807b01fe1af436990f704ce1ac48a984eb221a175c81580310236035c4338863115e230c7e586192b89175e89286d321ee099c3c344eb8d7a1ac48a980ff00f644946a5902b0062046c06b8867115e212c27590550da643dc13385d68da719b44b244eb84723e6c7cf80572bea13ac80190f7100a099c116914b0896010491592108d7b1ac48a980ff00f644948b0873d0d7a0aec970803f0cba094c132828121ee1b4c88691a90d76254a369c65d007e094c14090f72cde45646a5902b02364bdc82a84d70e8d1af63589153224a458439e80ff00f61af43ce91590fca443435d86d3098a22c48a58265050219043e890f68fcb1ac48b086bd0f3a1db407f9153224a1cf416e8c888f3b1ac48a980ff00f64494bd6966f221a0bc4369c6bb2056572408d80a90fca232235ec6b122a603fc89290e70d7a456413a85b98b721e7235ed0e70d62454c89291610e7a1af482a811512225ec487b46bd8d62454c89291610e7a03fc35e90f704ce1b4c3ced02b0f0f131437fc84d22951b4e018811b157a035a35ec4eb00f51ac607f807b224a12dc25f914b205600cc358803f0cba1af415d90252cde094c8ac828121ee1b4c8b0945920aa029c08686ff15691b4e03d86b101fe197401f86bd0576094c14090f704ca12fc81584b7229600cc89286d320aa029c0868da90dff5c2406746d381fe1af415d84bf11ca449235ec0ff0d6201ec25f902b096e452c35e91610d9e456432086d3221a02a43ce46d380f61ac435e91610d9e456407f865d007e12fc81584b7229600cc89282dd1f8a094c82a828124662abc87b46bd81fe1ac432e807b007e12fc81584b7229600cc211910d05ba23c2211c0a90846) (q (ReplayFast.packedGroup 6 0x457c03d9159007a40ac06a827d2bd6055c82a40d580f6456402a800121ce03548fe826b09b90356000805522be01ec8ac803d205600c416797d5116621a435e80d501ae443405280a70e5a4154118915302323f8485b805728ea2892118c75b01da1634bf98675290900f631f80ff221a08c435b803d21ce0b9c33282652d72477c8b1914b088a1c5c7f0961521ee19a42eb471784ca477c8a582712fe243dc47c8ab106e60d8446b907b22822b3c7cb4665807a439c17380ff221a18fc3328fe10272585414990f706761cc4af689128ccb00f487382e701fa43dc30591531ae2252447d82912fe2477c8a5460b89721596bb8914a81fb19e413e95eb04be477c82a804f22965fc4016890310c201e408481131d0a0cea01ec0ff221a1adc16280cd1fc2585487b826b2c2a43dc33480ff221a0b1435b863f244e415402b8f2b09d2454c39f86e112aa22bc3eb8035007a41ea066c63f1a4e22cc45a890112b25fc4370914b0e7e12e48a9407ba2be015400087590cda01ec87b860b205619940668e170e42000402a82650cae1b7c88682c70152009c2b240cd8cca0994000805500f643dc305902b0eb2457c87382cf04d23f84066910d05fa1adc35e88631186250c82a812d0675033603d90f70cca439c1348fe100020154305902b0062457c16782650cda1d648dc80fd20aa467c05386ab01aa195443380cd229503f68dc84a324f204b402b858d01760cfc07e84cf087e523a332c00100aa01ec87b860b205619b43ac915f0cca439c32b82951c2e1b7c88687170e433f84367848909991c5e02980270d62219c36946df85a21b348b846d381520b1c06a46b1a3c621747d689a9229612048a946658002015403d90f70c1640ac336875922be0b3c01897d5116621a435e80d701aa443405391b920aa13a470c9153099a0464ae18fe08c1719b43ac915f13be439c07f910d0d6e0b14305826504d23f8435890551286231c06686652295033601c80cc8d6304e401d875900ae1b444fd96bf24760cfc40f8f2b0912567425185c30991182e4ef90e701fe4434162866d0eb2182c82a857b115618941168fe122960a84332c4891591182e3ac8127053e11c619f81b9887e41fa07fc6cd06f901ee02a866d00021d647cd8f9f0512592412f806700ca454431089cb0e521f3c25195e10916391a02ac00122c203fc02a87c11fc201ec8ac81b921ee09c4122902b0b56009cbb89617229622e425b886522a6046406742458cce3f8425f84c522a6452c39c864115365fc20dcc07b22b2000407f80550f823f84174827d1162477c815914b0b561904af3874d0212454c3b0833a80f7000407f80550cba0ba48b0829504a6477c024914b20f6111403d910d04621aec12290f70cd60dd41b091632282192c0dc424580aa03fc00082e90cba0a54129800924ae0e5cb30407b80aa03fc00082e90cba0a54129800b0ebe281cb6285ef0ffe599202ac0ff22c20004873807b00aa456423890f7048a4154aef910d058640ac25f852d22a6240439c894d15110916873805522b211c487b826b0c8603fc8b08da9117223ec296902b00620912296c643098a452c01c845488e3458402a91590cce439c321807b01fe0004238910d058640ac25f84c522a6452c39c803908aa23e44808927129a35fc34490550d6247f2238c05522b2439c23880ff22c20004aef90551a9606ac81580a500620d64143852d22a6043c39c84d7019e21ac281c9150a0514b63b0814706750d667f091fd02af042c419405580f6439c23880ff22c200043af815721ee015488682c3205613148a581931fc20a842ac41938c9e00e413480532ede57fa02ac00101fe439c238807b02ae43dc3af91612bbe415402a8193205616ac0188359019e219c431884b10da36a4077826504d2135426b8fe122a6051c2478f7b091610fc29643598216043c7f09153216e10fc7bd41939a9603fa0abc6510ebe45847cd8f9f24a20a24339934120aa377c0038157221a0b0c056902b097e13148a9914b09ae00e4327845511f221b41238fe10aea5954687819322a1091e028811301dd055e92b8673051208dc328875f0d8e256c9848d091f561e841ac407ba1ce03fc03d91590c86091c886815721ee09ac3c3902b0d7a54a4aeb415781fe182c7f091610d7611c40008157097e1ac401d813910ee0392305cd27116621a448086bd2fe2182a123d0e700f611c412380fe8c17452c22dc4c52055091e87391591a9606ac81580a500620354305886680f7439c23880ff22c200043af807b221a1aec123826508b643dc1348fe10ab2055e81585ab02ad156609c833a88b703fc000916124a2415492988c71192478c43486bd205613148a580390c9e1152123d10d22c2360415082891fc243dc7bc9617205622e426288ad045a452a03dc00101fe439c8b095df20aa01ec53490f700aa0aa481585ab00620354433886310da03348a584b722a6135c08780ee819b22bc327824680f703fc873847100021d7c36393090bde577c82a82390ca245847cf8fe1005601ec81580cd10ce212c22d82690bee43dc6ef895b0ce6001c2ac81aa88b736046d4845a88e303fc8b0800105760bbc16b902b221a16ac35d8157afbe1af207fd1610002457c35980ff0576055c238910d04620b1c162902b21ce277cb6882932102) (ReplayFast.packedGroup 6 0x175c357986d22a64584244910d0e6a211c8a5486b9a260cfa424c4eb2056457c135884910c70cb40b64849a1ee21244198fe085571cc4000801721ee1d8c3ac86572cde454c8b0986d05760cac33586b3221a02a41558b4b1cb6232c27d97b49093000400b827122b21d8c8a98119216e10fc5be8b8116f21644a04896084d743dc873826904d63f848ac87630eb2454c8b0892b20aa04b4419d0b7087e239a38bc5c111b1158e2e0948c8ab3170ca5e44eb89d6156407f82d522be45842b18127028241548a994f709ae1cd42788e748ac70b5419d455989d61c5c09381410272457c87b910d20aa454c7f085590652158c87389df22b218fc138873f2bd9158e16285628ab343dc000801702723f8441990e705ce1562419c2691b0d20ae796801719dd1c5e275915f221a06e438b4559a1ee277c8ef915922965dc42ac8fe08e2f43dc00080c306020d0415d82e721ce1c5c134881f9fc21f5e47390b68e2f005c6dc8db71656177427f959f1be615ec01a88ab0fad13ae27580ff05aa000487b9161002e1c5c0938141066a41548a994f709ae13c472b471781fe458405b82d50e12039487380470076452c0c98fe089d713ac4ef82e72d72000487b915922c6005c40f814102720cd43b28fe10e2e361a40fc2e723be452c4ef915922be1c2401e97710eca3f8428d97ae89d713ac3ac915f007a45623f2c4b1247d188e71b92c70bde188c7e785cf1d0513ae689800122be43dc88690e722c2005c1628d8704d209ac7f084eb22b11eee72d87b7802e32623cec06522a11e5e33c964904be004c9e6872c8f27195c905472f8cf21b343ad82652c92097cc1f838300261cb49e6931d2bc21cba390c72122a91a6634c914e8f0f19a432186872ab2575a35ec6bd127d1df68288feb059e40fa3a6d19b185a20fa390d0e3058a441a35ec6bd04d609c47e446d3a07e0b1482346bda1c63f7c13490f48a1f1b44287978c8d33441416290e08ca71fec3298f72837b044c82441b1837a06c42c34689846a4ca4974863186c21df226ed72d19210d6626e83588bef136c66845e5a79a57d2159c2bb0565175e32b89688aeb17fcc0c452da86e082a282c6750e5d134e51584d289bb047408b9020897719b432b86ac80f701ec7ee81151f710a16142903888fb00fc67f447b8a56319206bce810ade5662069c0d30006035a22bc02700f10d667d9811b1fc90ade15b8fb3021a3ee215bc111022e3faa150d1ff19790a160888fc082af19cc3f485e4827719cc2bc838d072e11ea07ec05b007604ec23e40ed8c9e00e422a89231511029632495db0c4901ee08e81112099015608e91e0803f08e48da82b6801304448f040018002015403d87550d82007c3e082e90cba3f8438280ed22b20294132827104a643dc0049610814b000402a807b0eaa007c174865d0d821c1407691590f823f84052902b0b56009c07e90f700a6055c25b91530232033cb79807882af000402a807b003e0ba43e08fe10eaa1974360870501da456407e856521ed03b63368456814b0a44458401f80aa000403d87551f363e7c873801f04ca03547f0961521ee09ac8ac86510aea48bcad78491091e12243f191532296161c05280390c9e1154886890310d603b481582c30d7903b601d81393055035687386c10eaa01ac13491fd0bee43dc33692511069007e873807b00aa000400f8fe101da454c052910d01aa40ac01882c30d7a219c4578fcb045a190c8a591590542122491740d5ac2a43dc87382ef0272035482a815722b219a4296976d239d055e3aa82a10675035617788a8814b01ec02a80011f363e7c16b95df1a9606ac06a9055205602942f784c1021e27fc8a5869922b103b603d805500023e6c7cf84b7097e12ec8a5902b01aa443416186bd2a5208b206ac6c10eaa0b5c4a78ff30ffe20144e58704803f439c02a800100f601ac06a90f700a603b48a9801f221a055c81582c3116e1af20abc05300561d5426282ef2296193c22a890310c201e408490b7087e0cf200fc07b00aa00047cd8f9f04720b5caef8d4b035653dc82a902b003e02f41ac86510cda52044ff40ed80d6439c03d84b7097e452c815864f01da443416186bd2a52578a076c07b097e40ac25d80550d8200043aa8f9b1f3e0b5caef81ab129e3fcc82a80bd0ffe61c41ac40d580d6015403d80010cf229ec25180d52bc20a1412f40d5800201ec02a867914f61d5425f93190a0a40ac82a8d6d06b101ee02a800122be01ec8ac863f007a40ac06a815704ca175c7f080ed22a6133439f866323be61b41b982bb0f6e4432076c0550002175c7f080d502ae09948af807b22b200f481581470eb603b426e9055221a029c163963b119221a436980330c62229a2ebc15704ca0354000805522be01ec8ac803d2056009c13890f72bd647bc82a910d058e1b4c8fa879282af0354000805522be01ec8ac803d205618fc0ab8fe12c2a0a4c87b86690bae454c266873f0cc6477cc3682bb221a1adca30466592961a222ebd61521ee0a4c0a3875b01da415426e910d0d6e0b1c91344dd85a20cea076c75b028e13a407697f3067e102c869415780f645640ab90f7000201548af803d2056009c2eb9055014e042c26e80ce8baf000402a915f00f6456401e902b004e03543dd910d0da613764338445909624f20abc00100aa)))) (q (q (ReplayFast.packedGroup 6 0x44415c8fe081c70a648af90f7224a182c82a8001002e099487382cb1bb60bdc07182a31fc1038e32482cb0002005c015826b23c2458408e91530eae038a305c001002e099430590e705363f844628111221a0c7c468884b197a22048b0460b8002005c165831911a2233c425893b2b9e58022ebc29f005115eebea88b310be5dd2275d0510582411a25dd21719790d3e2bd921c850b02dc16d8708817b17541e580bd0e5909be41d96fd26c106f60de911a84630a1484e422f846257d20d8d14302324072071c66d0b1901d601580750c49027e5a58017160102760718c9a80632c3400b8b7a805300c48af90f7224a027401491590e8209bc04f822f1b0206c481582fb069e235482a8fc513ee45821a7d12504de40ac8af874122a6046cae88b2f127241520d8d12522b209bc6c0915f0e8206c431f82db221a095635b87d0845f00c487b809d0052456404f912522be06c401f82bb31560b3412994ef205506c6892826f22be1d0487382cb1085027e892826f22be1d0431f86691fc2027c0d8834f04de3604029915f0e8228c431f8669045e0b6c1ba910d1042458c35b979f1baa251485241b1a24a457c15d98ab059a05ce81594ef0b75027e8af91250e8206c202ac02b00aa454a014c03121ee0274892915f013e00a47f081731b221d0c39b91530d9e45820b9c0291fc2457c8928491013a027c6c090e705fe05cc8a984b90572452a0b9c49102e6122437f41738e86370a014c09d000244948af81730052454c00b8491013e09ac8b087930902452c016864700a6115447c920304a901f608895d28053014c04f8491002e1d0c08e8dcf05420c848b088d10f262174358807900fa00a4155d8551a2105ce8af91250922027c0b98d8084d71cdc150417380a644948af90e705ee00ac31288ab1166480c42f8cbd00f229b48b0811d20aa19b42c69152813f099c13690e71fc20dd41b9836122c641ec8a08771013e1f5413584890e4a452a04fd07b22c61abc24482aa813b44948af873102e61f5404e91590ede1d9c334863f04de5fb43439055128e480c461809f09763f1401b910d30d640aa04fc93d1fc10276892915f0002005c34f849104d636042758fe10bae1d5c8a9860b2d860bfc17d803f1266415402b80bb2bea027c04e81a7076628b49b4460ba2a644948af86d112664152275c69f04d6124439882a122c21d5c8a9811d0642234445791e30c4a289c873914b12ba47ca135cf9f1f36099c13690e71fc20ebc01f87e90fc6027c02c91f882e71cc4892915f02e645643b787670cd209bc13584bb006e40ac1668d8105f63f1455d905489774494137915f0002005c87382cb1b020bdc7e2905508ff47fc55a426b8e6205cc8ac912504de3f848af863f04d60d3e8158117004e4182135c76f0c1645620d8cfe122be18fc89290e70596556c6934173a24a457c000801704d612442758fe10bae1d5c8a9893320aa24e48af9125092219b4b16914b0d7e12ec01f82351b020004b5f83a708fe1d5c8a9866d2c5a3e7c7cd80171b6e28b459584fb0c4605cc26680dd216e36cc6da9791044e06c438f9163069e1dccac346bf909a439a2ebd15f224a12446c087310002005c3b59161091e5ef482a87230da200fc17f44eb892236043988053054245843ab9153023a0c8446888cd115e2174461862521ce12ec35880792056000c16d963b2219124615d82cd059640ac32690e684d74494133826d21ce3f841b9803f0cae0dd483d916304d64424b1686ad0557452c248853f0aa23992135cf9f1f36123c35686ed13e260ac3384147a3fe24f2072c2bb01c902a62e19856806313ac8af90f7205609ac054803121ce1fcc19491df2b621332018c0312faa22cc42f816d1fc204b40a390550fa6454a0b6c10900a601e2054c4710002005c275902b22be02a419683351bb60b3c0b690e681531cc405487d504d6000400b84eb205643dc8af85d721ce1b9415591590cd218fc3438949127623ec35f83a916551afe31f800101961d1c35f45d78e621f540008017059e1e1c6c0915906561a7c6d840a984d6000400b84eb205643dc8af85d7106611c46898db901523f8443b814710024562054c0270212212442d886511f63eb48a591df05760b4488680a901a120ce13584eb205643dc8af90e72faa22cc42f88330212229c424c05308ad20ce23885d784d613ac815915f0bae439c431915f09d640ac13585d721ce20cc372c731205643dc8af80011fc2009c37291590c7e1fcc1958d81019641823f9c001002e361a372d02b0ec61b9402584cc8dcb000400b87630cae454c129811906562caa2ebc7310002005c16797d50c92360445a832d065625646db8dbb2bba1b9485b87f3101a4a6c115877f08ce36d2135d15f21ee13ac815826b116e09a4138802721ce456432b90b710d604240a4813122a64154053892b22c21b7c88682c730fd15a621f833e84d709ac27590f70ad23f8434983a90fad15a6815915f04e245643b1875922a645844959055216e10fc09883af045509ae275902b21ee457c42485d721ee09ac2b488b79fc21a4c4194569846a09c48ac87630eb2195c8a989d322c25604495856920a92126275902b21ee457c42485d790d6175c453c6931fc1175e134827121ce45642eb9161216e052409891531256415243bc6572d92) (q (ReplayFast.packedGroup 6 0xdc191832f00f90336014828922b2457c8b0873304ca000c05880cd111a40aa066d1610e66000400b82d5028e53dc093814120aa454c27884d71e3d02c61328001002e0ccc1938147007a376a002c0290006000400b80052c2a57ac11780ff04aa3f8482a832d20560cac397810b16550016689800480fb051c01ec2cf2055001600080171b0e4584014915f1f3e3e6c00287310e661cd48ac91530ce63eac245857900f9001601490e700064584000801722be3e7c7cd800523fa58d4b1992730cf60e2c1be8e47205607041678ddb007a1a4c19f403d8eca0cb424680a0800b3e7c7cd867324a229a47d5857920aa3f841c68e47013a1fa43b1926910f2454a001d15f1f3e3e6c01480030e62001401e91250e82456414180b0807b0014001873122be3e7c7cd802904fa02c48ac873f22a6344c13e95b1067d00160018731221a457c01490e7058a001489282f70e861d048a99159051a000400b8ddb1b0209cc7f09655073a5b22002d0e700061cc48af8029000a0994144828722b23f84399873f22c2454c066832f007a40ac2bd905509d22922066d0e7005200141438fe1221a457c162828922b21adc00080171bb6033417e407d871a391a002cd13221a457c87382c500061cc400080171bb60bf4070833e800700a4002827f000a0994001915f221a1adc00080170052439c1628649006e449407e807d22c103f618c88d1119a22bc461884080fb0a2c1328fe100fa0e640f5905480ab09940008017051e1d5c02a8fe080e323444579520806f099414380a51fc10016001910d0002005c8af802900e2001489298ab01fa0bec09195eb20aa288401b88c322b2233418c831d04f204247f082b5216d048e002802922be44340018071224a62ac07e82fb0002005c8b0803722b218fc3338123063219944684123a24a3e7c7cd802904f23f84091805b036a0e6c0e096d4824700a4341847c806f00a403880371f3e3e6c05840fda3be36048a581230c9a16ec8ac861f04f23f841c89652806f0014c55912500e24434000801722be00a409d82fb01fa57ac82a8a211186233418e81150222454c7f08757006d04ee892915f0d6e477c8a58647027657ac82a8a211686232a09dd1df2296457c3b3864d0247211c81540b18cae02be1358faa80e3457c886802921ce0b14002912505ee360413982751fc2612c8ac40059a26000e00080170052000c132800504fa0a0c140912531563f846ed807d05f6415405780710ede454c08e869516f502be3b3809c800b000c8af910d0d6e000400b802921ce0b146ed82fd05ee0a241439159019a3f82001d10d0002005c8af8029057208b489298ab1bb60bec00195eb20aa288446188cd063a044408a8fe122a61b3c01b4003857208b400080173156376c17d9125221a457c7cc8f9d005245841ba882122c603f47968f330bba203c09d8109063a2344466885d1186581c5108003000a02c4057905511d2048c4968fe11a2201da09dc001002e00a415c822d3156376c07e8db9224a3e7c7cd8b7b216e08ac47381b3037e3f8433e8279023a04448ac915320aa195c09d94a481fb458417d98ab224a457c7cf8f9b0ed603f43c58fe0870745646c58fe0845b000400b8029045a19e412e983f070508b615c910d005211fc82a809d0002005c8af844520560b1c6ed832d045a207a23fc001002e58fc5c1838387062b3c1e98e42888b277c173876502820cda15cd15f221a1adc00080170052439c1628ddb05ee0ae433c9615088a09747f093cd014a47f4c1f83830eb22b3c77242b98002005c886915f21ce0b146ed82f705fa192435b802905721b82222d0e71f3e3e6c33c961504ba3f8405291fd0eb2272c13542b9a2c2457c162895112aa230c457925320aa049c928833f22b21d942878d271fc10ad60dd9254854b57ac3cb814f0a2e57c20dec5092be101ee03d81bd1fad0a8e14186730cae1ab4b2a83a313dd0a662f281ea84d719cc40c80670f39095633c879724f108be33c946c845b042c04f40e385760ad2014c0e3074a00a20a3c63f24f646f48b08047007612f2071c001002e43dc8af802904ca038c8ac822d224a1d040a3902b059a376c17f82970002005c7f0811706421114468414781c645648af822d224a1d04000801721ee00a41328147045e095416d828511520424831905484ab457c89287410c7e4434c558254845f051c071915922be08b489287410002005c87b802904ca439c165847f20aa048c3eb414781c645648af822d224a1d0431f8001002e43dc01482651fc20a94029814705b60a14ad3810920c64154a2c876722c22acc4158f330d66139c31992192149051e8af91250e82000400b98ab028d08b6014829d00523f84148822d2056038c8ac8001002e43dc8af802904ca439c16797d51bb622d417e8959125215ec6b8905522a608bc3c8422d81c64564000801722be00a41168139052600ec8de90e7221a0b146ed8327007a4584399809c845b456487b822d0e6600f48b0422d813a18fc1328327007a458435985b880fb4494000801722be4434c5586b700f9038e00080170bae44948af80e320560b340148ddb05320bfa071c5d7224a457c01480e30e621cdc3a1916122a60a6425c914b0cda4494000801722be00a413290e7059608b46ed88ad05ee233c2c69055062e) (ReplayFast.packedGroup 6 0xc14091590eda199c15a8001002e1aecaea831f205623340598129124e222c08041eb80aa07ac0c9405584ca0064398912503263f84000801720aa044402a4237a1ce00ac536421990be234c18f4055863e234442e8a6d005609fc8734019a24a064c7f08001000600648ac8279074a015407395eb035a458439d8dcf04320a945974219842608646828bd7030a164ca1f4055874a44947f0801922b209e40c9800320aa044402a91610e7620e45978245096e053a0abd1250006443411b95d5116240aa02ad1250222014413c8001002e19e412a910d015a055c8928001002e000c32e88b114e640ac02a84d504d50ad688682a3a5ee05cc15d80cd21cd07ae1cc81ea854340ac15d828f814e09ae4399222837b449400080170006443405680ef10da233418b84bf2049055e8ab90e724c2349a00cc1931f3e3e6c00186730ca2006413286a9073a055a00cc1930ce63f8400c81bd04d6481c140c28d032509ae892916122a61cf400186510ce6415426b828d1b9613cc35541bd8ce606f482a828d240d06f600186510ce64494000801702220a3435581bd10be234c1408316846f44940008017221a455cafd40199f3e3e6c001828d0ca209ac00c41939fc2000c87b8237051e0cd43aa876106621d7c8b0915322b209c415190552bbe4434150819320550a8e0898b24851f08dc39890f71fc2000400b8003224a09b41519159051e458465e9203119a0c7c152c117048a40aa147d0f71fc208dc89282a322b219a4136873100a6000400b80030ea6454c08e906320aa0a3c12b42a384da000400b80030ea21d748b0825922a50a8613880030b563de41e690e70576477c2b24299800612fc8158fe102163d5211bcd13046d064e00188b105de499c87380470326452a11bc3a521ee3f840008017224a09b411b91610cd632f412c88bf22a624a414c91590e760a84151863d2c090a66892826d00a6000400b80030ca20a64151c003050312fc02ac055000508de87b83a505023f84892826d00a6000400b8003046e4564334828f0546454c08e8745064257bc14542a384da014c000801700060a6612b811705d9095e90f8256851f0aeca2c91572302409211bd12504da014c0008017000608dc8a9811d047e2a3c145c003135201e4815802b1162439a140cfe1224a09b4000801700064154088828122b219441319161197a09649019153119a0c5c25f8055a35201548644281a24a3f84088826d0002005c0018ab5117a480c42f88cd062e16bc7f097752055098e00186c1245e19b441a426184da12040de914b10b2216c016920311f6580430b845484bf014c001893d2ee222f48a5885f098a26a48154259823a070211fd12500060aeca2c91570f8e409211bc6c109d25252117c6510cda4e5453d422d896e15920e0c73d097506f62408a6d005a452a0dac001002e4434812834e835b0e1c220417385ba4bda0a3c6c124bd04ee1c5882e8033598400c867324d6194435585a5046e1b0429b95fd26520982091d047058640fa02dc05b1f6501d632e80750c750436360866d0a2248ba07ed5cd2fe102f62fe8837017901d63d6922880b73f541618fc8809f016c0278074819b190c01591e081630654bc5407d889a113c12c405b80b63faa03ad049021e446a01cc6c70072253a02dd015022a408202ac2dd0d8e45c2020c48900821aac53381ad0cdd013e08d810d209900e63ff8ff2806f3fbc80f853f205100a61ac8fd7202a046488d40098f2a48a2002c7a12899000e014800504fe00a4001800523de002401b86792bd60954b248aad04be220415280130e5a10049a88606806f00a40018005001200dc82a83912c7d00de8af8029000600148f7912522c21cdc0008017006e0aec16d902b021a0c74467893b121500de8f791250002005c38891df20aa452c0b986470e6e0b3408697a724120c72004d1ef224a000400b80090cf257ac12a8aad11020adc1528b4a801347bc8928001002e457c8b087371cba457c8f7912522c21cdc00080170ece1dacb07849120aa376c16d902b021a0c7446888cf109624ec004869d1fc1002624782a2800b00dc1d2803704ca439c8af8005224a0b2c0018001002e00a46ed82ff016e00e433c872d001249e448e8299266e013c02d90551fc2044403a81a115c50026132915f224a0b2c3248001002e1cc402a876f121a415400480b70e5a19e402d8263279a06f201cc0050002005c8af912522c21cdc72e915f000a44948b08737006e099487382cb0002005c0148767051e3f8491a8624806f439c8af8005224a0b2c0018029006e360417f8039224a0b2c32480b122c21cdc6c84039a2be449432482cb0162458439b8001002e01f2004c0091fc100de01b915f21ce192489282cb01624584359873704e609d47f091592caa19cc1ce962d229600e45624037a1ce457c3249125059602c400080171bb600dc17f40b18002005c33c95eb04aa4154b1a87311fc209cc004c02b001100de8af912505961924000801722c21cdc01b8db900fb1d9c3b5960f097208fc82a914b1fc204445d84037a24a09cc13a8382800b439c0018029000a00dc33c807d06460cc4269927880fb457c001803701fe40ac0148679050e3f84144915904ca02c493c82990af6415201bc02905124564132800322be45843598733019a))) (q (ReplayFast.packedGroup 6 0x7a2152c58f2592059c97c42a38f122052150c017192d0a665b5801716090a3e58d801715f90a366aa801718d90a2e5bb801716110a066b294571de909ce3f7805513024b34a3c8d5f28a63bb20b9ce1b05020fa44c0827307d226249dc898b113624840b98d68850334645a081f11c2909fe3fa852f0bbe015413f86d518ee260213fc7f50a5e177c3c4805529a653fc4c54279aa163b7a139cb1f2a162dc2131c16704c509ae95984cc84c70a9c73141e983d2079a0d7cbc1035e30ba0f4c1e10bc207a2130c1cd2749097e5778259988205e45e14257961e2e6c58f909516e1091624b80548347068c731423f87fa348a11bcc3128c6356a116d4592aa508661f38e4283d70dec66341e9910e39920e0cddb07ca3b920dec3950bce005c0de8815075631d20dec77f0f124e8465541b5992e0dec64941ad802e32320c9c01706160c5457f41738e1e13f440d4157802e155a0a3c0171935041e90d810682533984a6181671921046e49a8c96821b005c63240fd802e2c0c1848c8481df005c6504071802e1fbc03897c881ab005c67d96a118dd034608a811b1f5d033608c8fe8815b059c0f4407d802e327203ac017193d01c61fd8c6480ab177cb354053802e2e8a015cb8700e630f2002c01718e5000e00b8c9280030014000802b0032238c19f40018056001400c83391fc200048a9805522b2001482a805300a200ac00182bb05d2439c8fe8d272cd20a2a02ac05522c23f84002802b00320ce400182ef00e240aa02ac02b04c500067f0800520aa014c01580190002005c001805500ea0d043078b2a80ab3f840028003097e40ac013905500a600ac00c805522c201d41a082bb05ae443492991f525dd01d6ad8800480e3000c3288f9f1f360b5c174910d015e17ec87340558056001400c8fe10002005c001810d06822cac17480d4805700647f08001002e000c015807100aa454cba6811908b6127202ac07122b200140018fe1005600640008017097e40ac0658ddb05d2439c69388b312025fc425b914a80a703bc001402b800a0064001802b2bbe4434029827d21ce015404f4053a1ee3f84029802b04ca001400c800311c60cf415d82ef205616ac01380d12de6115a02ac001002e0c9409384df1bb500ae00280190002005c82a807521ee0a248ac807d22c200ac8a9873909ae3c4c2798f1e8057001403a90f70512456413e90e71fc200ac132805480fb001403a90f704fa439c7f0802b20aa014413280030d8219e40a3872909aa01f488680ad00f2599c42c407d85ae134a03ac26500e245647f0807504be454a03ac29920a901c614f8005800a449400c8fe10002005c038915904f2361a038c005000619440388f9b1f3e02ba038cfe1224a43dc13680190002005c6c380058032001408490b7075608aa002c00504ca44947f08001002e000c038915300fa45643a282a300ea01c48a9912500fa45643a282651fc2000400b827f21ce455c066407d851a01d60389153000a099489280191fc2000400b90f700a609648b0823f1bb601d40b9910c80eb014c000801700060c5c12b88d1119a185c30d88af11865484ae290e705e240aa038c0050032222404f4005a24a00647f08001002e000c82a8111000a456403891530e8a2dec789814f098a1272038c00522b2449482a8265000601c48b084b7107101c603891251fc24154088805104ca000400b800300ea5b2c9af8d4b09a6135415040758cf2000c3609125022201441328715037901c60029159224a3f8482a811104ca000400b800321ee21441169152800b4154132912500323f840008017000a4584038828300ea454c39e8e5c80eb000c25f90e7005644940888001002e40ac86480a72446233c43280d080e3449482a916100063f8408880510002005c7cf8f9b21ee0704335915304ae0aec09486c701fa4c22002d1251fc24154088805104ca006400080170006001487b828300ea454c038935f1a96053c5bc919f2d0d01c687391250222000400b910d22ae574c18b861900e101d600191250002005c03a935f1a96135481590c9051d01d687391250002005cbf3915709720c5c8a5983311a1001633680030d8219448928fe120aa044402882651f3e3e6c002807d00ea08e40b9863b13fe1fec2f78ff280eb19b400186c1224a000400b910d02ae0aec8ab89ff046a01d20abc2570c36574a002d1250cda000c36086511fc2044402882650032000400b82610d4e055c11c817313fe17bc25f84b7000a001c83689ae82e7000400b800305760b8c16e8257062e40ac87386172d1623420abd12504ca04a600184bf03690066689801881fb17bc01c40ef8226042c09440559fc241540288003096e03f48a540199fc2000400b8003224a0064398805502ae09cc13c90e722b222c43a8875d205645848a9802901de41540b9910d204a1aeca9595c881df1cc402880a709ae03bc281887482af015400c912503263f84001815720aa07ac0d695eb2c1e1db40998b2482af015400c8731224a3f8400080170006044410c916102ae0c7c468885d048a456441c823704ab0b748ef424580a2000c3ae828b22a5086608880510e62000400b80030ea6454c10c828a80ab44947f0800300aa07ae08b811d025340ac25f915280ab07ac8b0819300aa018413280190e6244947f08001002e) (q (ReplayFast.packedGroup 6 0x1e24732837b16d907c61868da083d301b474541c1b0ce308a0dec06d1d11064e949943d1de505e65798af702f22baa0c1d70d1a2105e675e968882e7005c7184147ab121d32094d1cd1cc903a60e3830e81ab1fd40e688e88117022c5d540c9802e3952045c07318f501c689e9033057e444a037c3ed19ed01b603683af00de005c038806d2a86397a037c06d2a86324403685e72bd22c0403685a32b323254036806f019201c404583af2e063302064c06d0b4635ac8cc8cda8117179c03695432bd2027c04593cd00da168cacc8ca9011601bc03885e700da168c30684f71ad6466466d80d511d60c549e68caf2e3a6032045c06d2a86324403685e72bd22c04037806d0b4656646b59543192a02740f98ca080e3022c03880e9002e179c03685a30c1a13dcacc8d6b2a8657a48cc83f11bb63c4c04f80170686395a045c5e700da550caf4809f025203a40458071002e179c03685a30c1a13dcacc95432332051c6ed83e501920e5475640c9802e168c30684f71e2e3b742f180c925c63aac0c18980828f005c1a18f0c825301c400b806d0b4635acaa191991e2503a6038801700da179c8fb95431a45022e03885e700da57a4aa18017169604a403891990bce01b4aa191f70b46566414681c7002e183427b808b07e20f9c6ed80cb03d2224c44c887b093203a413c8f228117005c0a38ddb07ca3c5c06481731e465c8c0454173802e071c78c81f11e2d051e00b81471e463c840648178828f005c0748205250e3cea094c06d0b465664aa18d6b00e2005c78f85e72bd200c48cc91f7051a071c30684f702520fc41f38ddb084a032ca0d82a68253005c79a87b91e660324a498179038101c6038806d2a86324206ad41b088e4d5a038c5e700da168cacc8d6b23ee550caf4807107e20f9c8ad8c6501aa064c580812919721494b4b412981d25a5c64740d5806232fc67383092e7501c603685a31ad646640a381bd19bd01be03685e723ee3192036c06d2a66087c0378043174501be038806d28ee15c4a998215043e14848e680d5002e3994037935307ea5cf4691406f802e0f9ca99821f28ee168410a826300dd0356036807107ce54cc10f8c9123323ac4a998215043e4664146407180da14848e680711cca51dc2d09533042a087c06a8ccf28c6356206ad4770b4201f2038c06d0a424734732806d2a66087c03883f301c2148406a94770b1208542f381292a1e31ac13f8cb4825303540369533043e01c41f980e123321484a3b85890bce005c094827f196d04a60369533042a0432038c07101aa01b429091cd279a3994a878c8c80e303540369533042a087c29091cd1cca1e240b9938300e204a4669407180e203ba0b9d50f18d601c463840d580da51dc2d09533043e035467b80171e6d03560369533043e0854a3b8521239a399406a825f0ae2466412b825f02e63c5a12fcd5b002e31ba12bd48307ea5cf464f40d581aa04a479d4173a5163bd2036c5e700da1684ab78172840b248468b849882e701b40b99199072e005c7554173a33201b41cb8ca680db01b418c85e70a0e10ec309406da33205cc61e806d02e62b9a036c31906a20c64036931b062e39940b9919907da0f7c1f58c3f0f120c745f080cb1b7a2efc50c8c1e83071f3c76b406d862e0c64732817323320fb41ef83eb040a30fc3c4806d178a312c0bc8be280db466461f878900da060c5e48273179d060e074818280db107c8cc947304be01b2102c5e72332085ca3986110ae655f461a82170412039c0c1cc4118764a1c8ad417383062d5418c835103060c640b9931b062e39948cc8f3d07be386c9648893020a4664b5b8d6283070c641a8831907da0c6418b81730306399498d950f28c62c820c1c3ed1cca46640c1950f1e7d060e73281672636179c8cc843b28e65aa4a8783eb22b6032c0f088931132041443d818309fa12640748d6483073c0cbe88d7682e70c641f6818302e6466479e418b838e0614152417383060c5c18c919903164734ab8851f042e05cc5cd8b99163e08141ef8b7082e755c410b8f5107be0fac70d81731afa38b449092832d6d05ce0b98d75040a3c020c5c183062e0c642f38e650bc2062c5cd8b9904ae085ca3986130c222e4c27b8573267253645b8898107d653245a042579cca0f7c12b418b862e0c6473281832332062c732816707be0fac7a88f4b22b6061c5ea418ba8e6085c1ef8e1b2592224c08296b71a59060e18c83ed062e060c18c8351233239941ef8f3f02ce17840c58dfd1df1060e8cc83190502060a18fd8791645060e5c48b8b07be2db46fe94571cca060c58e428186320c7c8cc83212ae2085c1919571042e473427b83df07d60a041928d671dee38440e393a4864b521c38787ef259a4ef4a6a8dfa85030a047a943239e9a3d3c6b0889f07be3bca190c31f233239941ef83212592073477b8ef526da3bca190c893112e4b3448d8a431e9a3d4c4ea8ef4863f4664a398d6b042e165c7328167083e0f7c1f5806d019607844498897020a246c52196b31ac90c7621d947286330c5c00b91991ca90c5e8cc8c9285df173cc1a42ed9bfa390a171c56119990ae615c8cce85af50d475a411b802e046a162c59515ae30ac4c58567102105760b8815c8573334c3f78e6500aa2604966855b28690ade0b38bf4856b005c64742a79126) (ReplayFast.packedGroup 6 0x824191c7d505c20724190cddb063b0f9472142098faa0b8410484131c6108266e68e650bb65d64497929312c61dfc18e819b09c60e4c190820904150c86af596b4863b5d6449792931bfe057c3ea82e124fe3aaa18cc4490a620352104c5d30abd081e10382090ae62bc20b7ca3902dd09fe2338eae839309fc0e4807484ff07241708e60839309fc0e48c9c84ff09fc0e48cca862f4b4c215427f83920aec17083f304fe4c1c646427f85c209fc0e4806d044a05bc632428f8bb65a2427c951884ff07241708c9083930b840e4839502e5072617080171cbe0b840b9806d05c20a3c18781c913a20aec1f98017260e08940d78a152a1e39943cf8f4506de09fa147c1c9062e0b8415d83f300da08ac147854d002e2f04a878e6506f60a32147c59105760fcc00b81ed038e5d1c18c81b5125a5c6c57681052c8651020e4c31705c20aec1f993cd051e0c741d0854d290a4cdc9a197790f9a049407c8d3b0e520d9c36081c8863b01b418780171a690a3e9e6801700da08ac2a683191aae0814147431992c224bc949801712422d7218bc01705c201b472d430f83da1baa155c77f0f120aaa170c3a7003908162f18204859338ecb44898b260645ec5468e6528963b0a15ec5db211a5a22155c4671cc906d62f1958d2eb1007600e8c9f003a327400e82ab07be323cbac892f256a1fd402a81b48557007414042a78b32117a152c06d19de1b741f5830d21b60a9c7329449054a1e2421e90c6854f01b41bd8cd8854b3994a248789227d0a060368c98803b007413cc3eb0722375a00ec01d04e70e445f841e981f24bb42c18208837b1b740a3d4ed2eb1007600e81e90876051c2058d2e828f0fac1ef81bd028e10e41b8836f06da0a020f4c43b03d254247329579037b0fac1ef8147087206f2130d4d1218506f61b8836f06da0b2444784c72f71007600e81bd04e610ec21683df04c20cd41f5814706e20dbc1b6827905030b244478e65098a0af213cc9d114d609e2130c261085a0cd485183eb07be051c1b6937084c32744a878e6503e20f7c218821304c2284c13cc52303e633b2139c27307be393c0c18e8e84e710e413c81f12a1e39941ef827304c64e6c717427983e2543c73283df0862084c130826284e75d64498932b125e4a4c2c985e3038e0614a1f81e701ce030c94b814a84c70dec6a34261aeb224bc95a92932a1e39942f181c726ca079c0af81c1102e204c3f6877f107a090e2b89310837b00740de806d1d1205e40e6806d26f23994216852313a207cc5328cec83e717ac37984610f6236fca9c9304837b05e40de85e300da07cc061943d113a2634a648e8683e707349bc8e6507be07cc7ff8243085e55ac16682bf21860b8484d424387d60f7c0a3933283e71fd41f583df087a10c40f986dd2942262c44d943d1bfe057c13f814704861c143608803107d090e89d82bf222107ce0368e8682f301b41ef8e4a803b0fac1ef806d048637a40f983eb048637a40bc83df00da00747108e031a220734497929304c10076a878e65003a10b41f583df04f2001c152823b0472562c51f401d87d6543c73282631a2224bc94985eb07be01b4218822304f2001c00e8a3f0501007613c80070bd6258c6ff877f02be4c442a985710ae6118441e8ced0ba60074105426386f60fac0368e0a84af0d9cbd090a8848705e41ef806d04ae090c57c8af315ee268c57589a10fea07342f18dcd2eb2258c732892d125e1dfc2f588e125264ad4a1e8dff102e057c1638553077a11841fa8cec8487095c0bc83df00da032c1318c2118aa073461e837b0486291c62384fb1f25098e1f583df04c617742c8843b04e6308c5fd9293125e180c27d8c3f04863122139c5dd01965d647ff892f25262fec4908bbf081628d413c8be484c701b45fe425782f2098c12b8b5516ae0f7ca878e6506f610b413942a58bd60a0667687b108c262c2139cb6d04e62e2213fc5eb186d09ce2ee8279000e5d644b187f51b9a24bc3bf8e6525264ad42f5943d1bfe205c0af82cf058e154c86a846119d9098e0bc826304e609fc735427387be09fc73685dd2eb224bc949892117f6351c205827284ff032c1bd8a4702ce0aaa13cc71f0e1a2ea2139c5dd019602b4bac8e65125e17ac949924903c207142db815f25361dfc98885530ade15cc22584611752082c00e8cec84c701b4744806d1d1601b406580ad032739941bd8e6682f30fac0bc8de90326389c5f4950f1cca0dec706419387d60f7c036819303e72f9c5f58bdf1b9a39941bd8be083270fac1ef806d03262cf459b8b411b9a39941bd8b3883270fac1ef8193200e24bc94981f31c060734130c9e11cca0dec70741f387d6543c732837b1bb9064e1f5806d1c42543c732837b1c1505e61ef806d02f2064c6298c5b15ea307c4b085dd2715064e03683df03262e4c5ca8b6f171a07c64b085e3039a1fd44979293256a079c40b81c1859a36820c9ce9103823a3c06583df015a5d64732892f06f6064a0e0c06d07be3bf47ac8dfd1cca0dec7a3417987be01b40f881c102f22be20e0c3df00da07cc0e08c5683e7178c0f98205a70e24bc94992b5253907ce03683df04c230720f8c3df03e208142f186dd03e607c412bc06d16a108161ef806d171e2dcc68881cd125e4a4c4f08e6506f62e220f9cd11125e4ad4a64881316e2))))) (q (q (q (ReplayFast.packedGroup 6 0x5174203923c837b447ca68407f80fe06f404e418983823d0a0c1c167054101fe0c183970306062403f83950572005c64e80170fde176c3dc81472b0a1b744988323120e0c5c3a0969885731fbc2ed82b907be0fac169814725361b743c4838b1cc90b4e1c38c2085731fbc2ed82b9028e1b7419042b99dce333c61783e51a22376c9d8892e80ff06242ed807f0557005c0e4d43b193901fe0c1839500fe06f61c8818280ff2fd41db83f3003a062403f83b703920ae203fc5db0b265d0c49792b5209624b496687ef00da01fc1158e5f0f725174a59873721460b4c17582e521363ffc550908e80ff176c2c99743125e4ad482586d70db624b496692932df61fbc08481bd0f0251743858c9111c2164c2ed85f1063207341508acd077e0584119807e837b0dec78a41898312060c00e8cf5037a0aac1d18c5c855700740c48cf5037a005c79a83df067a3c120dec01d0312005c79a83df1e0a0fac71481f11eb9062600e80ef030600740de820505560af41ef8188857b007473142ab872a0aac1ef8cc5184a3c24a87837c8557334c79c8c332a1e0af2102c3eb07ca3baa0dec1bd072e060a0dec183003a0e543fa85db040a0fac1558bef037a3182155c5932e8624bc94992b52d12322c1a8837b1c2108166698c33055607220c1c183040a0c7471d80170bb60d0c65183e5190a1b74825898b2606005c1d793f317490d0e3f780170bb6328c65783e5037a321218ec01d01de060a102ce3b0306007407787f507f20c741028017075e2e9218ec5db0b265d0c75f930b125e4b3495a988b106108161fc87f5002e5f246574183803a060c102831d07d60f7c0c48e4d07be323c1f583df076637641f4898b260634445f941898bb633147828e050dba0ebc6128d11125e4a4c95a8817102606249e2431d803a060c102831c85c3071caae892f25264b241709364863b398c04e8c91075e0c746ed83e913164c0c6888bf485c3057c164d807148d08160c183a9040906263bf818885435ddcba142058306329419e83af1811060e2ed801d030608141ef83eb07061fbc752838d1c750a3e1d38bbe840b0b840c1c2a1003a0d7c0c182051c7616441f587f505920a3cb448981259a514ca2e8d390e0e377c69b42c9990a500c68642059a7e500c657418387d6060c2c88cb3068637e20c1ccf91c5a3d741028183059231821afc3b7003a0a84b2d8eb926963ad2150c01d05420d7c1cc83df1c990e661f583df0bb60e641cd87ef1c9e06f41d38bde87370e9c612439987d60f7c2ed83830fde0e1c1c6c1bd1bd90e2e1bd8dfa870f33047018d1123420fa21c1c3df1d510df6732837b1ded0dc6773859104be1dfc23383fe86bf0a84170c5db003a3a6c71d8eb91d6a0f943f781bd1bb50af673282ab86f63c62150c2a10fea00742ed8e3b06be0fac1d282e107060dc43dc859106fa0af45748b270d0a0aac2a743838fea38f43dc859107065a241478981259a20b471a870729d50e0e1f58bdd064a37ba170cc1505c20c94763437d8b222f74155825e86e32d946fa9867195d0d7e6048eb50b221fd412f8dcd0efe09fa102ccf91c5a08145cd42e196d237e4c338cb285430a8471d818319190a8671883eb1bad08262c98ba2803b08241cb81ad0039082600e80170412327200ec2a105c20ecc00e4359a2f6291a1a7c58b1e1d0a8600e83af069d036611c885312fd007606c83a90039097e2ed92b681b303641cb834e81b301b472d8c0901b20d3c1ac8cd104be3444497929305410d6606c834f06b20d7c1b88ff1198d0d7e2c99743125a04141af8e9b301a0fd4a9a8d3486cf0dbcc03435f8b265d0c49792b52526176c3e183b71bfe4b8cb87815f0efe1704c11835086b332442c99743125e4ad4949834f067a3a6c1ac83e51bb60d7ca50809c86bf602c9e2433d8b265d0c49792931bfe602c0e44201a9fa56ec3a540d9867a2fd406c834f0f863e541af8201198d0d7e3d5859b0fd50d66688892f25264ad474d83e51bb6291c0b393c5294238ea06cc0d9067b0d3c3e194851d350726688892f25260d4206ccbf5069e07241db83f31d6e0d7c1b7941506e21fa406c869f300e08044f989f5278d0806688892f25260d0478740d986de1fa419e87c30bfa14d498785510b7e17042258655232a52a441e86ab237612044af82a708ee07f410084ef23721ca431a80252356030c17580d91e86137485143518682291a19ec33d19210d3e1048e5e83930e940e44343ae8e24bc95a96891c750d060e689e0867f048498b42a1838e4d944f0815f300e3ca20e4c2a11bb60eb40e442a184120a8219ec1cd1a2224bc94992c91cb10a861f583ad1cbd0826150806d04121eda198c8c112f50a8603687d505c2396c104c2a1041201d2192c36f27210a863ea82e11cc2082615082090bb61f540e48325002e52d46324325802e0a32191cba107ca2e9a150d759125e4ad4104832315ae06b427182a10f9e066c2fe85350726391c2cc80028647005c3ea81c9051b320c1f28c8e84131f541708c9104121f5417081c91bb60f94bac828d03420c8c6e68a61072a297a146d75912624cac49792931bb60f947218dcd1bfe39940af832517ea0cc4146818524c6579404f428da4fe0a32198c3e50726297c9f28d34864b373473289630efe01b4187854b1aa908263ea82e11922) (q (ReplayFast.packedGroup 6 0xf041e483c51eee3fec84390a706f21dc41a5906911ba24043f292152171035606282b5018f06241ef8c9103120f941ef8ddb01aa03f403682230fde03142ed85f1037a3df40bd85931a22060c12f892d125e0f1408292cd25264ad4854904b04661dc432286d903c2071c49093652882236c0f388e9135a2df40b0816511ba031ca2f80eb10fd07860c481c987be03f4691417b95da2f040bd8c2e837b176c0de8d11125e4a4c1708b1b019607840af8167059106f61cb8c08831303140c481bd1c85062606280fd01aa390c64782bb075207c473281891a2224bc949826312422d220c4caeb177e30840bdc1c7036903563f780fd0bb601bc036817b03120f941ef8ddb044a06bc7be8f811efe164cba1892f256a412c36a94d1078e0f2406a8ccf061e31aa06ad1ad25260f7c2f880d51cca0dec2f585d5093e24140e38d5483130314647817b01fa03140368189037a089417941bd87d637620c4c0c502f601bc15d83f317e60cd429185db1a2224bc95a904b0daa24b4966876b0e0e517c727417b83120f7c0bd8397194905ee07e818907be01bc5fa8d11125e4a4c8d685db256a412c36a80d5148e0f7c170837b1aa903f600e80fd01de05ec1ef80fd057902b6062801d040a3bac7028cc501960ea478480ad06f9060600b8cc482f703f4062801d1ca503f60bd80fd072a06b207ec1c903020f940bd841f00da08ac0de92c51c7a03f418b41c982f607241928002839306041f2817b00de00742ed80530b265d0c49792b520961b540d681d9258a4d44206834d01f203c409981312ace0f7440493f704ad06f60bd83970359060606282b502f706040de817b0b3a1fbc11f82e5253506f610783df030207240f5806d07be08ac96283e51bb606f40c183c121762a0413c41c98392083c1ef87ef0bb60ae46679759028e0aac49642b9841e0f7c2ed8bf51a2224b449792b520960aae36a92cd041e0f7c037823f28be1c1c12b8e3084f30fd41ef83e51bb6060c8c182390c5a05f62b9817d286d095e9629351026604c43b5423f841e0f7c0e48e5e841f031472180c5072238ba0e4c367030106f61ef8bf4831303141d48e42830306040c48e6507be1fbc2c5825f0f12397a0c4c18903021fbc062806f037a0dc40e441bd8fde03142ed83eb1cca162c0f8818f041e45ec12f892f0f124ad40de8e0283e3162c3f7917b04be24bc3c4929318423304701958f0fe106260c087ef00de06241ef81f1064a4cb4bfc83f505ae264c95a8f0f00aa3c520f8c7ef0bb601b473289c322f6097c497841909b64a4c8d692b520961b5406a418983021fbc06281891dce0ffc94d4189818a0fac73287ef0bb65d14701917b057226e20c0c3af03120314037806d075208ac0e48397194a291c1f28ddb072e176c8bd892f256a412ca6883c1230606045dc8c088393305c7708cb507e6059c688892f252646b437d81e11466030c22884cd0a363b720c4c3af0752324403783a9148e176c8bd892f256a412c36a91ad25262fd406ac16714660784228869a818b031400e80ef003a07c473180c584f2031400b85db039103160f880c5076e007413c82d2818b07c4a0080c504f2356411f934a818b06240f8825700de1cc413c82ab018a291c1bd82c6818b07343fa85db0be214bc2c5917b1b9a5bec496892f15722adc5be87850f1a4b3406a9293256a079c82590310dc222ec06289510f7e1c4c25042c7858e0bac2c88f1485d705ec2ce96fb05cb1dfc98842c7948e373478a42ab83e2095c19283951d5509e61d7825784ae09e400e80ee84f3007412b81f11cc5095e2ed82c7055601b40f88279045600741638189076e176c037873117ea164cba1892f256a412c16985932df61914ba1892f256a24b47be85db0be20734150903102c21b845618951211e235c12b4279858e176c155827885a7333c2ad934a84f301bc0f88279058e2fd419685db0b265d0c49792b520961b5449692cd1cbe3954a2f85290be90b1e2ed8ac703e22fd42c98397194a028c150980b1d5d09e69a681f184f206261db82bb07e60e9c0c441bd837a412a0c4c2d30bb61fd40f8801d058e164cba1892f256a205c0c48ca08573084cabe82b885a70aec9a642c7803a30140f8c2bb076e07c41f942b985764eba152c9811ffa262a046c529011907c61c881f1191906f615d81bc83e30e443fa85db039a2fc42c98f431a22028c12f82a1125a24bc0b088e1256a412c32282c7077e5e843b888df10aa07c43c741838bb63444a6889b88147162c0c1406f80da01bc74580a3003a01b40378e8c814701bc140806d054a01bc05182b9074e314a15cc06d19de178c1ef8efd1ade0ff484a8fcd113e39940af98071eb10a961ef806f00da392c1f580a300de01b464c85e31bc653244c0950b1a510a0603687ba814701bc140806d00de028c037806d1d0e01bc0bc83eb00de378c03683a900de0ae41698cf1054a2c2a169c7ef00da07349d18b50857332641f48981259a3a2471c9487080e39ca03fcf3b002e33ea037c07f00de07060b48c9e80df0e9c03f8e9100fe007474c807f07be394403f81c107520ae40378bb328ae31ba15cd4031a5d070600e83a900fe0f7c0e08cfb1ebe318c7858961125e4a4c1a8837b1ea507061ef8e51193e1fdc1f58de9003a619c6018d11125a4b3471f8e9516ae) (ReplayFast.packedGroup 6 0x600c0e48805260e047a026c0c90086001c3009511039203240ef80438c02001c0f2800702e6144c0f88043019207640e48007003a17fc206819b26a24b141a68c3901e203d4095812526fe0f5c2e5880703ea39949c98197004a093c0c1804d0f62151c11441f59a2224bc8d680171cbe290c73041f1872e07ae003817283cb08ac0f0c01d216d0726064800702e610340e440c98086001c688892f2526005c72183511a2224bc94985dd039a07940af927f0191010e00380428393076400e9464804704849c94007874a001c0e481e100465e3c0088fa307221dfc3d78e65180a059c4fc891f10ae369c9978b6883cf007431082510dea4b720f0c1c9000e007401186f91f460784201836530e9078600381c900460e44be986011f461ebc4e18e650efe1be4195801d0bba0dd4a8e924d0d9a1dac3b384f70d02180ca0c893102ce241ca8b87dd180107461c88e3e8393001c01193d9000e008c00883a9003a072412092ca8393072460040238722008c71f41c997b61774ac2892f25262fcc5fd8ae682fb01ac00c402380460e44139817d2eb224bc8d68a431cca0724720801d10fa4a8c1b28363048507260be827307225d6449791ad148639944988593120e53c45008e3282fb0ea406cc3911c79008e00e8391074a008c717403184ee4372011c60100322fc405190b71cca084c56580a0800f26f41d2801d000e0e446c1831305f1001e1d2803104e60724003840b0dce00741d4802302fa2d545ad8c39297e21f415683531a2224c4483892f235a177459389ab16ce52cc8d294e114861ed40af8b5f0efe39942cc82a70a6a257ca1b80d882fb4c1c5a44023806209cc0e4800708161b9c1c88b6701462d7c5658e64800f344400e840b074a0ca41c8821307520784011892f235a079c5218e65000e0742011c40b04260e441d28a3703d5001e61c94bf00464d1c156800702f907ae10983a9003a0e4419483a51d4a368c43e83612f55078620582130dce078474a81e79a2224c4483840b0dce36944418a9115264694a7093cf14a2057c762877f054e39920f0cd11125e4ad494985dd01461fd49da8e65102e42743bf82070e821cdc07c90af2a0e42ca0e4c3a504e607240e7c391168d07261d480310816007410983910392073c72781d19b3234444988907234a53840af816714fa29fc74e877f1cca0a9c52841cf8062102c00e821303921824aa68391077208ec1ae86372d0a294481d8c4c839307d411697ee828f176c0a341a38e62068a0e2c2bf084506f631f87c8836b169450e41af803a1bc20d6c06d0cbd064e036899c831300749224183803a0dfa0c0c06d257105ee00e8f9e82f315dc62f416f803a1e8a0b5c01d03a105961968e7e81fb0f8c8c840eb80da4492063c01d0e06557c50f4031937a0e447208391074a0ea4018407586262f42018c5dd1c7a5c7c6c1401d80da00c400e83ed0f7500c60188017003a0f9c6478031035a0e540188075035903162c58593175901d600e80750062005c8908ba32516319203ac03101d601d496a85910062005c30285ad2f92328203ac07500fa00c203ac031002e00741f38397194600740188397075a0fc400b8075018a0c0c64240c5802e31d203ac017018a01d406340eb803a00c400b83e70aad031e479930322f632aa062c017084e0fe464596dd190101d61b793aa8063007401883ed192100c600e83ed043200c40758f1b003900c603a85dd003a0fb41f88ddb07ce03140188d451dca0a640e388a0806303142ee801d07da0fc46ed80c700622fec45292932d0e24bc1bd8358818f00741f683f11bb6619c00e83ed013e0316063801d018a0fb4a1240eb803a01d41f692ab1a45031600e807500da0fb411280c5035e3444497929306a20dec72f830f1aa903165fa8d112346031203ac01d07ce0fb403a8e42818f00741f6821880eb03ac00e83ed00ea4d14192834f041a031c0e685dd07e2376c1f38605125e4a4c0f380c3075617bc37b85230d6a0b7c8ef8eb2818f031c075c075003a4d142ee83ed07e2376c523917b125e4a4c5fd801d07da2d2a063c01d07da01d49a28325069e07342ee8605125e4a4c0f383ab003a0fb4106818f07e2376c1f38339223e60a2062c1cd0bba07949f4835080eb00741f683e71c8607342ee801d07da2fd4688892f252607940af835123ae395200ec01d00ea031400e8e3e818b00741c88e6080df2a64661401d80de031400e83a702f201b464c806d03263a246fe8bfc818b0ea4037c281003b007403780c701dd01be00e80c71cc60e9c063801d01de007407e80c700de0f7c05683e500da334c6ed81c7018a3ce418781b51701031600e806f07be031c07e80ad19a630cc2ed82e0815b31c400b8d5c80df031c07e80c5003a30946a980eb1e1201bc20f816e80df031c00e80fd018a354c0758f092eb224bc94981850bb601bc77580ad16ea331419a81c72efe079c07380c30a4610ec0a840eb818e007406283a903023baa06acddb002e320a063c0eb018e176c50440c782ca031c06a83df0fde0e5475a929b0efe1e2413f416581aa0f7c1cb8e3081d703f408681c901ab03f406285db01aa005c5048c6881ab031c06283a71c85031e07e80c5018e005c06a828d00da107c112816b0bb604341fd92a7257a400415281c5039e412c16582cd29a2))) (q (ReplayFast.packedGroup 6 0x7c45818caf195a38eca9e817083e31b9cc1c843303e107ce0b88e3a83cf2e5ca8d959a839b35340b8c5910d0a501cb474075805e01d421f815f80da42da03ac3a9072238fc1c8817103a200bc01881e71c5e07342f1806d00ea01cc47a815f02ce3994b7c91cd24b60dd40f941e796921f841d3806d0882085c5b28ae916d2227c58b417187220e9c017931b03a201b40188171238e13d40f38103041e33b41fa84352ae254bc732907d04622c74b9e8ae6841f08d411c86fb05ed05c671d817101d500be1c88e39006200bc64641f183e2428a0c3d09f030e3a22103cbfd270634a2102c4ef09e211bc93c4031af8e00c20facb5106263a1a0f8cc9b06262c020f5c82106ea0bfa018c03103be085c1f0840320fe1102018c3a90722077c018897d1cca06a41f08329043e10146468e3f03d607c49cc8d2c83e306149aa8e3c83d7350c0c293551d2d06a61c88075874e2fc2018c391075200c40ef8075034b60dc7324075806207c40ef93ef087e14f4032d1990a3e1bec2f388fe80630e946c193ef03be08741d281a51cca07c421f843507c22d1c0d4803100e6059c8cc85e701421abc0f5894100ca3ef2018c1df043a0e940d28075043a10fc21a83a507c246642f380a10d5e07ac7ed803102f901d603a8bfe83532d1c5d1953f00e6163c0d48c9f10ae25ec64e953d1051069621f843503be0f842cb91cd24b606940f9c4b7253107ae1b091f3263a07ac1e941f183be4fbc21a94830ae235ac9f7843529061f342b883e1100a20fc0ef843f2b3246e439483d30d824fd2032c25d04b625ac33d957500ca470a0f5c2dd05b613420efc3911c72077c0f1c0c903a1077e0ef839103a2056468f41df872238e20e8c391191907261c88d82834b0dcc1ba836126fe4c3a0c3c6851d0d05f6860843f226d05c61898b46828f051c6464161978e2e7c5e4959b176d05661d3814787222fc400e85dd0c0205f409fc593030a2244aae40d986d24c42061c4c91a96132a017c3a70c02032401780a382120562021c523003a26c437d98a9008609243b7910908b25e5a017c3a701b2028c01780c3072205c45ad8961125a0414a2080e727ca0fd40198523027e051c0f98a5519d9051e0198ea9030a1ee49c48e9c81b32fcc017c1d101b23444498932b125e4ad4949892d11c204140e680a30b2217742f887f512c63d0c1508319028e1e040178161030e0614a2094ad014e0efc119834911ba213c02881a8830f00cc56580c9072234da06ccc0301461644019853d0fea5d1c4b182a1028e24bc3c09293030e50f2061c1df0392028c06c839116b63a744b0892d020a5104073818512624cac49792930b2200cc93f851d1c76057caf981a5234a030c0358d83065e053a0efc0d917e5072606480d9072234ca06cc1d101b2028c2c89747125a041449792b5252623840e680330a7a1fd4a1e89630542051c0178781030e51040b094ad077e0d2446e886925de007416682f8830f00bc3fa892f256a4a4c49688e1039a52b490783be81b3032406c83911a81036600e80a30faa00cc0648acb074a1d22051c3a91c9e0ea41c88ed900662b2c735406f8c0a24b469f950b1d4900ce1d3801d00661804064810921b100ce0e7803307520e9c06c80111cca0e448bd892f235a38fc5218bf080670ea403780a3074e0e447328e3b076e00ca0bbc01d22f100ce71e8a4b149e00cc5f840a38722032468f406f8752061c73280a302ee07248bd892f256a01bc5b881df16e64bac5ad41df96b65af43f6805480df0e441d380111cca45ec498932b03be3c1c611806f08ea55ca0efd17b125e46b46038a431d49061e0bb80a31cca0ea40e48b490022394419a83a722f624bc8d681df0fde061c5218c2483bf45ec49792b50b160154498932b125e4a4c4968105038e30840b381852882078c0d280e7018601ac71141c981922c6406480111aa20ea46a7878908860a3a0bbc3a7014605dc30080c90022056611181e081470e9c05181590392077c97586e707ea4f9460341df8752072473280a322f624bc8d681df183e3c0c5218f0083bf39940ef8aa3154a3c1c0198c2283bf39948bd892f235a2fcc5218e4e8393399405180c902b22efc0b383a91a9e603c6a892eb1a65028e1d380a302b205dc37383f527ca10220bbce6507522b841c88c131b9a3042051c3a902b2032405192eb1a3d028e73280c901462b845e640a38192028c6e68bca82b305dc0ac8e52806745ec498932b125e46b4949892d020a071c2c5816708860614a2081e314664694019415982ee39341d38e65075205dc0e481591c9d00ce3c181a53022029c019977482b345ec496858b12624cac49791ad252604140e385dd17e6294c52b816708860614a20971f03c628cc3c181a53022029c22b80338066216446b8845068e05620e4c17102ef0e9c0bb8e652a12500c60241779cca45ec497929301920d045dd41718192348208fc0932722169c0c7820d1c3a0eac0bb8171072a047a0b9c01d22a503260ef80c902e5047e08f81c883bf0e5400341c9804a48e4a1641978d5e169cad9416f8e6644ba08fc5ff2c7e4cf4b6340c9874e001a055c7c5258501367e190a3022e3ffa021c59b0f5605ba003c0c9000e25b40f540078192001c00e860100865fbc026811f045602aa08fc6010086001c064804d2a62) (q (ReplayFast.packedGroup 6 0xafc88043a1803a0ccc8d4439d803a46a21cdc5ff0a760e1e11a851504e60e1a1ccc297029d0e361c984168717173c2e08045070f012c26540d987061452011c23500460364a0a438386e60d84a0a437f8c82199ca09409182a202440a7437d80c6145204ec9bd01390aee15d8976841f0aec91641718576083a0b0c2bb02e104fe15d816081ab0aec09f4025804a03521bdc5b501a90de68e580d4854f0a9c06a406580ca03521b8ca8301a9010e02180d4805f00bc06a40c7818e035204dc2bb01350dbe15d8eee86d30aec9e54367857656da01cc2bb00710d9615d966c86c70aeca38401f8576007a1a2c34501a909e613c80d486bf0aec2a1435d921e03520d5c2bb03550d6e15d917086b341ac06a4351aa9203521a7c2bb22fd05960b280d486970aec89443498576442a1a3c2bb0e110d0e15d8ff286830aec984433d85765b1219dc2bb25ed0ce6c5480d4866f5f1c06a432d85765122195c2bb2ef10ca615d8c2c864f5e0c06a4325857653da191c2bb129d0c8615d8d72863b0aecb3743198576193218bc2bb2b110c3e15d945886070aeca6542ff857649ea17ec2bb23bd0bee15d91b685f31bbc06a42f185e20352174c2e901a90b6e16d80d485cf0b9c06a42dd85ba035216cc2d901a90b4616880d485ab0b5406a42af855e035206ec0dd01a9092612480d484a70aec12942f785760cda17ac2bb06710bce15d833a85630aec15842eb865a0352172c32701a90b8637d80d485bf0bfc06a42d78e020352169c2f501a90b2615d8704855b0ab406a42c78e060352070c0e101a90af601780d52d8a46a207ec02b1b8900de0178a5d005e0dd400e800b104206ac01b836106ea03f201bc02f06e6477c1ba90fb003a035415e800b008a2084b628e65006e10fc8334037a13241cc01b82bf20de14fc88142bd805e297215cd073006e0b3483c91490a7e4572155c6cd0065048648c83a91d1100860108391123238e2012c121004900c60908030854f0484be0411f8242047a150c1210ca509be090826e85330484344401f8242007a147c1210ae90a36090852c85130484a55408982420222140c1211b2509fe0908e8284f304844c74179824205e2139c121256509ae090932884c70484676425f82421f2a12ec121296d056e090815a84af0484a1b4251824215fa127c1210f31090e0908d9a848304843cd423f82425a4a119c1211ee508c6090922a845b048497441e982424da20f1c12126c1056609091b4828f04844bf408d82421bf2019c1210c7500860f1808d02b2051c3f7839118ce00cc94d877f0041051e1d38391028d05661c8808d196200cc4b08931120e16443dc87db0efe152c762408d9d322464746839102b202340648d42811b0e44638953d011a100c66287f5185616a4732877f0a963382046c12104260e44a9e8a050bb60e9459f81e91902037c674985919ea338419a808c82b30e440ac8cb2845332646508c9b28d63252111c12104d5087e017888501a908663a78219057e40d426c902e84334454838853f221d083e0908eef0e0a18d436094aa815f0a240574209802e27a2103c1d9202107d611c82352d86547c06a41f385ee434406a41f182421b0433a90770c761dcc41141eb8c3e16c20f3c5c12aa90746090823910a5073e3f78efa839b284417d80d483930bf4ac880d4835f24c4483892f256a24b496694f481ab03546eb41adadfe54344ca877f265658a4b7c417d860205f40c341a981b6129c7b8419d9f163ea413b8f62832745b489e91770e8a45ca002c0051b0d062606487ba82df05bc89591330e6a44d20b7c16f0e7e1ce489c416f82de44b20c3d1690e7a1d0c8ba417d8e761d148b740d5872203520b8c0bb29ee46dc2ea4161879e53dc2b6413fa00a49bc86840d986d6036201ed15f007a439a05bd08f21860b3c7ff40ab84125d0a03ad837035901ce39f911c804b46d4915802507ae0d6c0ce406f8b4a02aa018c5cb20ee19dc2ba402f80624f8c017803107de0ca438180e103d500c61d281c9006201d41f7806f027e074403a806f0bd20ea41c88031016e073c0d4807302c23a940b88d3f042e519c761417187fa5244b9e88a31cca4cac9a7933a82c3073c03a806f016e06a42f483a9072209943dc85951c760c4c342889502fa1874357859f0a1a601469c40b780ea01bc05b83911c8104fe19586f903263e8c3fe9122816f17a41d48391074e09943739839307a0604219946706ea5152037c3a907220e9c03a83ef006205c4037832b0df23e8c3bf83750f5e5494a8e8e65138600cc05b872d0ece1a0409f8ed502c227e48d689711da21ee43ee41618f5e00cc1d38bfc827f5e3c103406f82e20ea41c88031030e058409f81891c720ea41c88031019217742c9806f0f7207ca0c4cb630192500c58b413f9d4a1ee45ad8ea100e603242ee813f039905861d48391074e0994a8b8c07181a0324a0181611795061e03a83ef02e2061c1d48391074e30540c480731daa03242ee813f1a8506265c881e71735061e1d482650dce1fe4c1c95930866062401981f5030d05c61d48391074e01d41f7803102e20cac37c820f035e3e8c1ba87af2a4a547473280b70e5a1dac3b384f70d0207c46578cad2a7a176494741f18ece273c132978f25e2323c70f84a908f632745d18b011ba231920b8c3a90722) (ReplayFast.packedGroup 6 0x469c93e4023a1e23fb40859016801319741644007801a007400380090a1603e425192ed2a9e4c4c2c1846f040a1c9c15986c10d920e6c2e185eb040647cc26680e1027a62aa004c007001a1caa003c007315e003404e8009002e03247988023006300748b040238e0e1c3ca758f1c8013003404e80090e0e53ac2aa40218cba083a004cca1001200340038235004600840cd8c8c804762bc64c87ef315e07642ad883113324c0c00e81d503ae02742ed93f30062008c0ad8baa806307a40004021813a00c4038820d2aa2080c70e80e701f21cac010804300b2335c8b9812f0111010e28e944b008645ca038c09d00e224b405540718fde4b3441883f50416039c07c84e5192900c6c578c988047031464b917b035e32341cb8c9c804351ac08f8cd4801362bc004800702ea327a004d8af0046003404e80090616007489280210062007400687c1000100c600e85ef046a20944108fd3315601c486b80db01be095a011c01d0061002600480070f75002600380c919a600842f7801d00460024018c2c701c20d440388820804700743f687f7104632d41b582068013001c0648009199e00842f7800d046a020c125824d0162142c07c964f09464bb4aa7856f0b02008c255803080474bb42b784a32626142caa7801d046a036c0468273004647ca058ccd3013a0b8c664945d09f2266498194fd1cca0904663408d8bde08d428580f92c9e128c976954f148a07c42b7803180620e6a041c5ef05fa31e4041906d11622912041ccd3013a0b8c664945d09f2265c9dc83068013007400382350f4a0024410808d075a0bf40da8cc680e3173c2f7881d0f5e1344c2191f2804317bc01082c701c20b6419b882106a202fc2b198430f5e47ca010c5ef064a0084b3b803f803a3e6a003c02f007e020c00397d9004300741a4400781b2003401083a7000e1cac10980710139020e00680d90e56084c1d385ef013a008400380718aaa431201fc00d01b224641d3803f01ce01c42f785eb00423994003822880e300fc07a823500e20e0c139407180e20e9401b4071801a00fc04180d9074e00bc01080070e5602742aa8070810700bc1978127026a0bf401b84cd0996197425282c8807f036411a8213074e003405882b3024215cc0cc825704e6012401f814b08c60534180832f09ee00dc0108007005e027473285550105048610989b681b3084c006850b01f2128c976954f040a02c415983870b06462a041c201193d0086010812080b313e466a404389f2338a00ac2c706f500460b7817d0e82061a006c01105d60ce4006804323e5003600880e105d60ce40068523029e11640b24011802a016411a85230dee06a4006823f0022020c00e95b901b2174c3ff838d0519036600a801d0dee17bc1ba88268153007441340838bde0bf4129836d03ce5a9a02cc5ef0dee148c19982fd099a079cb5c836d104d0056291801506660bf402c808321ae22c40544083802a0cd4006833305fa148c35a87c10ebe053424e82150106005c1db4083803a41548a9915922961e9c8154059802a0ccc17e83350a4608d42c18585033206540c7819b0446096c32e86e9077a1d7c3aa838b0cfe00cc14c83b4802b00342918235002a084c058815102a601640414015b15e062400a40838a46003411f82350106080c17e83bd0151005664f8523046a003400e80d9047e0054092855b062e32841598257054a08541418c988567036c0eb96a2854b0544041820311620bf405442838bb60a9482586d53155049600693511919016602c827281b3148c006823f024a0e6400682350a4608fc0928083042603640ec876b0dd219742ff84c70966090c347876c8107148c0a880db010503662918235001a08fc092801501b20a0c06d8083042a083464c8c9f0bb6323c6488ba3194250ec2c98c9d29f61a84a2242838a4600340a7831d0ed908fe022803f029d0366291800d01b2129c06d91ab029e0c743b486e9056504961de82530cae1da206cc523046a003404182150311020e05891da802b148c06c80150ed6036400a80db0e32038c034c01d3155005606f80db001a148c11a85ff0cba131c1de84b300d21c6c5998263067e14e41cd85d5002a07ec8ed4069846a0ef412b8523024a01a411f876c80d300342918235073600540418069294e476a092c52305061db206cc00d0a46053c2ff80d9024a0cac35a82fd012a47ca195c32b0645049619285350bd6133c3748323100a0d0a06cc523001a00740a7803f039a0a5c1de400d81e2036417081ab001a049400e8131098e46a2092c0f101b20b840d5800d098e0e8400680d90982131c170865d0bce148c1b2815520be1d7c1dc40d9801a17ac06c801d068a049409886b5039a0bf48f9830f1ce10d1606c800d0bd6148c1a284c305fa47cc199957a868b148c06c801d099a049c3b5830f077505d600b80c91e5d036607880f5046a0ce402580d8801b0e8c1d9800d077a0efc175837101c2173c252801d039a528c0bb89cd03fe05d40b28344877f0e8c1d9800d077a148c17e8253099a195c093876e877b197412982e0876703c407a8523046a1454139804b007e13341d983350ebe4d241dcc49d0006127464883b781923c421d9c523046a03d413980f10a2a012c19c84cd003a03c40d591a8874703c407a82350496036215fd117203a)))) (q (q (ReplayFast.packedGroup 6 0x10d42fe865106be2a1c0448adf0ce1022e04584150cae0f52082c5fd03fa022c33886570511040ebdd922f0f26022a07dca03001e0a7c07d85c10ad2470207dd23b242503be8cc83a904122aaa074c29505e9037e64d83111921035e00e915681a31b4c82840cd82463faa062c65d0092094a058c325079602b6192832924ba0ac2055c10901c9026e13b8f88811756f40f9407f81262f6203ac23901bd0196071802e80b70fdc19340598eaa08ba02ac57d02f1014e2aa809c808746a4169402da00a0b7a015c5c10c5d003e021802d0342003c2f3916b0a3e01540298b7d161e4d7409480c5163e062c01583a51661014e02a8043001e014c58383911605014e28f802d00a601649cc812880b30154021800f00ea2dfc1c88b6680ab179c9bd80750086398402a8053005a60dc73293990bce4dec0218c9080ab179c9bd804322d6397a029c043001e01542f3916b00b2014c5cd937b1e71016600780550bce01d45ce937b00fd014e021802d001e015428f805317022c4409480c5063d014e016804300aa179c9bd8cd300a602b40e393790349014e2f3934880870154077916b00fa01d48b58055001e02ac03a8017193e010cc50811a8087005c0078b00805b010c029802c8087003c2f389192f124d74577402d801e2fd4ada809e801f51cc0218075018a0704007851f239a4664021916b018a5cfc02c80031cca309c0928cc6801f003c8cc8043018a5cfc084806d05ca0284045400f80b6147c021973f001e46640368109009e026c03d400f801e00b4172805b9ad601542cb8064805b010c28f80c52e7e003c170802d00b5022e0458fe080b74664045806d1fc100b6a3a8a8a801f010c062973f0212179c28f806d306e0334181800f151600b48cc8109060639e421084a500b6022e08480b1002e022a02dc0e300b500b617e83bd0999003e0848043019a0c0c0fc81ff306e5cfc2f3851f0bf2003c30691990ad6522473c81610b9e0e4c03683d90bce147c306856b04ca010c06280550e6217e406881c900b61d7c3aa9211005903468cc82650086031402a851f0e6201b414a91f3099a1d547f0802d80da06c42ae80cb204e408c016901e801f0424066830300da003c06a833b2a3d003e03681090086033418181f903fe60dc2f3851f001e18348cc8e790b9e4c7409f83d8801f042402180cd060607e40ff9837001e0154062973f0a3e01b4014829b01a202ec187811f0ecd03460848303057e5e1c2ad815702fe032c73282b71fdd033602181f9001e0424844400f8a3e473402180fb0a3e128c38e81090bce033400780d1068e0d8c023827f0a724e343bd87750305034625185e70a3e01b494884cb035611748f9951f0eaa035a066c4a30bce147c18191991cf1031610b9472808704242f3851f0086128c8cc80cd005e35ac8e6856f237e5a7406240cd8212034202cc0591e2903161818e78808701d402185e70d71010e2f3916b0a3e473430691990b46010cb6c8e650bbe30040748cdc8087042406285e70a3e18342d1919900aa010c094878904b22eaa062c5e70a3e18342d19473005e0882021c51f2332473473287890086324a02acd6b28e6168c06680c5083e0884062801722d63274062801700ea327c6b58571290a041408180c50a3e47342f3935d00da005c8a98cd7196e1fd402a82c5131a04749df4105818a107c06685e726ba0a2a081c0c500a735ac2d18052818b35ac2d1916b018a300406280cd22d62d5406285e726ba45ac78a85e726ba471c8b5851f02524c6c64e96d90bc203a60b380e91ac5031628f91cd0bce4d7403a81051cca0314081810d1cda04963c48042821b03146b5851f239a041473280cd0ae2179c03a802f024a52141768e60820703146b5851f239a041473280cd0ae2179c03a8103024a2dfca4287891f1e2daa081c1670bc2471c951931b02062c8429980e882071e247c79383163103160668d6b0b462b9c6b585a3018a04146b585a317ea35ac2d1931b177635ac2d191c700ea5c2c60191c7019a4c6c08180cb0a3e473473285e726ba01b43c48feb20a652ec09341059ad6168c5d181051922179c9ae931b18d904160668d6b0b1215c42f3935d238e147c03a8185021a04a49518cdf0bbe1e24295812708a2150448b810503de074c65b41279ad6179c9ae80cd0ae24a8c28f9473005e01b40938367025e00bc26481e7094e20f41a38437043d04be379843504c5049e8e685e700da108426684cb0b9e20f421b82bc821b07b406680d19ad6168c1109472819b179c9bd80d1192201d42f38d6b0b464dec9a4851f239a0344732810d046e2fd43c493831f1e0332086d16b01a2179c9bd8e5e81a3005c2f393491ad6168c0869569002e103a058c1cb184d008e0118fe501a202c2092c60d0786184a055c01701562c04ada8ba2816302c47db40ab802e31946508c9f193a06b400b8c9d193e328464b967318c9008e01180aa82430d341da411f867a0b72016c02d06fd045611883da81a303448788fe4821f5dc480640d1a1e2034206fc66d0555036e19d814e8083195402040d98ff20d62066cd35279a3512062c02f17e902fe3bd880a816304540878fb08047044c01140ab9fda0474066408d92820012044c5fd07020e249688c0b04f1020e3e7838e80e3005c5da4059802e3372021c16713f2) (q (ReplayFast.packedGroup 6 0x17342e18153015a07640bc401b80161314374822d0b8e17342e985c3068606ba006c33301c9002e00d800b007e05ec908400b803600340cc800b066601fa006c01b0cb612dc00580d5001e024c199800d01225c1414d868f073a053c05d801e8123006419980910739024e005807f801e0eac0ba401b8016035400d8291029501be41b82628037035401e400b8032035417e800b0a4612dc17b802c8017002c17e80d502f600f401f921080170bf406a81af0032035438b816105ee1d7c32d85cb0b8a170436282fd047206ac19180b10036004c005815907a201bc049807f0a92151c0c1407f803215bc37b865b05fa1194874807f0241024e00c87170cb6056417b875f0dee0bf4046846521d249040498120811b1164001406f84d6059c046980702ce1a2ca5c924100de024c1cb9541033d059e2d28f2482c30bf401740d58986131411580d50f7a059c17e82a1027a0bec0b0416781aa131425c833304a6198c32a816703e50a8617d81f284a7131406a84c30f7a08ac25c83330ede1a3c00f806881ab035414284c504a601a213ac0191cad094e06a822d85220bf206ac4c5008e0354262804702cb46f40b2422b807e12c4261817b0ba9087604980028433127400141ad8c4e08d431c87b3035907962df82ee812f025c001407d80fa0792104c72b22e507f625194c50005079600c8e5e839f006415a8e4281bf006406f409f8032027a001c00303c9030ea4883fd039d005629085e9018600520f2c0191ca9077e00c839e837300641154005803200120bec18903fa09d4126404d80320424115804c82f300640bc41178316045c08f41758032079209fc019057103f67f8871b0e3208b2062c0191c6101ce00c82f480cb04f40f0404980321eea01bcc910033077c48c8018805f066401a401983c210fc00c802f02ea078421f8019005e00d46a58019005e06e406b4035831600d410440198752078401783a50032087401b813f01fa056a01bc019005e0e9417e989f1cca01cc01b8049057a0bf40e680c5065a0862024c1e10032087401783a505fa627c039803702fa0bcc732802f05fa0afc15080492b46094c3108064857f00dc01786612d76094c0058064857b00bc1d282f300e7003c00cc02f074a01cc32e801880e700bc0dc8069050a052a032c065039900661b28018803b007403942b9803a2b8a066c01d01990ade00e86bc856700743be407b803a01ea158c01d0e410aae00e8698805700740154115803a0452152c01d06950a8600e82b883eb00740fa40d5803a0352012c01d00490a6600e837880530074014404f803a013a147c01d05410a2e00e91fc8507007456741cd803a073213fc01d10f909de00e97ee84e70074872405b803a016a016c01d0059099e00e8f6884c3007461c40d1803a034212dc01d2b55010e00e804284b30074805424d803a432a125c01d1f09091e00e8f66848300747b2423f803a408a11dc01d21e908de00e901e845f00748a54229803a440a111c01d2159087e00e9146842f00748794213803a409a105c01d1f05082600e90e6840f007486f41c9803a0722102c01d210907ce00e81f2840700741ec4201803a44720fec01d21dd07c600e8fb283df00747fc41ed803a410a0f4c01d2121076e00e8fd683af007482741d5803a40fa0e9c01d1fd5072e00e83da838f00747ea41c1803a45620dac01d21ed048e00e9054806b0b2c0864001803a42dc000843f0245000600e803522ae00740da81b1006a0004a99813d2b2d06d600e81b1006a0e7c8ab41b1803a00d437b8b348247035c01a4001803a048c00041af803a565a0d6c23b0305055e0ab9618806b007416381ad221a0074406907b021a439c32486e3006a47720d6c01d058e0ddc41041a9803a00020d2c4892b86601c3574121803a565c0d583232b4604840c14199803a4b820cac01d25c20b8200cc01d0031046e00e811b110262aa0c5c01d2249062600e8ea3223a099c8714187900a15120c2c4110519060626b824682ff572cbba417d801e281a0bcc01d25cd0246187809082eb00748644171803a13ac82440fd801e02740b883a901f905c600e9199001e00bc3ea86af22b22cb418682f3224903f6aa1919901f905be00e90ae82cf0bfc3b44165803a2cd20b0c01d2199056e00e8fe0807b007401e4153803a47ea0a5c01d023504febd4836881bf037c639413984ae59d2097c14904c1001e1128007045503a607482e88037006c19280ad05f6076c2ea41298d8e0b22061c3250185046e08d9124824f0d4c28a4073824e1d0c0394127a29a1d0488d41259c2647ca091c1392b2d020e209819b0105046e08d811f803a40aa08dc2cd021b00748af4105a82a0a341be828e82070fd42708a5e81f7177c9b540ef83c620ea050c5a50fd65ab4116408d86ee1faa045d0eb22260b0c8194089929223ecbf8406d801e51f40368089005e0ec41794089a8fa01b400794e880db0ebc2d0808901164664036947d075a02843f3839730820232045c375011101b600787c30b4200bca7c806d0cb205c2036d2a5011201b41ba821e811351f41d691991406003c2d080892952465490586212b321ca2044c0fb2332280c007806d100a200c08185a10b8218348e08803100a174c2e580fb2332280c0c080ef001e01b42fe8837086a0224082808a8113) (ReplayFast.packedGroup 6 0xb1a001c49b0005048e2498002822f125400141118906000a087c45d0005042e28e80028207121400140ff88f2000a074c4770005025604a800281cf1a3400140db8d2e000a06cc69100050356244800281a7121c0014085810a000a043c0870005023e0478002819f11b400140cd88d6000a05dc5a5000501c603880ba818f003406340b7ac124fea018c0390e5600c205ac0030a4e027a029c3ad00a502ce3bf87890116003406c40a78a32000a034d02d1fc6415a032c01d021900463b480108047008c022c14f013d00e6022809c801b003401c85ef306a1ffc03282a500d10196053803982f600e46a580650029029e00685ef014e0732058c04b04624842057c1f701610196032800d01ad00e600685ef007e00e41ce4093a3e612dc8f5400d815e00bc0908093015e00342f781b1057660d43b08172816307e40fd8146815f005414e8072814f0aecc1a400d800600340178073012a0052006c4f703be048437b800d0d462694266849d094e0da2050c76f0139024e1498014803f007c1a680b0811705a464f40898436027a00cc103003101de2d3800280cb0a5c458405986c2072a029c0a100050096130802480a3428c85e87452181011e633801701250046008809c806b002c4c2402f85d607840a18014804f009c069886710ba00bc87681c521f100be1368848802b00bc00a8035008e08640a0823b03bd011e0178047053e0482023c01500ca00ba01ecc95002e09d200ac03502b602244fe803d008e014c0578015040e075405980b50432096c32880590116029c028810b09ae0604438886f10ea478c42e8865122a11542298077019e14043258442816b005404480b300a6056c05781d50216027c05a802e8167014c0ad80af011200540ea810b013e00f401780b7008e1b1c04480150416092c01a803d043203541a04015816600f401a802f002a02dc10c4015819a011c05986c7007a00d41a080150351033601e802f021e014c0ad80af0112033416180350452193c4fe817e816b05247fa40af808e00bcaef8053007a02240ef81311fe9014e017805303a600f40ef813103dd014e01e802f00a601e608481de80b300041074053805e027c06d815b011200d4023803d13fa00bc10c80030ca201440738241048e01cc05782650d4a096403c805910b258c41094047807a056c01a808913fa00bc08680b500a608642f98a271206218407480ff008e0acc028810f00f103fe928807303be0964132816c81d30434513890310c20b3c08c80e905664944039824d04ca2122074c647021e05fa029c089007a00bc02981de816700f405940db829207ba05ac237059e081a01ec089007a00d406d802e811300d40178089016a036e3b0875f043102d608f802f02b6036c04480b501d200d4017821903be042409a81d71eaa07b205ac15b01b600d4017810b013e02d410c814903d2042c7aa816e816b0224074802e8113056c06d8035016a00bc0868219011203fc11b8217043e077c0848f5481ff077c084813501fe3eb448188610222075c0f68271109104467d6890310c25dd4087c26500e503fe087823e811300d405a8219005e1d6c08680db02b608e411781c1006202240de40b582a6043406d802f0cae0a5409086df016a1d8c08f81b5006205cc495822d024502d605a802e81b700bc13e91ef0242036c097802f006a0c8410c40db805e09f401a807306421d8410c40b7829202da06ac0db007102dea9981a8816b0a540394047822604640e94035806a00bc00681de806b00bc0068035005e027405a8047028204f40d48125016e195425885b2816f043413980ff05561cfc15840b5806a00f40d49199147647ca029c149016d01160298017034500d600184b7006a130402240b383be00ba022d793035100d6006802f816a00d4262802f008a06a203dc0d5002e3392022c045006a02d42639795000500be02280b5000614a408b802e808b00d405a809f008a01ec05983470331032e8cc8002808b00d425f80b4806b02d401a804501960a14181810d0296032c04f81710222062a065c003019646640d440cb819602d4005802f022e000a0a5c1db0582071a08bc2192a4e0c62065c523019502d605a814a81b717a40d440b5873a02d406d8117019602d208bc117016a08ac0a7830f0ed9045e05a833b029e1d74065c521035102d604f81170052076c0f88309061a032c05a823b8a36000a11cc1c102b609c40da422d826207820c4c25d013d05f60c4817d047508ae2948002824b47440924227a3d6000a112c2e9099908862cf800281fb5e4c00140a18d3e3fc43e185a5308203f43d480a10c520a220abc4690005006600c8156800f006400340e9803203a2081c019020505a600c8168835f00642fb41ab80320b8a0d1c0190345067e00c8aa882f300642ad4175803227aa0b5c01904cd059600c816a82c30064113412180320bda08dc0190449039600c822081ab006478e40bb803230ca05ac019199902c600c841a815b00645fa4093803234d2048c0191a4501fe00c83b4803f006420e401b8032398a005c01b0dd21314006800b0ba6171c2e685c306860e7200dc00d0296003400d81f309720bfc3b5401b8972003408d876a801b002c00f8047016a006c00682fc8037007c023801b00ca059200fc01b0016003c2ac85230b8e))) (q (ReplayFast.packedGroup 6 0x58202bc01f0492004c11a804b034e00fc0bd803500aa14540c8866300ee073417c84b7011e008c63f8063037101560ee80dd055a48440e6401f8026069c124804b077a007c02880dd055a0732028c04b00ee08d428a8191011e01361b981c2803f003c0098017006a05ec01f816103b21f9400f84b50959007e0dd801f03fe008a00fc1d92551004e00b81c5003e004c00b8035049205ec0258663007e08d402681850bce057c11093df01ca076412b938d0baa12942588023020231fc031826b2b66000a026c4b9014e013200fc0170492007a009c0170492004c00fc1c502d1004e12480170222012c04c80570212004c11a801f013a00141898051027a00e43958069225d014602880e502bd0146b1793bb0009007e11a800f0146055409c4017803e015402880e10492012c00f8017077a00bc0e682ad029e003c01a8235013e017428a819f02ed0176028801f002e003c07a81b080a3092401a80e1003e005c017814f00960ef40e682af0ab205ec331803f046a054c03b81a7019207440a3806318fe000c0f180e704be00cc3bc816a803f042c00f404186ea0dcc988401f81c209240258235003e05440228041077a003c0e68153055a046c09e8006803f038401a824902f6012c11a802f05d20b4402085590406072c040814d069a007c2f380cf00a2046c208800680a300fc028401f8ab2072c1a68355046a012c040817b0cc600fc1408473003e014603b9118803f15640a6801f000e05240b2401f84ee014200bc04101c200d40bd804b0cc600fc11a801f00ee069c085805f0262062402e82310ab2018463f81bd05f2078c282801680bb00d4020810b00be04c40d38663009601dc070817b007e08d490881cd055e074402e81e318fd017e070809f05d20b442ac8058803f007c09981e0803f0104070801f0b8607642ac82e9013e014607e811a803f010401a817b009600fc11a921100a2017402f8203022a0d4c0bf801e80bf038416882ad03a2027c0bb800703fe041a02ec24902f6012c331803f046a03d402f80f702ca0b4415781a10cde093a028c04101c200d40bd8663007e08d402880f500be018c02e82d1055e027c0f1811b0442161a02ec17b007e484402e405182f600fc01a921100820384025805100bb073409881e080a3038416882ad03a2027c1a9817704fe041c0cf404180aa054c01a804101c2014402e804b0cc608d4042808130da0ab40a8813d0196046a040c1152d46049a02ec04b046a02141184041808201460a281e08083024c0258235008208c402b80810161010612480e102f6010411a803f009600d404985eb00ba484402881a0816303842ac82e902a24734003405d82964e34251805d0461024e01a817b009600fc11a95c30216021411880b100a20684084805582560782028c0e1046a050c09682d102ca5a8c09c40358b82068c01a810b01c21c5c17481ed037a198c11a8159019a201c40285cf00a208cc33980d509da005e01c913d1fce005c8194051900a00d40f6810b01c21c5c174809d0cc608d40ac80cd011a014404980d080a3042c0a9800700a100d6331823502b2092402581ef00aa0ef4073803505ce1dba02ac5c10346198c0e0805501a606a20e0c09d03de198c11a8159019a201c2e7823309da05cc03dc4ff09fa01ea02ac09d04920154002807d0d0a07020f7c23b014e04440d440558ba6170411a805530c107b6070814f0069074e0e980e083bf00441de8193013905e61c285ec804f02740e987e102f2449c1488168802f005c01340df802e037a0d7c017035d06ae00b81aa82f3005c0bc41db802e32aa0ebc01719d5075680d81191fb5074e00b81d28003003400040d1800e034201bc017006d074e18a8036838b003c0c2c15503c1023e04781848373000c135819680030b54173800083431cac00840178196005a0c2c0870a2905c639881688193054c06840c5832205c200bc017019202b41ca80c482eb05840f040c9809203240d0813e81a3042c0c240a581a2029482d40d1838a0b52052c06920ba277c06882e501a21acc034873103723eec7b590411eda05d4052826901d2040c822813b1f5506e606a8175a08206e482c4069813a13dcb2784fd0079006600c817500d1071e066800280f31cc403c41c5855200520dec65d02520b720dcc649063506960f984c50085010602081a4836b0c7400a41b181c200bc0a7811b013d036606c8122806b1c5c01a82e08347029c07e4109894604220ccc00f013903fe07f85868313052c0c48044830b038404f4089811202d430a418185c202720bfc0f10a2905c6067858682db0b9404e4123819a048a084c15709dd02660848098820304240804161821205820b4c10908e1055608481b881cb042407241218212048204fc155013d05360a6809e82a3054404f410b8216027a04ac095013d0216042809e82a7087404f40e181c2027a0a7c523013d052e285809e826704cc04f41318262027a0a1c143013d05160a2809e8293085404f40f581ea027a07bc0f7013d03e607c809e81e303c404f4137826e027a040c081013d051e106809e81e703cc04f412b8256027a096c12d013d00be017809e827b07640c240c7827a031a029c39700a504a60068128828300341ae4021801a0082004c00d001104f60068336826b00341b7412f801a) (q (ReplayFast.packedGroup 6 0x4c0018161037e5392017c003053e00bc0cc8037062a03aa00dc00309fe032c024400d82ea000a003c0130006277c14a81210055000600985ef025e001c00081e5099d001e0038375018d001e0068013025e006c06e85ef00b602a400381e6805f000c1d581848023004404e402d81b60272005c00b0139009e0ca809c80431cc401040098e620022012c7310351008e131809c803f1d6404e40178eca027200ac75f0139004e0f0823b0006029c0aa81bb0351000e085800280230b8400d4003802a004400f801b002613040d1801f0022004c00381a50006005400d82d705f207d401185fd03c600942e58187067e011400b80cd02a603540698587027e19fc0cd9632804b008c00a8011003e006c00182d705f207d407740238022000c0fe8015003e006c17080308027000c0fe8011002a007c00d82e1013a0b5c17c81f5130a032c0778039005a0822001c011002a007c00d82e10046179c11080030066132c2e884a3016e009c0914003804608840088015003e006c1708451011a000c539872b004e01b40e380950025000e00a8011003e006c257810f000e008c110815f0bce0b84b0482d705f207d4084815701ee04ac14c8003046219b412140238022005400f801b05c20b5c0fa80230212128c0ab80f701f203cc09f807702a600d40018007034a043c260866d0a6e400c14c80bd0049008e00f8011002a009c01180950432001cb1381a4804700540088027013a007c06f8005005e001c2668a7300464fc403e402f802a0044013801f00864d7c0be402d809213e401e401f803e050c0f0401f8196007a015c0070449009e0f5862b0cda01d4539802709990046008802f008201ca008c0150022002c26681950022005400584cd0dd21bcc1ce833b002e0d6a008c015013a00ac0c980150056004409a8a7300421b04084804301e6038a008c015099a00b40e6801105fa0c3c00b402b813a003404586dd021a194409481b500850056070802b0029010604a8014806b01dc0a98116806716f42e484ca8037006c266402b826e0782013c0070391008e05d80d88037001c016401981ce027200bc0950089003e132819d001e3e9c04d8f60801f04ecb6340078492114400382210082029c007801380560012007c0070492003c00b8013028201b41cb8027001e02740e78019000a022c00d8311008e4c7cb4d80708037003c0568091003600cc011402b801e027403e868530e6022c01582a31cc900ce061815702c500ae03e808b1cca06bc07d4023815a02440d580c30035006605a81490249001e00b81e1000e006411a802300a600ac11a803f0096005c00c81e10cc609241b983610046059c00387c30066046c029809d0706042c04680e1008a570c04280af0a2a129c060825500c900ce08d819f03f203c40824023802e0784003804b04920d8400c810b011a046c070817b007e01f403f80330336020c3e78e470206034c0118aa703bd00ce00280e1046a0c0401782e905a204c401b809d0ab25a8c14683f5082610a447789072e0e02cc0ed402b828606a200fc02f035100660c28017846a006404380d502a60444046801f0492005c17882e7054e0ebc03b817b007e063407f87b5000a01ac11e807d30ca1dbc04e83130069005e00c80d50222005c331804b00ee09240bd803f046a00ac1de84cf0ab21294253808f02ba06341ab80ff006619d43b2402b8032054c046801f00d601dc124817b007e08f4015818f01fe0ebc3da8005013a0c4c03e9865006b1a1413d83310fbd00ae00c8153003e05d2014d7590091007e00b81a28033005c3318077049200640078089013a0014189801f0052029c0e38003075e16041248005013a01f4342823500a209e401984a5099e0b9c1004029801e05ec01f815f075e06cc0cb401f8032005c03b801f0972183200fc0190112029c38b82e9005100660d4824900960ef411a801904761c5c173802b0ede0a3c00f402b84761daa00fc5d30492012c1de866300ee004c0bd803f046a1b2403780bf101605743bb823b018a0a9c38b40198492012c1de801700ee004c0e7817b007e08d400c823b0ed6007c0e680e104a21f94026816103f60d84141401f85b657d401140198492012c1de80170cc601dc009817b046a00bc17382d1293e007cb7e826f00320ebc0c7802b04761d92015c1cf0cc600fc11a867124d20154019401f802e092402583bd05ce198c03b817b007e1d6c3ac85590d9608d400181c70b020144019401780ee004c124817b007e16fc2e084b50986130400280170056007c168803500ae1d6400185830b02391c11c40578cc601dc0e7817b007e08d4b7e876504de03a407384ed006600640c7858700ab097c3bc87e105050066b05801880a30dd43184035803e012c0438a2503c1007e00984b5098613042f580171c92007a015c153005e007e0e690930045005e2f785eb0492179c25a8013013a073c04587f5000a0ebc03e868502e6005c27f824503ad005e0a981a88027007c168801306c200aa009c01f05a2004c0d38017006a05ec01f93df00a20154007816103b2016202ac249003e05a400b401f802608d402581a7007e05ec01a80550a2a0644124866300ee005c002801f013a0c4c02e8057055e0314135807d032e4fc202ec1a700a201dc0bd803f0972130c3f281d90c1a) (ReplayFast.packedGroup 4 0x13000600240038011001605b40158001002a01dc00281e1001a5854b088067001d003600980030012001c008802b000206ec15b400b8012001c0c080130002005a003c013003605ca001c0130002000c004800703020282003c0030026001c00d9130800f00240e940038196000c0c2800900160b9c000800902da0014003828a8017000c0b8800b00f6055c0c280010026025c113400b802642f4001817102aa025c0124009800600240908001002601e4005800d04320a4c14381990002000c0aa81e904460814076816e801b00240018079001604840008013012e0862004c001002600240058219000e0034004c01300020024001830d003a44ea004c0191a96035c00c80130006000426282190076131c004817b007e1b0c05c80aa8033000400980650026000c00c802100860c3c02740198002004c0c940018002005600180cb03090036001819903090006000800783760782000c68100020ebc03e815b00620054003877f0fb225e498181990052022a003c003005e01dc018802d0032066400685ff075e000400981730232044c08e81e1023e06dc98881ad0316007c003812105aa07f46a480a5030607fc795802302f2031200ac02f000a004c0018181002a009c1829131069e0752018c1e1006208440dd80248063)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40534 : (runProg 6 (evenMask 217) (s40534,get4 s40534 0) p40534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h36 h64 h78 h87 h90 h92 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3143 109),Z6933,(R u1 Z3 1)⟩,⟨Z767,(R Z4180 u78 78),Z767,Z767⟩,⟨Z1599,(R (R Z4976 u23 23) u87 87),Z1599,Z1599⟩,⟨Z2435,Z5460,Z2435,Z2435⟩⟩,⟨⟨Z172,Z3412,(R Z7294 u16 16),Z172⟩,⟨Z1018,(R Z4476 u27 27),Z1018,Z1018⟩,⟨Z1875,(R Z5087 u78 78),Z1875,Z1875⟩,⟨Z2628,(R (R Z5574 u23 23) u87 87),Z2628,Z2628⟩⟩,⟨⟨(R Z349 u87 87),Z3639,(R Z7597 u30 30),(R Z349 u87 87)⟩,⟨Z1201,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1201,Z1201⟩,⟨(R (R Z2071 u36 36) u38 38),Z5198,(R (R Z2071 u36 36) u38 38),(R (R Z2071 u36 36) u38 38)⟩,⟨(R u102 Z2779 102),Z5747,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨(R u92 Z1387 92),Z4867,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2238 107),(R (R Z5313 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2947,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3206 u128 128),(R Z7003 u30 30),(R u65 Z31 65)⟩,⟨(R Z824 u78 78),Z4244,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5009,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2507 113),Z5500,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z192,Z3462,(R Z7339 u16 16),Z192⟩,⟨Z1034,Z4540,Z1034,Z1034⟩,⟨(R Z1913 u38 38),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2672,(R Z5658 u27 27),Z2672,Z2672⟩⟩,⟨⟨(R Z378 u16 16),Z3716,(R Z7657 u30 30),(R Z378 u16 16)⟩,⟨Z1227,Z4782,Z1227,Z1227⟩,⟨(R u102 Z2090 102),(R (R Z5224 u23 23) u87 87),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2827,Z5772,Z2827,Z2827⟩⟩,⟨⟨Z565,Z3974,Z565,Z565⟩,⟨(R u92 Z1448 92),(R Z4906 u78 78),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u107 Z2274 107),(R Z5358 u27 27),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2983,Z6616,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3262 u128 128),(R (R Z7081 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R Z905 u26 26),(R Z4334 u36 36),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1675 u128 128),(R Z5028 u36 36),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2525 49),(R (R (R Z5531 u23 23) u27 27) u87 87),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3515,(R (R (R Z7391 u16 16) u64 64) u128 128),Z244⟩,⟨Z1099,(R Z4608 u36 36),Z1099,Z1099⟩,⟨(R u102 Z1986 102),(R Z5145 u78 78),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2708 113),(R (R Z5676 u27 27) u36 36),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z395,Z3771,(R (R (R Z7704 u30 30) u64 64) u128 128),Z395⟩,⟨Z1253,Z4810,Z1253,Z1253⟩,⟨Z2176,(R Z5256 u27 27),Z2176,Z2176⟩,⟨Z2853,(R Z5802 u36 36),Z2853,Z2853⟩⟩,⟨⟨(R u92 Z611 92),Z4056,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1494,Z4927,Z1494,Z1494⟩,⟨(R u109 Z2316 109),(R Z5384 u36 36),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3028 107),(R (R Z6770 u16 16) u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,(R Z7173 u16 16),(R u65 Z126 65)⟩,⟨Z986,(R (R Z4398 u23 23) u87 87),Z986,Z986⟩,⟨(R u102 Z1774 102),Z5055,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2557 113),(R (R Z5549 u23 23) u87 87),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3589,(R Z7455 u30 30),(R u102 Z289 102)⟩,⟨Z1130,Z4724,Z1130,Z1130⟩,⟨Z2021,(R (R Z5164 u36 36) u78 78),Z2021,Z2021⟩,⟨(R Z2757 u38 38),Z5711,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z460,Z3825,(R (R (R Z7795 u30 30) u64 64) u128 128),Z460⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z4843 u27 27),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u43 Z2221 43),(R Z5281 u36 36),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2882,(R (R Z6026 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4116,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1547,(R Z4957 u36 36),Z1547,Z1547⟩,⟨(R u45 Z2336 45),(R (R Z5425 u23 23) u87 87),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3151 109),Z6942,(R u65 Z19 65)⟩,⟨Z775,Z4190,Z775,Z775⟩,⟨Z1605,(R Z4992 u27 27),Z1605,Z1605⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5475 u36 36),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3432,(R Z7300 u16 16),Z178⟩,⟨Z1022,(R Z4496 u27 27),Z1022,Z1022⟩,⟨Z1879,(R Z5098 u78 78),Z1879,Z1879⟩,⟨(R Z2651 u36 36),(R (R Z5578 u23 23) u87 87),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z353,Z3670,(R Z7601 u30 30),Z353⟩,⟨Z1215,(R (R Z4759 u36 36) u78 78),Z1215,Z1215⟩,⟨(R u102 Z2078 102),Z5207,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2789,Z5751,Z2789,Z2789⟩⟩,⟨⟨(R u43 Z525 43),Z3877,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u92 Z1392 92),(R Z4874 u36 36),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2242,(R (R (R Z5331 u23 23) u36 36) u87 87),Z2242,Z2242⟩,⟨Z2958,(R (R Z6346 u64 64) u128 128),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3210 u128 128),(R Z7007 u30 30),(R u1 Z37 1)⟩,⟨Z828,(R (R Z4260 u23 23) u87 87),Z828,Z828⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5015,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),Z5505,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3467,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R Z1063 u23 23),Z4552,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1930 109),(R (R Z5131 u27 27) u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2676,(R Z5662 u27 27),Z2676,Z2676⟩⟩,⟨⟨Z383,Z3739,(R (R Z7672 u64 64) u128 128),Z383⟩,⟨Z1241,Z4788,Z1241,Z1241⟩,⟨Z2094,(R (R Z5230 u23 23) u87 87),Z2094,Z2094⟩,⟨(R Z2836 u87 87),Z5777,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z3996 u23 23) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1452 90) 92),(R Z4911 u78 78),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u107 Z2278 107),Z5363,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2987 90),(R (R Z6688 u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3321,(R Z7109 u30 30),(R u65 Z69 65)⟩,⟨(R u90 Z920 90),Z4360,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5040,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z5536 u23 23) u87 87),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z258,Z3524,Z7399,Z258⟩,⟨Z1107,Z4680,Z1107,Z1107⟩,⟨(R u102 Z1990 102),(R Z5150 u78 78),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2718 113),(R Z5693 u27 27),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z399,Z3794,(R Z7778 u30 30),Z399⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z4815 u23 23) u87 87),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2196,Z5262,Z2196,Z2196⟩,⟨Z2863,(R Z5810 u36 36),Z2863,Z2863⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4067 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1501,Z4933,Z1501,Z1501⟩,⟨(R u109 Z2322 109),(R Z5389 u36 36),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3037 107),(R Z6784 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z139,Z3378,(R Z7180 u16 16),Z139⟩,⟨Z992,(R (R Z4408 u23 23) u87 87),Z992,Z992⟩,⟨(R u107 Z1815 107),(R Z5062 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R (R (R Z5555 u23 23) u36 36) u87 87),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z309,Z3613,(R (R Z7478 u64 64) u128 128),Z309⟩,⟨Z1134,(R Z4739 u27 27),Z1134,Z1134⟩,⟨Z2032,(R Z5177 u78 78),Z2032,Z2032⟩,⟨(R u102 Z2763 102),Z5715,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z477,Z3847,Z7833,Z477⟩,⟨(R u90 Z1341 90),(R Z4848 u27 27),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2225 43),Z5295,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2889,(R (R Z6100 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R Z696 u30 30),(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1554,Z4962,Z1554,Z1554⟩,⟨(R u109 Z2358 109),(R (R Z5429 u23 23) u87 87),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u92 Z3098 92),Z6889,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3179 u64 64),(R Z6962 u30 30),(R u65 Z23 65)⟩,⟨Z810,(R (R Z4200 u23 23) u87 87),Z810,Z810⟩,⟨Z1614,(R Z4999 u27 27),Z1614,Z1614⟩,⟨(R Z2484 u128 128),(R Z5480 u36 36),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z184,Z3439,(R (R Z7311 u16 16) u30 30),Z184⟩,⟨(R u92 Z1026 92),(R Z4506 u27 27),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1883,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1883,Z1883⟩,⟨Z2662,(R (R Z5582 u23 23) u87 87),Z2662,Z2662⟩⟩,⟨⟨Z359,Z3691,(R (R Z7629 u64 64) u128 128),Z359⟩,⟨Z1219,(R Z4767 u78 78),Z1219,Z1219⟩,⟨Z2082,Z5212,Z2082,Z2082⟩,⟨Z2801,(R Z5756 u36 36),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z547 107),Z3881,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 (R u90 Z1440 90) 92),Z4897,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u43 Z2248 43),(R (R Z5336 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2971 u26 26),Z6464,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3235 u64 64),(R (R Z7026 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4299,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1654,Z5019,Z1654,Z1654⟩,⟨(R u113 Z2515 113),(R (R (R Z5522 u23 23) u27 27) u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3493,(R (R Z7366 u16 16) u30 30),(R u1 Z213 1)⟩,⟨(R Z1089 u87 87),Z4572,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u102 Z1976 102),(R (R Z5136 u27 27) u78 78),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2680,(R Z5667 u27 27),Z2680,Z2680⟩⟩,⟨⟨Z387,Z3760,(R (R Z7677 u64 64) u128 128),Z387⟩,⟨Z1245,Z4796,Z1245,Z1245⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5234 u23 23) u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2840,Z5782,Z2840,Z2840⟩⟩,⟨⟨Z596,(R Z4016 u36 36),Z596,Z596⟩,⟨(R u92 Z1457 92),(R Z4917 u78 78),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 Z2308 45),(R Z5373 u36 36),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2992 90),Z6719,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3326,(R Z7141 u30 30),(R u1 Z89 1)⟩,⟨(R u90 Z927 90),(R (R (R Z4376 u23 23) u27 27) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1731,Z5044,Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R (R Z5540 u23 23) u87 87),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3547,(R Z7414 u30 30),(R Z270 u38 38)⟩,⟨Z1122,Z4696,Z1122,Z1122⟩,⟨(R u102 Z1994 102),(R Z5155 u78 78),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2726 113),(R Z5699 u27 27),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z403,Z3810,(R Z7784 u30 30),Z403⟩,⟨(R u90 Z1284 90),(R (R Z4821 u23 23) u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2205,Z5266,Z2205,Z2205⟩,⟨Z2867,(R Z5814 u36 36),Z2867,Z2867⟩⟩,⟨⟨(R u45 Z633 45),Z4080,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1510,(R (R Z4938 u23 23) u87 87),Z1510,Z1510⟩,⟨(R u109 Z2326 109),Z5410,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3045 107),(R Z6797 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z152,Z3385,(R (R Z7226 u64 64) u128 128),Z152⟩,⟨Z999,(R (R Z4414 u23 23) u87 87),Z999,Z999⟩,⟨(R u107 Z1828 107),(R Z5072 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R (R Z5566 u23 23) u87 87),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z328,Z3617,Z7507,Z328⟩,⟨Z1140,Z4745,Z1140,Z1140⟩,⟨Z2046,(R Z5184 u78 78),Z2046,Z2046⟩,⟨Z2771,(R Z5720 u36 36),Z2771,Z2771⟩⟩,⟨⟨(R u90 Z488 90),Z3859,(R (R Z7839 u64 64) u128 128),(R u90 Z488 90)⟩,⟨(R u92 (R u90 Z1346 90) 92),Z4856,(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u107 Z2229 107),Z5304,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4148 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u90 Z1563 90),(R (R (R Z4967 u23 23) u27 27) u87 87),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5449 u27 27),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3111 45),(R (R Z6916 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3183 u30 30),Z6978,(R u65 Z27 65)⟩,⟨Z820,Z4232,Z820,Z820⟩,⟨Z1621,(R Z5003 u36 36),Z1621,Z1621⟩,⟨(R u49 Z2491 49),Z5495,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z188,Z3455,(R Z7328 u16 16),Z188⟩,⟨(R u92 Z1030 92),(R Z4520 u36 36),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1887,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1887,Z1887⟩,⟨Z2667,(R (R Z5586 u23 23) u87 87),Z2667,Z2667⟩⟩,⟨⟨Z366,Z3708,(R Z7653 u30 30),Z366⟩,⟨(R Z1223 u23 23),Z4773,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u102 Z2086 102),Z5219,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2815,(R Z5760 u36 36),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z556 107),Z3885,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1444 92),Z4901,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2270 107),(R Z5352 u27 27),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2976 90),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3255,(R (R Z7059 u16 16) u30 30),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4316 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1662 92),(R Z5024 u36 36),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2519 113),(R (R (R Z5527 u23 23) u27 27) u87 87),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3500,(R Z7370 u16 16),(R u65 Z227 65)⟩,⟨(R Z1094 u87 87),Z4579,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u102 Z1982 102),(R Z5141 u78 78),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u49 Z2693 49),(R Z5671 u27 27),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z391,Z3764,Z7682,Z391⟩,⟨(R Z1249 u87 87),(R Z4804 u36 36),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5251 u27 27),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2846,Z5787,Z2846,Z2846⟩⟩,⟨⟨(R u92 Z605 92),Z4044,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1477,Z4922,Z1477,Z1477⟩,⟨(R u45 Z2312 45),Z5378,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3005 43),(R Z6739 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R (R Z7157 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z970,(R (R Z4380 u23 23) u87 87),Z970,Z970⟩,⟨(R u102 Z1768 102),Z5050,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2553 113),(R (R Z5545 u23 23) u87 87),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3557,Z7429,Z276⟩,⟨Z1126,Z4708,Z1126,Z1126⟩,⟨Z2008,(R (R Z5160 u36 36) u78 78),Z2008,Z2008⟩,⟨Z2743,(R Z5705 u27 27),Z2743,Z2743⟩⟩,⟨⟨Z429,Z3817,(R (R (R Z7790 u30 30) u64 64) u128 128),Z429⟩,⟨Z1293,(R (R Z4825 u23 23) u87 87),Z1293,Z1293⟩,⟨(R u43 Z2214 43),Z5274,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2873,Z5863,Z2873,Z2873⟩⟩,⟨⟨(R u109 Z660 109),Z4102,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1516,Z4950,Z1516,Z1516⟩,⟨(R u45 Z2330 45),(R (R Z5420 u23 23) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6824,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3393,(R Z7261 u30 30),(R Z164 u36 36)⟩,⟨Z1008,(R (R Z4419 u23 23) u87 87),Z1008,Z1008⟩,⟨Z1867,(R Z5078 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2614 113),(R (R Z5570 u23 23) u87 87),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z335,Z3632,(R (R Z7565 u64 64) u128 128),Z335⟩,⟨Z1144,Z4749,Z1144,Z1144⟩,⟨Z2057,(R Z5191 u78 78),Z2057,Z2057⟩,⟨Z2775,Z5737,Z2775,Z2775⟩⟩,⟨⟨Z500,Z3863,(R (R Z7852 u64 64) u128 128),Z500⟩,⟨(R u90 Z1350 90),Z4863,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2234 107),Z5309,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),(R Z6264 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z752,(R Z4166 u78 78),Z752,Z752⟩,⟨Z1576,(R (R Z4972 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5453 u27 27),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3134 109),(R (R Z6923 u16 16) u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3145 109),Z6934,(R u1 Z4 1)⟩,⟨Z772,(R Z4184 u78 78),Z772,Z772⟩,⟨Z1601,(R (R Z4977 u23 23) u87 87),Z1601,Z1601⟩,⟨(R Z2457 u16 16),Z5461,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z173,Z3415,(R Z7295 u16 16),Z173⟩,⟨Z1019,(R (R Z4480 u27 27) u36 36),Z1019,Z1019⟩,⟨Z1876,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1876,Z1876⟩,⟨Z2637,(R (R Z5575 u23 23) u87 87),Z2637,Z2637⟩⟩,⟨⟨(R Z350 u87 87),Z3641,(R Z7598 u30 30),(R Z350 u87 87)⟩,⟨Z1212,(R (R Z4756 u27 27) u78 78),Z1212,Z1212⟩,⟨(R (R Z2072 u36 36) u38 38),(R Z5199 u36 36),(R (R Z2072 u36 36) u38 38),(R (R Z2072 u36 36) u38 38)⟩,⟨(R u102 Z2780 102),Z5748,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u43 Z516 43),Z3874,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u92 Z1388 92),(R Z4869 u36 36),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2239 107),(R (R (R Z5328 u23 23) u27 27) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2949,(R Z6314 u30 30),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3207 u128 128),(R Z7004 u30 30),(R u65 Z32 65)⟩,⟨(R Z825 u78 78),Z4246,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5010,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),Z5501,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z193,Z3463,(R (R (R Z7342 u16 16) u64 64) u128 128),Z193⟩,⟨(R u92 Z1035 92),Z4545,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z5127 u27 27) u78 78),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2673,(R Z5659 u27 27),Z2673,Z2673⟩⟩,⟨⟨Z380,Z3719,(R Z7658 u30 30),Z380⟩,⟨Z1238,Z4783,Z1238,Z1238⟩,⟨(R u102 Z2091 102),(R (R Z5225 u23 23) u87 87),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2830,Z5773,Z2830,Z2830⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3976,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1449 92),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u107 Z2275 107),(R Z5360 u27 27),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2984,Z6624,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3263,(R Z7086 u30 30),(R u65 Z66 65)⟩,⟨Z906,(R Z4336 u36 36),Z906,Z906⟩,⟨Z1678,Z5036,Z1678,Z1678⟩,⟨(R u49 Z2526 49),(R (R Z5532 u23 23) u87 87),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3517,(R (R (R Z7394 u16 16) u64 64) u128 128),Z247⟩,⟨Z1101,(R Z4616 u36 36),Z1101,Z1101⟩,⟨(R u102 Z1987 102),(R Z5146 u78 78),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2712 113),(R (R Z5677 u27 27) u36 36),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z396,Z3773,(R Z7770 u30 30),Z396⟩,⟨Z1254,Z4811,Z1254,Z1254⟩,⟨Z2177,(R Z5257 u27 27),Z2177,Z2177⟩,⟨Z2856,(R Z5803 u36 36),Z2856,Z2856⟩⟩,⟨⟨Z613,Z4062,Z613,Z613⟩,⟨Z1495,(R Z4928 u36 36),Z1495,Z1495⟩,⟨(R u109 Z2317 109),(R Z5386 u36 36),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3031 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3372,(R Z7175 u16 16),(R u65 Z127 65)⟩,⟨(R Z988 u87 87),(R (R Z4400 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u102 Z1775 102),Z5056,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2558 113),(R (R Z5550 u23 23) u87 87),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3591,(R Z7456 u30 30),(R u102 Z292 102)⟩,⟨Z1131,Z4728,Z1131,Z1131⟩,⟨Z2022,(R Z5172 u78 78),Z2022,Z2022⟩,⟨(R Z2759 u38 38),Z5712,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z466,Z3829,(R (R (R Z7796 u30 30) u64 64) u128 128),Z466⟩,⟨(R u92 (R u90 Z1336 90) 92),(R Z4844 u27 27),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u43 Z2222 43),(R Z5282 u36 36),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,(R (R Z6028 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R Z693 u16 16),Z4120,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1549,Z4959,Z1549,Z1549⟩,⟨(R u45 Z2339 45),(R (R Z5426 u23 23) u87 87),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u92 Z3087 92),(R (R Z6862 u64 64) u128 128),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3153,(R Z6950 u30 30),(R u65 Z20 65)⟩,⟨Z776,(R (R Z4197 u23 23) u87 87),Z776,Z776⟩,⟨Z1608,(R (R Z4993 u27 27) u36 36),Z1608,Z1608⟩,⟨Z2479,(R Z5476 u36 36),Z2479,Z2479⟩⟩,⟨⟨Z179,Z3433,(R Z7303 u16 16),Z179⟩,⟨(R u92 Z1023 92),(R Z4500 u27 27),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1880,(R Z5101 u78 78),Z1880,Z1880⟩,⟨Z2659,(R (R Z5579 u23 23) u87 87),Z2659,Z2659⟩⟩,⟨⟨Z354,Z3680,(R Z7603 u30 30),Z354⟩,⟨Z1216,(R Z4763 u78 78),Z1216,Z1216⟩,⟨(R u102 Z2079 102),(R (R Z5208 u23 23) u87 87),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2792,Z5752,Z2792,Z2792⟩⟩,⟨⟨(R u43 Z530 43),Z3878,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u92 Z1394 92),(R Z4875 u36 36),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2243 43),(R (R Z5333 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2960,(R (R Z6348 u64 64) u128 128),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3211,(R (R (R Z7008 u30 30) u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z829 u78 78),(R Z4268 u27 27),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5016,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),Z5506,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3488,(R (R Z7362 u16 16) u30 30),(R u1 Z201 1)⟩,⟨(R Z1065 u23 23),(R Z4554 u36 36),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z5132 u27 27) u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,(R (R Z5663 u27 27) u36 36),Z2677,Z2677⟩⟩,⟨⟨Z384,Z3756,Z7673,Z384⟩,⟨Z1242,Z4789,Z1242,Z1242⟩,⟨Z2095,(R (R Z5231 u23 23) u87 87),Z2095,Z2095⟩,⟨(R Z2837 u87 87),Z5778,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4004 u27 27),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1453 90) 92),(R (R Z4912 u36 36) u78 78),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u45 Z2299 45),(R Z5364 u36 36),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2988 90),(R (R Z6700 u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3322,Z7112,(R u65 Z71 65)⟩,⟨(R u90 Z923 90),(R (R (R Z4373 u23 23) u27 27) u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5041,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z5537 u23 23) u87 87),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,Z3525,(R Z7402 u30 30),Z261⟩,⟨Z1108,Z4684,Z1108,Z1108⟩,⟨(R u102 Z1991 102),(R Z5151 u78 78),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u113 Z2719 113),(R Z5694 u27 27),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z400,Z3795,(R (R (R Z7781 u30 30) u64 64) u128 128),Z400⟩,⟨(R Z1279 u26 26),(R (R Z4816 u23 23) u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2202,Z5263,Z2202,Z2202⟩,⟨(R Z2864 u64 64),(R Z5811 u36 36),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4068 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1506,Z4934,Z1506,Z1506⟩,⟨(R u109 Z2323 109),Z5399,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3041 107),Z6786,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z141,Z3380,(R Z7185 u16 16),Z141⟩,⟨Z993,(R (R Z4410 u23 23) u87 87),Z993,Z993⟩,⟨(R u107 Z1818 107),(R Z5063 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R (R (R Z5556 u23 23) u36 36) u87 87),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z315,Z3614,(R (R Z7487 u64 64) u128 128),Z315⟩,⟨Z1135,Z4740,Z1135,Z1135⟩,⟨Z2041,(R Z5178 u78 78),Z2041,Z2041⟩,⟨(R u102 Z2768 102),Z5716,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z480 u26 26),Z3849,Z7834,(R Z480 u26 26)⟩,⟨(R u90 Z1342 90),Z4849,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2226 107),Z5301,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2890 u128 128),(R (R Z6166 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u90 Z1556 90),Z4963,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z5430 u23 23) u87 87),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3099 u128 128),(R Z6892 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3180 u30 30) u64 64),Z6967,(R u65 Z24 65)⟩,⟨Z811,Z4210,Z811,Z811⟩,⟨Z1617,(R Z5000 u27 27),Z1617,Z1617⟩,⟨(R Z2485 u128 128),Z5488,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z185,Z3451,(R (R (R Z7319 u16 16) u64 64) u128 128),Z185⟩,⟨Z1027,(R Z4508 u27 27),Z1027,Z1027⟩,⟨Z1884,(R (R (R (R Z5106 u23 23) u36 36) u78 78) u87 87),Z1884,Z1884⟩,⟨Z2664,(R (R Z5583 u23 23) u87 87),Z2664,Z2664⟩⟩,⟨⟨Z360,Z3694,(R (R Z7631 u64 64) u128 128),Z360⟩,⟨Z1220,Z4769,Z1220,Z1220⟩,⟨Z2083,(R Z5213 u36 36),Z2083,Z2083⟩,⟨Z2804,(R Z5757 u36 36),Z2804,Z2804⟩⟩,⟨⟨(R u107 Z548 107),Z3882,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 (R u90 Z1441 90) 92),Z4898,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u43 Z2249 43),(R (R Z5337 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2972 u26 26),(R (R Z6492 u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3236 u64 64),(R (R Z7035 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4308,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1656 92),Z5020,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2516 113),(R (R (R (R Z5523 u23 23) u27 27) u36 36) u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3495,(R (R Z7367 u16 16) u30 30),(R u65 Z221 65)⟩,⟨(R Z1090 u87 87),Z4575,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u102 Z1979 102),(R (R Z5137 u27 27) u78 78),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u49 Z2682 49),(R Z5668 u27 27),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z388,Z3761,Z7678,Z388⟩,⟨Z1246,(R (R Z4799 u23 23) u87 87),Z1246,Z1246⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5247 u27 27),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2841,Z5784,Z2841,Z2841⟩⟩,⟨⟨(R u92 Z597 92),Z4032,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1458 92),(R Z4919 u78 78),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u45 Z2309 45),Z5375,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2993,(R Z6722 u30 30),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,(R Z7143 u30 30),(R u1 Z91 1)⟩,⟨Z932,(R (R Z4377 u23 23) u87 87),Z932,Z932⟩,⟨(R (R Z1753 u36 36) u38 38),Z5047,(R (R Z1753 u36 36) u38 38),(R (R Z1753 u36 36) u38 38)⟩,⟨(R u113 Z2550 113),(R (R Z5541 u23 23) u87 87),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3550,Z7419,(R Z271 u38 38)⟩,⟨Z1123,Z4700,Z1123,Z1123⟩,⟨(R u102 Z1995 102),(R Z5156 u78 78),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2731,(R Z5700 u27 27),Z2731,Z2731⟩⟩,⟨⟨Z404,Z3811,(R (R (R Z7786 u30 30) u64 64) u128 128),Z404⟩,⟨(R u90 Z1286 90),(R (R Z4822 u23 23) u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2206,Z5267,Z2206,Z2206⟩,⟨Z2869,(R Z5816 u36 36),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z634 45),Z4084,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1513,(R Z4943 u36 36),Z1513,Z1513⟩,⟨(R u109 Z2327 109),Z5412,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3047,Z6801,Z3047,Z3047⟩⟩⟩,⟨⟨⟨Z158,Z3388,(R Z7229 u30 30),Z158⟩,⟨Z1001,(R (R Z4416 u23 23) u87 87),Z1001,Z1001⟩,⟨(R u107 Z1830 107),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),(R (R Z5567 u23 23) u87 87),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z330,Z3618,(R Z7532 u30 30),Z330⟩,⟨Z1141,Z4746,Z1141,Z1141⟩,⟨Z2047,(R Z5186 u78 78),Z2047,Z2047⟩,⟨(R u102 Z2772 102),(R Z5721 u36 36),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z489,Z3860,(R (R Z7841 u64 64) u128 128),Z489⟩,⟨(R u92 (R u90 Z1347 90) 92),Z4857,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u107 Z2230 107),Z5306,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2921 113),(R Z6236 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4150 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1569 u78 78),(R (R Z4968 u23 23) u87 87),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5450 u27 27),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3113 45),(R Z6917 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3184 u30 30) u64 64),(R (R Z6981 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z821,Z4236,Z821,Z821⟩,⟨(R Z1622 u87 87),Z5006,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2495 49),Z5496,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z189,Z3456,(R (R (R Z7331 u16 16) u64 64) u128 128),Z189⟩,⟨Z1031,Z4532,Z1031,Z1031⟩,⟨Z1888,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1888,Z1888⟩,⟨Z2668,(R Z5653 u27 27),Z2668,Z2668⟩⟩,⟨⟨Z369,Z3710,(R Z7654 u30 30),Z369⟩,⟨(R Z1224 u23 23),Z4774,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u102 Z2087 102),Z5220,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2818,Z5768,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z557 107),Z3886,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1445 92),Z4902,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2271 107),(R Z5353 u27 27),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2978,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3258 u128 128),(R Z7065 u16 16),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4321 u27 27),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1663 92),(R Z5025 u36 36),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2521 113),(R (R (R Z5528 u23 23) u27 27) u87 87),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3501,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1095,Z4584,Z1095,Z1095⟩,⟨(R u102 Z1983 102),(R Z5142 u78 78),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u49 Z2694 49),(R (R Z5673 u27 27) u36 36),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z392,Z3765,(R (R Z7684 u64 64) u128 128),Z392⟩,⟨(R Z1250 u87 87),Z4806,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5252 u27 27),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2847,Z5788,Z2847,Z2847⟩⟩,⟨⟨(R u92 Z608 92),Z4048,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1489 u30 30),(R (R Z4923 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2313 109),Z5379,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3007 43),(R (R Z6747 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,(R (R Z7169 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R Z983 u87 87),(R (R Z4384 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u102 Z1769 102),Z5051,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2554 113),(R (R Z5546 u23 23) u87 87),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3559,Z7430,(R u102 Z277 102)⟩,⟨Z1127,Z4712,Z1127,Z1127⟩,⟨Z2017,(R (R Z5161 u36 36) u78 78),Z2017,Z2017⟩,⟨Z2745,(R Z5707 u27 27),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z437 65),Z3818,(R Z7791 u30 30),(R u65 Z437 65)⟩,⟨Z1299,(R Z4838 u27 27),Z1299,Z1299⟩,⟨(R u43 Z2216 43),Z5275,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2876,Z5868,Z2876,Z2876⟩⟩,⟨⟨(R u109 Z663 109),Z4104,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1517,(R (R Z4952 u23 23) u87 87),Z1517,Z1517⟩,⟨(R u45 Z2332 45),(R (R Z5421 u23 23) u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6828 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3395,(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z165 u36 36)⟩,⟨(R Z1015 u28 28),(R (R Z4420 u23 23) u87 87),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1869,(R (R Z5079 u36 36) u78 78),Z1869,Z1869⟩,⟨(R u113 Z2616 113),(R (R Z5571 u23 23) u87 87),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z341,Z3633,(R Z7569 u30 30),Z341⟩,⟨Z1145,Z4750,Z1145,Z1145⟩,⟨Z2058,(R Z5192 u78 78),Z2058,Z2058⟩,⟨(R u102 Z2776 102),Z5742,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u90 Z501 90),Z3864,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1352 90),Z4864,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2235 107),Z5310,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2937 113),(R Z6276 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z753,(R Z4168 u78 78),Z753,Z753⟩,⟨Z1582,(R (R Z4973 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5455 u36 36),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3137 109),(R Z6924 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3147 109),(R Z6937 u30 30),(R u1 Z8 1)⟩,⟨Z773,(R Z4186 u78 78),Z773,Z773⟩,⟨Z1602,(R (R Z4978 u23 23) u87 87),Z1602,Z1602⟩,⟨(R (R Z2458 u16 16) u64 64),Z5463,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z174,Z3417,(R (R Z7298 u16 16) u30 30),Z174⟩,⟨(R u92 Z1020 92),(R Z4486 u27 27),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1877,(R (R Z5090 u27 27) u78 78),Z1877,Z1877⟩,⟨Z2646,(R (R Z5576 u23 23) u87 87),Z2646,Z2646⟩⟩,⟨⟨(R Z351 u87 87),Z3661,(R Z7599 u30 30),(R Z351 u87 87)⟩,⟨Z1213,(R Z4757 u78 78),Z1213,Z1213⟩,⟨(R u102 Z2076 102),Z5204,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2782,Z5749,Z2782,Z2782⟩⟩,⟨⟨(R u43 Z519 43),Z3875,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1390 92),(R Z4872 u36 36),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2240 107),(R (R Z5329 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2952,(R Z6316 u30 30),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3208 u128 128),(R Z7005 u30 30),(R u65 Z34 65)⟩,⟨(R Z826 u78 78),Z4248,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5011,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),Z5502,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z194,Z3464,(R (R Z7344 u16 16) u30 30),Z194⟩,⟨Z1038,Z4547,Z1038,Z1038⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z5128 u27 27) u78 78),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2674,(R Z5660 u27 27),Z2674,Z2674⟩⟩,⟨⟨Z381,Z3733,(R (R (R Z7659 u30 30) u64 64) u128 128),Z381⟩,⟨Z1239,(R (R Z4785 u23 23) u87 87),Z1239,Z1239⟩,⟨Z2092,(R (R (R Z5226 u23 23) u36 36) u87 87),Z2092,Z2092⟩,⟨Z2834,Z5774,Z2834,Z2834⟩⟩,⟨⟨(R Z587 u16 16),(R Z3980 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 (R u90 Z1450 90) 92),(R (R Z4909 u27 27) u78 78),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u107 Z2276 107),(R Z5361 u27 27),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2985 90),(R (R Z6628 u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R (R Z7094 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z907 u26 26),Z4346,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5038,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R (R (R Z5533 u23 23) u36 36) u87 87),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z249,Z3519,(R (R (R Z7396 u16 16) u64 64) u128 128),Z249⟩,⟨Z1102,(R Z4620 u36 36),Z1102,Z1102⟩,⟨(R u102 Z1988 102),(R Z5147 u78 78),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2713 113),(R (R Z5678 u27 27) u36 36),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z397,Z3774,(R (R (R Z7775 u30 30) u64 64) u128 128),Z397⟩,⟨(R (R Z1275 u26 26) u27 27),Z4812,(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨Z2178,Z5258,Z2178,Z2178⟩,⟨Z2859,(R Z5806 u36 36),Z2859,Z2859⟩⟩,⟨⟨Z618,(R (R Z4065 u23 23) u87 87),Z618,Z618⟩,⟨Z1497,Z4930,Z1497,Z1497⟩,⟨(R u109 Z2320 109),(R Z5387 u36 36),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3033 107),Z6779,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3373,(R Z7176 u16 16),(R u65 Z128 65)⟩,⟨Z989,(R (R Z4402 u23 23) u87 87),Z989,Z989⟩,⟨Z1781,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1781,Z1781⟩,⟨Z2574,(R (R (R Z5553 u23 23) u36 36) u87 87),Z2574,Z2574⟩⟩,⟨⟨(R Z294 u78 78),Z3595,(R Z7457 u30 30),(R Z294 u78 78)⟩,⟨Z1132,Z4732,Z1132,Z1132⟩,⟨Z2028,(R Z5173 u78 78),Z2028,Z2028⟩,⟨(R Z2760 u38 38),Z5713,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨Z470,Z3830,(R (R Z7816 u64 64) u128 128),Z470⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z4846 u27 27),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u43 Z2223 43),(R Z5283 u36 36),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2887 u128 128),(R Z6066 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4124 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u90 Z1550 90),Z4960,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u109 Z2356 109),(R (R Z5427 u23 23) u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3092,(R (R Z6873 u64 64) u128 128),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R (R Z6958 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z808,(R (R Z4198 u23 23) u87 87),Z808,Z808⟩,⟨Z1610,(R Z4997 u27 27),Z1610,Z1610⟩,⟨(R Z2482 u128 128),(R Z5477 u36 36),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z180,Z3434,(R Z7305 u16 16),Z180⟩,⟨(R u92 Z1024 92),(R Z4502 u27 27),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1881,(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),Z1881,Z1881⟩,⟨Z2660,(R (R Z5580 u23 23) u87 87),Z2660,Z2660⟩⟩,⟨⟨Z356,Z3684,(R (R (R Z7604 u30 30) u64 64) u128 128),Z356⟩,⟨Z1217,(R Z4764 u78 78),Z1217,Z1217⟩,⟨Z2080,(R Z5210 u27 27),Z2080,Z2080⟩,⟨Z2793,(R Z5754 u36 36),Z2793,Z2793⟩⟩,⟨⟨(R u107 Z542 107),Z3879,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1395 92),Z4894,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2245 43),(R (R Z5334 u23 23) u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2963,(R (R Z6400 u64 64) u128 128),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3232 u64 64),(R (R Z7015 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4276,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1652 92),Z5017,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2513 113),Z5507,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3489,(R (R Z7363 u16 16) u30 30),(R u1 Z206 1)⟩,⟨Z1076,(R Z4556 u36 36),Z1076,Z1076⟩,⟨(R u102 Z1970 102),(R (R Z5133 u27 27) u78 78),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2678,(R Z5665 u27 27),Z2678,Z2678⟩⟩,⟨⟨Z385,Z3758,Z7674,Z385⟩,⟨Z1243,(R Z4790 u36 36),Z1243,Z1243⟩,⟨Z2100,(R (R Z5232 u23 23) u87 87),Z2100,Z2100⟩,⟨(R Z2838 u87 87),Z5779,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z593,Z4011,Z593,Z593⟩,⟨(R u92 (R u90 Z1454 90) 92),(R Z4915 u78 78),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u45 Z2300 45),Z5370,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2990 90),(R (R Z6712 u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨Z87,Z3324,(R Z7139 u30 30),Z87⟩,⟨(R u90 Z924 90),(R (R (R Z4374 u23 23) u27 27) u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5042,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z5538 u23 23) u87 87),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z268,Z3545,Z7406,Z268⟩,⟨Z1111,Z4688,Z1111,Z1111⟩,⟨(R u102 Z1992 102),(R Z5153 u78 78),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2720 113),(R Z5695 u27 27),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z401,Z3799,(R Z7782 u30 30),Z401⟩,⟨(R u90 Z1281 90),(R (R (R Z4817 u23 23) u36 36) u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2203,Z5264,Z2203,Z2203⟩,⟨(R Z2865 u64 64),(R Z5812 u36 36),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4074 u27 27),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1507,Z4935,Z1507,Z1507⟩,⟨(R u109 Z2324 109),Z5406,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3042 107),Z6788,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z146,Z3382,(R (R (R Z7187 u16 16) u64 64) u128 128),Z146⟩,⟨Z995,(R (R Z4412 u23 23) u87 87),Z995,Z995⟩,⟨(R u107 Z1819 107),(R (R Z5064 u36 36) u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R (R (R Z5557 u23 23) u36 36) u87 87),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z318,Z3615,(R (R Z7500 u64 64) u128 128),Z318⟩,⟨Z1136,Z4741,Z1136,Z1136⟩,⟨Z2043,(R Z5182 u78 78),Z2043,Z2043⟩,⟨Z2769,(R Z5718 u36 36),Z2769,Z2769⟩⟩,⟨⟨(R Z483 u26 26),Z3854,(R (R Z7836 u64 64) u128 128),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R Z4850 u36 36),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u107 Z2227 107),Z5302,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2891 u128 128),(R (R Z6168 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z724,(R (R Z4142 u27 27) u78 78),Z724,Z724⟩,⟨(R u90 Z1558 90),Z4964,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2361 109),(R Z5443 u27 27),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3105,Z6895,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3181 u30 30) u64 64),(R Z6973 u30 30),(R u65 Z25 65)⟩,⟨Z812,Z4214,Z812,Z812⟩,⟨(R Z1619 u87 87),(R Z5001 u27 27),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2486 u128 128),Z5491,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z186,Z3452,(R Z7320 u16 16),Z186⟩,⟨Z1028,(R Z4512 u27 27),Z1028,Z1028⟩,⟨Z1885,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1885,Z1885⟩,⟨Z2665,(R (R Z5584 u23 23) u87 87),Z2665,Z2665⟩⟩,⟨⟨Z363,Z3696,(R (R Z7632 u64 64) u128 128),Z363⟩,⟨Z1221,(R (R Z4770 u23 23) u87 87),Z1221,Z1221⟩,⟨Z2084,Z5217,Z2084,Z2084⟩,⟨(R Z2809 u23 23),(R Z5758 u36 36),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z551 107),Z3883,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 (R u90 Z1442 90) 92),Z4899,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u43 Z2252 43),(R (R Z5338 u23 23) u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2973,Z6504,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3237,(R (R Z7036 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4312,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1657 92),(R Z5022 u36 36),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2517 113),(R (R (R Z5525 u23 23) u27 27) u87 87),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3496,(R (R Z7368 u16 16) u30 30),(R u65 Z225 65)⟩,⟨(R Z1091 u87 87),Z4576,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1980 102),(R Z5138 u78 78),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u49 Z2687 49),(R Z5669 u27 27),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z389,Z3762,Z7679,Z389⟩,⟨Z1247,(R Z4801 u27 27),Z1247,Z1247⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5248 u27 27),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2843,Z5785,Z2843,Z2843⟩⟩,⟨⟨(R u92 Z599 92),Z4036,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1464 92),(R Z4920 u78 78),(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨(R u45 Z2310 45),Z5376,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2999,Z6724,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3328,(R (R (R Z7144 u30 30) u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4378 u23 23) u87 87),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R (R Z1754 u36 36) u38 38),Z5048,(R (R Z1754 u36 36) u38 38),(R (R Z1754 u36 36) u38 38)⟩,⟨(R u113 Z2551 113),(R (R (R Z5542 u23 23) u36 36) u87 87),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3551,(R (R Z7422 u64 64) u128 128),(R Z272 u38 38)⟩,⟨Z1124,Z4704,Z1124,Z1124⟩,⟨Z1996,(R (R Z5158 u36 36) u78 78),Z1996,Z1996⟩,⟨Z2734,(R Z5701 u27 27),Z2734,Z2734⟩⟩,⟨⟨Z405,Z3813,(R Z7787 u30 30),Z405⟩,⟨(R u90 Z1287 90),(R (R Z4823 u23 23) u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2212 43),(R Z5268 u36 36),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,Z5854,Z2870,Z2870⟩⟩,⟨⟨(R u109 Z657 109),(R Z4088 u36 36),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1514,Z4945,Z1514,Z1514⟩,⟨(R u109 Z2328 109),Z5413,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3052,(R Z6809 u30 30),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z162,Z3390,(R (R Z7237 u64 64) u128 128),Z162⟩,⟨Z1002,(R (R Z4417 u23 23) u87 87),Z1002,Z1002⟩,⟨Z1833,(R (R Z5076 u27 27) u78 78),Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R (R Z5568 u23 23) u87 87),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,Z3619,(R Z7534 u30 30),Z331⟩,⟨Z1142,Z4747,Z1142,Z1142⟩,⟨Z2048,(R Z5189 u78 78),Z2048,Z2048⟩,⟨Z2773,(R Z5723 u36 36),Z2773,Z2773⟩⟩,⟨⟨(R u90 Z495 90),Z3861,Z7843,(R u90 Z495 90)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z4858,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u107 Z2232 107),Z5307,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),(R Z6240 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4152 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,(R (R Z4969 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5451 u27 27),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3115 45),(R Z6919 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3189,(R Z7001 u30 30),(R u65 Z29 65)⟩,⟨Z822,Z4241,Z822,Z822⟩,⟨(R Z1623 u87 87),Z5007,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2505 49),Z5498,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z190,Z3458,(R (R Z7334 u16 16) u30 30),Z190⟩,⟨(R u92 Z1032 92),Z4533,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1889,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1889,Z1889⟩,⟨Z2670,(R (R Z5654 u27 27) u36 36),Z2670,Z2670⟩⟩,⟨⟨Z372,Z3713,(R Z7655 u30 30),Z372⟩,⟨(R Z1225 u23 23),(R Z4775 u36 36),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u102 Z2088 102),Z5221,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2819,Z5769,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z558 107),(R Z3926 u27 27),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1446 92),Z4903,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u107 Z2272 107),(R (R Z5354 u27 27) u36 36),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2979 90),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3260 u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z883,(R Z4324 u27 27),Z883,Z883⟩,⟨Z1665,(R Z5026 u36 36),Z1665,Z1665⟩,⟨Z2522,(R (R (R Z5529 u23 23) u27 27) u87 87),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z237 65),Z3505,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1096,Z4588,Z1096,Z1096⟩,⟨(R u102 Z1984 102),(R Z5143 u78 78),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u49 Z2699 49),(R (R Z5674 u27 27) u36 36),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z393,Z3767,(R (R Z7686 u64 64) u128 128),Z393⟩,⟨(R Z1251 u87 87),Z4808,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2155,(R Z5253 u27 27),Z2155,Z2155⟩,⟨Z2850,(R Z5799 u36 36),Z2850,Z2850⟩⟩,⟨⟨Z609,(R Z4052 u78 78),Z609,Z609⟩,⟨(R Z1490 u30 30),(R Z4925 u27 27),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2314 109),Z5380,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),(R (R Z6763 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3353,(R (R Z7171 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R Z984 u87 87),(R (R (R Z4388 u23 23) u36 36) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u102 Z1770 102),Z5053,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2555 113),(R (R Z5547 u23 23) u87 87),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3560,(R (R Z7433 u64 64) u128 128),(R u102 Z283 102)⟩,⟨Z1128,Z4716,Z1128,Z1128⟩,⟨Z2018,(R (R Z5162 u36 36) u78 78),Z2018,Z2018⟩,⟨Z2749,(R Z5708 u36 36),Z2749,Z2749⟩⟩,⟨⟨Z455,Z3821,(R Z7792 u30 30),Z455⟩,⟨Z1306,(R Z4839 u27 27),Z1306,Z1306⟩,⟨(R u43 Z2217 43),Z5276,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2878,Z5870,Z2878,Z2878⟩⟩,⟨⟨(R u109 Z664 109),Z4108,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1518,(R Z4954 u27 27),Z1518,Z1518⟩,⟨(R u45 Z2333 45),(R (R (R Z5422 u23 23) u36 36) u87 87),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3076 u28 28),(R Z6850 u30 30),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3399,(R (R Z7291 u64 64) u128 128),(R Z166 u36 36)⟩,⟨Z1016,(R Z4470 u27 27),Z1016,Z1016⟩,⟨Z1870,(R Z5084 u78 78),Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R (R Z5572 u23 23) u87 87),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3635,Z7574,(R Z347 u87 87)⟩,⟨Z1146,(R Z4751 u78 78),Z1146,Z1146⟩,⟨Z2059,(R (R Z5194 u23 23) u87 87),Z2059,Z2059⟩,⟨(R u102 Z2777 102),Z5743,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u90 Z505 90),Z3866,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1353 90),Z4865,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2236 107),Z5311,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z756,(R Z4172 u78 78),Z756,Z756⟩,⟨Z1588,(R (R Z4974 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5458,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3139 109),(R Z6928 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3150 109),Z6939,(R u1 Z18 1)⟩,⟨Z774,(R Z4188 u78 78),Z774,Z774⟩,⟨Z1604,(R Z4991 u27 27),Z1604,Z1604⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5474 u36 36),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3418,(R Z7299 u16 16),Z176⟩,⟨Z1021,(R Z4492 u27 27),Z1021,Z1021⟩,⟨Z1878,(R (R Z5093 u36 36) u78 78),Z1878,Z1878⟩,⟨Z2650,(R (R Z5577 u23 23) u87 87),Z2650,Z2650⟩⟩,⟨⟨(R Z352 u87 87),Z3668,(R Z7600 u30 30),(R Z352 u87 87)⟩,⟨Z1214,(R Z4758 u78 78),Z1214,Z1214⟩,⟨(R u102 Z2077 102),Z5205,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2787,Z5750,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z521 43),Z3876,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1391 92),(R Z4873 u36 36),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2241 107),(R (R Z5330 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2957,Z6320,Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3209,(R Z7006 u30 30),(R u1 Z36 1)⟩,⟨(R Z827 u78 78),Z4252,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5012 u36 36),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),Z5503,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3465,(R Z7345 u16 16),(R u1 Z195 1)⟩,⟨Z1042,Z4548,Z1042,Z1042⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (R Z5129 u27 27) u36 36) u78 78),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2675,(R Z5661 u27 27),Z2675,Z2675⟩⟩,⟨⟨Z382,Z3735,(R (R Z7666 u64 64) u128 128),Z382⟩,⟨Z1240,(R Z4787 u27 27),Z1240,Z1240⟩,⟨Z2093,(R (R Z5229 u23 23) u87 87),Z2093,Z2093⟩,⟨(R Z2835 u87 87),Z5775,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z3994 u23 23) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1451 90) 92),(R Z4910 u78 78),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u107 Z2277 107),(R Z5362 u27 27),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2986,(R (R Z6686 u64 64) u128 128),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R Z7098 u30 30),(R u65 Z68 65)⟩,⟨(R Z908 u26 26),Z4348,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5039,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z5535 u23 23) u87 87),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z255,Z3521,(R (R (R Z7397 u16 16) u64 64) u128 128),Z255⟩,⟨Z1105,Z4676,Z1105,Z1105⟩,⟨(R u102 Z1989 102),(R (R Z5148 u36 36) u78 78),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2714 113),(R (R Z5679 u27 27) u36 36),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z398,Z3793,(R Z7777 u30 30),Z398⟩,⟨(R (R Z1276 u26 26) u27 27),(R (R (R Z4814 u23 23) u27 27) u87 87),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨Z2195,(R Z5259 u36 36),Z2195,Z2195⟩,⟨(R Z2862 u64 64),(R Z5807 u36 36),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4066 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1500,Z4932,Z1500,Z1500⟩,⟨(R u109 Z2321 109),(R Z5388 u36 36),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3035 107),Z6781,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,(R (R Z7179 u16 16) u30 30),(R u65 Z130 65)⟩,⟨Z990,(R (R Z4404 u23 23) u87 87),Z990,Z990⟩,⟨(R u43 Z1801 43),(R (R Z5061 u27 27) u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2576 49),(R (R (R Z5554 u23 23) u36 36) u87 87),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3609,(R (R (R Z7460 u30 30) u64 64) u128 128),Z300⟩,⟨Z1133,(R (R Z4737 u23 23) u87 87),Z1133,Z1133⟩,⟨Z2029,(R Z5174 u78 78),Z2029,Z2029⟩,⟨Z2762,Z5714,Z2762,Z2762⟩⟩,⟨⟨Z472,Z3845,(R (R Z7831 u64 64) u128 128),Z472⟩,⟨(R u90 Z1338 90),(R Z4847 u27 27),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2224 43),(R Z5284 u36 36),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2888 u128 128),(R Z6068 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4128 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u90 Z1552 90),Z4961,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z5428 u23 23) u87 87),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u92 Z3093 92),(R (R Z6882 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3163,Z6959,(R u65 Z22 65)⟩,⟨Z809,(R (R Z4199 u23 23) u87 87),Z809,Z809⟩,⟨Z1611,(R Z4998 u27 27),Z1611,Z1611⟩,⟨Z2483,(R Z5478 u36 36),Z2483,Z2483⟩⟩,⟨⟨Z182,Z3437,(R (R (R Z7306 u16 16) u64 64) u128 128),Z182⟩,⟨Z1025,(R Z4504 u27 27),Z1025,Z1025⟩,⟨Z1882,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1882,Z1882⟩,⟨Z2661,(R (R Z5581 u23 23) u87 87),Z2661,Z2661⟩⟩,⟨⟨Z357,Z3688,(R (R Z7617 u64 64) u128 128),Z357⟩,⟨Z1218,(R Z4765 u78 78),Z1218,Z1218⟩,⟨Z2081,Z5211,Z2081,Z2081⟩,⟨Z2795,(R Z5755 u36 36),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z545 107),Z3880,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,Z4896,Z1412,Z1412⟩,⟨(R u43 Z2246 43),(R (R Z5335 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2970 u26 26),Z6420,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3234 u64 64),(R (R Z7021 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4292,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1653,Z5018,Z1653,Z1653⟩,⟨(R u113 Z2514 113),(R (R (R Z5521 u23 23) u27 27) u87 87),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3491,(R (R Z7365 u16 16) u30 30),(R u1 Z211 1)⟩,⟨Z1077,Z4568,Z1077,Z1077⟩,⟨(R u102 Z1975 102),(R (R Z5135 u27 27) u78 78),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2679,(R Z5666 u27 27),Z2679,Z2679⟩⟩,⟨⟨Z386,Z3759,Z7675,Z386⟩,⟨Z1244,Z4795,Z1244,Z1244⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5233 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2839 u87 87),Z5781,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u92 Z594 92),Z4012,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 (R u90 Z1455 90) 92),(R Z4916 u78 78),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u45 Z2301 45),Z5372,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2991 90),Z6713,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨Z88,Z3325,(R Z7140 u30 30),Z88⟩,⟨(R u90 Z926 90),(R (R (R Z4375 u23 23) u27 27) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5043,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z5539 u23 23) u87 87),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3546,Z7411,(R Z269 u38 38)⟩,⟨Z1114,Z4692,Z1114,Z1114⟩,⟨(R u102 Z1993 102),(R Z5154 u78 78),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2725 113),(R Z5697 u27 27),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z402,Z3800,(R Z7783 u30 30),Z402⟩,⟨(R u90 Z1283 90),(R (R Z4820 u23 23) u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2204,Z5265,Z2204,Z2204⟩,⟨(R Z2866 u64 64),(R Z5813 u36 36),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4076 u27 27),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1509,Z4936,Z1509,Z1509⟩,⟨(R u109 Z2325 109),Z5408,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3044 107),Z6794,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z149,Z3384,(R Z7218 u30 30),Z149⟩,⟨Z996,(R (R Z4413 u23 23) u87 87),Z996,Z996⟩,⟨(R u107 Z1827 107),(R Z5071 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R (R (R Z5558 u23 23) u36 36) u87 87),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3616,(R Z7503 u30 30),(R Z323 u23 23)⟩,⟨Z1137,(R Z4742 u36 36),Z1137,Z1137⟩,⟨Z2044,(R Z5183 u78 78),Z2044,Z2044⟩,⟨(R u102 Z2770 102),(R Z5719 u36 36),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z484 u26 26),Z3858,Z7837,(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1345 90) 92),Z4855,(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u107 Z2228 107),Z5303,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2892 u128 128),Z6204,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4144 u27 27) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1560,Z4965,Z1560,Z1560⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z5445 u27 27) u36 36),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u45 Z3108 45),(R Z6908 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3182 u30 30) u64 64),Z6976,(R u65 Z26 65)⟩,⟨Z813,(R Z4218 u36 36),Z813,Z813⟩,⟨(R Z1620 u87 87),Z5002,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2490 49),Z5494,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z187,Z3454,(R (R Z7323 u16 16) u30 30),Z187⟩,⟨(R u92 Z1029 92),(R Z4517 u36 36),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1886,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1886,Z1886⟩,⟨Z2666,(R (R Z5585 u23 23) u87 87),Z2666,Z2666⟩⟩,⟨⟨Z365,Z3707,(R Z7652 u30 30),Z365⟩,⟨(R Z1222 u23 23),(R Z4772 u27 27),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2085,Z5218,Z2085,Z2085⟩,⟨(R Z2810 u23 23),(R Z5759 u36 36),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z554 107),Z3884,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 (R u90 Z1443 90) 92),Z4900,(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u107 Z2269 107),(R (R Z5339 u23 23) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2975,(R (R Z6532 u64 64) u128 128),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3252,(R (R Z7052 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4314 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1659,(R Z5023 u36 36),Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R (R (R Z5526 u23 23) u27 27) u87 87),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3498,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1093,Z4577,Z1093,Z1093⟩,⟨(R u102 Z1981 102),(R (R Z5139 u36 36) u78 78),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u49 Z2688 49),(R Z5670 u27 27),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z390,Z3763,(R (R Z7681 u64 64) u128 128),Z390⟩,⟨(R Z1248 u87 87),Z4802,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5249 u27 27) u36 36),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2844,Z5786,Z2844,Z2844⟩⟩,⟨⟨(R u92 Z603 92),Z4040,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1466,Z4921,Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z5377,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3002 43),Z6736,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3339,(R (R Z7151 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R Z959 u23 23),(R (R Z4379 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1756 u38 38),Z5049,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2552 113),(R (R Z5544 u23 23) u87 87),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3553,(R Z7425 u30 30),(R Z273 u38 38)⟩,⟨Z1125,Z4707,Z1125,Z1125⟩,⟨Z2006,(R (R Z5159 u36 36) u78 78),Z2006,Z2006⟩,⟨Z2736,(R Z5703 u27 27),Z2736,Z2736⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R Z7788 u30 30),(R u1 Z414 1)⟩,⟨(R u90 Z1290 90),(R (R Z4824 u23 23) u87 87),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2213 43),Z5273,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,Z5856,Z2872,Z2872⟩⟩,⟨⟨(R u109 Z659 109),Z4100,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1515,Z4948,Z1515,Z1515⟩,⟨Z2329,(R (R (R Z5419 u23 23) u27 27) u87 87),Z2329,Z2329⟩,⟨(R Z3073 u64 64),(R Z6820 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3392,(R Z7260 u30 30),(R Z163 u36 36)⟩,⟨Z1005,(R (R Z4418 u23 23) u87 87),Z1005,Z1005⟩,⟨Z1866,(R Z5077 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2613 113),(R (R Z5569 u23 23) u87 87),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z333,Z3620,(R (R (R Z7538 u30 30) u64 64) u128 128),Z333⟩,⟨Z1143,Z4748,Z1143,Z1143⟩,⟨Z2049,(R Z5190 u78 78),Z2049,Z2049⟩,⟨(R u102 Z2774 102),(R Z5724 u36 36),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u90 Z499 90),Z3862,(R (R Z7847 u64 64) u128 128),(R u90 Z499 90)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z4859 u36 36),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u107 Z2233 107),Z5308,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2930 113),(R Z6262 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z751,(R (R Z4156 u36 36) u78 78),Z751,Z751⟩,⟨Z1575,(R (R (R Z4970 u23 23) u36 36) u87 87),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5452 u27 27),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3121 45),(R Z6920 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3205 u128 128),(R Z7002 u30 30),(R u65 Z30 65)⟩,⟨Z823,Z4243,Z823,Z823⟩,⟨Z1625,Z5008,Z1625,Z1625⟩,⟨(R u113 Z2506 113),Z5499,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z191,Z3460,(R Z7338 u16 16),Z191⟩,⟨(R u92 Z1033 92),Z4536,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1890,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1890,Z1890⟩,⟨Z2671,(R Z5656 u27 27),Z2671,Z2671⟩⟩,⟨⟨(R Z377 u16 16),Z3715,(R Z7656 u30 30),(R Z377 u16 16)⟩,⟨(R Z1226 u23 23),Z4781,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u102 Z2089 102),(R (R (R Z5223 u23 23) u27 27) u87 87),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2821,Z5770,Z2821,Z2821⟩⟩,⟨⟨Z559,Z3970,Z559,Z559⟩,⟨(R u92 Z1447 92),(R Z4904 u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2273 107),(R Z5357 u27 27),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2982 90),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3261 u128 128),(R Z7073 u30 30),(R u65 Z64 65)⟩,⟨(R Z904 u26 26),Z4326,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u92 Z1668 92),(R Z5027 u36 36),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2523 49),(R (R (R Z5530 u23 23) u27 27) u87 87),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3506,(R Z7390 u16 16),(R u65 Z239 65)⟩,⟨Z1098,(R Z4602 u36 36),Z1098,Z1098⟩,⟨(R u102 Z1985 102),(R Z5144 u78 78),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u49 Z2700 49),(R (R Z5675 u27 27) u36 36),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z394,Z3769,(R (R Z7687 u64 64) u128 128),Z394⟩,⟨(R Z1252 u87 87),Z4809,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2175,(R Z5255 u27 27),Z2175,Z2175⟩,⟨Z2852,(R Z5800 u36 36),Z2852,Z2852⟩⟩,⟨⟨(R u92 Z610 92),Z4054,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1491 u30 30),Z4926,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2315 109),Z5381,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R Z6765 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3357,(R (R Z7172 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R Z985 u87 87),(R (R Z4396 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1772,Z5054,Z1772,Z1772⟩,⟨(R u113 Z2556 113),(R (R Z5548 u23 23) u87 87),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3561,(R Z7454 u30 30),(R u102 Z286 102)⟩,⟨Z1129,Z4720,Z1129,Z1129⟩,⟨Z2020,(R (R Z5163 u36 36) u78 78),Z2020,Z2020⟩,⟨(R Z2755 u38 38),Z5710,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z459,Z3823,(R (R (R Z7793 u30 30) u64 64) u128 128),Z459⟩,⟨(R u92 (R u90 Z1334 90) 92),(R (R Z4840 u27 27) u36 36),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u43 Z2218 43),(R Z5278 u36 36),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2879,Z5872,Z2879,Z2879⟩⟩,⟨⟨(R Z665 u78 78),Z4112,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u90 Z1546 90),Z4955,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2335 45),(R (R Z5424 u23 23) u87 87),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6851 u30 30),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3403,(R (R Z7292 u64 64) u128 128),(R Z167 u36 36)⟩,⟨(R u92 Z1017 92),(R Z4472 u27 27),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1873,(R Z5086 u78 78),Z1873,Z1873⟩,⟨Z2626,(R (R Z5573 u23 23) u87 87),Z2626,Z2626⟩⟩,⟨⟨Z348,Z3637,(R (R Z7577 u64 64) u128 128),Z348⟩,⟨Z1147,(R Z4753 u78 78),Z1147,Z1147⟩,⟨Z2069,Z5197,Z2069,Z2069⟩,⟨Z2778,Z5746,Z2778,Z2778⟩⟩,⟨⟨(R Z507 u78 78),Z3868,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1358 90),Z4866,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2237 107),Z5312,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z758,(R Z4176 u78 78),Z758,Z758⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z4975 u23 23) u87 87),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5459,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3141 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40534 ok40534)
