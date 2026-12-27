import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s35147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727329169461) (lf 6567833605142233874452) (lf 57349)) (node (lf 12684894363) (lf 7379382255796850196496) (lf 8781505966376422457404) (lf 12684894363)) (node (lf 101717107957911) (lf 131949717749812) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750395921) (lf 6124949611188743929864) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 110511187370119) (lf 8389599329) (lf 855787294031331388) (lf 110511187370119)) (node (lf 127005875364007) (lf 711652308303462424) (lf 127005875364007) (lf 127005875364007)) (node (lf 138001260109995) (lf 131948912312384) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 6567833598545164107784) (lf 2023575) (lf 2023575))) (node (node (lf 113811198697607) (lf 3440943) (lf 936852087592583228) (lf 113811198697607)) (node (lf 130304007577765) (lf 819742001921966110) (lf 130304007577765) (lf 130304007577765)) (node (lf 1614019) (lf 950362884863918092) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1071944681640542220) (lf 1990885) (lf 1990885))) (node (node (lf 10182981059645083369476) (lf 3375457) (lf 846770195413827626) (lf 10182981059645083369476)) (node (lf 26941189365801) (lf 136347495694376) (lf 26941189365801) (lf 26941189365801)) (node (lf 42336231399437) (lf 130856850325614) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824868412175078228012) (lf 738671712278839310) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 1597579) (lf 16712130803) (lf 91270472269862) (lf 1597579)) (node (lf 990895282853200020) (lf 6420241635954756255760) (lf 936853183077679166) (lf 990895282853200020)) (node (lf 9076653868811560468630) (lf 9150539923744552026166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178546321) (lf 720657313366704136) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 10403029131) (lf 3547567) (lf 828753601907589158) (lf 10403029131)) (node (lf 57728185999369) (lf 1116976278525083672) (lf 57728185999369) (lf 57728185999369)) (node (lf 68723839311917) (lf 109959485063240) (lf 68723839311917) (lf 68723839311917)) (node (lf 761931) (lf 828737105206640648) (lf 761931) (lf 761931))) (node (node (lf 44531361882121) (lf 3506487) (lf 129753378816104) (lf 44531361882121)) (node (lf 34637904994347) (lf 9150539910550412492830) (lf 34637904994347) (lf 34637904994347)) (node (lf 117111747289221) (lf 122606285127700) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 6494001588452941152268) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268893319) (lf 3195245) (lf 6936804530807277813808) (lf 10268893319)) (node (lf 132503030849709) (lf 7822320301741961707564) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871693) (lf 116009886089258) (lf 130305886871693) (lf 130305886871693)) (node (lf 110621361578709332299202606) (lf 882795696448110606) (lf 110621361578709332299202606) (lf 110621361578709332299202606)))) (node (node (node (lf 11074183301) (lf 1121531563521802424) (lf 846768000148668454) (lf 11074183301)) (node (lf 105014031999119) (lf 918813493921579024) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524279119897) (lf 918836586887086138) (lf 66524279119897) (lf 66524279119897)) (node (lf 134704738771141) (lf 936836692550746120) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 112709673787531) (lf 3522833) (lf 93469495066666) (lf 112709673787531)) (node (lf 129205167055019) (lf 900803494800850968) (lf 129205167055019) (lf 129205167055019)) (node (lf 69823350956079) (lf 113258154393678) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826971) (lf 882780300735184904) (lf 1826971) (lf 1826971))) (node (node (lf 114910844559503) (lf 3293509) (lf 9002803832771928522790) (lf 114910844559503)) (node (lf 61027123585063) (lf 112155286732840) (lf 61027123585063) (lf 61027123585063)) (node (lf 8486430125394151096454) (lf 116009886548010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 6567833600744187363340) (lf 15503777959) (lf 15503777959))) (node (node (lf 101715094462613) (lf 3187075) (lf 9002866888664269963312) (lf 101715094462613)) (node (lf 92487031319406406267060242) (lf 7527172397661583638574) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535523106831) (lf 116010422960178) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194665) (lf 7674692289463813898254) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 13356032135) (lf 68727329366077) (lf 882802294725836848) (lf 13356032135)) (node (lf 1400995) (lf 927820694518611984) (lf 1400995) (lf 1400995)) (node (lf 94902964506261946789871642) (lf 927853678659469376) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 581655) (lf 6272640657369000624136) (lf 581655) (lf 581655))) (node (node (lf 43433863667727) (lf 3490079) (lf 855781796741627954) (lf 43433863667727)) (node (lf 59927477723149) (lf 86869740421150) (lf 59927477723149) (lf 59927477723149)) (node (lf 860289795624386718) (lf 122606553464840) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810637) (lf 6493920523659648335884) (lf 1810637) (lf 1810637))) (node (node (lf 1204243) (lf 3244369) (lf 6567833617236861780010) (lf 1204243)) (node (lf 96218744414351) (lf 136347495432232) (lf 96218744414351) (lf 96218744414351)) (node (lf 7969930299079227113608) (lf 122607493218354) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 8781478918390379118604) (lf 15906726059) (lf 15906726059))) (node (node (lf 7969822186296669536392) (lf 102265520652346) (lf 8707718984583891894322) (lf 7969822186296669536392)) (node (lf 64325255864341) (lf 112155286831156) (lf 64325255864341) (lf 64325255864341)) (node (lf 8781650092566125297862) (lf 1004410481794383934) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506990543024) (lf 747687708029403156) (lf 132506990543024) (lf 132506990543024))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905641320661) (lf 792714905257377812) (lf 77978150488493595035746308)) (node (lf 10805747853) (lf 684626316519211024) (lf 8707746011679214305340) (lf 10805747853)) (node (lf 135802505339063) (lf 837769594571014198) (lf 135802505339063) (lf 135802505339063)) (node (lf 62127843385361) (lf 6936606350433440595976) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 110511187435657) (lf 8389402689) (lf 1071960076145508412) (lf 110511187435657)) (node (lf 1035923583015338118) (lf 819738698689347608) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9224227824150619963546) (lf 1117024657037197376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385289) (lf 7231916385199915925512) (lf 5973385289) (lf 5973385289))) (node (node (lf 7600842263877932630150) (lf 3211569) (lf 1098981674178215996) (lf 7600842263877932630150)) (node (lf 103915460010125) (lf 837756400431480862) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734412161093) (lf 1098994316951322636) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 792723703766319116) (lf 1990887) (lf 1990887))) (node (node (lf 10268876933) (lf 3490145) (lf 9002866885365735079978) (lf 10268876933)) (node (lf 26941189333009) (lf 131949717749800) (lf 26941189333009) (lf 26941189333009)) (node (lf 59929625468997) (lf 1004399485067329574) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057823917) (lf 792721504877281294) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1409359877) (lf 16577781943) (lf 101166076919864) (lf 1409359877)) (node (lf 1302559) (lf 783705506442493968) (lf 9003074065242245660740) (lf 1302559)) (node (lf 31339772813337) (lf 1116992771468492854) (lf 31339772813337) (lf 31339772813337)) (node (lf 696403) (lf 6789068426640514777096) (lf 696403) (lf 696403))) (node (node (lf 11476787339) (lf 3326217) (lf 936839992964677670) (lf 11476787339)) (node (lf 58827831877675) (lf 7527091320773662916632) (lf 58827831877675) (lf 58827831877675)) (node (lf 11658900736126696718380) (lf 954875277631717452) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 679963) (lf 7231970428395444469768) (lf 679963) (lf 679963))) (node (node (lf 10035389073414974177288) (lf 3244349) (lf 1099008062457282668) (lf 10035389073414974177288)) (node (lf 26941189316623) (lf 1080950780309930014) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412670170696942895236) (lf 950352989795991572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 747674510937079820) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671546503) (lf 3162479) (lf 9002839867066505691184) (lf 10671546503)) (node (lf 131953275027628) (lf 94566456721452) (lf 131953275027628) (lf 131953275027628)) (node (lf 121510062301325) (lf 950360688256548912) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192058031) (lf 1098968478562287630) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1105927) (lf 8523849851) (lf 792727003643379754) (lf 1105927)) (node (lf 8191210140627843072142) (lf 1116971880478670864) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 66524279021593) (lf 954865384040333370) (lf 66524279021593) (lf 66524279021593)) (node (lf 9003002018649834406084) (lf 765702105733611528) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 95117487743109) (lf 3293461) (lf 801737501701455920) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 8855355973274968883224) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 69823216705591) (lf 116556689277012) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 8781587002582412951560) (lf 2056395) (lf 2056395))) (node (node (lf 97317584773261) (lf 3408201) (lf 8707691956389057855526) (lf 97317584773261)) (node (lf 91277957943850287122137102) (lf 8321925160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259970569) (lf 116011094507580) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 7674638245168773726220) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 88520954912905) (lf 3416479) (lf 8707800048277673082928) (lf 88520954912905)) (node (lf 1089973376620322978) (lf 927837189072076846) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100949364644900102929465358) (lf 1004406083345154104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 90170692108308) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 22541666230281) (lf 115457101795695841518534718) (lf 828760198708920370) (lf 22541666230281)) (node (lf 125355869642914) (lf 9150539902853831098384) (lf 125355869642914) (lf 125355869642914)) (node (lf 105016045559979) (lf 1117004865827602496) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827033) (lf 7674593206973476683784) (lf 1827033) (lf 1827033))) (node (node (lf 87420906365067) (lf 3227943) (lf 1062947379601047602) (lf 87420906365067)) (node (lf 97318390292645) (lf 6862972508620426952734) (lf 97318390292645) (lf 97318390292645)) (node (lf 105015575691422) (lf 950362884595482632) (lf 105015575691422) (lf 105015575691422)) (node (lf 778271) (lf 8707529812508821061644) (lf 778271) (lf 778271))) (node (node (lf 82814444134824463330082835) (lf 3473749) (lf 7231916403891613597738) (lf 82814444134824463330082835)) (node (lf 131403384971407) (lf 954873077803057192) (lf 131403384971407) (lf 131403384971407)) (node (lf 972891882211803272) (lf 122608164307004) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16846250155) (lf 7674692288364302270476) (lf 16846250155) (lf 16846250155))) (node (node (lf 3959676955) (lf 131954482479168) (lf 8707709980683172020280) (lf 3959676955)) (node (lf 93091568025198314593337364) (lf 136347495432244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092016033906830) (lf 950373883738456132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111830139851395719213236274) (lf 828752501322219540) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1335429) (lf 136355885498580) (lf 7231952420594004721684) (lf 1335429)) (node (lf 14832377997) (lf 711647912404434960) (lf 9002947960054632546364) (lf 14832377997)) (node (lf 135801968418983) (lf 100062001102902) (lf 135801968418983) (lf 135801968418983)) (node (lf 132505178595533) (lf 8707493781512778776584) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 900803497552822404) (lf 7584096321) (lf 1062957274937262148) (lf 900803497552822404)) (node (lf 26940786663433) (lf 83569326489624) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738222026805) (lf 136347898544192) (lf 35738222026805) (lf 35738222026805)) (node (lf 8120901705) (lf 8781442887394336833544) (lf 8120901705) (lf 8120901705))) (node (node (lf 1187857) (lf 3391797) (lf 1062953976670814270) (lf 1187857)) (node (lf 6936768500368374268044) (lf 1116979577060065310) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 97926681115941660810297348) (lf 1004396184921784334) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 855774098549620748) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 954846693886673028) (lf 3228003) (lf 9003074050948594499626) (lf 954846693886673028)) (node (lf 35737416605713) (lf 8456732712) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344237589254090412032012) (lf 950367284655325222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080994218401956012) (lf 1062937482520002574) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 4630683653) (lf 8121131065) (lf 114360216453200) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 918813493921480720) (lf 1071986461069115496) (lf 10551960982613777399822)) (node (lf 31339772715033) (lf 927843783054721082) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728707) (lf 90170692009992) (lf 1728707) (lf 1728707))) (node (node (lf 7453250302387237781643) (lf 3326221) (lf 1098969579550310438) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 900803493190172696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 35738356244535) (lf 112158508318796) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 8781496930589865377800) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 79724190736521) (lf 3440961) (lf 7010528451209908797478) (lf 79724190736521)) (node (lf 61026184060943) (lf 819750793317302312) (lf 61026184060943) (lf 61026184060943)) (node (lf 6912794631) (lf 950362885400789012) (lf 6912794631) (lf 6912794631)) (node (lf 7449944167) (lf 6789167508031340363788) (lf 7449944167) (lf 7449944167))) (node (node (lf 31337759285257) (lf 3342703) (lf 846773493948710960) (lf 31337759285257)) (node (lf 131953275011216) (lf 819750793988456494) (lf 131953275011216) (lf 131953275011216)) (node (lf 130305886822541) (lf 950363986791481392) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 6936741461720796839950) (lf 1974385) (lf 1974385)))) (node (node (node (lf 9597689991) (lf 16846315707) (lf 882798996190953514) (lf 9597689991)) (node (lf 88521357598865) (lf 7822320286348798918672) (lf 88521357598865) (lf 88521357598865)) (node (lf 136351858475160) (lf 1116994970625966138) (lf 136351858475160) (lf 136351858475160)) (node (lf 9003002017000365523092) (lf 846766899026427912) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 11610988677) (lf 3424537) (lf 882802294994272304) (lf 11610988677)) (node (lf 26941055131661) (lf 83571340214296) (lf 26941055131661) (lf 26941055131661)) (node (lf 34638307647519) (lf 136347764326496) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321749) (lf 738668413609689100) (lf 6510321749) (lf 6510321749))) (node (node (lf 114909770817673) (lf 3375437) (lf 7674692302657953431590) (lf 114909770817673)) (node (lf 131403519221931) (lf 102258876825640) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754527527676485861384) (lf 129756533358700) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205353373736) (lf 6789203536828359393292) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 119309428007061) (lf 3383707) (lf 1071953475720249392) (lf 119309428007061)) (node (lf 33538930286643) (lf 95665968349230) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405666967755) (lf 1098994319904112696) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107185) (lf 801728704534691860) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 79790579942186610048679940) (lf 8523849793) (lf 1062947379332612146) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 79173159485456) (lf 1368103) (lf 1368103)) (node (lf 103916399648923) (lf 113256140750912) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728711) (lf 6789167505832317108232) (lf 1728711) (lf 1728711))) (node (node (lf 96216999387271) (lf 3162411) (lf 882806693040783416) (lf 96216999387271)) (node (lf 103915460059301) (lf 783713205037154334) (lf 103915460059301) (lf 103915460059301)) (node (lf 4362592305) (lf 1098994316682887176) (lf 4362592305) (lf 4362592305)) (node (lf 843877) (lf 792721504743063564) (lf 843877) (lf 843877))) (node (node (lf 12013723795) (lf 3408215) (lf 8707664936990316838954) (lf 12013723795)) (node (lf 131404458745999) (lf 112156629106728) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772262603) (lf 122608701177924) (lf 15772262603) (lf 15772262603)) (node (lf 59930564993069) (lf 9002857861673805905932) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1532059) (lf 13087260736) (lf 1062950674377801784) (lf 1532059)) (node (lf 34638441930791) (lf 954873077803057204) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535523155985) (lf 1062965524495695952) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846348531) (lf 936838892379308052) (lf 16846348531) (lf 16846348531))))) (node (node (node (node (lf 1335431) (lf 8121147507) (lf 7231979442191768993812) (lf 1335431)) (node (lf 14832607381) (lf 954842291477217296) (lf 9003074060844199149628) (lf 14832607381)) (node (lf 9076653869361651925158) (lf 7527172402059630149686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178595473) (lf 6493893499862860808200) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 1006739467) (lf 3252619) (lf 1099008062188847212) (lf 1006739467)) (node (lf 57727112241161) (lf 83567179104280) (lf 57727112241161) (lf 57727112241161)) (node (lf 68723570860085) (lf 8855355999663247949896) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564368537) (lf 6936804508817045258248) (lf 14564368537) (lf 14564368537))) (node (node (lf 26939175854089) (lf 3359031) (lf 107763146227780) (lf 26939175854089)) (node (lf 8707709974640019669132) (lf 8855355976573503766558) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713432342661) (lf 950362884998135822) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1062939681409040396) (lf 7047258181) (lf 7047258181))) (node (node (lf 3691241495) (lf 3228009) (lf 7231925414389403238448) (lf 3691241495)) (node (lf 91882494649641645491191848) (lf 94564442964012) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 130306155323595) (lf 950362886877184042) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438094895) (lf 792723703900536846) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 13221568645) (lf 136905641107641) (lf 134151425753204) (lf 13221568645)) (node (lf 105014166282391) (lf 79173159125008) (lf 105014166282391) (lf 105014166282391)) (node (lf 35737953542169) (lf 102262903406650) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327135043605) (lf 828750301493657608) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 9887797105876965343236) (lf 3375377) (lf 846770199440359466) (lf 9887797105876965343236)) (node (lf 129204361732267) (lf 83571205734424) (lf 129204361732267) (lf 129204361732267)) (node (lf 35738356211759) (lf 954876379156611150) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056413) (lf 855758702970912776) (lf 2056413) (lf 2056413))) (node (node (lf 97316511015049) (lf 3547567) (lf 6936768496512700645414) (lf 97316511015049)) (node (lf 34637770743823) (lf 95665833492520) (lf 34637770743823) (lf 34637770743823)) (node (lf 13490512007) (lf 11007164499) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 7674611223571009454092) (lf 16577847527) (lf 16577847527))) (node (node (lf 84628054252196339615170568) (lf 3309941) (lf 7231979457584931782704) (lf 84628054252196339615170568)) (node (lf 63225610018867) (lf 927837185984954414) (lf 63225610018867) (lf 63225610018867)) (node (lf 8707800064226900869260) (lf 1071979318672736304) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211049) (lf 7674638246268285353998) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 10134610055) (lf 8389566573) (lf 801737501433020464) (lf 10134610055)) (node (lf 352291) (lf 900799098767605776) (lf 352291) (lf 352291)) (node (lf 34638710399019) (lf 109957605818432) (lf 34638710399019) (lf 34638710399019)) (node (lf 729111) (lf 90169081135112) (lf 729111) (lf 729111))) (node (node (lf 1171471) (lf 3359007) (lf 1071953479344177200) (lf 1171471)) (node (lf 59926403964941) (lf 837756396002148382) (lf 59926403964941) (lf 59926403964941)) (node (lf 105015911309487) (lf 131949852065904) (lf 105015911309487) (lf 105015911309487)) (node (lf 8389369941) (lf 7674485122781442850828) (lf 8389369941) (lf 8389369941))) (node (node (lf 7674638247921714299016) (lf 3408207) (lf 7231979452087373643814) (lf 7674638247921714299016)) (node (lf 105015240155279) (lf 112155286831144) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455598217) (lf 122606956347434) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 7010591487311040937996) (lf 7449960491) (lf 7449960491))) (node (node (lf 119309428007049) (lf 107212987432990) (lf 8707691962986127622194) (lf 119309428007049)) (node (lf 64325524299827) (lf 100062001020980) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405666967695) (lf 116011094048828) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507124990128) (lf 882793497827508244) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 79791760605869320014209030) (lf 8523751521) (lf 882806692772347960) (lf 79791760605869320014209030)) (node (lf 88859811084653856798556166) (lf 1080943083862753296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911276715) (lf 116554675683392) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023647) (lf 7674611221371986198536) (lf 2023647) (lf 2023647))) (node (node (lf 96217938911371) (lf 3326251) (lf 1071957877390688312) (lf 96217938911371)) (node (lf 130304812884139) (lf 86869874737182) (lf 130304812884139) (lf 130304812884139)) (node (lf 4362543153) (lf 950350790235832332) (lf 4362543153) (lf 4362543153)) (node (lf 942183) (lf 882793497290637324) (lf 942183) (lf 942183))) (node (node (lf 46730922074131) (lf 3391835) (lf 8707691958588081111082) (lf 46730922074131)) (node (lf 8781505959783715651726) (lf 116554675683368) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772246155) (lf 14966620264) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 8707800028486463782924) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12550627475) (lf 13087260768) (lf 7231979464182001549372) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 116556554731572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750395977) (lf 1099008065611399276) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 6494001592850987663380) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 155653) (lf 112434528969722038816768052) (lf 6936768486617095995412) (lf 155653)) (node (lf 10403094669) (lf 7822104113566684741648) (lf 9002866895261339729980) (lf 10403094669)) (node (lf 135802102669491) (lf 8456732724) (lf 135802102669491) (lf 135802102669491)) (node (lf 62127843418129) (lf 6272523563778688778248) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 84122371432581) (lf 8389599297) (lf 882808891795603516) (lf 84122371432581)) (node (lf 127005338427527) (lf 711652310450946072) (lf 127005338427527) (lf 127005338427527)) (node (lf 7010609527555859234970) (lf 136347495694400) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076798002143725928598) (lf 6789194527430081380360) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 113811198828687) (lf 3457327) (lf 103365099716668) (lf 113811198828687)) (node (lf 103915728511117) (lf 819742002056183838) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630403) (lf 950367282910494732) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1098966279404814348) (lf 1876163) (lf 1876163))) (node (node (lf 10182981059645284720644) (lf 3408225) (lf 8707709972986590625834) (lf 10182981059645284720644)) (node (lf 35737416622125) (lf 8322285608) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162629) (lf 134154579902580) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 7010429358823966933006) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 7158066364012550996100) (lf 16712130791) (lf 93469495525418) (lf 7158066364012550996100)) (node (lf 990895282853200012) (lf 7527046280379342618640) (lf 1098982770468519998) (lf 990895282853200012)) (node (lf 1515577) (lf 954863184882860086) (lf 1515577) (lf 1515577)) (node (lf 941365585509941392) (lf 738671711876186120) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 11476770955) (lf 3178761) (lf 846768000417103910) (lf 11476770955)) (node (lf 10920724719606218145800) (lf 83571205636120) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 68723570810925) (lf 109959619280968) (lf 68723570810925) (lf 68723570810925)) (node (lf 761883) (lf 8707691939896383438856) (lf 761883) (lf 761883))) (node (node (lf 44533509398541) (lf 3359035) (lf 130852890460264) (lf 44533509398541)) (node (lf 26941189349391) (lf 954849990743326750) (lf 26941189349391) (lf 26941189349391)) (node (lf 8412670172896167502018) (lf 116009483796500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 6789149493632830849036) (lf 15906676933) (lf 15906676933))) (node (node (lf 12282175639) (lf 3244397) (lf 7010591507102250238000) (lf 12282175639)) (node (lf 132503030849681) (lf 8855355984270085161004) (lf 132503030849681) (lf 132503030849681)) (node (lf 130306155323589) (lf 1062965521945559082) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090831) (lf 936838891976654862) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 13221666949) (lf 136905708208312) (lf 855775199403425830) (lf 13221666949)) (node (lf 8191075032088930599054) (lf 927820693310537744) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35737953443865) (lf 927843786141843514) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704738771093) (lf 1062937482117349384) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 11610988683) (lf 3358995) (lf 1062942981554536490) (lf 11610988683)) (node (lf 6862972516324592599178) (lf 900803496814116888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 69823350956063) (lf 116556554829908) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 8707745983091911983112) (lf 1728715) (lf 1728715))) (node (node (lf 88520417976457) (lf 3342661) (lf 7010564480006927826982) (lf 88520417976457)) (node (lf 61026049777679) (lf 116553870114856) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646665) (lf 122606956314666) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 6789194529629104635916) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 88520954929289) (lf 3219847) (lf 7674728336952530599984) (lf 88520954929289)) (node (lf 102816619585683) (lf 900815589428756526) (lf 102816619585683) (lf 102816619585683)) (node (lf 61028331806735) (lf 1062965522482430002) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722695761) (lf 846754802251038734) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 7305658333200028598407) (lf 114852565098911132447113276) (lf 96767761514544) (lf 7305658333200028598407)) (node (lf 1466531) (lf 927820696397660176) (lf 1466531) (lf 1466531)) (node (lf 94905178124558541550665770) (lf 954875276826345536) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 974871) (lf 6494001586253917896712) (lf 974871) (lf 974871))) (node (node (lf 81604190059559036492267526) (lf 3522847) (lf 882803394505900082) (lf 81604190059559036492267526)) (node (lf 11068316686594672508940) (lf 86869874638878) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 105015844192430) (lf 950352988990685192) (lf 105015844192430) (lf 105015844192430)) (node (lf 794719) (lf 6789068428839538032652) (lf 794719) (lf 794719))) (node (node (lf 1543675923) (lf 3375445) (lf 6789194546121779052586) (lf 1543675923)) (node (lf 131403384971431) (lf 8322023464) (lf 131403384971431) (lf 131403384971431)) (node (lf 936859236700815496) (lf 116010826104888) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16846282987) (lf 9002839847275296391180) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969822190145161576584) (lf 102265521143866) (lf 9003074055346641010738) (lf 7969822190145161576584)) (node (lf 64325524299797) (lf 113254932676660) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191291231262545068174) (lf 116011228266558) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 765702106538917908) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1106053) (lf 136905641205973) (lf 8707655917696434176020) (lf 1106053)) (node (lf 12684894357) (lf 684626316653428752) (lf 8781532987974186729532) (lf 12684894357)) (node (lf 101717107859607) (lf 837769594705231926) (lf 101717107859607) (lf 101717107859607)) (node (lf 62128917192721) (lf 7231754255613330292744) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 684626317392527492) (lf 8121098337) (lf 1098981673909780540) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 837753097467265048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9224218816401005428890) (lf 131949717749824) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385241) (lf 7674638242969750470664) (lf 5973385241) (lf 5973385241))) (node (node (lf 7600842271574581174410) (lf 3162419) (lf 882809991575666750) (lf 7600842271574581174410)) (node (lf 130304812884133) (lf 837756400565698590) (lf 130304812884133) (lf 130304812884133)) (node (lf 46734143692805) (lf 122606285078542) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892547) (lf 801730903021076492) (lf 1892547) (lf 1892547))) (node (node (lf 14295441557) (lf 3514795) (lf 8707746001783609655338) (lf 14295441557)) (node (lf 35737416622097) (lf 131949851967528) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132458639373) (lf 950360687585460262) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057627309) (lf 801728704132038670) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 4630585349) (lf 1117028513516142774) (lf 103365100175420) (lf 4630585349)) (node (lf 34636696838159) (lf 783705508321542160) (lf 1062963868517335120) (lf 34636696838159)) (node (lf 66524279136309) (lf 100064014860342) (lf 66524279136309) (lf 66524279136309)) (node (lf 942163) (lf 7010429355525432049672) (lf 942163) (lf 942163))) (node (node (lf 13624270987) (lf 3178765) (lf 91270471811110) (lf 13624270987)) (node (lf 90067113590792198824411146) (lf 819738701508034584) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12685107373) (lf 9150539935839179931724) (lf 12685107373) (lf 12685107373)) (node (lf 1007691) (lf 7674692286165279014920) (lf 1007691) (lf 1007691))) (node (node (lf 10035389090457605750796) (lf 3350935) (lf 6494019617145101828134) (lf 10035389090457605750796)) (node (lf 61026184060967) (lf 1116979577328959518) (lf 61026184060967) (lf 61026184060967)) (node (lf 8412670172895966150788) (lf 950356288330924052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 8707610877302113878028) (lf 15369543845) (lf 15369543845))) (node (node (lf 12282224791) (lf 3211631) (lf 7010609521500759752752) (lf 12282224791)) (node (lf 1080961229026328720) (lf 918829986595897390) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 130306155323533) (lf 1004403883784994864) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507191861423) (lf 6936723447322287325198) (lf 132507191861423) (lf 132507191861423)))) (node (node (node (lf 1006706695) (lf 8389615675) (lf 801734202898137130) (lf 1006706695)) (node (lf 8191210140077751713934) (lf 79173159223312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 136901614297241) (lf 102262903668794) (lf 136901614297241) (lf 136901614297241)) (node (lf 8117540287063797563540) (lf 792723703497883656) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 11611021453) (lf 3326229) (lf 828759099465728048) (lf 11611021453)) (node (lf 8633913991695749628042) (lf 954846690329395224) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 34638576082975) (lf 1117024657037197408) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663131) (lf 9002947931467330224136) (lf 1663131) (lf 1663131))) (node (node (lf 114909770817677) (lf 3424585) (lf 9002839861568947552294) (lf 114909770817677)) (node (lf 97318524510375) (lf 100059853537320) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874249) (lf 122608164274236) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 792710507210866700) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 101715631349909) (lf 3441021) (lf 8781587024572645507120) (lf 101715631349909)) (node (lf 1089971177395601554) (lf 927837189206294574) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100949364644900102929432590) (lf 950367285863284792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584161841) (lf 747685509006147604) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 40133852274697) (lf 8523849849) (lf 846774597218435122) (lf 40133852274697)) (node (lf 1026915284114751620) (lf 954842294161932304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 105016045559963) (lf 112158508154944) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777863) (lf 747672311913824264) (lf 1777863) (lf 1777863))) (node (node (lf 96216999387275) (lf 3309863) (lf 1098976176620077106) (lf 96216999387275)) (node (lf 103915728511147) (lf 783713200876404766) (lf 103915728511147) (lf 103915728511147)) (node (lf 35738356260913) (lf 1004406080123928584) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827023) (lf 90170692042764) (lf 1827023) (lf 1827023))) (node (node (lf 10134659219) (lf 3490133) (lf 792726999885283370) (lf 10134659219)) (node (lf 105015105872015) (lf 109957605818408) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663051) (lf 116011228758078) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 846753702739410956) (lf 15772246187) (lf 15772246187))) (node (node (lf 1302683) (lf 10939760704) (lf 8781496956978144444472) (lf 1302683)) (node (lf 11363716799950966136852) (lf 8322023476) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1712209) (lf 116011630919748) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 846766899831734292) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1597573) (lf 1117027414004498644) (lf 8707691946493453205524) (lf 1597573)) (node (lf 14832607393) (lf 711647914283483152) (lf 1062952873401057340) (lf 14832607393)) (node (lf 105015642742935) (lf 1116992771199598646) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912858316945) (lf 9002641686692668473352) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 900803498022609030) (lf 3162371) (lf 1098986071956291652) (lf 900803498022609030)) (node (lf 57727649128487) (lf 1116976278524985368) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738222026797) (lf 8456732736) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973286937) (lf 9002803816279254106120) (lf 5973286937) (lf 5973286937))) (node (node (lf 9346855575561) (lf 3473717) (lf 1071961175925571646) (lf 9346855575561)) (node (lf 8707709976289488486564) (lf 86869740617758) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 97926681115943859833552900) (lf 1004399483456716814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 882795696313892876) (lf 1876069) (lf 1876069))) (node (node (lf 1237015) (lf 3309923) (lf 9003083058147849257002) (lf 1237015)) (node (lf 62125695672337) (lf 7527055302971760164908) (lf 62125695672337) (lf 62125695672337)) (node (lf 100344827939109294114947084) (lf 950356289807319082) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 1071944681774759950) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 9463472261) (lf 66528306077753) (lf 11007164520) (lf 9463472261)) (node (lf 10551960982613777367054) (lf 79171280076816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524279136297) (lf 954865381221597242) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990867) (lf 765699906710355976) (lf 1990867) (lf 1990867))) (node (node (lf 1155085) (lf 3244303) (lf 792727003911815210) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 927825091357048856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 35738356244527) (lf 112158642536524) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827037) (lf 9002857859474782650376) (lf 1827037) (lf 1827037))) (node (node (lf 97316511015053) (lf 3473729) (lf 8707628905994274553894) (lf 97316511015053)) (node (lf 34637770743847) (lf 95661806960680) (lf 34637770743847) (lf 34637770743847)) (node (lf 98531217785703672605851654) (lf 950367283447365652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 6936741460621285212172) (lf 7986815079) (lf 7986815079))) (node (node (lf 10330428896601853558792) (lf 3482023) (lf 8707709976285125509168) (lf 10330428896601853558792)) (node (lf 1466419) (lf 837765192497971246) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 1004407182319927344) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946281) (lf 7674611224670521081870) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 10134560903) (lf 16846250171) (lf 93469226631210) (lf 10134560903)) (node (lf 10805780625) (lf 900799096754339856) (lf 10805780625) (lf 10805780625)) (node (lf 16644513944) (lf 102263038115898) (lf 16644513944) (lf 16644513944)) (node (lf 729171) (lf 855774098281185288) (lf 729171) (lf 729171))) (node (node (lf 13758472325) (lf 3473689) (lf 936845490522816560) (lf 13758472325)) (node (lf 59926672416811) (lf 83571340443672) (lf 59926672416811) (lf 59926672416811)) (node (lf 69823216672815) (lf 136347898544224) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 6493893502061884063756) (lf 6510321741) (lf 6510321741))) (node (node (lf 114910844690577) (lf 3391821) (lf 846767996390572070) (lf 114910844690577)) (node (lf 105015240155303) (lf 102262903357480) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455614661) (lf 129757338665068) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 7010564465713276665868) (lf 1925227) (lf 1925227))) (node (node (lf 101715631349897) (lf 3441023) (lf 8781713125362212110384) (lf 101715631349897)) (node (lf 31339638579221) (lf 100059853537332) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858300559) (lf 1004407183125233724) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191877809) (lf 828750302298963988) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 79791760533807327459983364) (lf 8523817073) (lf 1098976176351641650) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 79173293703184) (lf 30239724216359) (lf 30239724216359)) (node (lf 138001394393267) (lf 1117005965339246656) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023635) (lf 6936741458422261956616) (lf 2023635) (lf 2023635))) (node (node (lf 96217938927759) (lf 3195179) (lf 936849888569327672) (lf 96217938927759)) (node (lf 95119232770189) (lf 954849988058710046) (lf 95119232770189) (lf 95119232770189)) (node (lf 35738222010417) (lf 950340894631034892) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 828750301762093068) (lf 876645) (lf 876645))) (node (node (lf 12013756563) (lf 3424599) (lf 6936804527508742930474) (lf 12013756563)) (node (lf 7010555477762724118670) (lf 1117004865827602472) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 116012436717648) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 8707718963693170966540) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671579283) (lf 10939760736) (lf 1098979471933636664) (lf 10671579283)) (node (lf 34638307680295) (lf 954875276826345524) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750412361) (lf 129756532932712) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 90169886441492) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1597575) (lf 7986896951) (lf 855765300040679444) (lf 1597575)) (node (lf 14832607373) (lf 79171279978512) (lf 7674728344649111994430) (lf 14832607373)) (node (lf 9076653869361651925142) (lf 900819989354315830) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178579145) (lf 6936615357632695353352) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 2885787659) (lf 3293443) (lf 765703207124287526) (lf 2885787659)) (node (lf 31339370061833) (lf 900803493190074392) (lf 31339370061833) (lf 31339370061833)) (node (lf 68723570860077) (lf 918844283602698312) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885001) (lf 7010591485112017682440) (lf 16711885001) (lf 16711885001))) (node (node (lf 44531361898505) (lf 3408183) (lf 1062957275205697604) (lf 44531361898505)) (node (lf 8707709976289488437388) (lf 918821193724297246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 125908377215173) (lf 1004406080526581774) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 1071946880663797772) (lf 7852630117) (lf 7852630117))) (node (node (lf 3691175943) (lf 3309929) (lf 801737497674924080) (lf 3691175943)) (node (lf 91882494582086001678942224) (lf 94566322012204) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912724082829) (lf 1004407181917274154) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332567834670) (lf 801730903155294222) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 10000375941) (lf 136905708437720) (lf 765703206855852070) (lf 10000375941)) (node (lf 105014166282383) (lf 79173293342736) (lf 105014166282383) (lf 105014166282383)) (node (lf 66524816023605) (lf 102263037624378) (lf 66524816023605) (lf 66524816023605)) (node (lf 102762974726248130400632900) (lf 846764700003172360) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 9887797121270128132100) (lf 3408145) (lf 855777398695116842) (lf 9887797121270128132100)) (node (lf 102815948431499) (lf 83571339952152) (lf 102815948431499) (lf 102815948431499)) (node (lf 35738356211743) (lf 113258019946574) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 8781505937789120135176) (lf 1810587) (lf 1810587))) (node (node (lf 114908697059465) (lf 3178821) (lf 7010555472807673069606) (lf 114908697059465)) (node (lf 61027123585067) (lf 95665967710248) (lf 61027123585067) (lf 61027123585067)) (node (lf 15503843527) (lf 14161313952) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 765688909446594572) (lf 16040911047) (lf 16040911047))) (node (node (lf 10330573028832560988168) (lf 3342709) (lf 7674701315354766327856) (lf 10330573028832560988168)) (node (lf 63225610002451) (lf 95663954591790) (lf 63225610002451) (lf 63225610002451)) (node (lf 8707854109071898132620) (lf 1098994319367241776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 8707691943194918322190) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11208351879) (lf 8389566525) (lf 828759099197292592) (lf 11208351879)) (node (lf 417827) (lf 918813495263854608) (lf 417827) (lf 417827)) (node (lf 33539064487979) (lf 1117002666804314176) (lf 33539064487979) (lf 33539064487979)) (node (lf 680007) (lf 1062939681140604936) (lf 680007) (lf 680007))) (node (node (lf 25840603766799) (lf 3408159) (lf 1098975077108449328) (lf 25840603766799)) (node (lf 33538393350157) (lf 86865713889310) (lf 33538393350157) (lf 33538393350157)) (node (lf 105015911309471) (lf 136347898577016) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369933) (lf 720657313635139596) (lf 8389369933) (lf 8389369933))) (node (node (lf 7674638256168252850316) (lf 3440975) (lf 8707718977986822127654) (lf 7674638256168252850316)) (node (lf 131404458762415) (lf 113254932676648) (lf 131404458762415) (lf 131404458762415)) (node (lf 119310502109321) (lf 116010289233968) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 7231952416195958210572) (lf 16040960235) (lf 16040960235))) (node (node (lf 6789122479188201341064) (lf 13087014952) (lf 7231979458684443410482) (lf 6789122479188201341064)) (node (lf 64324987412501) (lf 1116992771199516724) (lf 64324987412501) (lf 64324987412501)) (node (lf 113813078204559) (lf 1062965523153518652) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085498367919390896) (lf 87970863185940) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 79791760605869320014209028) (lf 8523751489) (lf 101165808025656) (lf 79791760605869320014209028)) (node (lf 88859811120682653817520134) (lf 1116971880747565072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911211163) (lf 1117009263874179136) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826967) (lf 8707628889501600137224) (lf 1826967) (lf 1826967))) (node (node (lf 113810124955787) (lf 3391789) (lf 1098979475154960440) (lf 113810124955787)) (node (lf 130303739125901) (lf 6863008537417445982238) (lf 130303739125901) (lf 130303739125901)) (node (lf 11806208975238779568176) (lf 950352989259120652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 936836692819181580) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46732801155093) (lf 3440987) (lf 7010609518202224869418) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 1117009263874179112) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8634004080183119200394) (lf 129756533391468) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630988) (lf 1062926485121990668) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12550627467) (lf 10939777148) (lf 7674701321951836094524) (lf 12550627467)) (node (lf 93696104730989123407757334) (lf 136347495694388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843418185) (lf 5239505895649074839560) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727597867093) (lf 6494019607249497178132) (lf 68727597867093) (lf 68727597867093)))))) (node (node (node (node (node (lf 90119) (lf 112434676543674628493180980) (lf 7010555462912068419604) (lf 90119)) (node (lf 12684845205) (lf 684626314640162832) (lf 7674728343549600366652) (lf 12684845205)) (node (lf 105015777091751) (lf 837769590544482358) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192777) (lf 6493884492663606050824) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 110510650499205) (lf 8389533793) (lf 103364831281212) (lf 110510650499205)) (node (lf 819750800901554310) (lf 711652312329994264) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9224227824150620029098) (lf 8322285632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777753) (lf 6936768480020026228744) (lf 1777753) (lf 1777753))) (node (node (lf 6420178585566483398790) (lf 3522863) (lf 1062952877159186492) (lf 6420178585566483398790)) (node (lf 130304812916909) (lf 837756396404949022) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663171) (lf 950373879980359692) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 747687707492532236) (lf 1876131) (lf 1876131))) (node (node (lf 10268876947) (lf 3440993) (lf 8781496949281563050026) (lf 10268876947)) (node (lf 26941189365777) (lf 8456503336) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388872717) (lf 134155385208948) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 90170692059150) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1089541) (lf 16712130743) (lf 96768030408752) (lf 1089541)) (node (lf 990895282450497676) (lf 774698309201002512) (lf 9003074061943710777406) (lf 990895282450497676)) (node (lf 35737953558581) (lf 100063880413238) (lf 35737953558581) (lf 35737953558581)) (node (lf 1080978823360118928) (lf 6272559592575707807752) (lf 1080978823360118928) (lf 1080978823360118928))) (node (node (lf 13624254603) (lf 3227913) (lf 855775199671861286) (lf 13624254603)) (node (lf 1400875) (lf 819738699360550936) (lf 1400875) (lf 1400875)) (node (lf 11658630518499585720364) (lf 1117002667207360584) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 778267) (lf 9002839845076273135624) (lf 778267) (lf 778267))) (node (node (lf 44533509398537) (lf 3391803) (lf 134151425392744) (lf 44533509398537)) (node (lf 61026184060971) (lf 86869740879902) (lf 61026184060971) (lf 61026184060971)) (node (lf 7822338331541218279556) (lf 122606553563156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 6936723446222775697420) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671546515) (lf 3309933) (lf 828759095439196208) (lf 10671546515)) (node (lf 132503030833297) (lf 94566322274348) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912724033677) (lf 1071979318270083114) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090799) (lf 1062939681543258126) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 13221798021) (lf 136905573990584) (lf 1062940782262845478) (lf 13221798021)) (node (lf 8191210140627843104918) (lf 954842291477413904) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524816023593) (lf 927843786276061242) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510330671253) (lf 1098966279136378888) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 13758472331) (lf 3178773) (lf 1071950180809293866) (lf 13758472331)) (node (lf 8633913991695816810658) (lf 7822338305145354944536) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 34638576148527) (lf 116556689047636) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056403) (lf 936823496263729160) (lf 2056403) (lf 2056403))) (node (node (lf 97316510998665) (lf 3293511) (lf 7010591501604692099110) (lf 97316510998665)) (node (lf 61027123585039) (lf 131948911951912) (lf 61027123585039) (lf 61027123585039)) (node (lf 57729796874309) (lf 116010826072120) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 6936768482219049484300) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 101715631349911) (lf 3375485) (lf 8707746005082144538672) (lf 101715631349911)) (node (lf 133603213631667) (lf 918829989951537198) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929465414) (lf 1098994319501459506) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695729) (lf 8781496933888400261134) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1122313) (lf 8523735103) (lf 1062946279820984368) (lf 1122313)) (node (lf 125905692565637) (lf 927820696531877904) (lf 125905692565637) (lf 125905692565637)) (node (lf 94905178124558541550665754) (lf 112156629106752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038938879508502) (lf 6789149491433807593480) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 81605370723237347941498886) (lf 3162407) (lf 936846590034444338) (lf 81605370723237347941498886)) (node (lf 11068532865974057410602) (lf 783713200071098398) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 105015844192414) (lf 950357387037261832) (lf 105015844192414) (lf 105015844192414)) (node (lf 778319) (lf 6936642381429482881036) (lf 778319) (lf 778319))) (node (node (lf 1812111379) (lf 3391829) (lf 6936768498711723900970) (lf 1812111379)) (node (lf 105015105904783) (lf 8456241192) (lf 105015105904783) (lf 105015105904783)) (node (lf 972888033719779464) (lf 122607895871544) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 7010609501709550452748) (lf 16040943819) (lf 16040943819))) (node (node (lf 7969822190145161560200) (lf 10939531328) (lf 7010609525898806263864) (lf 7969822190145161560200)) (node (lf 11363464596172608782356) (lf 116553870213172) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8781650092566125297806) (lf 122608298033214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255348851) (lf 792723704303190036) (lf 8255348851) (lf 8255348851))))) (node (node (node (node (lf 1138821) (lf 1117027414004498644) (lf 9002803822876323872788) (lf 1138821)) (node (lf 14832378005) (lf 711647908646338576) (lf 936852083566051388) (lf 14832378005)) (node (lf 135802102669479) (lf 918834384642506806) (lf 135802102669479) (lf 135802102669479)) (node (lf 101553901283135817486237712) (lf 7674476113383164837896) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 7379382255801213173892) (lf 8121098305) (lf 882809991307231294) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 83567179005976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9224227823600260169882) (lf 131949851967552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288969) (lf 792708308187611144) (lf 6510288969) (lf 6510288969))) (node (node (lf 7600842271574581174406) (lf 3227955) (lf 936853187104211006) (lf 7600842271574581174406)) (node (lf 130303739076749) (lf 927828389891932190) (lf 130303739076749) (lf 130303739076749)) (node (lf 55531042086981) (lf 122606553513998) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 828752500785348620) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235077) (lf 3539297) (lf 8707800044979138199594) (lf 117108257235077)) (node (lf 35737416605737) (lf 136347764326440) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928551661581) (lf 950362886608748582) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152652) (lf 846764700405825550) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 1409392645) (lf 2039929) (lf 104464611803198) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 783705508455759888) (lf 1071971067906293840) (lf 10551960965571011592206)) (node (lf 35737953558553) (lf 900822184887844922) (lf 35737953558553) (lf 35737953558553)) (node (lf 679955) (lf 7231790284410349322248) (lf 679955) (lf 679955))) (node (node (lf 11476885643) (lf 3244301) (lf 1062940782531280934) (lf 11476885643)) (node (lf 90068884532267570048622626) (lf 9150404799263056248856) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12685099180) (lf 954875279510765644) (lf 12685099180) (lf 12685099180)) (node (lf 614427) (lf 846751503716155400) (lf 614427) (lf 614427))) (node (node (lf 10035389090457605750792) (lf 3375425) (lf 6789167522324991524902) (lf 10035389090457605750792)) (node (lf 34637904994319) (lf 86869875327006) (lf 34637904994319) (lf 34637904994319)) (node (lf 1630279) (lf 1004399483859370004) (lf 1630279) (lf 1630279)) (node (lf 1099008066820014244) (lf 6494019602851450667020) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 12282159239) (lf 3244399) (lf 7231970450385677025328) (lf 12282159239)) (node (lf 1080961229026328720) (lf 95665967759406) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 130306960629957) (lf 950362887279837232) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407143362735) (lf 747675610448707598) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 2617319431) (lf 8523833459) (lf 828755800662409258) (lf 2617319431)) (node (lf 10805829785) (lf 79173293441040) (lf 10805829785) (lf 10805829785)) (node (lf 12416630936) (lf 102263037886522) (lf 12416630936) (lf 12416630936)) (node (lf 9003002018649834406036) (lf 801730902752641032) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 13758505101) (lf 3375385) (lf 846773497975242800) (lf 13758505101)) (node (lf 1417261) (lf 9150539907251877609496) (lf 1417261) (lf 1417261)) (node (lf 69823216705583) (lf 131949717749856) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056347) (lf 9003074032256896827400) (lf 2056347) (lf 2056347))) (node (node (lf 114910844559501) (lf 3457353) (lf 7010609516003201613862) (lf 114910844559501)) (node (lf 105015240155307) (lf 1116992771199516712) (lf 105015240155307) (lf 105015240155307)) (node (lf 99135164195684672269221896) (lf 116011228725310) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751456828358694338600) (lf 8707655913298387664908) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 101715094446217) (lf 3539325) (lf 9002947953457562779696) (lf 101715094446217)) (node (lf 1089973376418857106) (lf 95665833902126) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 100949364644899552838074382) (lf 116010825613368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 765699907515662356) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 40134926016521) (lf 8523849841) (lf 855781796473192498) (lf 40134926016521)) (node (lf 125355399856260) (lf 1080943082923098128) (lf 125355399856260) (lf 125355399856260)) (node (lf 138001528627387) (lf 112158642372672) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023641) (lf 6494019600652427411464) (lf 2023641) (lf 2023641))) (node (node (lf 113809185431691) (lf 3326247) (lf 846777896021753912) (lf 113809185431691)) (node (lf 97318390292621) (lf 783713203023888414) (lf 97318390292621) (lf 97318390292621)) (node (lf 4362592317) (lf 936823494854443016) (lf 4362592317) (lf 4362592317)) (node (lf 1826975) (lf 747685508469276684) (lf 1826975) (lf 1826975))) (node (node (lf 10403094675) (lf 3539285) (lf 8707655929791062081578) (lf 10403094675)) (node (lf 131404458746023) (lf 109959619084328) (lf 131404458746023) (lf 131404458746023)) (node (lf 5302231115) (lf 122608298524734) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 8707709956493916209164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269907) (lf 13087244352) (lf 9002866893062316474424) (lf 1269907)) (node (lf 1499191) (lf 8456241204) (lf 1499191) (lf 1499191)) (node (lf 44535523156041) (lf 1062965523690389572) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846332147) (lf 855774099086491668) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1138823) (lf 134706416615636) (lf 7010609506107596963860) (lf 1138823)) (node (lf 12684796045) (lf 711647914417700880) (lf 1071960072790016060) (lf 12684796045)) (node (lf 135802505322663) (lf 100063880151094) (lf 135802505322663) (lf 135802505322663)) (node (lf 132505178595529) (lf 720654014831771656) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 900803498022609028) (lf 3187075) (lf 129753110380648) (lf 900803498022609028)) (node (lf 31338833174537) (lf 83571205537816) (lf 31338833174537) (lf 31338833174537)) (node (lf 68723839311931) (lf 7822338331533634011208) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368585) (lf 7010564463514253410312) (lf 14564368585) (lf 14564368585))) (node (node (lf 26939175854093) (lf 3506485) (lf 1098982773689843774) (lf 26939175854093)) (node (lf 8707655931444491223180) (lf 86869874835486) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117111747322053) (lf 950360685974847502) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 936838891842437132) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080579607) (lf 3178857) (lf 6936777509209513541680) (lf 2080579607)) (node (lf 35737416572945) (lf 783720901618548780) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827939109294114897932) (lf 950357389318963242) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994217999302828) (lf 747687707626749966) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 10000343173) (lf 8121032761) (lf 129753379242092) (lf 10000343173)) (node (lf 88521357615247) (lf 1080943082922737680) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524279136281) (lf 102261024358458) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728659) (lf 792721504474628104) (lf 1728659) (lf 1728659))) (node (node (lf 42334217707533) (lf 3293455) (lf 801734203166572586) (lf 42334217707533)) (node (lf 102816082665643) (lf 83569326686232) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356244511) (lf 112158642765900) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 7231979435594699227144) (lf 1810643) (lf 1810643))) (node (node (lf 114908697059469) (lf 3506497) (lf 6567833615037838524454) (lf 114908697059469)) (node (lf 25841409253391) (lf 918829986595848232) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893181639) (lf 116008409694228) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 7010528436916257636364) (lf 7047274535) (lf 7047274535))) (node (node (lf 10330573011789929414664) (lf 3424627) (lf 8781496952580097933360) (lf 10330573011789929414664)) (node (lf 32439284441139) (lf 837765196524503086) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898132676) (lf 950367285326413872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946257) (lf 6789194530728616263694) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 11208302727) (lf 138004951548090) (lf 1062942981286101034) (lf 11208302727)) (node (lf 88521290481808) (lf 8855337954478412857360) (lf 88521290481808) (lf 88521290481808)) (node (lf 1531963) (lf 918844280247222336) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 882795696045457416) (lf 729159) (lf 729159))) (node (node (lf 13758734477) (lf 3490073) (lf 96768029950000) (lf 13758734477)) (node (lf 33538124898317) (lf 783713199668396062) (lf 33538124898317) (lf 33538124898317)) (node (lf 69823216672799) (lf 8456732768) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389402717) (lf 6789041407241773760524) (lf 8389402717) (lf 8389402717))) (node (node (lf 6493974569610265067656) (lf 3457357) (lf 8707709970787567370278) (lf 6493974569610265067656)) (node (lf 97318524477583) (lf 102263037575208) (lf 97318524477583) (lf 97318524477583)) (node (lf 110514274869385) (lf 122606687911974) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 8707664920497642422284) (lf 7449976939) (lf 7449976939))) (node (node (lf 119307817394313) (lf 3473791) (lf 9003074054247129382960) (lf 119307817394313)) (node (lf 64325255864371) (lf 918834384642424884) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405666967751) (lf 950367286131720252) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057660081) (lf 846764700808478740) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 79791760605864921497911300) (lf 8523817057) (lf 846777895753318456) (lf 79791760605864921497911300)) (node (lf 56628540137479) (lf 9150666003643397701648) (lf 56628540137479) (lf 56628540137479)) (node (lf 103916399583387) (lf 113258019799104) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728663) (lf 7010528434717234380808) (lf 1728663) (lf 1728663))) (node (node (lf 113810124972175) (lf 3244331) (lf 101166076461112) (lf 113810124972175)) (node (lf 130303739125925) (lf 1116979577059967006) (lf 130303739125925) (lf 130303739125925)) (node (lf 4362575929) (lf 116009483730956) (lf 4362575929) (lf 4362575929)) (node (lf 827427) (lf 846764700271607820) (lf 827427) (lf 827427))) (node (node (lf 7748434236364146507923) (lf 3473751) (lf 7231952432688632627242) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 113256140750888) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772278987) (lf 122609506484304) (lf 15772278987) (lf 15772278987)) (node (lf 62129722466349) (lf 9002866868873060663308) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671579275) (lf 13087244384) (lf 8781713129760258621496) (lf 10671579275)) (node (lf 93694038668630720082395158) (lf 112158508154932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 44535523123217) (lf 129757338239080) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315699) (lf 1062939681945911316) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1204363) (lf 8523800631) (lf 8707718968091217477652) (lf 1204363)) (node (lf 846764701211852940) (lf 79173159026704) (lf 882809987549134910) (lf 846764701211852940)) (node (lf 9076626847213796245654) (lf 918834387863830582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 114912724066449) (lf 7674485120582419595272) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 2885804043) (lf 3318163) (lf 792724804888559654) (lf 2885804043)) (node (lf 57728186064937) (lf 918817891967991832) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738221977645) (lf 927851482857455688) (lf 35738221977645) (lf 35738221977645)) (node (lf 14564270233) (lf 7231952413996934955016) (lf 14564270233) (lf 14564270233))) (node (node (lf 44533509398543) (lf 3424567) (lf 114360215994448) (lf 44533509398543)) (node (lf 1433647) (lf 927828391100006430) (lf 1433647) (lf 1433647)) (node (lf 117111478853765) (lf 1004407180038225934) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1098968478428069900) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268893331) (lf 3342697) (lf 8707664940288851722288) (lf 10268893331)) (node (lf 91882494649641645491159056) (lf 94566456229932) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 130305886871749) (lf 950367284923760682) (lf 130305886871749) (lf 130305886871749)) (node (lf 110620845065368920025317422) (lf 828752500919566350) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 11074117765) (lf 136905708437688) (lf 792724804620124198) (lf 11074117765)) (node (lf 87421577519247) (lf 837748703850086416) (lf 87421577519247) (lf 87421577519247)) (node (lf 31339638497305) (lf 900822188377571386) (lf 31339638497305) (lf 31339638497305)) (node (lf 102762089264516544363790356) (lf 855771899257929736) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 9731940491) (lf 3440913) (lf 882798996459388970) (lf 9731940491)) (node (lf 129205167038635) (lf 7527172385566955733016) (lf 129205167038635) (lf 129205167038635)) (node (lf 69823350956087) (lf 113258154164302) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 9002866866674037407752) (lf 1827019) (lf 1827019))) (node (node (lf 97317584773263) (lf 3195205) (lf 792724800862027814) (lf 97317584773263)) (node (lf 61026049810447) (lf 4295393320) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893165191) (lf 11007164511) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 8707628891700623392780) (lf 16040911015) (lf 16040911015))) (node (node (lf 10330573028832560971784) (lf 3252619) (lf 855780693203468336) (lf 10330573028832560971784)) (node (lf 92487031301390908245950482) (lf 95665833639982) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854107422429315212) (lf 950362887414054962) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913457) (lf 7010609502809062080526) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13355835527) (lf 8389500989) (lf 846773497706807344) (lf 13355835527)) (node (lf 1351843) (lf 8855355968876922372112) (lf 1351843) (lf 1351843)) (node (lf 34638576115755) (lf 109959484866624) (lf 34638576115755) (lf 34638576115755)) (node (lf 679959) (lf 1071946880395362312) (lf 679959) (lf 679959))) (node (node (lf 43432789811215) (lf 3440927) (lf 828760198977355826) (lf 43432789811215)) (node (lf 59927477755949) (lf 927828389891735582) (lf 59927477755949) (lf 59927477755949)) (node (lf 105015911243935) (lf 950340894362599432) (lf 105015911243935) (lf 105015911243935)) (node (lf 14832804045) (lf 738671712144621580) (lf 14832804045) (lf 14832804045))) (node (node (lf 7674638256168252850312) (lf 3457359) (lf 9002866883166711824422) (lf 7674638256168252850312)) (node (lf 131403519221903) (lf 116553870213160) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311039013001) (lf 122607359000624) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846266603) (lf 828739304229896204) (lf 16846266603) (lf 16846266603))) (node (node (lf 7969714099905612644488) (lf 918828887084204067) (lf 7674701316454277955634) (lf 7969714099905612644488)) (node (lf 33538930286613) (lf 100063880069172) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405532717199) (lf 1098994320172548156) (lf 131405532717199) (lf 131405532717199)) (node (lf 1085498367919390896) (lf 1062937482922655764) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 84122371432583) (lf 8523620417) (lf 1062950677867495480) (lf 84122371432583)) (node (lf 88859811120685952352403462) (lf 1116971880881782800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 138001528610987) (lf 116556554731584) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 8781415865796572561416) (lf 2023623) (lf 2023623))) (node (node (lf 96217938911367) (lf 3457325) (lf 855787294299766844) (lf 96217938911367)) (node (lf 103915728511141) (lf 819741997895434270) (lf 103915728511141) (lf 103915728511141)) (node (lf 565315) (lf 950357387305697292) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 87970326315020) (lf 1892581) (lf 1892581))) (node (node (lf 46732801122309) (lf 3539291) (lf 7231970447087142141994) (lf 46732801122309)) (node (lf 8781505959233624260750) (lf 116556554731560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 129757338697836) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630956) (lf 9003074034455920082956) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10805797013) (lf 13087260796) (lf 855787290273235004) (lf 10805797013)) (node (lf 105015777091763) (lf 8322285620) (lf 105015777091763) (lf 105015777091763)) (node (lf 44535388905489) (lf 720652915320127496) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727597867061) (lf 6789167512429386874900) (lf 68727597867061) (lf 68727597867061)))))) (node (node (node (node (node (lf 548883) (lf 112434676557187076642734132) (lf 7231916391796985692180) (lf 548883)) (node (lf 12684845197) (lf 8855121781696298680336) (lf 882808888037507132) (lf 12684845197)) (node (lf 105015777091735) (lf 837769592691966006) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750363153) (lf 6789032397843495747592) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 110511187370117) (lf 8389533761) (lf 1062952876890751036) (lf 110511187370117)) (node (lf 1035927981531652258) (lf 83566373699608) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9224227824150620029082) (lf 8456503360) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288981) (lf 7010555456314998652936) (lf 6510288981) (lf 6510288981))) (node (node (lf 7600770206283894702214) (lf 3178801) (lf 1071960076413943868) (lf 7600770206283894702214)) (node (lf 130304007577741) (lf 837756398552432670) (lf 130304007577741) (lf 130304007577741)) (node (lf 1613893) (lf 1062965519932293132) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 765702106002046988) (lf 1925351) (lf 1925351))) (node (node (lf 14295408787) (lf 3473761) (lf 8707718980185845383210) (lf 14295408787)) (node (lf 35737416622121) (lf 1117024657037197352) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162573) (lf 950352991003951142) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 747685508603494414) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 872488965) (lf 16577880247) (lf 97867542036530) (lf 872488965)) (node (lf 990895282853150860) (lf 783705504295010320) (lf 9003083069142965534782) (lf 990895282853150860)) (node (lf 31339772813353) (lf 100064014630966) (lf 31339772813353) (lf 31339772813353)) (node (lf 1080978823225868432) (lf 6493920521460625080328) (lf 1080978823225868432) (lf 1080978823225868432))) (node (node (lf 10403045515) (lf 3293449) (lf 882796797436133414) (lf 10403045515)) (node (lf 25841543503883) (lf 7379517368183718068248) (lf 25841543503883) (lf 25841543503883)) (node (lf 11658900734477227950124) (lf 109959619510344) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 680011) (lf 7010609499510527197192) (lf 680011) (lf 680011))) (node (node (lf 10035244958226898321416) (lf 3178813) (lf 1071986464693010540) (lf 10035244958226898321416)) (node (lf 34637904994343) (lf 86869875097630) (lf 34637904994343) (lf 34637904994343)) (node (lf 8412634141899923931268) (lf 950350790772703252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 7010510422517748121612) (lf 16443547845) (lf 16443547845))) (node (node (lf 12282159251) (lf 3342701) (lf 8707691961886615994416) (lf 12282159251)) (node (lf 97318457409680) (lf 94566456492076) (lf 97318457409680) (lf 97318457409680)) (node (lf 130306960662733) (lf 1098994318964588586) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507192058063) (lf 1071946880798015502) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 7231862348606289805445) (lf 2056315) (lf 1098969579281874982) (lf 7231862348606289805445)) (node (lf 8191210140627843104910) (lf 79171280175120) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 66524816023577) (lf 954865383906115642) (lf 66524816023577) (lf 66524816023577)) (node (lf 134704470204565) (lf 747687707224096776) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 9731940485) (lf 3227925) (lf 1098971778573565994) (lf 9731940485)) (node (lf 8633859947400709554314) (lf 918817893310365720) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 34638576148511) (lf 1117009264277127252) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 8707800026287440527368) (lf 1728667) (lf 1728667))) (node (node (lf 114908697043081) (lf 3375433) (lf 828753597881057318) (lf 114908697043081)) (node (lf 91276186993368266130636814) (lf 136347495333928) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535120437257) (lf 122607895838776) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 7231916387398939181068) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 101715094462601) (lf 3391869) (lf 936845486496284720) (lf 101715094462601)) (node (lf 837769598262853778) (lf 927837187193028654) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100948774286038799349235726) (lf 950362887816708152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194609) (lf 8707800029585975410702) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 40133315338247) (lf 69826975227967) (lf 1098975076840013872) (lf 40133315338247)) (node (lf 94569074278532) (lf 954842292282884112) (lf 94569074278532) (lf 94569074278532)) (node (lf 105016045559987) (lf 1080976068271767616) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777875) (lf 6936723444023752441864) (lf 1777875) (lf 1777875))) (node (node (lf 81605370723245044590043146) (lf 3211559) (lf 97867541577778) (lf 81605370723245044590043146)) (node (lf 11068532865974057410572) (lf 6715398556030482104350) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 105015844126878) (lf 950360685572194312) (lf 105015844126878) (lf 105015844126878)) (node (lf 1040479) (lf 7010429357724455305228) (lf 1040479) (lf 1040479))) (node (node (lf 3422724115) (lf 3424597) (lf 7010555475006696325162) (lf 3422724115)) (node (lf 131404458746027) (lf 918844280247222312) (lf 131404458746027) (lf 131404458746027)) (node (lf 972891882211819656) (lf 116011094540348) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040943787) (lf 7231970430594467725324) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269787) (lf 13087014976) (lf 846777891995222072) (lf 1269787)) (node (lf 11363716799950966136882) (lf 6442975284) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8781650092566125265038) (lf 1071979319612260414) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 801730903557947412) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1204357) (lf 136355885498596) (lf 8707664924895688933396) (lf 1204357)) (node (lf 12684894349) (lf 711647910256951312) (lf 8707800054874742849596) (lf 12684894349)) (node (lf 105015642841255) (lf 927841584031465526) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912858317001) (lf 630578721601978376) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 900799099506311300) (lf 8120967233) (lf 107762877792324) (lf 900799099506311300)) (node (lf 31339370061863) (lf 954846689523728408) (lf 31339370061863) (lf 31339370061863)) (node (lf 1548349) (lf 136347764326464) (lf 1548349) (lf 1548349)) (node (lf 6510288921) (lf 8707655911099364409352) (lf 6510288921) (lf 6510288921))) (node (node (lf 7600842271574514024582) (lf 3375413) (lf 104464611344446) (lf 7600842271574514024582)) (node (lf 130304812884109) (lf 86867861569566) (lf 130304812884109) (lf 130304812884109)) (node (lf 97926681079912863791333380) (lf 950352989393338382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 846766899294863372) (lf 1925283) (lf 1925283))) (node (node (lf 14295408773) (lf 3162467) (lf 1062942977796407338) (lf 14295408773)) (node (lf 26941055115281) (lf 136347898544168) (lf 26941055115281) (lf 26941055115281)) (node (lf 100344827939109294114947140) (lf 1004407181648838694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994218402152620) (lf 855771899660582926) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 4630618117) (lf 8121131113) (lf 107763146686532) (lf 4630618117)) (node (lf 10551960982613777399830) (lf 79169132593168) (lf 8781713142954398154832) (lf 10551960982613777399830)) (node (lf 66524816023607) (lf 918836583665762362) (lf 66524816023607) (lf 66524816023607)) (node (lf 1745107) (lf 7674512142180183867400) (lf 1745107) (lf 1745107))) (node (node (lf 13624500363) (lf 3293453) (lf 1071947981786038310) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 837753097870065688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1564735) (lf 1080976068271931468) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 8707709954294892953608) (lf 1007643) (lf 1007643))) (node (node (lf 10035389090457605734408) (lf 3408193) (lf 6936741474914936373286) (lf 10035389090457605734408)) (node (lf 61027123601455) (lf 1080958476085461032) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302198343) (lf 950360686377500692) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 6567806579146423091212) (lf 1892455) (lf 1892455))) (node (node (lf 1253401) (lf 3309935) (lf 7674692308155511570480) (lf 1253401)) (node (lf 131953275027600) (lf 6863008546213539004462) (lf 131953275027600) (lf 131953275027600)) (node (lf 121509793800333) (lf 1004406082808283184) (lf 121509793800333) (lf 121509793800333)) (node (lf 1076488969238724782) (lf 6789167509130851991566) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 2617368583) (lf 8523833403) (lf 846770199171924010) (lf 2617368583)) (node (lf 10805829777) (lf 7527172381168909221904) (lf 10805829777) (lf 10805829777)) (node (lf 16644513974) (lf 1116994970491748410) (lf 16644513974) (lf 16644513974)) (node (lf 9002984002601856041108) (lf 828752500516913160) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 112711552868493) (lf 3408153) (lf 855780697230000176) (lf 112711552868493)) (node (lf 33538393350187) (lf 83571205996568) (lf 33538393350187) (lf 33538393350187)) (node (lf 69823216705567) (lf 131949851967584) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 720654015100207116) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 97317584773257) (lf 3539273) (lf 7231970444888118886438) (lf 97317584773257)) (node (lf 97318524510351) (lf 100064014286888) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135754527527676485877768) (lf 122608298491966) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487591464) (lf 9002803818478277361676) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 119307280490633) (lf 3359103) (lf 1062946276331290672) (lf 119307280490633)) (node (lf 8929061901273685835922) (lf 95665968119854) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858300615) (lf 1062965522885083192) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192107217) (lf 792721505279934484) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 40134926082057) (lf 8523849825) (lf 882803394237464626) (lf 40134926082057)) (node (lf 1026915284114751620) (lf 1116971880478933008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103916399648939) (lf 954876376337989696) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777815) (lf 6567806576947399835656) (lf 1777815) (lf 1777815))) (node (node (lf 87420906365063) (lf 3457321) (lf 855785095276511288) (lf 87420906365063)) (node (lf 130304007577771) (lf 783713204902936606) (lf 130304007577771) (lf 130304007577771)) (node (lf 4362592313) (lf 936823495659749384) (lf 4362592313) (lf 4362592313)) (node (lf 12986944728738600517712) (lf 765699906978791436) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 12013707411) (lf 3359063) (lf 9002803834970951778346) (lf 12013707411)) (node (lf 131403384938639) (lf 954875276826345512) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893214411) (lf 116011631411268) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 8781496932788888633356) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 10939777088) (lf 8707746009480191049784) (lf 1269899)) (node (lf 31339772796967) (lf 918844280247222324) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750412365) (lf 1098994320709419076) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 882795696850763796) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1204359) (lf 136355885383892) (lf 8707709960891962720276) (lf 1204359)) (node (lf 14832279693) (lf 79169132494864) (lf 1098981670956892220) (lf 14832279693)) (node (lf 7010591510958326464662) (lf 100064014368822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912858284177) (lf 6124958618387998687240) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 1138699) (lf 3219847) (lf 134151156957288) (lf 1138699)) (node (lf 57728185999399) (lf 83571339755544) (lf 57728185999399) (lf 57728185999399)) (node (lf 33539064504365) (lf 918844281589432392) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711885013) (lf 7674647250169005228040) (lf 16711885013) (lf 16711885013))) (node (node (lf 44531361898509) (lf 3522869) (lf 936856485639094340) (lf 44531361898509)) (node (lf 8707709976289488486540) (lf 918821191845249054) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 125907840344261) (lf 1004403881503293454) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 90169349570572) (lf 7852597349) (lf 7852597349))) (node (node (lf 3691192343) (lf 3211625) (lf 7010564485504485965872) (lf 3691192343)) (node (lf 62125695639569) (lf 918828887084269612) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912724082885) (lf 950360687853895722) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 765702106136264718) (lf 1957999) (lf 1957999)))) (node (node (node (lf 11074084997) (lf 136905775554745) (lf 130852890869870) (lf 11074084997)) (node (lf 88521357582479) (lf 1116971880478572560) (lf 88521357582479) (lf 88521357582479)) (node (lf 35737953542185) (lf 1116994970222854202) (lf 35737953542185) (lf 35737953542185)) (node (lf 1744981) (lf 801728703729385480) (lf 1744981) (lf 1744981))) (node (node (lf 9887652990688889487364) (lf 3326223) (lf 828755800930844714) (lf 9887652990688889487364)) (node (lf 96218878664843) (lf 1116976278525181976) (lf 96218878664843) (lf 96218878664843)) (node (lf 69823350956091) (lf 9150539936938691559502) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 7674701293364533772296) (lf 1810635) (lf 1810635))) (node (node (lf 88520417992841) (lf 3522881) (lf 6789194543922755797030) (lf 88520417992841)) (node (lf 61026049810471) (lf 95663954444328) (lf 61026049810471) (lf 61026049810471)) (node (lf 15503794375) (lf 1062965520469164052) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 7231889365801174908940) (lf 7449927719) (lf 7449927719))) (node (node (lf 10330573028832560988180) (lf 3228021) (lf 9002857881465015205936) (lf 10330573028832560988180)) (node (lf 30240126951443) (lf 837765196658720814) (lf 30240126951443) (lf 30240126951443)) (node (lf 8117504253868195217548) (lf 1062965522348212272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946225) (lf 6936768483318561112078) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 13355786375) (lf 8389615677) (lf 1098971778305130538) (lf 13355786375)) (node (lf 319523) (lf 900799098633388048) (lf 319523) (lf 319523)) (node (lf 34638710399027) (lf 927851479636181056) (lf 34638710399027) (lf 34638710399027)) (node (lf 974937) (lf 936838891574001672) (lf 974937) (lf 974937))) (node (node (lf 7527046280383705464964) (lf 3522841) (lf 1062946280089419824) (lf 7527046280383705464964)) (node (lf 59927477723179) (lf 819741997224230942) (lf 59927477723179) (lf 59927477723179)) (node (lf 69823216607263) (lf 1117024657439916144) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 6936615359831718608908) (lf 6241820749) (lf 6241820749))) (node (node (lf 7674566190327676371080) (lf 3359055) (lf 8781496947082539794470) (lf 7674566190327676371080)) (node (lf 131403519221927) (lf 109955995140136) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455614601) (lf 116009886580778) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 6936804511016068513804) (lf 7315742763) (lf 7315742763))) (node (node (lf 119309428072601) (lf 89620801388574) (lf 9003083061446384140336) (lf 119309428072601)) (node (lf 33538661834773) (lf 954863182198259764) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858267791) (lf 950373883201585212) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507124990160) (lf 855771900063236116) (lf 132507124990160) (lf 132507124990160)))) (node (node (node (lf 79791760605869319544422404) (lf 8523817025) (lf 855785095008075832) (lf 79791760605869319544422404)) (node (lf 88859811120685952419553314) (lf 1080943083728535568) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 138001394393259) (lf 113258154016832) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827015) (lf 7231889363602151653384) (lf 1827015) (lf 1827015))) (node (node (lf 113811198713999) (lf 3309867) (lf 1062950678135930936) (lf 113811198713999)) (node (lf 103915460059277) (lf 86869740519454) (lf 103915460059277) (lf 103915460059277)) (node (lf 4362575921) (lf 122606553497612) (lf 4362575921) (lf 4362575921)) (node (lf 876647) (lf 855771899526365196) (lf 876647) (lf 876647))) (node (node (lf 1220629) (lf 3359067) (lf 828755796904312874) (lf 1220629)) (node (lf 8781442908838841073806) (lf 113258019799080) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893197963) (lf 14161313896) (lf 13893197963) (lf 13893197963)) (node (lf 59930162339885) (lf 8707745985290935238668) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12550660251) (lf 10939777120) (lf 9003074058645175894072) (lf 12550660251)) (node (lf 93696104730989123407855654) (lf 1117009263874179124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750412305) (lf 134154579509352) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 1098968478964940820) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1335435) (lf 7986798647) (lf 9003074038853966594068) (lf 1335435)) (node (lf 990879889287708812) (lf 79173293244432) (lf 9002893917958615629886) (lf 990879889287708812)) (node (lf 9076653869361651826838) (lf 927841587252805686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579089) (lf 639585920856735752) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 9597722763) (lf 3350935) (lf 801732004143317030) (lf 9597722763)) (node (lf 57727649128457) (lf 83569326587928) (lf 57727649128457) (lf 57727649128457)) (node (lf 68723839311925) (lf 1080973869248675912) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711884953) (lf 7674674271766769500168) (lf 16711884953) (lf 16711884953))) (node (node (lf 26939175837705) (lf 3473719) (lf 1098992669294493776) (lf 26939175837705)) (node (lf 26941189349415) (lf 927828392979054622) (lf 26941189349415) (lf 26941189349415)) (node (lf 125908377247941) (lf 1071979316391034894) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 6272640659568023879692) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671562903) (lf 3178861) (lf 9002812845468741419056) (lf 10671562903)) (node (lf 97318524526737) (lf 7527172396562072010796) (lf 97318524526737) (lf 97318524526737)) (node (lf 112713566560397) (lf 950373881993625642) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332567638062) (lf 846766899429081102) (lf 110621361578709332567638062) (lf 110621361578709332567638062)))) (node (node (node (lf 13221601413) (lf 1121531563521802424) (lf 828753601639153702) (lf 13221601413)) (node (lf 105014032031887) (lf 900799095143661584) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524279119913) (lf 900822188511789114) (lf 66524279119913) (lf 66524279119913)) (node (lf 102762974726248130400632852) (lf 882793497022201864) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 95117487743115) (lf 3457297) (lf 936842191987933226) (lf 95117487743115)) (node (lf 102816082649227) (lf 7822320290746845429784) (lf 102816082649227) (lf 102816082649227)) (node (lf 35738356146207) (lf 1117005965742243918) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056415) (lf 7674728314962298044424) (lf 2056415) (lf 2056415))) (node (node (lf 114909770817679) (lf 3227973) (lf 8707655927592038826022) (lf 114909770817679)) (node (lf 34637770711055) (lf 109955995041832) (lf 34637770711055) (lf 34637770711055)) (node (lf 15503777927) (lf 14966620320) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 9002776796880513089548) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122774184073) (lf 3449251) (lf 8707718983484380266544) (lf 84122774184073)) (node (lf 92487031319405306755432466) (lf 95665967857710) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8707854109071898083468) (lf 950367285460631602) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856716849) (lf 7231970431693979353102) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 11208417415) (lf 8389369917) (lf 855780696961564720) (lf 11208417415)) (node (lf 1368227) (lf 918813497142902800) (lf 1368227) (lf 1368227)) (node (lf 34638576050203) (lf 109959619084352) (lf 34638576050203) (lf 34638576050203)) (node (lf 974919) (lf 1098968478159634440) (lf 974919) (lf 974919))) (node (node (lf 43433863553039) (lf 3473695) (lf 846774597486870578) (lf 43433863553039)) (node (lf 59926672416781) (lf 86867861372958) (lf 59926672416781) (lf 59926672416781)) (node (lf 105015642808479) (lf 116009483698184) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810645) (lf 6272559594774731063308) (lf 1810645) (lf 1810645))) (node (node (lf 7674638256168252833928) (lf 3539279) (lf 9003074048749571244070) (lf 7674638256168252833928)) (node (lf 105015105904807) (lf 6442975272) (lf 105015105904807) (lf 105015105904807)) (node (lf 972891882211819716) (lf 116010423451698) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15906726091) (lf 8707691942095406694412) (lf 15906726091) (lf 15906726091))) (node (node (lf 7969822190145161576596) (lf 918828892922937388) (lf 855781792715096114) (lf 7969822190145161576596)) (node (lf 64325524332597) (lf 918836583665713204) (lf 64325524332597) (lf 64325524332597)) (node (lf 131405532684431) (lf 950367286265937982) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124760752) (lf 1098966279941685268) (lf 132507124760752) (lf 132507124760752)))) (node (node (node (lf 110510650499207) (lf 8389599345) (lf 1098979474886524984) (lf 110510650499207)) (node (lf 100617059360903) (lf 79173293932560) (lf 100617059360903) (lf 100617059360903)) (node (lf 102816351084699) (lf 116556688949312) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 9002776794681489833992) (lf 1630359) (lf 1630359))) (node (node (lf 113810124955783) (lf 3408175) (lf 882808892064038972) (lf 113810124955783)) (node (lf 97318390243469) (lf 819742000042917918) (lf 97318390243469) (lf 97318390243469)) (node (lf 581699) (lf 950360685840629772) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1062937482385784844) (lf 1925349) (lf 1925349))) (node (node (lf 83418980840614172431630340) (lf 3318163) (lf 7674692304856976687146) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 131948912312360) (lf 1450033) (lf 1450033)) (node (lf 59928551710789) (lf 130856045019246) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 720657313769357326) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10805797005) (lf 684626312492679184) (lf 8707718990081450033212) (lf 10805797005)) (node (lf 101717107957927) (lf 8456503348) (lf 101717107957927) (lf 101717107957927)) (node (lf 62128917192781) (lf 738667313829609480) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528305913909) (lf 8707628896098669903892) (lf 66528305913909) (lf 66528305913909)))))))
set_option maxRecDepth 524288 in
private def p35147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115422c8eb707fa0f241e387ef02de3b2c1f18e2e959305bc95145df8bbe1a0a4d3c89f134d23ce4e088e4913b096473c825d113a225c39282f504d1227612d8e9704b239e412e82cd252a099a44bc8130f2a227476542ad93be3a2c12e82ad059a09a41338725007a3b1c397c2df1c190ab64578ebf13be3a2c12e8ac90e4a09a4136830b061a0bd40078013004a01047558e0d1cf238bc04d83e307ba0f5c7658e9f1d2e1fbc1e583ed259a0ffc1568e6911e223cc44a889711ce1cbc1498ec4959322bc75f825d1d8e204c76587530f2a227473c8ac904da009401e8e0d013616349554ac990263b2c3ca889d1cf21d4c763871b115e3afc4ef8e8b04ba1c0476287c513ba38341848eab07b20f8c4308e971c5e492c919899f259a225447882ac93bb026c2c6928f056122be12e8045256d1e564098ecb1d8e277c745825d253209a41338ebf0dfa002c01e80411d8a38342dc8e2f0f8a16345d1879507b60f844ee87db1d2e3a7c1ff92448ea7204c7658ec713be3a2c12e87530eaa1d5c7648e79113a4a641338ebf001a00f41638e0d0b720da42c68794913b3b1c4ef8e8b04ba0bc41798eab1c1a0f7c1ec83e31d3e3a5c717804102de09b4380872b24660f347628ebf0b720ffc1fe82b50b1a39a444e8eb690273b1c4ef8e8b04ba1ca4134826d001e009401e80450082383475f85b91c5e16343e388130eae39e41788eab07ba0f5c74f8e970fde4a8c1e58479056a0ffc75b8e691d8a2276149832716691f1e3e38ec690273b1c38e858d09fa1ca44ef825d0efe268c4d28899113a24fc45785130c6e05ec05d809b1cf20bc475583dd07ae3a7c74b87ef10260f2c22587e115911f1e3e38e8aa5a7226447452d18f1a4b3e3ae875f0d9d0ab616689df055a3a2a966ce791d1649ec190840f1d6d4ae610c86ce920f23944e08906a52b00f4706800d13be3a2c12e82db05be3aac763846f25710ab694a82ad1c1a1d5c1868ec6a52b026c16882aa8e5f09dc3978737252a1c44764858d0eb63b1a965c9c311e54a9612e834b259209ac37e86ff25494b26005800d05121c1c16352c786960b12137c25d001a09ba962c1f1090d129604d82d5094a0aac961d29d124d4b0612e826ea57f0974134528d84ba4a3295ec501008a1cac29352bb8a0201143958528a5731d8416448c9913a232294ec9c111e1277e4ef929ca54b0a2400a82c68b7f19bc20f45b98b7e1adc2dc49df84ba0c0417e82ff05d23b1c7558e0d1cf24a944ef8ebf256f1cac13652b5a4ca0892959c0bb256326944bf88aea55f1a54956c6df0c994aae15892a7a54e23c2456c8ad255326f449f49df85fe383401783011d8e163438e84fd05fa3aac1748e79254a026c3ab8259059a097413687010e523b2c4308781133e268c44a889911e224fc158851308aa116c31c8e9713be38ba953c89525294a9604d875704b20b3412e800f004a01140208ebf1c5e13f438e858d017622ac4568895113223c449f82b10a26115422d86391d2e3b2c951c7ef07994a7612e92991d7e4a6c94e8268a5430d34161529d808238bc01e8e0d004a003c00684fd04ba1bfc38087130e4a1ca47628ec71d96163431c8513127624fc44a889911ca263c456929d1cf24a7e04d82d901754a76163831d06a20d3c1a58ec91c3a39a43aa8731009e095c37d827d0fce0fb41e58e96a5370974133529984ba0114395826aa52f016c14452938ed602bc1644b9382de1fbc23783cc93bf05bc1e649dd972639a41bf8293172e1cd418e89dd13be003c012803d1c1a1e5494b8e7906d24a4a94bc09b252a225447288f104ee0aac1f683b508aa0f1c74b5295915602ea949cec90f7a1f7c5d149919132264437d4b939cd2277c1bf8b9324f60ca41958e1d1d9202a4948c767058d4a3e3bf88f11382267a946c46714470f1c1e4800f0e0209ba3cace0d06fe38740ac811514451e463c886ff0f294a2e12c804f066a09e2944c9d111b104369448c8a8217042c00a810c90271fbc409442f888a10bc2238a88a51321fc435888319193aee13181ed03e20f32534ca3714d2200453d4e7d809a1cd413c4e759cea39f4743833b1d2139f619283211d7539d67368e7d065e39d2943c6690cce4a160f79283815e1b3a940c0a90ec20b2a93fc3a50196056a93ec661037125364d9894ca4f739a4745831f1cf149e60779270a4ef0a4c72c52759cbe0f6c7115273802e002c0c8821ea4e307ac121526f8dd6496a936c769058d49ae245926990a62144388456983ea008a2b1c5690cd6158a933c5010c8e1c9c29547638eca1d8c367526583da07bc01152638d3a078a930c9830ea327244b2474f8ea21bc43a745918ada164292fc5770bd1497637585350ade183c2f1525b8a6a179a92cc56f0b69398e7318e83052e3a3292bc767059549560dd925391b2274446652518896493e34f81e2a49b0b0c16381f10ed207963b586ce83b7079433781da890b11d405682c8890712143668482a4971d5c3be52498e621d643ce5247834a07cc125524586de0a32921c1f70489490621284b1076a0fe291fc3b509220fa291ec4bb247148ee22781dea3bb07ac1224bdb876a4772556caad17b6304c2148be8955b2adc556842515412f6e21c842d17b548e60cc822e8143028405286cea46f1c3c37f9235808209ba919c16f0795) (ReplayFast.packedGroup 6 0x145432452f5819a1b84309856f0b6d4bce31786489313262c4c443c782de0f1a929d253036d4bc60ca92aaa5df093c8ee4095835214e434140938126002c04a52ed8d3e077a975c9d113014ba646c822ea5cf06ac122527b8d3e49ea93cc1a924f14b960fa80e90485259621c8964a52b1a2c3149294a5c72624970c98b12692596314868b032a05ec0db88cd119e27444e488d912ca08bc351863ea5bf1a6c42152dd8ec20b1a4e7c9d1139d4b6e0c58220836b06ec1ee81b4a5b30b0438852d789b606ac92152d5889a210a966c1e910961ba40cc83b5098e119449289c911b608ba963c189030a008a95bc5350acd271e4e489c6a5571ba425a81e9045d4a9e1da83e8929325944e48948a5430ed42324967937e259a94ac63f036e4a464b289c9119d4a3e0cf81dea4f7068c0ef52678c5e202c3b18710a48b262c470523580ca04b2765c8d913a224b2764c697107d3b1e34786ee9d8b1a5436f864a9d3f1b7428a864a91cb028c1b19290914701d447289c111452d163a0873f0d0520f612f874110791f9612f87e5081a1a0c3a08b448fcb097c143844f10461f9274bc70d0e1e05cc1e648d59316235273cc2cd0f1d1ee643287b90f3523a64748865137a26b43cd4e69859a12b272bc2f9095938be0128e569c3b1d8405182fb05913836390879299df02b43674ced81464a8244fc263113d30063b092c69593098c5644bab84c60f1a5d1c23b04a92e5e04e8335055d2d160308288966b064436f822293bf02a44ef4b2f84c61fbc1e54a3184c61fd41e5494192fe25024efc34f058d26ee1318701079526e6380870d0f2516ce2d085b30d9d26de29b856693330c14390880f102a20e436f864b0d9e058c3af879292fb219464949298b3e1b3a493c8650f35242e0d7844c8f031d5c3c048f185da0b2244cc7b31131235e29c8022919313f431c8510918f0ffc13188c7050a0ffc13180170795231e1ff82630e120a1a146c2630e0e1c341468017079d22861ff82630515227e00a801d051a1c241e748998eaa1df2449c099022a02da422c6950d0520f6030828a8fcb1d04341458b8086499a2c0c89f137514ae41e866d108913ae4de8998895307ec0fc8022894b224c00444598ed21b3a22bc9bd13450e76483839c855b4b3c3c9426b8a0216c4295426989fa1c7c31c85128307097491a41638b5a1674367402584ba00941668269004a277c74587251d8e0b7c16e8e0d04ce3aaa012c4a51d56115c765826b08b2003c012803d1c1a011475f80411c5e216c0b141659382242a0b1c6390e3e3a7c15689df1d1609746778ced02c612a425384eb08aa3adc0b2879502ce3a5c1fe83c682cb09743f187e71d2e0ff41e541638c721c7c27e89291132231c49f89b70302060c2888513100a058c0b286930b1616043f286b112fa22760dd88959142235a403c6c90b751e5640281810deb23244dc46f384ba1c94136445993be097413687251d8a1f8422b8ecb094a3aac763886113be3a2c3e282ad180109ae2528eab08ae3b2c4ef8e8b09e609ac7068795100e1bcc37a871f1d7e4a6417a8e7908b2026c15788f1112a249c7558ecb055a216c2544807894a3aac22b8ecb10b61e54392825d100e09b244bc5010a55201e4ef8e8b094a3aac27984571d960ab402280411d7e38bc31c84a9125222644db8831100d204e030868284d700f4135830d0f2b3b1c15689df1d163b143e2829d0fc22d12135c9df1d16097413587251d8a3b1c3e2829d0fc22cba252c4571d960ab44ef8e8b115e3afc38f84a50e4a3b1476387c504ce38342dc858d172e0bc473c84590ea5099e12e803d0612099a3a9c75704b2026c2c68752894b115c76588af1d7e1c7c27e825d04d209b41788309061600940208e7908b238347638e2f04b2026c3ab858d0c720abc28988f1138224ea22bc25d0e52129422b8eab05e209a222bc4a50e5e0bd4179879508ae204c15a8e0d1d8e0ab44578ebf0b7216345ef4457894a1cbc1798e0d05ea3b1c39482ad13be3a2c12e8455112e22bc1368ebf0b72003c2c692a31d2e115c75b83651c3a056408a8a30912f1e54252872f05ea0bcc409ce0d1d8e0ab44578ebf0b7216345d547c7850a0a1c00a870705951e56252872f05e61ca417a825d04da383476382ad13be3a2c0228ebf0b7216345a0838717c11cbe39492be894b1ca412e82690e52277c12e84a50e5e39e42528ec70eae277c3e3845904b20c244578e0d1d7e026c2c6871d0ea74a3c157472f862e00f413644a59cf21ca412e830b1d56129422a845b1d2e4a8c007826c88b339e44ef8e8b24f60c8c22c805b1c3912961868e0d06163aac73c82590e520ab44ef8e8b04ba09b4005845909ee129222cce7913be3a2c12e831d24f60c94144873d1d910ab612e889d055a115439782cd08b209b400787531d96204c95182f506163a5c73c845b1d551d4e12e845904da0104717803d1c1a0094007872f059a22bc75f889d055a11544ef83db07c63a5c75583c705e20c2c9668e791d8e1d4c04d858d254e0aba22cc72f059a2274156825d0e4a1ca444b8ecb1cf21e5470683091d56116c1ef8e9708b23a7a3cac72f059a1c9444b8e7913be3a2c7628ec70f8a1d4c38988af1d7e00bc04d858d25661dfa397c9df1d16097413482670e4a00f4763872f0f29288e12e8a2288b3)) (q (ReplayFast.packedGroup 6 0xcc06b8015011917763b185dd0af54e3e2b985b6a71b14bc2e3538b807214929c4c7210f1d4e1e2b886ce93bb06b44ee53158dc2033498a5385a61a17129c1c5090c7a163c9c0c95512d14df693c8135017a031c9be537f818e089a9bed27126f706940115379848607dc27153778e4e149a40bc56f0bc1204640b870110214dd62b685c6a6e71ab42e35371834a05d2004c00912e94d662b685c4a6ab19f4421533d8086149a993d2910c794c0e2cc86cea603209442052e98a6a157a964c057011549de218934ea4cf0244926c0350072192a91fc1ad1cfb015c3414ced8a3e4bca600c7210e4620ec5cbc67d0abd2886020864e93bb069c01149d18b1e17144a8c95712a12726404926693871b949aa49c18e3a27724dfc24f26b126f6130924c936b207499349b38d1e4ba24b2c6e912c91ee639887b88ea70b643a949b1884a48fa4d4c3e32679268637593028dc71b8c980499d871a288204ac6ed0129264e12f8c008f8f09843e348998e2a22624c7c2ed19d923c613088f092ff095c5cb4939852249da434c2991cf90f0613092c884631ba4118425b84b60f021dec25b07790efe12d83be84f3095c13c427d84ae09f213bc25704ed0abe12c82ae8557096415542b184b20ac2159c2590565143e27e850e8a2313f4288451389fa144a2e3c6e50b8d18fe314863e8c7718a431d422d8dd208b2119c6e904651b9e37388688b9b1b942e645cb8dca172a2e2c6e50b89172637285c8922f24e448b48a5937a229249ec9c3127925ee4e189a092ab26cc4aa48fd936623f245fc9b3117d23be4d988ee8fd326fc3f44945937e25124b8c9c912e1254e4e489529223272448848fb939223ea4b9c9d112e505a64e8816892472744491492b925626c24bcc92b1339250e49589428a6725fc29948b592fe22d2453c97f114d1bee4e086fa894b27042524977938226a23f4c9b50fd11bee4c786fa92eb264c37d46b192f61ac24b9c9770d6125c64bc86b08ccb25d4332494592e61992461c9710cc914ce4a2853282d3230c0b4536f8e6a09ee12b827aa6db0664117c6e9045d4dae34786ef8dc61bba9b4c7ef02e210041e546498d2a1b74324536783d609349b2c19f048948f6374923ca6631a7c99853358d3a4cd2999c615266549ee225927a878f098c1e34ec58c5e3b12134c03104d1277e13089dea52f097c94b48e584c2239293cc6ed24f149c63769270a503098494052a384c64a8a936c26124d9497e375925ea4af098492b426d84ba09b2291c5010a4514a628085288fef18cc3fb448584c212120bac63502e90a2e12f828a85870984161428984be0a22143c25f050d0a1612f82848ca318bc328464b8c5e192a327c62f0c9d15ee282857a8a4b140429245278a02149a2f1c6eb0bc5150628185408597098416542c584c20b12164c26105910b1e13082c68bcb1bac2f245e18dd617822f3c6eb0bcd17a637585e8879b098c1e643cf84c60f3a1e5c26307950f2613183c8a467098c919525183464942124c6ed0491477637691dc84871bb412152438dda490a122c6ed0489091e3768246a643136c9904e1d84c23872949c26125254a9617492a4a48f1bb4923536384a6031c05e936180464b1c0ce81dca6bf014401c808aa6bb1a6c42052ef819a088a5cec1ab09be092e376824a97371bb49774b9997322e745cd535b8a6e1a0a9acc6ed24f202f40988023034a49c29abc6e1019a087a9aac22d0d5a171a9a9c03501224d4600b8190a69f065c763c68f0dc606ec97e8ec6a5f7065497d534d8d3620ea9a5c03301154d260a88092a68f08540af53458dbe031c0c7821ea6871b7c1108223031e061c9a0c0bd00454cfe37585350d054cf61f090ec973b21bc5ce52e58532428a6ddc6ed25c924fe31c8dba88af115c49f533b8ff214aa077c0e901de008a99cc6e9032a08ba99bc5570125252e4df894aa5c31a4c0dd48e191c24b8427d5335833e094404481dca6671eac92d490d937a2432998c8250896210a997c957128d496e376810324b518f6314863ca65b01b4097532b92ae22e244dc825089620fa1cbc39702590026004897f11354ca60ca81b6a4731ba426a9238a5bb076c0ee81a3089d262e33f81dc92d7262c4b548c1927223024abc9d112ad06f613092dc836706f432c81b2a64f134c9914a21872a0e1c51053258cb2195c1fd46498c5e192274fc62f1d3d44f6411883a9cc744f41508e62920b24e4482532384e60fea4eac61524dd240e4ea89b312054c8637681ab03ee092a98fc56f0d9d10662ab8682882f105c3408418a63b065494a531b8316068c34c81dea6331ae435d84868a7b14f404752d78dda4b5a98bc5d902154b9e35d86b325cd4c56932821ea627020c03e8022923707a448d52af8c5e4aba48dc3f908ca246c492c9c912494c4631485090c754c3e01980d69233274448c52db8dbe4b6a4b7c9d112de1992956c62f255924de49c8936a61b27544aec9b312b94c2e33e8564a60f49a498353098c661b3a983c4d9090e12241e292d8a60b03e401153038c32179a980c68d0c0e1bba97fc051011d238e49c88e2923b26fc48e52fd930a23464df88d0a5d7208c4108710a5d31b8c0f486ef130227440ca84cb25d1236697588d8a5f71a3c37181e924a608ba97cc33d2369193631786dd0c994bde317864c8c93) (q (ReplayFast.packedGroup 6 0x53ee3ac82aea9f304c4a7554f7809e0d0ca7a47e980aa008a358c7e90d612d562618b5499033234645886f190153d639b8278a9e702a492b54138d0e504aa78ca1f143621bc50e4b678b062d9aa77c74b29db25e447654eb80a2041aa74c73d252d539e37586ed0152489e02d810ea3af1a7c421519387ba44221fbc3f7238245bc19d91d687ef0fdc913832523110fde190832f23250fd61fb866307e9539634d869f0121538e0548361058d02e6017850f115a02e2a70c76105de277a1cdc09b073524262ac92bc87371d64192839b12120abaa6ec04f29b9537e1b482c6a9bb1cd4194839b120e09e2378c6f10dee1dfaa6dc9431151536686e83d71fd15356a6a90f2a9af0f4c86454d5a1ca0f4c7f841bf80a606fca6045e18f4e14ec2f054d38dba15bc30887870a3e16d22cac6890b2905b6390883a814f05b40538022a9a31b8406a8224a99f4f242e2418d8d32020c0c681dca99b062c36f86990c964bdc3939345043e4d5c05e852701124d840ee54cb858a0b2c051831aa9930bd4a4c54c786a20b1aa62c18b0c95528687a90ab052a3962725ce4b05260a7c7234e4ba942392aa61c767283d530601a8090a97f440416a8f14a97b20bc81c54bba20a3c3c16c90b8a9733c6416a90c2a96f0b6490754b5852643328c3d4b5296e461c16a8f72a96f0b5c1708f34a96b47fc8bd82d91ec952ce0e4808aa963433c88882dd21f952be39292c0a95b1f0438a877aa7871a1c9e154ab91822632a54c363050d236634388d8a94f00f494d54a585be461a48bc96d122e0faaa51c7670589528614c909ca93f09cc8214f0ba16a43a416c8f0aa93b437487583e11fcd526e78582d12191526639292bea92f1724a4ac6a10ddd03fe07f80fb0045524e4cd874aa923188ca47c7e10bb21f62a46c0410ca1522e02080450c95522636f92f2a90f038411954858d2a50c2353c8df12ba237437480dd0a5e251435385c6a90707c411154438fde1c844075305a8be510c8ee81eb048e063c0d49304a903203c393864aa8ff1ae435d8488a8fb19fc0d485e30aee008aa3dc5e70bca19fc365824a9d3f1a5474f54798ebe15eaa3bc6950acd51d616387670ec21f72a39c03b007e192a9bfc6df031e4dfa9c2c7990a5e15b49c286e6a8e307ac11140efa8be03ba9dcc4892772120a9a1d265268503be0778569a8be092412381a90ad151be07580f10045510e36f91dd28be07ac33781a9048e087c325809f007e008a113c03d2885087610e86bb044d51b604f8108a89b181ca26546b8e020f224dfc15b02ba031c4df546983d61b84110546783ee091aa32c66f0cfe1592a31d0271f920f5c81552cd89324b329a0c0c726815186310815ea6e307cc9b8545f834a4772a2ec74b00ea229c4cd46258bb21892a2dc56d0b9125ae0bd896a83f307e41e5537b83524deaa12c31b25020c4294ac17b284949160f6857b0d9d248692289208b2b1b5c284859492d71b6494a43e98c7e25ac1f44f8992d63e22a2cd459219a3c2416a90b2a8b3516478382db2171516616882cf1e1d4d460059350a8af0104a2ac7292581514e006801d03214c76368931ca4a706549299338a8a3188c3ef544f8086225aa26c06b1d8d512e36b863ea8931b4431f54478d0e1a2c3448ac0a88b20bc3a754438e4a0c3496054418a1218f251cc7ff147150fe3f99232a87b1fbc919543b890e49b424149cb801a0b1a4b3c9671396218aa12c6d928490aae04e8323055550e617d81bca86f0fec1a186e6a86b0ad42445433857a1c42953c03b032125ae4b589149f1312649534909a596242270acecf1c2a047c7c454318a6a18542b34ec58a3a063c76248d991b2504aa17c069036550960cb8801284950b630f8158a857003404653838d124e0aa14c0a90045509e3b38363058d50962149294a84706dc97e9412a84305ec21481b6a83f028c163541d92322332a0dc7ab283318442f2541780aa4d2aa0ac06d0259504e36886eea8231424902540f89a2503606d8232a817132c1185409832a05ec21481b7252a233435192892471501e3929405807a4b02a01c7210eb61c424bac9751282143a95ac00d0dc2031495a53bd81ba4ef42e45401858212229ffc06924ed4ff63918526a703150434145958c764e042ca4973909625ca9fdc5070b794fe6384880ea7ef1c9c29153f58ae616f29f9c7ed101d4fc60d0808ea7df14d42f053ed834207729f5c2530112076a9f4c61f019a16ea3fbc8210fed4f9e336868103b94f9601f8524a7c71a040ef53e18d9616ea9efc7270a514f7606e8230a6b314bc9ac53db8a521c8c2dd53d984964f5e07c80fd00454f56419907ca4b3184492c53d391b21bba9e8c19f1b7649e496353cf878a1fda9e6c72b112d4f2e34081e2a79325744c353c7833e078a9e1d3c30c7d4f1631e93c38ea2260c37753c18a0e15929dfc4c703d24db29b0c1a126c14ef6356822ca77700fc29353b98fea48ca9dbc1f109594ed607f9270a767027c06b53b18db205ec400863ea75f19840dd53ad8d9216f29d5c4550959146e34a880b0a364bca9d4c05101194e9e06e89c2a74b257446f53a3a6aa15929d0c039006616e29cfd29103654e762b88710a7370afc24453998142035a9cbc7110aea1e8c2f0539583ee092a4a4c035011915462a889490c754e4e062938ea723) (ReplayFast.packedGroup 6 0x1942af2c7010e1a1e324b9c6e912e5578e3b082c4abc3028c06b55df8e5209b2aeec6df2b874abcae155dba51218b2aecc6df0d9d575e37585351089575636f94812559524e395940489ff13fca494a018bf2180450055d38996551aacec6152b39574629b874297af1fec3fe8bd6ab9f1e1438855cd8ef202d42c955a78c2a569aa06c19528194cd69e89334835307ac8ee8247013e06a2ae5c2810e855726391944e8bc714d42f155c780aa023aae2c729101d570e95e865094ab17e452a55a38d32568aae0c5390acd302e25d84b518155466a8c8d17161556fe005800d020956f60c3818f00454a9e11092a704452f96ade87fd0ff62f92adecbeb0ffe31f2a1ac1f1095650d2aabc1ef0186088a922d5570591032600e8635248902fe05f80c90045488e8ef901b07b6488aaddd1230d324ddcad153618cde4d82adcc34d0696107a48bc917289556de7a786391dc145a68b482df05a2462a8b4d1c505b245a2adac19d02e956ce333867503bd4f8e33693e2ab63068403155af8d721b3410f55ad84c6097c20e55ab8ce618cc1e6841ca94b0b44a5255a9a35a46dc31c9002a40740548fc86392405544e8ff91f90b0647ea4c5c66b131548ee29c80629a2f12d4a894d1580a200cc047407b8d3a48ea03ccd171a2a1a0a000c079000201eaad3c7ab27dd25ce0f48972831b448cad1818d26ed56960d0808103b9568e0c592acab431374a33559f89ba490aacec7ab24dd566e0d584df049154860d584df23b9510636b9440835306a40b58022aa2712c425b8b02aa1b097ca8954cd84a65332a6ec29329b925ae400896aa6fb052c9be53d1849e4f42385c25f0e15132625e84c8a967135ca90540faa5a54329f4c03529654f0e36893c2a3270f848c9462d8332503a299c6e127d105a6316816889ff13fc29944638e4e118aa96c31d2a5952a639e94a8a98f1d9ca635599806e4a6a9c9c6e127254ec634593b093270bbc4c9498f84c2263a5c9c2631725565e0bd868f0da218fc4b1928926714f1634386d1278949e61279278ab2b07ac1268220908b18bc42255938be6564629785c48bbb1b3c05585dca51f093494749d18ada2742ac7c1f7048556360658316a5df1b8497754c58a02141437080cd0c3e16da916c0b3043948ae34b9488a2471b7ca624e5da246397414c90ae8f6f48ac8e387b72459560e03281549c97392cac189392155562ea329262a97f52fc85f447b88f61b3a9eec4cf27b9531634c94c4ab1307ac367495592aa261a2b0c5010a06022434e8560ab0f17b4a084f439e863d7c1698f30ab0b188404555839c964352ac0c6972aff1b7c32548d98d2e192a117c8d9045d23c605188f08bc703b42bb85e2aafb1854974557b8f2e1f62231c6470a51118623186af08c1537e054876729bd55e6005801501ad55de6b48d5d05ba35f2135c03f0e4609aaabaca4718ca55ce2fe8c58aae31ea43d28710aadf21bc63a556d80160034087556b80160a226f3c33d1bcd55a616182c5001a555aab3c6eb0dda036cab2c0df163d54fea9f8cf6aac7162c2af5439814650e2ab0c26304c2122a434c25710d133866aa8d7905323382a0bc145282d557e02a808aaabb54ac6ae555b8e0e0b1aaa2c6c10d7e1bb4243848b080a5512aaccd651af20a5c6aa55578dfe4b02aaac0a30585554e02a8156aaa333dc6ac82d91af9553e20284e8aa9b33dc6ae82db1ad12e965d2887d1751552e37681d3029e0952aa4c87d1701551e0f49338aa8b0d7c2745543806e4b02aa0c977132954fe6b482e11af90e6e168839a973f16345cf4ccd99b221f46664c81990232146498879191554aea958d789b931cf41454dab9b563722a9ec86f1875279e4f889ed10de279a385c70b0506008aa9dc05500a20ddaa9cc87119a5545e37695172a7213246c4cd89162954e6a8b86ed15fa305ca9bc4cf180954d66ae8d55051e35923a9c71d0ea554ce3f38167077954c602a828aaa5f2f3c4448bd0aa5b1bb4a81952d09ae1334582552d8dda2c542658c3aaa570a7c6705529977a4b0e649879918e9129e15892c3094d549e39e8286aa3f016c1425503aa06547aa92c4d71875344e526886f148d3206a928d13190222246674d13910e344aa92c86d10e23202513cbb901ba289aa91c7550efd548626184d51761547e376951f176e130c574551f8dda12d425b8af0aa3b170c9244db9911221c45e74da5977621bc5df4d1f806a023a689c885190d344602a8288969f01541424ae39aba35541498d7895af2b5c57184d1169d2b5e26b84d315ad2b7606f80db15b90cbe1978d11068a3692197c33b0672347a195cdb906560cbc689432b865636ca6dccd1f1bce0cb46dc551b962a21bc58755178dda545ca8cc4c3097a12dc57d55178dda545c60584b51605545e37684b109762c2a6d5c4f509ee36aaa8ac6c10d7e1bb427284e9056a122aa89c28900361c426e4cdc909f236baa88c4cf16c9543e25b8ae2899313542648b04aa1b1bb45d98aeb099e2efaa85cb6316ca21bc5af54f596c622145af54e786c2539a6c7c04d29e936262638c3a9a270c741a283411a26539c6c4432b863a0cc41958d1d29ce363aa84c0552a0f1cf41445505912221ec4438cd4aa071bb426084bf09662c2aa80c04d04f553fe447888319a953e637586ed013e53e2a7ec051021d)))) (q (q (ReplayFast.packedGroup 6 0x5584b6756e18f320384b7049e990de222455d819513d221bc44496ef18fe5c244b549e993d221bc4448abaad9f1a5c30d85152dfd270e2fb80dd0d1a1b8c2978981292a255c4e15623a92a08ca4f4c86f0daa222444296ef03e21b84b2396cf2dce03344f48c8d2dd627bc2f0861f104a31dcb8497072c46317ab84c43d16c95b3e43786d511122214b7781f10dc25b9c06689e9191a27bc60b861f0bc210a463b970718be5a1474f85150ac615ccb675707832a17cc763806f16c95c163948814ae070c5c3798310ae030b7c78756ff8abe4e4c28155ff82de57fa50cca1900d62da2afed5fd10815bf6233841eadf71c8440a56f9856a0e7c18b45058a0a14042de4fb9887a2d8a76cced9023e3ee2b7bc6350c660f2a5d6c4bf09862eb2b77d6ef10fa222460156d981c25b6297ad2f50ade59acb5b87230a65588eb4286bd2c455bd615f80b0ade7113496f4c89992221e464456f1ade2324c4428c8cade321e44378c8aaddf2fb44378beaaddb21bc55c53c9a792171ab75cc912dd321bc64756e784520952b72ca75110a29eaaedd5db28255b8e2fb928912ae4dcc43293bc936b10c44da56e1ad6208cab6fc6970c9949de0379276acd7214c3d1966aa6e7255c94480dd046608c43309372adbb0654119566b8dd615bc308966b102d58feb1f8a9908562a9230bc67f083d178e30b85e2adb700f4b29567d873e0ad4b3e86f3062d5b6625f8232adaf19bc2104c0589963012b6ac38902595b4e30f9662ada31e2c2dd85b90ae2581c4578318ad9f01fcade56cd947e5b2e2fb8c56aca3181c2f98a429847125c61c46138e4e16f207bc0f70c2615bc2f24bdd83e259425ebcbd718461ffc5ee463b8da218eab64c5f718ed5b1e2b786110b75534e1408374a83315bca0c45e18c5e1bac2b786110bc2534a98fc6eb263d5b16290864aac970364b2555a78ade569aa0dc56f28355b0e0708a62ad8314ec3a156bf8dc21b2c0ff85bc86f70a041bd56bd927a265a9dec5f727795aee06e93bd0cc2172aa05c1e928155ae62b7860f27dd525646f928912ba2604a4a85c6ad6f1bac2f09308abb7576c4c0564790ea223c4408c92a9a7534cb2353098e2249a498456b58d461bbab59c6e10a2a3a7c10485b6ad63237c944895d1302525aa05c0db28155abe0a581490fc1268629d89a0ac6358c42db531d82f64c721e1c3c302e95ab6a378154ad571b2c10f56a98a761a0a9e5c66d27954e6e254939b00455a6e059969a93d353144f444498e46225a220c441151a10fc54c44418882112459e56a796be21d45b24acb8a122b2ab52c6cb27b5118e0218462975f12ec5d756a3925623b25aac4b516a95a86325937725ed111e020929a888b10ec2228447150d5a7e0cc84bb046559f61cf967cad3b0e7c0aa569b82aa057c06c85eb0b8d302e2618c0aa55f56f4957569984c6098424156978f160e9418d56958a5e17b42a6569380b60a2a991c19909a24c8ab48c7230e424bcab47c4cb177d5a363108566ad171d8424256898d96088ab43c8af0b79458e3b78f4305b20b7c8b156858c3a14542db568382b6057c075968180a2008ab3fc61f02bd59f615a8310acf70cf4159563b987a58ec6204a5794d6295c2848a5ea7b74f6c2db56798b4a4f925e4cbc901ba28aa05fc07d017e056a958c61f0b711dfe958877e8e071c0c0114baf897e2ebab3bc61f02b559d62b786130b754f760f493dcace702842bd567180b6041228ec51d249a51cca458046a6b317b49ac566f8a2a448ab32c4ab2cc959b62488c4aa7db533434c818b224607bc0f6852100464c4c9f6566b8ce21b3ab34c5150ac5588e28a8e9f27263b14b1195bcaccf1b84b32c0d50445598e25696618f1603542dd54cf8a5e17cca67565f8baa1a0ab2ec0db1f1d596e31087e0a78314b49e05659856a0c529bac5ef26e954de26a9536ac8715b4b21565789560882b2ac82926b54e9606e856d2749594e17995e0aca312ac112564f8e46148ab26c69d04a6062c76295a522461404b26543589b250d2b26d2652999592e3d585e4a74b08cc9d29642ac931dac2bd5647a4d21b3ab22d2050b1a3da2b21c5f10b8d5906408907e91af041c1b945038a06235ab1fc441086a2f4ab1ec8b9025558ee2848c46ac7325c446d56379092212c61d5283a50626f2b1ac4c30976309a451c869009a228ab15c6b92c5558ce26184bf179d58c63658224ac5f14fc3a1558d874a5632937c61724dd17162e2895d12d158b6b168c3509863132b16c4b5099e321ab15c6cd044958a637f878905960c52b13c7890e520c52b12c03d2bbd4fe637e93f8ac472774b0254d9a9b243b2b10d60b0d8617a2b0fcb45051515de2828577258d587604f9460ac37068c20f561985fe5662a30c05102092a3e044946094072a3c0368a02ac2f01149e656158a4a4f94021821cac270104136528186ca4a02b08c041295d583e37f870110a958360b783ccac170a14143805f168958262ac924d0a4d080e10186ce87271dd41c980b51e99581e05782caac0b14e44225603a5261b3ab00c25d04c20c42affc041032157f6337841aabf71fb442a55f98dfe1c3440755f780a2022aaf9d5f320f957d639482ff280957ce7ee81b11c8557c613f841eabdf0bb4af055ed8e4e00fc44b55eb9096212462655e98cd21b3aaf3c7210e46) (ReplayFast.packedGroup 6 0x331e34f883e901f205446c880e97d70bc42378beb079a00749224cb9809e0ca413c4ca780aa024264ed0cb21ea0a4c8504c8d9fd20f6c87d4c7f83d6091a639cc7318fe3c2417090cc98ff0b74b804c73a1ae3c6416d910498df40e47e48639205d317e5a29380885f10bc5564c458ed20b1261bc3a12ae21f62618c7ed2c1e2052307c60f25d1307e31786331029198e30093d30c5903de3d580f6846308cc11886610cc61ab435785cd261a1b9a607c98112e5302e007800b07961c241454beb801e003423782f105921c341e64bdb83e22cd240bc0270e2a16343b5c5490a1d192e23c92568c77016402e868303a24d4434b84508a7b1dac1634129998e591c1cb8129292a1a7c37581110c76068c412844b25be30fc3039413189218bc891818b0d06148429e81e08c770e5c66396f10c22147c60596470252525434f822909ca205c9df84c711b61d443258c3f2cde3124abe94310a0e074c99d863a8c97205c30386e328261b5462495a310122fac1e48bda8253331c32589812512303c4c688c1130a252c1cb86e1277e205c09488250896181c96f8c3e8253502c9df81e90ade5bc430888170346209422592df187e1a3409484cf10de08c4b258bbc825304a45df4817982e19764378c148253197462f856f0c221eac40b85e50a5a03640948b64981f147c605cc3b10de30e232ed25d2d720dbc1b8841e8c97591ca4a43978c96331c1cb85f70cba21f444485f719812f8e21284fa8cbb147c6189331181e2f8c9668c74872f331c32e83972826302c43e8cb92cde330497a8c9c981731bcb378c7525ea315a1cbccc70cba192c4c09289072e4efc605887d2662307a605d289277e4cc460743978a3e1974618887d188904a6094806d072e323232ec0dd198e192c088851f0cba504c6058c3712e63ee461f966f1893312443e88891991312663e886f18fd30fe653886f1112317a61bc4cf096a131c63f8c37182d302e32e8cc70c964cc4a0980dd0a3e302c4b98fb9187e59bc6248c3310e2311a61fcc3f10de329a4b9c23304621964b5a465d81ba331c32581110a3e26044c2898d25124dcc4a588c1095e32fc3cb923503d24efc9ee84b5045a305c64981930cb219743308825089630dc36a8973083615ac5b296f10dc231cc0948c5ea46b26049b9864b198e147c9988c0a997f255c94496ba98e71a7c30d88410fde2b240f08065025a0dfc3ed8787102931461ca9414986f112c41284af0346106c34f91232b4659bc0c5852110120f340f08017011d302e605953718751a9e46f96b112ba19542e5412980da04b4094854d071e02cc28392351731192e663851f2c8e30dc35385f70c951a9eb238c7310fa32fa325d64728fa51244c094131f721a9c43e864a986f314443e8c36a92b5bac44496b2a89303740f493dd289208c2a3ed28927ba4dcca24c4b5192133b6405869719d95106605951898031a6c60054238d0e512231dc6870c754f3e41393cea81f1a24a204d1582623452a04c69d2b494ef6a81940e913f1dacb03428d881e0d7c23c889f051a0b2a9c2c5ed27094d0e9bf9342a74f0694a3e45518d1215429aac68b2811270612c89c08b7f16fc42152f58daa1b8a7dcc68d0c0e037497a4cc782225b9a652c0931c5d316e3f7881493f719ac9aa49c38ac6157c02b93e88d4f331cb378ca48c9731ecb378c5a8a3f147c325851f11125bc228fc51f04a6591c4e186a713f627f453f8cdb1f7233049d3933118554e9e2fb80dd1926066425d823317522604a098cc92cde329c34692f58a5e5252353c9c30a3e094c35396ff10fa27b47dc8c748d4f270c28f82532c8e5acc43e8a4b0d4e4cc460a46a78bee037443e8199103a135411996e31302504c63e966f194e1a3435352358f1616f24e1c51f04a6591c36a888910de32444f88a4d13de3ee463b89c303324cc460b4fb983e21b842b786112cd65adc3c385bb0fae1f8406a87ab074d270e34f80dd0bee270c62f861b2cde31fca098981131a4a244ab88c1277a4e9c3cb852d0fbe159c1bf9234975317dc9b949e98f16186c2dd46a983e212aca68451f8a3e27a4569887d1571147e4f4851f0c951a86214931c8c975bc443e889119b117ce0bd93c28a3f27a4b7796472d661aa4412851f194e1a6cab092df1076108c3fc931d2e15147e114825513d25bfc97a96472d66531434781952dde1b843258c93198210e42f9852f0d422f4428f8cc902f6508a350c68f032a12fc07096228a3f1a5ca62861f019a1b841d186a10416147a350c1f1044a063cb3e8b9125362ea41c690d28c9721f463a864b18fa05ec7dc86a08c9721f42f996e1177a1a5c7dc86a102ee147e32596df0a3e2024b6756e18d1e065426b96e0ad9f187c1d195710fbd1a862f9868f032a06dc46688d112ae26149b586a30d42494c43295928d53591c4f496b304520954b7796cf0d52329cb8487f9263a5584b85cc7d10fa3322ab0d56104163a7ab84c44d0a551aa6b7f92f50d525c2297ad4c50c3e07c437092f4ae135b3c3478195037601bcb83cb6310fa2e42b7fc9eb247321f44fd46a991a2261446692890d52324c6158cc1247a17cc351936a8d534a2434781950dd221f463a8c150a5e207491c86a912dd329e62e887d194d5b3e21c842918295ace647887d19b555860f8861b1d3e3b14b5981870d92)) (q (ReplayFast.packedGroup 6 0x11cc42a419ba046060611382a880cf1f9c38f84fd04b200c40b38639030225c446288cb070a4a740b284a50df6250c2c082b3077a066c13a881f0a6209a4464880308ba1a4403385fd0e8a153c4a3891910620fea154c2cd2ea65d44bab871b1aa6354482a8259059e421c81a8215043600f47ee939901ae515400e90992bba5d6c9e690712122059c3f383db09fa1c7c31c8031030223144658165128616041df88c91006425415487450df51c6e16682dd05a6408c6a1904f1a8200f410a821b01ae3f349cc801d28aa577482b871b2eb6412c3ca83db0ef250145f9872b0c724142badc4732eb31fd41e647959f9a577482b8795279a4142babd7532ea2412483282d7204a099c82e47958c7200c43ca575588e60f323cac1670fce0f6c3ca5753aea60b7c16c9048aea741541689064aea33bc477f82d31ddd5d3e93c93408c9f4a643275253896a07a4929574dab761492b38c3552ce1552635786e6971f55245c753a38d364e8aba5c6df043d25264a4808d0066087aba2d745281d5236022948cae934dec34156ef83161a640f0569b8a5e15b4b4d8590ab9b14bc2fa85ca92b325644ad8751123a4c9431f54ab8ada5732628d4ab18a10a8e13982a297db5bbc5f64905920a257aba3cd15043d51a60f586e128d2087c06a84ac9807300cb77d6ef17fa21c45f34c0397fe300c4448beca6770144019933aae8b258c4ab9358ae8713749ca5741872a04b29c6c5f527195cfe3cc86e6a65b0e3c996567d833e09446dd967d26255cf627d8ecb25e1494e21c817b24a51d963b2857aae771bf440a883aac9b1a6c99f52ed8d3e02f406393ed00fa4c4c963819d25d94fb69b081e2a4fb033437081eb27a2087a4b4d3ed2c9a56ea4a6c5090bf2503c4b4896d129a225493e854cae731a6c2b356578dc2595ab9bc6e12d1216f2a3fd47f29055cd63949612ae67098c12f8416ae6321e44368b828ed71c643b5572fa1520a6488e572d849a49c213cc27929da1d22b95c549222d5ca62fc941286930e241a4572780b60d8414253b583424ed23ffd2930ec233bc16447fb8ffe1feab92c63307995c8e02a8d1eaccb067c121565783e259925d7c0cb06292cae0c480c7043d2bde0f8965695eb1ffc57a47fb8ff62bda591c0ab02111ffe3ff8b2b10022c823ffc7fd0ffe2c8a57dcef1022638d2579c10706ed2b9e36d95cc915b2ebc4568afb09662b9a456c4b109722ba205dc8ad017527662a480b88ff71fec57949d783d627644eb9264ae43068473e4baf896a2eba647c28b038e2d1263dc2d9216529a62a08682947329a451c897097cb2f946478c7b10022fa22a0c55700ae15025d8cbb315d6131c5d8571f8ec617442bd4a398ff628e2b8ec1f108fa4a0ab8dc7f912c95c662789080ae2f433488282d3217126a67f489a921f55c561ec92f4ae2743b41ea90de8aa314242a857118f464fbab87c07d0112071c9c0570d83ae071434156ff839a5bfab85c1f108ee4a0ab80c2fd2b315bfe01a81392bed1f96b05840b0fc929ae23783cc835300ec0d44a678346106a522c7791ed925c65228a67111229aa32dc8db11be25c44ae865b0b994e1e9c38710ade3018414456b7897213ec76596b6acc3137cb30526383420204931536d884a23849b64fdf8f0e1c4255fd24d2d4125d627e897494a3579c32892f70b621a549dd4a1994323f5484583e120e9286650c8fd307be3f7a50cc3dd07c641fa501ca03143201bc0348a509407280c55f56eb8b06151c2874bf98c722fe2306c7b50c192f2e7c2902d0672408a306c5c30c192e1e1ed9038911b353c6a6868290e7170c4328bca821b2e1c446810d111621cc64356e785fa4afa158c75705615b8e005826cadc320f4145805f0d054de69bc84e8aae755cc52356df98b217d463856cf802a003404750ebad9e43ac88483db21bd43ae1eb83e321d55b3e7f38feb07b23fdaa5dc015001a022aa5cd4bb29720b8416b8f06ad7757dc02882afa6ce041a002c8ed11f209e400282aead6f0384b5ac19904655ace369860126d51f763d587dcad630144a36567d827659de0f98242acd7093c93856618356040cb1ec1eb049532fe06e8cbf2c794fc69cf940e900b05ec9cf93b08deb077c9f881da831b1a64b26825327da06320bfc1670c721f9c0bf86f51009592e29b85648027008400980d6ac47007c00880d699af1c9c9dd4ccb8aea17a2644c017003a04225c3cb87191221ec4488cd29913332c43e8cd6821b0434446c877111a223c6674b879912320a5c0cb8716be2e044468b7e971b00345c6519f87ae467a5c3cb87111622045c45607907a15925c6c0a92e052e1e5c38885171956960c581daaac35574b055519915e1592a81c0a90595536ea55812aa98b1c642a4800129b6143aa40c6f3062e4a6a381c25d0e0609b2a3ec0a9058551863f783c8a8930334b3b456f8dc215bc3089660a7db094c9f641a9841206a2a13c04b004e044c03a540b8e2a1cd42a587c30e954f7638c88690a1e24f447353d383a6022a940d3d306364a0418853d380821bcc13683170dfe02a41b282caa6e7047c71d451d8d2a147299dc131013e022c011946103e656d2986c76905914bd6875910907a243ea974c43912d548d639e8363246a509a326c6990dba5204326434984e60d22922c7610eba122291ac0150511) (q (ReplayFast.packedGroup 6 0x40dca9383a7080a05140a690291c6240c42b1845f85422d9a0bcc1690a0e0e9c0a2814d2062158c2c18bc082d305a40b08f85013a1c743ab831d06a60d5c81690370f6612942c4857f02f208547e490370e6240b40b48d391a7a141c27e82590a22232431b8c6f09fe26544bb86fb08be21343cd44ffa06e1cc43a3882d1021117e12c929d12ee1bec159879b08ba117c43386b0894b1c74252850e87772a1c0b282d91dd604ac810871d0afa0eec18e835306ae40b481b84a502d2143a252c75702f305e449d43bb82ca0b3416c8eeb019a0e9a0bcc9770f7105860998355074d04ae0b282d90eae0b4c12c873502f20584718829902562a6c94582a7066e0ccc03b416182f21cd40b282d91dd62a1c1668145077640a40a283a707f23e1418e83b1006629041388d3f1a761c743ab821b042a49c47e481610afa160c06b939920625b3c3e9855d0aae0df43418409086b11b42724161809e027427e825912ea143c3f1893b11e6129413e816102ce409c1f683ca87f300cc0a2809f1a2a0d7451d96b901ad0eee16c8eeb00661cd428382cd08460a5c095928b1f0a027c68a80512bee035c34e8215251e183c083417982ca0b647758a8702d300c410a8fc882571c7447388c511d901de38e84fd009a0fe44ca8997133623cc37d84a5127a229ca80862b2dd61dac288807700ea065c1dd881b0eea15fc3458179025622e445f895702d2172435284ff0cc90fe6026871d09fa1d343a5940b0eea1dac4ba893b1286206447984a51152540403b8075032e0eec21a812b07f2247445e4a9b8e6a1524015871d27ba21a43ba94ee950f1dbc6a188a08c9300f415641658ede0b348118bf1150e413456690511536408c166858120ae1c742a1929b04ce4afc005800f008200dc77786fd0e023f34719858d20a618e4464893b11e605945f790570c920a6481d828b07da0ffca99904a8c932d043248b42950f2b3454d9023059a108c2c090572536010401b8fcd1c66562c82983e1054206c45434d43859a2fc6a538274919300c44644acda0462b1616692989537414c81182cd088e2b147199023059a4a6482885491f9a529c777858d102e24ec479929b001e1cbc95f90570e0218e454d8acd17df0f6c82583cb07da0ffc81d827b809a1cd414c827a959b2fc45f786dd29192a6e7e68e33209a076c0d883e115352b168118a5f859a5662520c053038e022a51dc3592d7528e62ac974d011928be23984ac9197250c4548076918b24f44bc850f0eea1d2a13ac2751dea3bbc16b8efe9143408c81a82d72055200e39a827880930734229400180020122348ca2f08d721f451d400180020b343a295991c860b6471940498002019c1df8e31204640cc16682d9206a01243489030855300e49fe41818e1a1c8425688150dbe07c4967404985b240d416687910fa240dc3ac809b074e0c7402481171f0a0d6481687b913564b2c9d582b280930b3469f8d3b016606042c2902f0072012422486df276e087a0c0ca5f1482222452d400180ce0b3403282a9077e200c16c903520661e443ea90310242152c000902908d640bc2b1818088d740cc16c9035059a1e443e890370e621ec469f8d3b0e461e4c386875d009211ac4cb883120724edc4cc48318e2e20bc3a3446b859a0b6481a8d3b1a7e012439187930eba1c343c887d1206e1f5404d846b0d76266481c86df2c9e28e4b9c869b0c8b19f441d446ba59634fc69d92cf095a1d6422a846b0566029e19d902c80931c8c3c995c90c8a081496740018a9604843c887b11a7e34ec013883505421d3c4cb899b127a229c03a8001284e012402681b11f0a40847e4825f106240bc2808723008657243c980a70c8a4b3a418c0270b0a1daa401c2a920451e5641d882510420f2a348c7d50f210efe81182d520550aa616682a904ea584491682a98d220aa41df8067077a200c3ca481f8e1a20523cac2cd0e5e0b647ee96172122019484c863912e21e5405a94650d3607745b7806915891a461de881f209a0efcb0b905100ca0b347e681db03621cbc3489056903f207c1df961720a2009c03382cd2dce4a6c37e87250e520ef41d3800b20a6415482b8fcd063a15242c6863917e64f741ed903b1142412a40fc275059a02ccb08821c90071c94b7342a985521d1616694988d2318e44b880b515890aa603383bf0e8a0194348872b077a0aa422992dd0d3a1e5416c8fcd20ae414c82886390b1a152464a4795a13242442988fdd0c72325405a8970855301940ed82a905b23f3482b9053209a06c441983e115410aa60ed82a9213257cc8488fdd0c722b323a2c2750e371ca4b7343bf8b020efa348d6e704e91606394854f859a4afa298d0950a9242421dfd5dd077b0104156c2cd25350aa684c93d5212909d613a905505aa421a13ac2e105b2413a0c0c585149d019e033818103360b34a4c82a883373bac168902283030aa416694992049019e15482cd030234fc0cd8d3b04ea086c1038067055909d681282cf2055019e69d821b042a3f24391902f204a0b343c882152bce1c8c39087130e0240cc81c8c6f12e20e3c13a8e310066035c9cc8067003a0f6cbaa902684eb00c43d88549119225044cd944480cf0b3410a95e70e461c84637897120721e4438086ff01ae4e6404b809f1f0a047481887cf206e1d64033902704d3) (ReplayFast.packedGroup 6 0x303a439c8231085219e3f094030fbd21360cb89b490634b641bc481b9232490240cd4cf2825198e36986628ed700ac3b547f1900205ec9d884291f11172e035852f01be17d4096932b0b951dee03792e08e9b44e47db833522c91cce34f844c8df318d431786c7254d1bd6037864c8d631014a9346a5806a0642348c0430a4919360bd93f0849309245cc4641839a162c2b24637833e093493881eb2e8e07722f0c6dd0bc118ae99189210c59183e0e881c10d05170630a93ee8b1318049ff457fa52206e2289c72f291a4a6a288c68f00d20e242fb80df025a22e445f8957130e525a280c68b24a510d61da891a87774cac096425b89f64b8ca094249974a22244388ba682d31b4c377416583324e9203bc5432c9e561a039c467079101c638c85450f76143cb5e8746800f096415988f5121a2644003825a80532ce45998889166d000e166876f02ca0b4c16c8077000601cc69d8d3f114240947759029205e086c10382151f9212b4014846d08ce10d48138145019a0f4c71881db03622a743bc8aa280531dbc03988a1059a12b422a816505b23bac00182d3204a40a403b902f042a3f24103821b1a7e34ec3ab824908e610d40888145026638c47c28bcb009606c4014809d056623d40b488a500e10926039902d0ede22840b282d91dd6000c81482151f92409c1e984ef17d908ae2f2887282d30a8481941678e6a0a5c027833504f1038e1ab950680e7000c03b816505b20b4c0398ac520c23be483c82cd007a515484982151fb20f8484788332e0238fc0ed81b10a562a82039c07702ca0b5c3b782cd04ea524c841400380ee059416c82d305ae1dbc166800311424a6484140038006099c94c8ef880070eec38a87571a7634fc8128eeb205e00fc03980032062169406b821b003a025c04f80a11f0a059c1d883a70f621f4c18e90370e62038c81683532042013c28882990a8609e49bb94bc82cf40c4718855902d1038e3dc89ab25960acc22a845d2eb2409a001c073007e34fc69d80031c622904071902100aa505c04781d90aaa0586341840d2c3d038e1d383f91f0a0ec401f8a410f8617ac69f8d3b0e2a1d5c3b780e3133e26540b0854301265b3c04781d901ae0064b90821b040e15f421a877b0fe21f5c28095710e4e216481c4161809e1cd404e831d0a02058413e88e711da4b2c49582b32a3a40dc1ad902d1062117481c90270e4e098c3f7957082c31cd43a3882d07da113a071cf85009e1cd404e831d11e64a744bb827d0566038ca8e903681c711541ad902d0492132426384b11629000e3e18073007e34fc69d87150eae152c0018f85013e035c10d82070afa10d407181612042059ca059037132a265c3b188f312f621a43bd8333205a216423695fb2071059e398874b132a23cc19b886881c70a640b090208007019406c809d0096046c00140738e2a1d5c0888145026605347188f852062027402587c30007000c81b833d0b86492427f80e4800738c47c2854b0a224084025809d1a7234f469f8d3b08460d5c39e952705120fb420683ff081610140309027205a2f2c341845d0d0a0acc47a88f7121a13ac45288b501ca038c2e0822b0a261be4399825b12de000c0b388cd036e01ca289c03f0e8e20c441690390e4e19042298215281214a2288c73505321d2ca76928a89ff24ac45b445fad4609f221ac03f12524e6203bc16505b22a1c03b83bba066099c77e412ba796586a03bca8702ca0b6416982cd00ee150c2a48545077604ac0b4c16904ce4a6c01b8dfc82d334ec69f90251dd638c4818816900660ec41d380932d9e023c68a8a410fa6076406b80552e5a0df4b90859b0b52081c20484350d9d0eee1dd8457842a3baa1ddc3bb042a3bc21ddd701042a37f20bcc69925e504ae03b8549150e0594169812b1f923884b808fce8257059416c812b1dd601dc2a48e310a8a0b4c8128169205240c469f8d3b0062150c5438507059a05e422b83bb07a6409c3f7845f102213fc891939089ff38c4326809288bf1fbc019821b040e117c2cd86cf08e60f341e4801724f6023222fc03301ae4e4400e927b165d0eee16c85450a920b4c3ab845f077512969f191d688bf0b641698eeb204a05a422f9413131a2304097869088bf2ff45f3887117fd115e41a902887773bac2a48e310066151481281690a860eec049869f0de90eee2a285490e3a28dc0978bfb117e261c37186d50da652b422b851282f33bac81c8c6f077504ae03b8549150e141c0b282d905a616040bc8639025605e4b808dfd1c720eee41983e1077614ac5fb43bb843619420bcd0672e0239120b4c145029a390203bca8702ca0b641698077204a04ae1338ef080ef2a1c095826702ca2a1c0958077063a1c7416c8757059a160494d97011e0601046fe8edb119224ec479897710d23bb41a983571dee1ee4780407785b20b3403b826725365c0495f800b1bfa1bf41448eed02830a6454d40778a0e1dbc166807704ce16e41d3861f075101de15382d90eae0b4c12c82cd04ce05a41d383a902823bb439a8335066e3b3c09c8dfd00560a6403b414182d23bdc0a08ecf067a3c0439e87d32aa60a220a0c5072a3e04e40a084051bfa158c77d845f1de505a6199833b06723bb478094e91d9d04ae543850702ca0b641668eeb025640840b08f85077605a40bc833d1796))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad436188af0b7a12545fa4a039aae0f5c1ec8d292e6a369a318cd570e5e0c046d182fd1b32365c5018da707be21845a48d970c62338c1508da09407355c39782ff05fa1b1c35a973504491cbe6ab872f1b4e280c2238d56940736846948d572532367431c863119c619c433a86670a92159450181dd1642529c67d4b218c5e2e8436186b501662c8464a85b70b7a054c3ea83b0964302d41298970940719c433386310aca338c6ce85490d8618bc35a8a031a8205240a98cfb1b3e16dc2c28c948c63355c12e86c30c5e19cc35a866725ea365c31892a719f62c846948b7b2a864a6439287291b4221046ce85bd1b46369c41986390b1a32aa5bdc6311aae2c8412e92a70d8e1ad49704b218c62014409c93e91a8118c66ab95991aae18c4b9a8da725ea365c361862f0d6a0bfc17e83011b32368c1ef886125ba368c67d86c30d6a36742de858d17e918c66ab86c70d6a4b8c6948d0f25ea365c6ab803704ba1b1c36186310c5e18d433886730cea199caa192990dfa1ca46d08d9d1b4e210431c883316f60a5c6c3805501c64ae468880230bd256cc1a980b1196e050c125897101ba2c8297acd572b32355c96c86c70d6a4b8e17f92e185fa089296ed617257615642dd52d9806e18bc31a81cd032132e639a8cb8a59700e422452b98c6218d412f805500461b1c3619417011604e405852b58c5e18d4352c1cd0d4943ee43590faa097152482552a999320c5618a8248968f368421186730cce369c4208833168d4a9e01986310c6a027cb40528b8cce57a2306c11b0b0618323ced6a30f39494e128815aa49323ac45a80e4a2c70b3c7b64f2da2c6492479682d71e89492617082d922c9458e7a6916d05aa46ca7a1d1631e860b448bc51a7a2c6469a916d22d05be0b44861522d9e3246961698f069bd34af4b9a92f299a316346f44c998e42307a221c443168d2a8e2c38dec8c17181c3058c9890eb18bcaec486b905a2a8c668887510d5464e3449310a1f7334487d508f827a08ec8478254a28f2c54587886f1625423e847823b06b213a499890fb2c8e321c435c86b190943ee64896e91905425637093da8c07425430185ff14a54256527860b192d424610986cea11f04f411d908f04a9176e37586710bb61b3a847c359047613a49988cd1954621f443b887119a13fde054810495cf17f45734a7d90e229f24d4c9a91fee464c7f5507198b2142463c4b6796ce5c4c97a4b67ae2a2d9a7fbc9a923260f7c7fb4fd9a5a6268a4b0c82509d111ee23e847a8c1b3f642a392a912c21832830d5b71e8d414e78690cb05a242da0cdc19b20492f265e480db2d8541469fb883a976322b45d8504b80564f7281dc02b29892e3604f8b8c97ef1b6c5fb45898da61622452c5f511493f6638e96ea9f7313dcb8c4b2b84a62caa767c14f27a5008631a8ece803f008400f49c185b22702358c36d0d6101ce1fe80729f1309349da4f0382625872780c5752e21232638f88c89dfb00dc653464b86ce192a77dc0372bbd3be617c968a9db702bcb24453d815e14f2676c6dd19d92e661c58385173126fe12789be9d9f19d4ad54ea18dae4e0a00fc01f256927063ab89c0888b033cb4b4441888a1102746c6dd2d0939ae26195369ccb208c8eb4e63917222fc944898712e5314662886e29c830a0420f4e3f90a24f3a639cc7306360922719c6e10dbe225a327c72f0c9d37f604d80ba81c701540714d53807e09ac2d8947727f911c61b794e882e711c40b992a29aa3393c87a82992141350e16f8eea9a7b1b74b624b7f96fe5cc45c24d39a152434c149911c993b03cca3e4295852a3274731829d053639aa64ec2951cca44dc14f9146852b0a5464e829105263a8264ec2951d060a648d24295851e0a5c14a8e8c991b323464e828f052e4352646d0a1213a0a748554c5f87e64372607c6ed0d9e19d41224bfd8ec2383240fc6ff103d2fee7f28edd1fea0b7c124456984c2003401080a90ad1091e95f929b0dfe003416441f5a8fa0b0c0fa82469403280450285fd15812fde2f894aa97e31a7404381dc920f0da4a7943998732241c13b4bef849e4b5a5f6c69b0ac927f636e88d893db27f44f64be780d25d025e5c69529112f060d5963c8b93037c2e44ba781be5b525a0cb41293a0f546464929849e2e6c4949270974b52e41244b67a1ba4bd41ef971293e3081495c49ed93e227b24fac9f513cd27c643789f093eb27d44fec87d111227f24fcc10924e127d64fa89f882d317bc0b449f590fa21c44fa4b4383e213925a0d49d1fee0f4c87d4acd8d8a1afc34147a1810a057a3cfc76129c51bbea6d86ee8def1e7c37b87a095472a8ca4a8cd2954753fc6498881190d2a763c495ce95370d5494b4a878f7224ac47c4a3b8e2e1524464496f8e52316a4a3c6e1044515fe344857f281d248608a8dfc9187577c41d45c78a5e14242b69695265e171a332c6e50bda14bc31486d70a12230c4b7866512a6251c4ae8920946f51ac13649b5a8760b1c38683ca8a33159c2b185190a0526ae91f924d01152436035890c9323093c977497b8d2e4ab24bac0d92641250e0cf972c925303cc2714921ad2a0194b4d491b903a134c9c2490d8872193247bc43902f64ca247ad48b28a9231621296b6917b19f441093969027204c62f48a9869e51f20f2c1e50919229606e8fb91752) (ReplayFast.packedGroup 6 0xb6c78e53839fca0f8c86d52cba59644020ecc1d92e1d4c4676e93111fc94d8e044869d2b824d8a85ad49b216932e67be83db1ea90e768d3938286530a4c194839d19714ede026873528b91c5e38b882f04f10cc68c283311f614ed635b86bb01614ebe7078374a59742fc16790d2a32740ac81282cf2045460e12490c3ae2e460c16782dd2185460e86b82d721653cb67968248a2c7383c3ef46458cd619127d6d2cb0abd15fe0bd857e9e531b5c8c94e1f8bde34e2707c9f52ae1380670082930522383a700ce01053e3ca270bce1f1f5a0a7c70b4e1f85260a4470f4f339c0a3c8414c8f4a9e5b3cb4799918305a2458a8c1cf3323060b6c79e4f3385ba0b7c1698f32a7570ca489753a587c240e29ccc037295d48b6001907ca0ab000c82a4d43a04a350c81a4da7a45a369a9cbc2c328fa4e2e0568242a70b0b7c8b053839ffe45be7fd82df1dbd3cfe8b78f3f05be46428d3d1a705a20b6480551a79dc20b4c7744f439e86469a47ac8f525e5369e6d38c7b98f63c22997cf1d05a2431a995c825083d4ca698686cea647432ca6b8fe4a0ff2cec83f531185a23f8a97ac72928094b8e33a867308354b8687083d31fd94b7628485f92789497e1e48bab0e1a0074164507f82e61b3a839c56d1d4141ae1bf812502323b62834c3ef20d93f4e15a82489fa340cc14c8e3094330f7c50c8b7f15922e2250cca1907bf3f4c834906b1fa20f7c813973520e541a61ea83d107a6422c81597351fa93f4e83a906920520f5c1ec8fd32e6a41fa7e8d06920d60f747e84b8b81f6497a518c483146212225c4d02b20520f747e44b7fa05640e41ef902894332cc450c92a3001e577a598c0412c1a1c041364ad796fe2e244378b8a95ab2b5c56a8b30a5b3020c0ed52b98dba1a5c97950d5a1ea0a6c86a503b91122b6a80ac6dd27e93ace1e494610fe6331a6fbc1eb268937c60cf824d03b9369e91690d69b470b1c29e82c503f61b3a242c4852c053016ba997509763408481683f3204d22b64568bb1180a13142688b04980b301457e4da1a22242ec16c8f109b3f3c3416c90b69b3b082c8ee4d998bba092a31bc69f0c6d365e0d584df27b13656339876325d5364e349894b11a24ebc2a645d986d201442ec813b1aad361e3d995229aef1c74017850e9aaf02a408445678fa6159a64dc2d51acd325e62a8c9710fa326a6a0c84321f5228e01388a29a53307c41d4d0f8d2e14a267dc003206933a634b868286171c94185818299c7421c42c908a99a33acc42c8eae97e75cd45f94cab99562d9a65bc697101620ea655c1cb21d5325633788429843003c047479b874a09223a4c7150eaa1d24aa0879a84f3013c39a832904f12fe698981dc8ffb1ff44008c2097e722bc394880e961312fc2598b0897c30cd419e915697bf0c445d0d45904912e7e1ca8b3896f70c4cb8b824896df05ec80a4b699d0a0a648d84b49835603cc1254b47a29a46ac14991fc967718d4b92489b8d3e226a378c6f119a237c2590c36528f92b5659d84d515a92a8e0e98092953315649c54a07940e37ca51acd371bf218e46f64a079bf220cc6e74a0385f209224d2c2f50491250666f829f1aed23e64308df6902f0a4c65c42f185e20922397c62f0ce2199c224964f0072159a378c585154518c6202836b2a3d12563ac84950f7a1cc447c892b0f351876185824889e721846744495864a53ea0d8cd57036200dc24a8d930d8618cc31786350d6a36843188d9d09e633ec77d8da70c3a4ad469486f30c72368c2de858d16de2fcc14983db1b0e36541ff83ca8c3b18746ab81b11df6369c6d08d97106612546c9829d0cce19cc42084f319f618c46ce86c30d6a1c946d185bd0b1a2dca30ecd57036200dc13641b1836212546c98d5719c618740d78da10e5e0a7c279830b19f6368c08f86f1115e3672378c58d207518766ab81b119c612546c98da1053e13cc67d811f0e5e0b341858da30e2a1f1430e8d9d0a92205c2c68941134a266c378874a8c3b355c361862f0c6a1ad4b0b92bb008a16ec0c8861b0c3a34a45038a3502f625c2397cda109e6355c67186710cce4a646ce85650a92280c64c96111b4e1cbc6944a039b3a33ec24a8d930d861ad46d185bd05be2e7a397cce31aae4a646ce8549092a364c14f862f0c722da2279cd5704ce06c21ccc191051f082c0f14137826e57da0d8cd99092a355c36386c50c6618d4397848909160f2c1f6840f07fa361c0d88b7b1b3218d431986c50d8e1cbc24583cb07da12241fe840f1b0e2c840d8c4951b26365c279828f1aae09741138da305ba06c49538da11a1e1f1439a8329073106c66ab803d092a364c6cb84f30c5e18d46718a03032234a40d883dd1531280e33a866703c208240f1472f8c6618d41e68d951b32280c3198635079a36545a48cfb168e338c24a8d931b420a7c3974b479b32355c113803d14062e846cb84951b26368414e8d572bbe2d1a5d0cda31b32355c3178efb25b222bc6d38d291b3a21845fc4b49816612546ab8b4916f70104b818446969302cc59fc6c716431ad4112472f9b4201946ab86710cce22bc6ce85650a922cfa318c8af1aad12566ab872f05fa1b1c36286330c6a18c424a83cd07960ff424444959aae1cbc17e8d991b2a280c36286c709160c046d182ff19f61b0c35a88af1b3a16f42c68bdf17c2)) (q (ReplayFast.packedGroup 6 0x530252ac75b0fbd1036206868282c3290404785570aba05822ffc5ff0c1718043054005863e1cd43a58979000904d609a94910c4d205e39283012a85143e04c850e8c4b1f3c312450f822e02e205dc02f0176143a302c099102e013c92445ff8c0a17fc52a4a5d8126293e0e981cd043902e62a285850e3202e24ecc7150b1a2762302ca5d0c0a293a5ecc7232775243e6088bbb04e62d7a216c90f085a2f62b46c68b11ed19963448664a0e341c4632568bac6a321c26a8c10ad031bfcb094c07859a035a586c0692d012b2e01995f6812b1a6c04a43b1859a0ec2563c7692a05289e15b93b48bf717ec52d44b1980e31342588c2693ff27fc558806d1519283e5078a2701b603845214a0f941e2c3406f8aea95832b1c5658ac0ad0b18849b18a8ead0301ac5b5567f80de294ab34ca0500da2b02a25c17b0d16512ab2cc761113e33bc16556399d2e1b3ab19c4cf098630e2b0ec1e92c71116644f8458ac371da442a56038006421aaf9d599253601040ed55e9871e4092720c8291c81319e63387730eea31aa633cc8b0ef2319aaeec55310894dce9b98ef4a7f715ac9fd55d9abae285c0378a3eabaf01ac0348b56ab9f152c8d74bada1120cdc8274af993ba575a572cbad15f2130457254b9ac6652e45934d998dda3662ae6c0892d190e561ca8a70a8173a140898fb6a80f0b34168902b280e3bd259bc383072228a218dd3fd06352aa62c6908287172cdc514838b070e286a553c3a5019e59fa0aecaa70a122aa205fc0bf02b90c0e1818248a34b0e0cb5b4c5180d601b454b4a8b80d601b45454af58c0e314238fc6c30e3d1fee3fd8af482ff00c40bf4cad904a32b26cfc1031b3d361e38a8d8698f7469463d460d805618328d2c2df2349193e223864e9c2b1eec70a46f98d6a1be2640cccd190137de14c940a9aef093c6fb4c958b1a35da5a4c4df16912ff63408c9485f30be45fe551d8602526200fc015003d3c0630a8f00933332644cc4435898e10d203bc57d00ed4e6eb4c939a917b208c45e464183a219024a6c68712994bb612992eca4fb12acb85471f8d6e5c7a0bfc71f02fd385619e951c95f7152cb9547fb905a1fea490c24d24f920c670a8afb023224821bdce0f06f620c2ae1cb45275d57061d09658ab7310e40d9543b8f3250eaadbc38b17c556ce9b88bf8857b1e8c15e8574ab571bac41496a8ab17175c3414bf9833e09446dd8bf8a6db12ec9b65587a4d207943884955a67210e4470458f92aa163a5ecc43917b155c6444887d14fd554ea568a729063383c41855418d2e20eaa9bd4fb271721f49c554fba97a2c9aa77d3132d5907e624181f9091151aea7d94eea70f0d8c3d74b9f87162e7a4d5c62f13550e561ca8b8299db07dc3768ceca7031e649c04ced904a51aa36ec62f19da1b749349386aa672d14b49552380ca50c2a82c61b2cd153fe39d8682a9e74c7c429926925d65aa220dc8250d2e18bca79841aa9f721c46248cc2a5a318bcb4892d0a9e71f9421054ef98923312a76c0450ac5288694c8a20a9d3097c13083728f1f4b3c3c754db8b72535e3c582488b8f1a242f685c6a8df27d4a37481b886e206a8f2c4f923c9533e54e8c36a98b208c4108a9ca69b1fe49a6538b91122cb2277c4ef271552f64388b24a97313042618aec980f12f425b8c06a95b21c453854ab911229fa5cac5fd19612cde1ca838b166d2896512838b07222e52512ca25070628b2a4ed49d10e221f4658549d9966222465a549b984e2e141398bcea92f19bc340883aa9271a6cabe548d90e25222615cc2b10e221f4612548990fa2b3a615cc2b1112309aa3ecad311122b42a3bc38d170951ae99085db0d05299e4128a66a8bb12f45f15445834201f40f1539d89be06ac12245178b7216ec28b939c999f1a0c5a296f0999b5414666888910e2333a277c4f909de417a9c5d05b09e241da137c26f058d422e92383ca9fab3f54841863921154be67db92f922c9495e92b890727154e0606f8348a3073f4482045a98b3616a43675075802e06749c049b1936241d2189c3132c4a0c5a555c31323052a7e6d38314936313e482e40718e6201c2487ca9f084a2aaa40dc38d09f50c1618282488cb31b1c1214657876a26c41f4890f0cb2195c40d5145ac164512a1dc0df2b99253e0cf9742913b22744a745758aea1db28aec27322b950be29b87aea84f1e243f0540f887a50baa01c52b104220529ffc6b90d9216da9fac61f0f161f820fdc11f20b50306060857303f603acb7a4fdf8f063f7a9e0c5a5063532a6081837898c732a46314cad8346112cadc4ca9995222246564591ac864f042c8481386d64a5a20ad12122060b8478b44138826105440953f188ee11d46f4cedb0d9d2c8ea458de92bbe570a2edc05d0ce21b3c2ed8b22a7df0f2c87549a18f4e26829f1c0370de54b969728e50a7bb2b449edc871159d2a4e5498442a7b300ec01a8156a7ab0b6475153d39d4a0a648a54d9f89ba1eaca3d4d41aa1635045c8887d17053506438888917092a266a08439084a2a226a0cb4b08522a325c7cabb2dda2ad2550cc4918f12a4e2208439086e2a4a43bc877171d27de12780f524e219bc34081ab033e11346a049f39b3e43da4f2c9f313ee21c44f2444388822a842218be8a79f5a9c5b04877911e21dc5c253cd8d76122a9e2d10921b6) (q (ReplayFast.packedGroup 6 0x9e65bd910321fe4e1ca6f8719214609e47cf446b88d628ca504ca0911122812505c69b065a0114554438b941628244378a048233046418b8c7321f65aa43f0838b2cb652744578615270e1a6c3b38a9715521ebc1b38c7709e2344c7e1950a95531a6cb25803706592a5e3b383690bb2592c3d7438bad5243ec08c87e1062e31cc3d892bd2dda0e2c0888619293a4e1c5548bc306ce31dc2788b4724123d9c16f8a9698ef47e48ff858d1ec92f0e9c387670f5e1bf413782cd152e2d1ca358509187e2dac1c38bc2968f5c2c2848aa0952f2d1c903438b98e65bb463992bd0fc25274311948f0f562a5c1c5888910fa2e7c53f4aa9827e3bd45549086979755bc63b4b479f7e53748a74a97ae162a84689850914af3d9c08a8fbe93db344cab8955293b71ca46ca411982321f82252cd1315425c2c2fe9410826b376c6eb85831ba90466b5490fb023200f490a96a9026a43ec08c803d094a4a6c34d81192db627d43d2825d062614ac41d86730cf219f441292eb0e562f2c2b2844d02c207340e9971f152d1296b5484a502690ad6b8a852a826b5aa487d8119056a04d434d8615007a0cb44cec7af0dfe09b23d1c6ed2e910ad615a80cb0296580c124432dabbe44f209ad6a921f6046415a803d026a188c37585d10f4e1e8c19680d7002a267414493ab00512676124899d0bab0e3c689432d93ea046415a803d04ba030c196864b062614ac4ed8fb90baa344caeb93312a4e22b49d58b470051276e35893ab2e3e00a2325d37b24e10cb606189f502324af415a803d04ba08440ff820911b20cb432584e3104a0c4c41d96b72515192e53e82552662549c45693ab23fa45341498028865b27d495e825d26121ca4295832d0c964cc44a184e88c970954990844c865b29f424482550d8a1a7c0e987e5275600a453a8e9914ae2e7c5de42b585e6530a08cc7e102321eac5bd836706c61ea405189db0c960cb415a8fb92e3e542a196cb7b06ce1d9c12482c929620cb42788d12856b07fc10889f506d20d9c1b180a30ece098406882b514fa09549988b5713da02040e980230a5657ec0644b57aa2e374a4f6d331041207fc10889f513da071491d80232b6a032456ac7f5079127b629593a3139257b24edc14702965ae47dc950a8c970464252c7ab0c4504663f08b7b2986034406587672996028c25281190c2a1a6c3d7913d0dfa1ce439d864b0d661ad471986831482592a325c7670f5e1cec39c87090dfa1a6c0f8864b15ee19042c5844d102a592c6a589aa8c971d9c3d7873b0e721bf476d89f50d3609844f68ad50c96276c37695152662095256aca7d04aa4cc40e981c5183e5ae43418ad51ba529f69bd824a93db1ce437e93171aae176437682372c96279eb028896823312945bd94c301a2032c3b394cb0232084409a85d513ce024c520933126f1279eb5c8a7d29e11756a338fb91a26575c99895272e3e2b548404119894a2deca6180cb0c462deca6180d101961d9ca6581f101460984375948f0ba217544ed811915ee3ee44f38d132bae4cc40e692c72a4e56c208cc2090231276e6b3847a8233276c998959503a65ae401494f115aa04647de49db81260954b5c824b26f627b44ed44a596f61d9c25292df0c2a26c639c87ae894b14ac5bd94c30196335c5ab8211042e26c42528b8f0126576471d4b5796f61d9c31185d10dd6532c0f88b5708fa11ec94591e58ce6210a5abcb7b0ece188ca4e87a7291e1bac29594cb03e209848f289e713925cac5508bfd15ee519c5ab88252662107cb96d3510511575e5c780932bae38eab95d48f293a2a845fe963d04aa4cc45abd527191a2b545ab850923f15c96880811d1f3d59ce108967294f700541634a4994f62922b39d6732d4d3f0eb9281151f855c967b582931e493f0e7e182931f555c7e842829320815adeb07826ca7574eac7d8831f1f554eae19193aaad3710844138e0e865b31cc5bd8369056a5a6cb5b411982320cb47534d8f9b1e3aac08e8e1a94fb29f47c653878ece1cf49c3555f806e557ab78c9dd08395276a4e96f090ef21dc9e75719807a035494d5717ac26534453cc8af2d7d29de53c8a7710de29b221ac19908695c5641d882508995c4e9a894e4ae234d44045570f804e01d2b85cc3f18b15bd6444887d19695bc66358c6d10de3192b76c6970dbe2c8a52bcea919a2295a689cd1314955bae7048eaf0b1a3aa2796d6eb1c12045470d4317862e3cb2b75c119023e3b5ab74c11f1d6107b60f68190a3cb13c48f256e79df620ea90bc08f01261a7cb904e999d32334414f9216adab00f490ac0cb25353a666688859053e484a53ac29f0522454a440ca7714da220453a4ce38cd620ea54bcce31faa2df2548ca91161a01ac4378b6c95232a444378a969a6337746ea86391a6129f608c8e3a94f729f453d888f14e129f64418a7c9493292c5248881148d36966d28bbc85373a64756829b23cd3a6614f829d1d310cc6198832506463f128c0d181064a4852b62d33121f55b0e3bc8a7ea96b428ca5a9102ad7b050c815416180aa00cc0a38160ad73394414f9102ad6f57840198e50ad5b035412456a98fb232026c7c12502323f023cec7370f3a363ab53c21103fe1b3ab51c26124d24c32b4dc1191f3d03961a887672d2d012e025811b01c95a5e176941ea9231ca47075249839a) (ReplayFast.packedGroup 6 0x448c34f883d15421cac2b285090d921b2c5a38c3f091212c23bbc8970eed2a86a358aa0913348247b382d922f9225e5f096eb0532484c2c68f6a8eef44bc8aa8f250ea6453a2bbc0130abb007c06bc2ff294d02de76796028027007c3eb80130632035c44b82cd074a43ec5c58777016e2d3c688805526621bf43848093011615747628576816f276487d80b729e23c3c7cf81131ca102de8818f0f1bae35a46b39105220e3e7c728809902260a8401380b721da22c420289a72c16226441c8e3a9baf441c7cf834521f91ddea4e90fb2e4e016c94b94e7266220946ab86fd0eee185404985231b5f5bac548cd1929e22a446d24b8b93b22e2c37d90a29717428c4ec8b8b211e40aa5c5d0fd0682441a522cdaf214528e62f48622912f035c3eb83a702a640aa3bbc62f0d2e1f944214165850a0a1c00a955a81af0c641a683a10746092488291071e1e43f4432949d016a5b0a02fd4f11b4a02d45224013803e059402f87d7029a0e84abc8249063a1ec487d949d105a3b24009837d112e00cc06b808f0116025c2a193311286139422a910521461dc43bb91030e6a1d1c4ca90b9253a0aca44bcdd7293906a69f281a880271f5c0a683a11d9243ecabc8353002600cc51c94e5282e448c998828b0dfa1c2e3848577902a44f2009d0fb2af2588c00982490fae15dc34d870b04f24cc4b03828b107a00fc37e88231cca035c9328897003a18bc96d8a3116ae5c32385c9432c7a1a040d596f28aef43ec311870b04f24cc4145883d0dfa17a49dd85772b0206a2385d0fb248e58f463f96610cde19fc340821105162e2c41d870b19ae51cc0d44ec9a93a09241aa83f91baf441485187791b4a36be88182991ca12b765e48aee80bf007c3eb814d00be0e9a4f3d08f044106a6a4e81a924263abc9048549168e07e661f8dd710e2328a0d4d0ff0ef236ba02fc01f02ca1f5c87d81a900be04644ec405f818603440a6805f169e4cc4a0b405f93b22e9456e8d1b0d36279c9988943107a0a1c14284e90aca1c24411913d00be57b4566884503f22d5a4f3c9f513ce413c7c6833d2111279e0ff89e704a9346e31186eb1a324cc434f974d107a582c361872a9a3334641c5806f187e294a68cc06d00d230fcb344add93b2097c4fa94f11b4a36e430a8d190c962b747c64d198d3607fc4f3825515ba4cc468d8d192c15279e34d825f0dda29f49bd8e99107a0a1c14285650dfa208c4f34e99904a10144214db98c461bac54893310d3e20f4b104da5ae0e2e0a5d2ce731d620cf470d49d99b4a36e45e6887d17a106a63eb814d16f6030c06889f5035227648478bad174938ee42c91089b5f1f9c6eb4ce98c5e33a25f0d2071d520a648a74bad975a41025d2d1830051276651580291b4a276472e88652a5d28ae5d28a2b22ae0ccc8c24ba5a2f6480419b914c8353097c94b951f2ce2016c37e870903561bb40118635168a1a5c40a852b080a0ffc0d4937096f7345430a96b094570d0419d912e93b347f48a682991d4d226644c910282cb059400f472b8bd209665f6862282cb1f5c0a695ef007e00cc01d82ed06fe096418e834f069a0d2c882949d21f6092405180b30ef2059439586b71db623644ea89d882cb5274124877921f60a942f586b9261a236424089d90c2a1a6c2b294650cfa14b4b1e8421145629c465d8c85184a2c94b1a816494573124a09898311f60b8a4ecd49d1bae232687f87e7968e1424a35472b8fce188c34d85651ad21caa3f3c6eb0bd21cae33896a7210a410484181411c7509663eb814d04b11bee88383431f3d0c6618c8ba484cb59142c385831ecd096617683a6823304648ab912f067a3eaa08cc11917c20cdc7e24161a93a44042c190fe823346141a18fb0803f320487d801f2d521e945bd87ab13ea046486691b31b5e46c43f081611e8a0c5c51583690dc2186c30f8fb7115e27648d697370d3e2674b5f8e8503a609920b0c03d2c4a48548db852b007a46c438a89f50f6220b46d68daf1d32150c34d861b1076594c33e8821104a4bac8b2872b04b21d5c8d6856509fa058489c87350e8e26544cb86fb127a1f9c46491952466400a74cd7190c45007e00f8c8093b322bc04991ad1d0a267604c811313b1007eb548119003e43ea05dc58d0175007e4ce83171e8a1f8486691b31456184400f4a2ba93a163445791ac933b433401e87e12366267437080d5145609224cec03d1d32282c30a899c9d33527445796ed235a2d1cb12946b236e142442c8dd7987e32826e9d40b1e89352e08d8fb698ef07540e1868296f709741308b7a978700540068090973316347924b3790123b22554c80112e12a5e29c828894f30974a48452990ea14a239cc7090e725cea519c0cb0491276e384973a858b0b34162411982323202132c25d0a56276c4214119ad5243ec132811884f30954b0142658dc209e463983172d8e007c1b38369115e5cdcb5f826504df111c112426598e61f84457861f062e0adc137852b04ba1b8428297372e2e5afc13294d114fa28b60e5825484df5cd4a688a790439007e3b387af0dfa09bcb09801f0d520b2a515d4c321864b0494c86fd0dfe49643d7427981aa03344169719144a1eac12487b116f6537c1b394b109e2344cb92838f0b4a09e2514ca2d145621bc5144a25944a344c5cc8da4944b0924512887d166d)))) (q (q (ReplayFast.packedGroup 6 0x4be214dc29b236246841508e8495af5ae486649d7a35a15248d849cb9b1e275c74242659396099254bc577080a375a53dc6fd0dfe29ec1444a6fa9ca230a122c2452b7d297687d973903f117663f085d90fb128ae7968dd293af352c8d74835a2fe52dc7b44803906a200a4e5c9cb1ed2044c7e049cb8242046c76b49a380a639f23a6d3ab0e99267e5b4829305223ab24cad5b5262525fe525806d18b925de026970e924f4afc94d86ff1395222e34b869b2575201e35c8806910f1ae49d6487f8d764f823e3cb8b13b11d1e3a38ad68eef1a6cb9c92b7285d1d1ea7a888711222e0a304c6e12ce9180eb9a852a8a531a6c0494447a632520a146cd8d1b8e0fbc6de4279ab022052137c26f111621fc538426fadca29ba09ac6090c05007e0e38837267d004e6408279003e0a3409a801304de1d1c30f83a721f61b8445785bd2e6e1b2c1129735257214acb8b81cb0dfa5cb2146c0130dc204d4b6382790632007c1a587770c3e226430d87d3074e0b346a089d9088e165c14680392b8d0a362bb8dd7080a0a34aa787c7050a0a1caa281eb08fa002c37e8528888f1b842be85bd2e6e1b2c1129723088d226602d8d56888f35042bb81cb152238247568eb11d5e3aa470d8099005e111a3bbd6c7270e1f5a13cc01f04f21ddc174813500261b84137853d2d0d1dde13c826f003e04d400987470fa6276445781191456423cb9b4747915e16e2137c01f026a004c37083a1253216f4365826e8b7714ac87d4279826a0c6400986e12d8e007c3a382790c3616ec2dc87d70d861af436585710a7a088c11283a503524fa42aa855b00a626c43414279803e004c09a87470eee187c13c477786321b842dd86cb0a7a088c11283a5035207240494747826a0c64009801f07460d443eb861b04f335045228a5d112d04d600980d5019a007c3bb813506ae0e9a09ac8990026007c3bb87d301aa034c09a90fb0d364a645cb88c2826b004c06a801f0eee039485191030e6a04d444c8543019a034c37087b121f620b43a3899511e64a7413c44c78412228213cc2492146440c39a83a71a820c741ae835b148a225c7cf90fd1482441485c804f2c7a1d5c04e827d04f20acc1f6808103a607342638d1713ae08820fcc1f92e15226600980d301aa4a6c3bb801301aa007c06683a706ae03941248d41148a225c049910503a6000a3bbc0130eee20be30d87d68eef004c3eb85a501aa0334069857d0f62007c1d3831d0eee0d4cae3929b21fa440c87f8e510ed624ec4bb9107220a1d5439889268eef20bc00980d5019a034c3bb808f2536004c3eb85a50dc243ec34f91231a822a8444b81cd03a6088436386c12e4220dc7ea4897865a440a3bbc777002520be00980d5003e03341d389f504920314069882f04be0d4c1a5835504f207ac53e482f80260334049877781aa034c6a0929b14891576905914f06863efa252c5250a46002c37e8288888f4acc6c342659d56382408b8e1a80c32a5c3bb401380c2007c00987d30aba111c0718471115e09949068025241e3da47e0899d240909962b18265094a325c3bbd2070a963aa2252c56304ca2a5c64b44478aba018400f80130fa61ec422382cd05d20e9425280370eee4834907917f22a220bcaef9210905f1cd43ab8715105e2164925899f13464a74275897f0e8e3f042a192fe8eef5274457826584ca48241328b46894b22bc6a084a517c1111e2ae8061003e004c3bb84470ece0b1c006929a888f1ddc1d3929904921f4c44c8897029e111a44bcd41094b158c44b8c97152e12949064a978a8a151c7564777a5321ec418e8351293a3504acc87768abb157403044a5804a0a648a84061803e004c03087d32202527478785872209120e78781171f3d06a65228d40826b1c5488240b7839a475a030c0e50fa643eca4e8d41016e038c1ab873d08e2549c2bb89d905124cc4412840b0d620ffc005801700c258f42419739026a20ec34b8aa127ca06a40c89203049243ac1d28ae5094904d641c8cd7026a544ca968cce816f350487d80e5016e27645228033173214ac54b80511d9e40aa5cccd41148a00cc0a290fb175a3c0cafb8b9903d6093496d95ec975b2a5c4ec4161970a21c45af40b7a1f603943e9835d07420e8c124957922023e7c0b0852b175a00cc05b4bad948a53c46d2811b19a105861d083a32c4643ec3e98bad1c1e2024af68160975b1c9c0b0c16122092e9686f83d31fd52e6668a94932d612ade41286bf0d8a022c049869b247d2a5e85c90a3066a3e7a196c32d214515de8818e51054243b2258c441152610f455b432d852e43b202fc287050a1bf400592c08027017c2bb8013003e12c417483a5115e27643eb8bad1732276487d832d174a346ca788da51b721a6cb258a970ac90cb601b8d1100aa53941964d1b93b243ec5d28d1b2662209468c869b2c9655ac4614d1ba1f60a14143800b1416346a5ccd49d21f6547c94b933114163bf495e8dae912f2f8444b8b9922a92eb608c8b8b9456423c5d644b180be007c009857709612d1e2c28f6c89630e9c3eb8153088f111c10e405f8aee004c3d8801f07420e8c1249299293a1f5c02f84b1254a0d3cacc8be12dd6225c8a991551e4a26747d544b18492527402f9299063a2264acc96eb0eee0d541a99187096209e468c94652c7912c6a4e90fb2662) (q (ReplayFast.packedGroup 6 0xd2c38590fb102e505c39593310d7e1b042448b56902f05b403b870b00aa320400987d521f6205c1a983c11ad21cac049808b0d3600d401c855f0cfe0874b1e82548e1743ec009870b02da320411387d5220222042d8856300c207e2440c0130e1605b464082270faa01dc1a98d41220229742bb830707821e4cabc870705164cc4205963d04aa40aa385c07702da0d5c1a583530782004c64087d507420924a4c8265220652fc72890fd220e152c4328f9f14b2170c4ea8a6482db05b487d440d881610320b6c3c100ee004c385805513ea320464b8d690e564d2c0b6472b80aa4cc434f828b0dfa21cc89e8c1f191d05b600980770e1601541e0872b13ea320464b8bdf0ec235a43ef825f01264cdc34d886d11022094205816d1076307c3414881802601dc12f83c10e1627d46408055192e2f7c3b08093089a21b652192eb25bd1cae02a83631b924cc49a5955f17bd1c2e0098b97152e1c2c64087df078201dc0098a2b29e20a6ca4c87252c261e2c17a88af06f210142ae883d044a1adc395474d9456089c56b470b878201dc12f80130eb61cf41b6870b0f9e27d44e594f115ae1c9411396130e224bac37d8d130e9a1e2c37092992c611d36a4e9617110213c43a6470b802621b4113870a90db0f04515886c91931f9c0fc43c1878223240a48013044e40aa5cbc227152f2b5c6a048c980260f041138d412d7a2b5a385cad70e8d0f0662b8c8111920e941d18b97002601dc87d89d91a82346c3b08a7b02ca0f040de853d0f264cc454b801517863a3468894e50e15352e5ad8c649193320462b801300ee361c3ef861f11922e5c6a548c99902315c00980771b0e1f7c310861f13ea097c3c48785119243ec4ec8d41293a07e4975833114ae2b5c6888b4f02a20aa43a0840508160cac67487e72105363e38387929b0f320462b80770026361c6c787df0c423504a4c8ad700aa0544924821c9b1f320462b8d410fbe363c56b81512055363e009807718ae27d46408d8721f6097ca6282f506f210146c78055133d363e03b883d002632043c58c5713ea43eca4e87df0c424af43c4961304be53146a081551b4a1c246c78bf3089a307c359970c9b1f07e487d913d0d2e2a843f38d8e9b4b004c3c592bd0f12584c0fc807704be43eca62949d1a822a7414586fb00162a843f395df1b1f56a4903829f1d51361e6408c57002623243ef861f172e2f7c3b090fb14861e4a464cc8113ea01dc12f80130f1643ec6a0949d298a4b7c0fc91d70536210c77e82a90d2e23226a5cbdf0ec229ec3c94d1ba20e3e7c19e90b8991f015434f8c8e94af1d8417a8a5698af01dc009873d19021f443e781591a220d8c9f18bde96b72d6c2fc85ef18ad297600987231a2e018452e4d178cd619f40b64ce38be218046384c9b83a611325b4c0cd16d12dbe17d887894ef05c45d5486d90da29da53ad20d1d56152490246058d3600e42af407780ee32020d4c09326961a6c08cc0570abd01de009811900ee43ec4fa860500a2325c0d44a098dc258c2235cd1308d628242788b6e910329d47a2474da3f63d942c291f8861b3aa4903854b240901de00981190f9e1f443ad89f5035209743928881061a0bd43c590fb0e9a527497589d91c1e1becb0b80770d365b9c2b1407783f201dc3f38fbe94af0b1c00694ae9103004c0d493990232004c302c7d1110101de55081f90fce01dc8d68f67229e481c52b8604968721bc4f546fb8d2e202441d41a5834a59da2aec1eb168506a608c80130fa2157208ccc8100260464a6481a889070054a1541a98aba004c08c94e103520e8c6a089d9148a1bec0a790408353004c0d4878b1a82120c1d34be1801e2eaa5c5c035249206fc9a8801700ae33a43608b34835306a42aed4b51a8106a600981190ec20bbc3c9872329c21f5487d8c0103520e8ca4e969713b2440478785850ab906a6009811905de06a4b6781bd09063502537c5d31db5120e08c801329c2120c7cf4885aaa6344a43cc0a3261d21b6442887910d9046608c8c80933f00dc537411982322f845c590fb0026267c02889f5192f00dc392825d25825394a6288c297c32e2c440c8811a81267e3a6837713b122064cf888122711d3e3a7821c94eb46b42c291ae9103267c53a426f84de22025d6d6e91edd29d653a8e6697333b947b386391ee12e5ea4c80129717004ca8e811896d3032c3c84b5b98b217b4638488594fe22144364b598cea0782551cce30e8529860d88c9b1a01290e390852a943700d4b88486d94e629b44368a70935b0e1c1c48d128233350408c94b48f8f0c1c09983a6823304643e38c81023235041d083a300261f54522889722020144b7f83f91e1e40ac0e98ecf04aa00e411a82250dc252742c290fe8e9f08940f58254823304644ec8c811f3e0e8c00987d50906290c50d9107023244043d885c30e9e2dd4a0d89d516e217f45b5474f8b8621f444786070dee26b427592d30e9e53dc8a94a1b9436222450e4a4396be285c88086010bee2d64a0c8b5a89070e8c00987d5148a225c88091070b86290c5b484832056074c12a809324b6299443e8a609487004c3ea9101112e29141d18b690906290c4ea8aa320552da600987d5112e29141d183a1006640ac76781d300ae55e404985b10abe1a6c87d4b47a6e64172572c287050a1bf4b7143318662) (ReplayFast.packedGroup 6 0x1b7c06882092d4128de51b92da9bfb3a0c5a791369bf74f4c8f940b9813602e26f4c051258e4cea22cc4590595375e374961d2a8d374ea0188429b732cdc40594ce852b14ac14a8efb1919318634d8c608a3b208c96f4137812604dc9f4851c83b7076c2954daf8da61b446314be184e6427251bc18b1d8a5024932484f97c228da21ac84f103a10d26d2c85d1d9936568128e31053e40ca6c7c043063534a6143960b0dfa208c69443118b464f0206ac0d529a25c0c02083109b1313448ae4d87969e5582315c81d0c5535a61e58b668b6b16d4a1c85b695932b249518c2103c1346e81383d32051308600b8c2099db5ca49308f2883b75cd477d81da99d701b45d34c97aaf65d12518c3a52cb5240e3e5890314613246b2896cc83e709440f98bf88e0700dc38147b38f66472a32cc6ed2a3e1964b0541f3833e1bb40f9937104860f2407a87090fe62db2630c82326b5315e21e80691c511b7634b8b3710e61b72518c81d09a65cfa4dac9b514612d0e4378c1693df2d0c4f7431ba57a0c6a62ac27309a644ea377c6010ddd2fde3cc85108fd31a643f445518dae15423a4c7310e912f66b048a98937f27d44df4bad93ea4e9a440c5ed110104d60888134857b214c15e4b978d3a573238bc2930e2d1c7e35e871e82ff0f6c0bf46fb90421bea565c13115951826066860894cf112c5334b3790422cda5c3c5b117b12e0609889f5018e02f4127864a96f71baca7945918be216421bdd4e906f5145e0d58cec8a0b141428b46578922195a5b6c63520e92d5e14c93b68ac315849b141e590a607925a3c6791b291d263d9874896330b646fe41819932060240dc49d10351f2e26993808e2f1f2c38b45db8cee176a57cce011e652bae1d293f491470a644514adb93ea4f5a56bc853280128fe2fc8a3e955f1e642e5422f832a08ba3c5c24d2a41033e3c580cf0c3e21fa3d0c62107461e84b414aadac8e324254bc5f718c12a0616f90ce94eb1cf43ef4a658746297630f87de899b12dc26647a18c421e8214dc24f2cd60a6c63f4a49a016471431c91d49453083c6d346ef8da602d43774a258c0e180462a49d78ef21b6c43149518be22542302c4510c0a27ca217c451085e27ca3e3c7c70c59272e25a973c9103142436b8880933f07a4950495197ee2544a2d4949a7ee14aa47bd321211510c6218806f109a50740dd489d8956092244cc693113a5a5240bc693102d220629789d0902f1b5c0bd8509264e23da3f4c1c9157d1f8e0d1844b08391f1e7658be28ee70b647d94331a8820cc23a6d5ad0fd25bc2241c21524f5006e3b98779163100660f580190036252200cc1eb1292120c005801900a2192a318c427182900060008efe8c0b58fc556401380264312267c35f06c231fa266c4cf099a2baa2f1cb87204d15de0548361244d143682f8ef7023e38f2264cadb2a222d420fdce3903f63bca198c3311b12305a235c46b1925125658984d5182911aeb198b12866339ac19843c195762abc2678a80875f2f94b2043ab8bc62be2198c4c915f90c3623b8de8853706ac271426581e65a72091c11d024637ea12fc1211da505b670393d51ce101de0018e4280c331445b64013a24e0b6478d4007802601dc0b6805b000e0d5403081390619018687d8077000e05b454d874100260d543e3951f19021f5412f94e126625ce43ea8d4103f215dc8808265080a0ffc205806104920e943c58d192c9e33ac20d42659ca2205c881425f800e5474009400780ee05b40098471000e097ca8f93e319021f7c09d8b7b17be43ec44c93310c2a024a12fc00700ee05b41b0826517be43ec0988acb266204c4565825f254e53e4b498c8f1cc9099600993e3000f2a5c009807702da0994003929708e2276487d8d4114160a6c0fc86311cea22bc19889d6800f004c5cb83ab078201dc0b6847106c22f7c14090fb104a27d4640836b1a820fb418e825f0026526437988af059a1e2c54e8041293a1f8c24a83ff08961bec55083af22ca46ac7a291b5236246548d6809b0eb21174398850d000d0ebe1d7846a875705b403b84711902350400983ab0fbd125614d8d408783004c03b816d06c22f7c392969308e2350439f90fb19021f7c1d5829b141620f422694990d3e1e2c89e8623183e1bacb868b4713d90eae1b08bdf06d60c74238813f29320b34842905d053e0eac75843af975a0eac08f829f1ed50eae7568e091ce63a9c04d886509290cc614f91808657003c01d93ee85eb2324a4e426f80c229d2132c2f50f3d05b603b8013078205b4132805504de0c366888b4f0e820ebc3ea90fb2662024c302808a84df43ec03b826502da344439f87410e7a01545a783c12662267c049934b0d362f7c74c884313b20cac6b3840c84cb004c186833104de0f040b687d50756099418383a68e171bf46c743ab94520e9c17783011a350cc6186816d07820eba186c26f02da0f04009830d145650e4198874d00510c36a788a290662295c56b426f82da0f04009830d11021f4413783ab060e1c2a440c8810f9e272c524488184de1d345c0430d80260c343e88c80861b0c3464048178a9652fa3f3c1f109110c3600987cf13ea01dc39e875b02da0f043bb81f9061a289474295cf23610c360fc807704be004c3c594c5153a527437d87e72c9e0c32385c3af145505b603b816d06a6))) (q (ReplayFast.packedGroup 6 0x1e8236ec9f50db91d364fa874ca00727d4b4243ab93ea0eaa436c9f510d93fae4fa96a28f4727d43d1464b93ea192a53ec9f514f90dee4fa837a9fcf27d4ac34fdf93ea53ba5fcc9f517f13f564fa94c496f727d45bd4fc593ea3f7a7e1c9f525d5365e4fa8d96968f27d45a34a9d93ea2a7245ec9f51179219e4fa88669f8327d49f64fbf93ea59f2490c9f512413ef64fa937a92d327d44b44fb993ea4aba7dbc9f525d93ece4fa939a986f27d461b4fb193ea4cd20c6c9f503193e9e4fa93409c2b27d498445e193ea17826fbc9f52629379e4fa93609b6b27d4ade49dd93ea27726cdc9f5299912a64fa84a89a3b27d49a140ef93ea03ba68dc9f52609304e4fa937c981f27d49e84bd793ea4b1a4e4c9f513912f1e4fa9264977327d49344b8993ea49aa388c9f50e21008e4fa802296ff0f7c5bf943d1711078e333867503c52d5e89082d721812a9614b8f0486bf0d7c1444a93aaba5b823fec7fd17ae30a2544d10922520b7486d49afa70643324cac9f5039a26524c9c427087e304a41fc83f21f524fe1708f0c916f2a242138437087a2a9245ac4cd2d1e2c52459c4a3093a2d8a451cfc9274a40a2306cd1b1f9113ae3908c5a888311045498b6086870d0c67b44ad9b6a24fc69543a593ea4dec8ee432f865e366c6f38d1c8673431419c8fa6847b519c607823d24850d0e1688d5c845742d4991905307a63db2086cb3b2c71012e521810c804f0e94124804b004e27cc3ea90f309d60d0a013c04b1e1a08ac1d28249004e43dc17090ed08d212b2025c3a3074a35946b18145029a04cc72790f31f3a13ac025802701465a5c87c90f7018e26f437f860d1c6643c2115d0ef045643cc0a99028845708ac1a1cf9d027a40a2013c7d529c243cc7ce902909d6012c87c8027068a43bc1a190a1074a0e8c6b18d650a7a09240a48f0d114643b417090f7037a264c00a847b05121b8438548a38a7a11a41618c45015a4242275c3a5049242dc013833d21f21f444d789f2804f009c814404b874a09241d187d101ca528c87b8f0d05c208ac876846921dd009e1d28249074604443d88149029e3c347278099004e13ac29e804b0fa248d487a90f72142152c38a8b56809703642f587b121f217942e18bb9009622dc49586f710fa2f1a275cf0d013242dc4f987d121ea43e42e188b51c2908ae1d284eb045640a2275c3391f6642da115c1491e1a02640a78e4f074a0924088822b0096170c87c87d121ea27cc2a5923511464282115c14f1c9e05241d28249116622dc275892b045642dc4f987d11f6108ae1d183a501b217ac29e8df7045643e26fbc3a50fa248d487a90f71bee42827d9c33f068a428491a90f89f6343d470a90f8935f052481448b5935e22d40254faba8be119c9b84f8d93ea21cc54e4f71849212b4a2c4f6f93ea1c3476496fb2b7a09e27b6cfe305a23b72652c03325be485a594cca52055006e00d8b289ed73dac79f8ee50c7245ba7b5c2d305b241827b4d3851e5d3d9e2a488a284f31c3413c95f89ecb3d947b391d907b647da7b3cf6507c20f4c8f14f55a33a3d5416891709ecb407c80783d52025288634b8a209e8b1acc360821e9e6f3cb47f14f339e4a431a796cff505b23b72792d12905b23c7278fc2150416350a6b0cd651ac20f4c6924f0f8d9e4a2c43a867310862042594cb290eea2c6a781d2930146081c10d93289dfb06047064ef7a2560b7c78f4ee5a2d23cda76bd13f238a412c8e74ed39d923674767d37115b53b2e99790da9d5f20942714dbb93ea49e46dd95bc93df3abc4f744ab842a082c255824903361f4467d4baf975e092200fc01f28613b2675789ef13c93ae60d184209d630a647244eaf93ca222491c4ead849a1132755c7d50631272e21c849113952e9641290fa87bb0f745d24ea9871a432a5d0c26104ba58045d04c5fa1de317c8504ea7aaae0922746c0d917cd3a164fa826128513a0ea4c929b007a0c5a73acd3b2052408469f87e49867151475c4bff82f656e25dbcbff2c0513de27b800697671394198902c9617432486d83db1fc92c166198c2d0a1230ba574c003210e413ca03905c898313045748bb709862eca260c4c1097e5492260cb0b09822c12739c9572b251f3612787cc9ce351bc0aa4e6b84a64dfc4b44cd799ae0872733c1f10a3e4bba721c6df13924ab271dc6df0d2e5a826bbc6210ac521160cb94208f9b35dc07747bd89b239049834519a7421462302cec50a0621122adc37f0f7a1eda2aac5550ab61a0a217c42f0c091f260c595948f870984a1947bf874e2e5c1d447bb8f76426c19e8f948f770d0c19b8f968f6b0bdca0f47b38f66471c8e787b523a11ece3d987c30f76474a3d9c7b323911ede3db87bf0f9248c23dec7bd0f9a48ba6a5d72f1c5d32466488d4a9c371c1cad5857a995f0b5c7cb4ca59dd60b8481a4bffaeae0b3c82a4a1fa04a0b7481a48f584ce3012218d29911e90efe9268e9f0121033e1df8eea80c3018450f40cb8196033c4a340ed832e10c205fc01d0c3203b405f4a6da29646a414991f294a71adcb444a27944e555a2ffcad1189a309c66287f117fd17ee4048e3e826b04d42ff8a530bf629b21eed4d907ba0f447f34c9f8e3a02ea62bc17b18ad05e634c88af2916577c0bc460b9cca0a1a09ac60b026a327c2fe8cae961b06bc5868ca49c13) (q (ReplayFast.packedGroup 6 0x1f8465d87970f523f1429786fb198618a44a288dd13a6552491e466583e20fec538881d0332300c21281f9190243ec1d1949d0b2632ec3328acf102e330c34b868904165604283889900de2e0a344c6df08624d14b5082151a86066cb4887610f2519967648d9b04a6199466145fd9d921a243498cc31b362b3a2c9c3a30c321eac3ef43fb903a123c0cc8c03084a21ec64084bb072251743e3936d125a24bc49986a30d5a1abc9448919139e254c45f969f07f61b9c06c80dd179a32ecace941b03f252742fe80b5265a04bc2c987710f39472e928916d841607822bccac50af1430e1d08ec91406534c54e50a3889a2ff24a5ca330f36057a2a6c985129626044ab806b271a14bc9fd854ca04f2f5c10f48f591ea33ea7dfc71b0a553eae2b68ea10ede325a2e4c5f70f3217227b5c175004528a65148cfa9eab063c3178db50c9601743d14f4995b636ee3408eaf23b934f60c78d3c8ff71fe4ad187fa9b471c5439a82990e95044e8358ed902263d225fcc767059129268df913f066645b2490c1e51b451f363b382c684cb09447df82648f031c743c047c58d3e2fe23dbcf3f23aa0b647a747b3a2c23d5416c8f408af33dac524455b8f66156c3e287b68ae73f0c674442f8ece1eba120c7450b7103be12780ef042a3b2480f8fab1cd228ca077cec90f9a07ac6cd86df01d2093c93c89f70dda087c6dd866f0d0206ac12080ef085e21d42368e691d921f3412786df03d6087c6dd824124f2366c07786210ae510be3108ec91b6a3b6c2bc842f1cd215ce3cd94c102a910be36f889d0ae610c496a842e81df3b243e6824f0dbe07ac10f8dbb048206ac340867f0cde49e46da8d9b01d227dc37690a3137e055c21883a3298211340778edb0af215cc217956326b915ceb48879281df21d4058846d188903a60f5824f24f23b24376861f0dc203349ab80ef1b6a03a42b980b110ea11dcb3140ef8c3e03bc3f081eb049e4d5c76489210c3e0334077815f006a5124079945329ae44dc0de819a81df3b2449081eb049e4d5c30f927907461e6c1de90271cd22fbc226828501de00d402190c281df3b244908e6917de11340f5824f26ae0ef4a2986ed01de0644325846d0c6a04e40b190c38ac635040fc94a11a962bec2a28e54a04f1e6c1d185330a7a093c0f59357077a33ea3eec7dd218518de34f81eb033e4d944a184e301f203f45eb81df0c6e2fc401181751076208403942cd859a409a124d43504913c0e1668f0293730b344dc4f8d9f1a0922741c2cd1d0528861668a209ee30b347b84efd859a3bf23dfc2cd0f7d144e1668512944f289c12440cb8196092205fc0bf04911f0e3e182489c1338241244431859a10c26c7cd8f049127a64f482489b7336e412451c9a84a092206ac0d504910c461888248946328c412451c7859a57ca18dc31b04911c2e166870aa36f0b349d949b5859a26d28dad5c1049109961328248924f0b344934a7b859a29ea8d9c2cd2af121e6166887880bf0b3402f4165859a05927f5c2cd1fd50af615e8248954f2a9c1244fd59faa09223c7c2cd0f1d06f616681bc86270c4c12451b1a84e0922575caeb049146beb338248a35b0b3497a4da3859a368a8d5c2cd272d4686166925e890b0b3424241f5859a07d23ffc2cd0ffd4656166955491530b344544b21859a2c8264ec2cd1939193e166864e848f0b341234bfb859a2fea54eca9d04911e7e166879e945f0b345174181859a0602706c2cd1c194616166954287f30b341fc5183859a5c728c0c2cd28092bde57b8248a2ff595c124517d859a48d28bdc2cd261931161668c44986f30dc124456f8ade09225c6cb8d049145be94082488a7b0b3429e5165859a588a222c445049145761669454a2af0b349c45155adf209228a9d6d104911aa6354824897bb2f741245151ac5209228a7d62704914536ac68248a2730b349415137859a52ba897c2cd2c2144ae16695e2a2530b34af05109859a55a2882c2cd29854406a688248a1ff0b34a7150df859a531a866c2cd29bd430e1669474a1730b34a2b50b5859a4e420c1c2cd0305277e16689de91cb0b3447250a3a4fe0922848c2cd2525422e166928c94470b345115089859a49b2842c2cd246d0c06180824885fb0bf4124430f861e0922184c30904910bce179824885ef0bdc12442ff85fe0922183c30704910bee17d824881a3034412442e985d20922177c2ef04910bb6176824885730ae412442eb85d6092215bc2b70491030e0618248a1070b3496043a7859a0e9a161c2cd05850eb616683ac8f0b1e1412443a1874209221cfc39f04911e4616687908f270b343c942c9859a0b22163c2cd058d1e263c48248937b0b344de42bb85760922840c1ab2ca92f8e24e8be287530b341d447c789721f1a470c4b511c24aaa7d9c4d91f661364af84a819e222a0488850758362356c1678d66a0c30c9c0a0504f9fca18e486850419de20b7477f4b999732410416d82dd1eee3df431c8ee8a08329241709060a02f37243ec4b99ab522e6416f9017241218e490c5027924e3a0a101c2170405287e50f902a93eb20944ee841e8f9b27d43e64e6b93ea39aa721c9f51c851ef64fa87bca03f27d4ba74a3793ea28da05fc9f5017d1f0e4fa87c29bd327d46f44db993ea36e2807c9f52b6503fe4fa80fe83e727d40f947a193ea) (ReplayFast.packedGroup 6 0x4bec0bb850113962a8436f92ad10122fcc6a08461053e4b7c203910e88cb2094b628431032a0e0c3478c030872017c97888dd11a206ec03284b525f605dc4e5837f0a023b245508ccd0dbe1a5c956957f196e20245f98e0f1a8211843ef952b2bb911866a0806f187d10c61fd8382876b22241c1cc8100be0e0c60183b513964f721dac38300be300c1da8aa10a024f721dac3b507064f721dad0fb00be115473482e7104a300c764819508724bc446e8cb711a235041c389d92a822024707877b03f24b7c61b90c3153a1014ae84391823e3b9a1c1d6c505cd0dee6018ec90c6a1b0c36380b117ae1c0c11592a916810c3622581a30d3e472a171c40506ed017e02f90fa84e3083c241405f80be4cc4173425badfa1072114c889111e30a202fc05f0452312c4388c4c8453222443e8c5300bf017c1148c031d920b8c317825b10fa222461590fb199a51f444e81f10dbe1a5c3478195087210c46a0838d04e2147c12a820b041e4ab418689d9097e206c496893125122344b6e96d903760364660806f0dd6268461f857924dd0c361d185931aba0c3477e8da684e3227466690fb0d2e35041c68c030dbe10c443e947d0872209431790251a7e09c41d19571135601a47184271913a34fc4ec8e7524fa408c0018337206a1f4481b425ba7ba2274666805f185643ec17186971a820e3460184370dbe10c44128cb70bf608a4247819504b6206c4aa892d125e1a8c3579289138e5b7406c838304aa082c1388871072213641d1837a872343ecac086df00be30ac4128cb70bf607c444e8ccd0c5e3b244ec96d919761bac2f089a124fa06645dc85790aea1c421c1d02d09b211a44ec8e75066a408a138ccd521f61a5c36f8ccd0452123c12a820b041e4ab43fc877110c6275c4ec876f293a5b64b3a8cbc84b708a425784c32972096c138825485c7300c1718383098621c45508acf113a5a34468893110363502173c05f18550b8e43e888919921b443438891111e300c2478ad319b210e4b46817b119e234447d89110ea224c44c2863d26d6141c2f58cdb113a07c46a0838d10360f9425783b305c60a9424686b90d920b9c65a82f50bde1a6cabe8cc085cf147c2db800301660b9a171c5eb0a0e123c17282e30ede160c05985b929390e0e6018ad1198a06549748cd484e30e8c1058cd50dbe227476486970bf6560421892f70e4e0dec138852128ee199212dccd50dbe22744418cd30d2e2094218825b07462e1453980691a7e26ac718425b8bf6227436f8697086207c4764839114e6096c1c186890a360dea1c8d5e917090e0e0f8934504e307c407880eb28de36d44ee83c284b70e8c0f89357018251240788db483334b3c391879280bf017c44e8c03084a123c0cc843510fa21c4625419980be22746018199189a4b3466a419984520fb402f889d09ca300c21281990976123c666888918a60ed40f488e1277e0dfc46d88dd11be249448e895d08c2119492083f5054a0c7c355865f04e22f441b9837501b21e5c3d585cd198103de12980890ac2055a02fc391091e300c212805f10fa39a41c180f7097608a476481f104a6366c4448ccd154218a41d18b91071a096c81285eb04ce297c0af46298d3e0fb42748bd120ee35346a787e5293e2e421c8cc0300be0e0c1f6862907221a843fc97088c53017c1fdc87d28f90e4602f887d111222445508cd907061a5c317805f111221f473480f71806109425d83ed04523b240f886df08620e4466086eb0bc2164c274927d0c52082c10786e925ed0e461f6838300be123c36f86970862222443e80f7180610948d289d9074611347548b908707017c447949481ef017c43e94ab00be12ec60180f717c624b4944969f01b224d44c4848f26da1a8c43e83ed04521f1c5d486e307220e0c6664391911233021c1c1f90c2a567492e83a709d22f1430091ba81ef017c1c8957080bf017c07b84bb1806123c4388c8114e60e443e38be326da2f3c496892f0d5a4a244a9969f01b2037465e941b2b3a32cc5738ca280bf03dc438947707f603dc6018871084a066402f8ad112d6331434b8c8107060e8c25d848f17c64db4496892f12621abc94489c711a25a7c06c8771255a05dc10582152b0606ca3b8cec9091e1fe4404880b13ae383c532949c8707320402f83fb01ee39a40f88c03084a066425d83ed04523b2424784e90bfa25ac4388bcf070623146628629197a18bc36f86970862082c10786eb0bc249f495686e99dfa3682314c44d20ed17f64388ad08af31a5c4e492ac80bf0fec34f80f71cd2300c25d85fd10e22004a3b805f0c5211a466683a30dd2099c1de87450b0215e2374d0db04a639a40f88ec90cca1b84066935701822cac0c28fde8ccb35746598efd0ef2435a314d47704a639a40f88629219e0e8c6664629877a1d142c09357244a1de4659405f970a0fb411484e9179e526c314858100be3622314cd6b1ada582c85245fd9cd207c47648d9b15410fee07b88832a7103de66a83fb1cd203dc5e643fb903a300c21281990976123c1c1945d26da24b435792891232273ca1b969e81ef0fec5388c0321f6320476483a301ee1a6c310965b0fbe30043d28e0f1f861e4c37d883b019a330c3fc9355159e094c54740f7903a066464090fb07f629c41d181f109761ba476481f90bfa199430f80f70fbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c4340866f107e012c9388c810f1219bc00c86df1ba6204200cc04b2b421bb40f5927119021e14afd86810cde006407b830f0ede3b2410f8f0f02ee15aca4e90fb1f1a4b7c4048c3f1d423122025c04b190105863ae8854809708dc081878501f215ec11a816100961bb430e8c03113a084c1058b412bf63c3a11bc305140605843c487850096006437680f70c3a1dbc7648c03113a07ac109820b29aa2d043e795fb06f23c3c11c856b21f627ec4368573046d10b64a1844c82c33ab41828a0309be10b40d587890f0a012c3768ec9113a07ac3c5824f042658f407c857b02c2430c31988270d9e114cafd883b0fbe099634d862282c30dbcb4d404b94060c14764804b04ca137c0d583ff06ea15fc3c48e0f0c661fd410981608aff099426f83051406012c1ff837506e603cc31280f70c3a34e43a342658096006407b889d04c910b63d58ca884cb5bdc376876f28c22eac1e383c914ee07ac1268213001e1c343fa87f308a21b3c064964d0ad64ff432882379b5e527462488c90b1e504a025c6ed14060c14025889d17560f2410980170e121c34af287f501921eac081828b06ed012e44e84df035639043768ec9167607ac109963d259e598407c857b0d9e1fd43888a9d009505861ba8373046a366200cc30f060a3b2411b801904ca03cc9294019846e058400c80f70c3a0c3c1829367033e593c3768ec909ba137c2ae8943072a0364081836b0432188c216817515b6011c0328d3916e22dac5bc85c716e910b61e48bab0e121fcc5b6869f21f508de00c8161085a03cc11b84df0b9908de0b08019085a22740f580f30206188c07c86ed01ee1874187876f046e2cec2bf85cd273a084c967857b0d9e211c3fa83cd001e4ea471785cf14b629c4502865312e1173e08f8f148aff15fc0b08019085a03cc08186232c9e03dc18291c3239a2b0458685ce846f058400c842d01e608dca9085cc8b9f300c5548a70846f058400c842d01e6593c30e830f041608dc7698093008d15fe0b08019085a07ac07c80fd020603ccb2786ed2df632643908f6f0fda15ec36785cd04264e72216c01902c20c3c1828c03113a07ac5ce85cf049e0554b3585ff00ca064c6428ca11962330c567842d0afd173e00c81610b9b227460188850bfe32146508cb119862434567401980321a5c87d4019860a187450180f7113a3b2418786df072a05842e685fd09be18bc37681eb259e300c96880ef110a00641058239255a5a84afd9461001a21d42bd87ab06ee2d1454e87eb10121a0c22885cf29a9006600c88308bfb1b7c0f586ed1d92300c68d837904960dcc105866f035629dc39e92d11c8611443e794d48b9b18bc37681eb0dbe4b3c764830f072a03dc501861d060a03cc08180fd01f2188c6da857b043e579c43a8ba3046e1e342e6869727e61944293800f2eb2300c22994d48b9b18bc95687ed0f12570c54e45758d8a12deb7b848c82c30584640439583d615d20b0c6290b9a058466186d7113a312c64281eb060a300c66a84b70bfa137c5a481ab0f163674567817b072a40122fec89d189632147648c03184a10942fe8acf02f643ec32b8fd5269917f699981eb0dda03dc30e830f060a3b249b38943033e093434e836b01fa03e45eb821f03ba2fc403d86b51faa31843d18b830a8234e20b0d33303d6227437680f70c3a0c3c1828ec90c7a03f407c85fd0bfe4d9c0cf824d0d3a2f5c03d836b043e07745f88fd50d6a31843d185411a7205822fec76f113a1e2caf585fd156a194c63c45fd8bfa57ac55086538db6300c247880112ce512a31ec1eb12862e742ffc5ff10e2300c61a8ab518221fc463c45cda6661e140f5889d1d921a5476285cd0c7a00746cb89431d9243ec7ea96f28c5331943148cb08c7b1b7c0f586ed1d92192c2bd820b10ea57ec97b45cd8dda07ac36f869525a218bc967810301fa03e42bd85cc8c5321c465945cd8f121bb40f58ec90c5e3b147dc88751f7a1fb49f98c61153916de56d864a8aeb250c12680fd01f2409a2b0d5730c0228fa07bcc8101ee17ac18287de84635c3412a40f781ee1eac64040f7860a140407b8231293a17bc5e54231846217bca4e4231a93a017c2f58ec90c0222245318561163d03de280949d01ee31c465d8871197903de44e87970bd60c3c1828ec90be215b42ba8b5b190a321c61a8a472c6e1b6c2b08b0f03d258b407b80d904621b9432d40f7961e3b24601815901ee019455a84bb1bae551c0ca843d0ca649522bac3051d92017c2ba887114e2158459245759d922c9c539856181e626fa280d4d71901130e31786971a7a1e8a25dcadf00be2d7a241cb1d00be31c213ecb1700be319200dc27d02660c0c001848304ce033463f84c308de006c1d184ba84fb0c0c00183a706960d3c18e83b10f62120c0728267098611bc810902d206e2ec47c287550e6e013c474827c8987099c69f8d3b1e0512ee69f8483040e086c76496970dfe1c1c3868d3b1fcd12d623791a0890711a44c74465869e0d3463f4461a1623f841ed909e88631c2440743b5a4ea393200dcc6700be006a1c1d0c105b23c5a173d17723e20b647ae405f8862017c17383b518060e0c5e890fb08c24cc4569446193960e1c5c8438390fa0e0a218c2e721f6119433788252d8a10c40ca83830d1e300c21c805f25e2237446881bb096a) (ReplayFast.packedGroup 6 0x42947ca90af098b138c20385df0f5d0c7e4ec831f21820a4c6a040efa1f6007c9b886ed099a3264640878929ae1e141828ec910122a74077819f0f8a15cc630873b0a765142077c30519021e14a6b8789099a326400f90fb1d92202454e80ef0d2e11347c6422d845a10d4259cc151686304221ac4c509a630ea116c4b9185503be34b86ed1d9206ac84085732b561cec3ef80ef0c45079e0f5974a803f43ec640801f099a535c00c861d1d923f54259889d045a139c2e785eb1806123c970949d13b2079c6428c391626324c36989b3086a2ae43298c1483cf27642f587f90ede123cb1b86db10c6271494489232a36079c437863d187649ec4d98b8e83cf30d43148c1124f6079a259c05f29f6007c2f584cd1112017c6408c9929ae006430e83051806123c5778b1b113a1b4c58484b3150a10e49b5898d126e13ec1c38ae089672bbc34f865309c22c045708d87070e3154596401f899a3204a6b80190c3a3b2444e90fb1faa007c11684b304bf222402f825e8967017c64087f929ae00643b78c03091e2bb45838b2504fa12cc42586db10c6273449b84cb04a6194c50895b715fd132e640805f164a535c13e86db0ff21dbc2478b071096218c4e6893700322bb42598c03150610e427d8387097508b63fc876f1806123c2658b0f04fa30d46428bbb259a1b6c4258c1110c6194c11689c489971fe47648c03091e18946358bbd18722c4c36984cb03d2139c64992e1086a30543298255157226ccacb85f90bde31f462e8c751d8a0eaa312c7f90ede195c32986252a79195e36a88ad10de18f458a46258daa123c4258863138a4a24312865710de2aea32bc1e9116a4ce2329c4e714cd18f63fc876f091e58dc43189c512462d0ca9e86299806123c4cf401f8c3a006464094d7099a227487d811d0ff21dbc601848f0c1a007c587827d186a32145dd86db10964b344318c11138a49ec116d28903cf574c55a401f860a32043ef883908460c3c7648fd519321fe4a6b87850032300c314949d13b2079c4ed8aa10f5e4c746768b8f003e07e20f3c7971e8a3f54404974b153a079c39d87a719d2064c5e580e10bde1a9c1164629962618964378b14823b017c9c5811c84bf21f4596411d80be53ea08dc11d022e3812089c11b0225049676c812504bd169e2d38a0c8bff1acc34145fd89c64d9a266c4cd0c3a300c2e3824f060a2c2c00c85e393b2175e4d68d40899b006430e889d1806139c11b84c1898222d426684b300be2bc211bc2371fd9173e45a84c08b9b300c55a8c85100a31e22e3c5e31f91169e02f8a168aa3199c64c883a86f34e4c6da42e38e6620ea154d36b25fa211211ac6eb2cbd073e2d393028033140400c41718fde203a07bc6ed2b11006607b861d1d9232043c481cf0032383c3e787ef0fe643eca4e86fb10761a6cb2788c9222d00661828a03039e08d400c807387fe0ff41ba4019a1f6073c039801905061bec0b8428388ce13920b8c1cf00e61fbc0b887f310761a6cb2782350d3e0b8c00c889d06620bd48464171803203dc30e889d055101ce11a81cf19021e2400c8a03060a3b2454e8073275e0de486182830e821cfcb7b844d089e48cc1e58c0b0d3e00740b88b450d661bac0838b972d4213ac41d42a98662139488642359902073c87d87891d923f54421852b0d2e316a0e7cc810c3a0c147648c03039e0aa411a932321f635047ea92df10861a5c4a482f50b8e435476042358aa20c1430e823505520dec171cc810f9e0064501830504720b8a2a8c55103ae07141548c81046a1f3c00c8a030c3a0c14764889d21f63f54998883b1a82139464c955d1c9654cc1bc455185521874182837a8a8319a433d81dc85c70b8c226443183a6054412a42a98552073c11a8c810f12280c30e83051d9243ec7ea8430855343ec6a08c81293a3b247ea889d00ca073c11a87cf003203dc501861d060a300c2a0837906ee1394140836b16824b7c6dc87f9055207e455088c90aa24c8c2e3c29d21e1150609d94bb01261854a7542e385c60de2218d0fb0f9e1a7c998883b1a8232642a086b315c62f6421895308a83475c0e3869f0e561a0c1bb85d70a8214dc09d86228b1f00d4ac294c088bb392c6a041cf860a0c3c30e8a0319021e1411a81cf04160dea209c94d09050dee6ca8d40839f08143e78ec92a7611742c786210c3204eca6081bf06f20ddc1bd81cf17ae02c435e84132c3d163e22e8ec91a3e15fe43690fa88bb00d492481cd2b090db65dc848c8557074c71742358c3a03dc2bf8c81046a227464c87850f62280c187830521ca3c5485f8d7521a644747f8802d0fbe57ec8188201042617747d181151126537445590a9253a0db4155845d221915fe10580f70c3a40c21e3c18b08a508d6601861d01ee08d4105903086d710142264239827e095211bd11507b6438203dcd390276392a025c29f21a90066025801900f6579444e9521079101ee00c804b046e2274a90946117560f1c1e48a77034a1fcc49481030c4608e434e883b00f508e631196f321f508de00c804b060a2274a908bab28be06941b887de846b447c87283db1fe100666408019009603dc30e83050f1243eca908d41046a040c0798ec91a7232347258623089a021c0e68ece846b54840f58ec906d647749b28d1b0cde11346e940198096566c4a1844d0096)) (q (ReplayFast.packedGroup 6 0x2534324894d0d861ad43a285bc929b1b0c35a96ad0b7a00644d283010d8e03524a3c94721752526105819a86870d0c6ac4947a1fa0b5478849458e1e1e4a4a0c92902de2d9c601493fa20e431416a8f1a926f158c1358d530a72347249acbd910cd24ce9f78c02926343ac6014067841e019a414cfe5059e3f8a30bc8290c2e1d0a497c66723c924b62e38c02925326a4601487b90f62ba2492d26317ad08f629e81f50ad2422411e46e58dca2f2450948cba3d20b647ab42c38a921dac01588ca83df1b844a3948303de0b0a491c6ab06a243e247dc9a3011523e6020803d043923ae1f8906880c719d4338863500c523a643490fc91bf237c7cf48e19c920b5c72d48df995e3e9246dcf7905aa4632464c8c91e760b848c748c985ae0b547bd4893912643b2462cb57220522d62518c0291333aac5ef4893927e43da448c53d188a33bc161401d803a003c6034883844e44bc10e487b976e21ec16d82cf2046089c777487ba0920b547788227204921be156854f001e26ea434d0bb05ae4442425c7210b6205c2423ce8317bd21163a287d8904f383c3ec481b815206f240bc69b28611fce34b86eb0a6a185495b8f01038615ca3f8cedb28f22aaa3f5c21d077a1a9a3f1c24f28e1146683a82270a311f6e1108223007644a236dc61b0db51f260f589908f8f1b7c5ee47c58c421f7a330c56d0bde12fc0708169046625cc33093c88f3b13d4003478ba3664d2a3bdc0c3144d1dc64118aa28ecb5ab4704475dae6627d23acc6ff04f11d2e2fa8cea81db1a4c076432b807a0caa3a3c44b191d12e6a408bde886b12e421a45ed8bda41ca3a0cefd003106060c080188cb71fd432d42bd8f0a0af239fc6df0f911cde8ab80188807383400c4263880650fa128c4d92d322ee42438ad7078a1c420f9c2630fde1c42098cfb1181e4a3c0cf825123ba403c1fe927103ba04c410e846703e51cce0e68b8a800b0a4c002471f84a6400a38cc8651cb91c1e39287d68e071ae49e646e989d24ee2008c00d002114660d88519059e0b5c6db45199b5a0b4c6ed40118022003c28c433b9cba394c1a0833b1cc10de628a83791d3d1b960888add17925592031c06300451b8e57580928483192412046dbad5a536a357c4431022024c5f286ad1d49090656282408d5b57644ff46aba1da42dc16b90f68cb71204b0d41259ab635ec16e8d6682471b14361865b11f2376208dccd110b63692089c113004a048c08d8e188227044c09244438882110a353d0251dd60b6c81546a3a26e1f6a350c759013a59ea091c12320d6009234ecdc307a634da34ac279058d1a2660b805f160519962788aa102f62e3a1c9d7052b02571203ac86911da25e447588a70e6a013438c854920961d2c1c980748cbf44fc8e78ed7016a3d9a0f2cd2b1a5a401c7fc900903ca050418e82c68cb737d46f986ce8caf19b4b6b46558cce2d62321c7e10e3e1f62091d06b024518f61698ef71dca3cd479d90611c0512c62e88764888312c4220461d84164d1a2c2c47722f51316734847713e105a6944898111be25740b4865526e90e6e6f18de50d050c1614c82931d0d0b8e456902c8487465c8d183d32009078697090ee803f5cd477d81e080330c146408785003e0b8c3f78ec90486510c1348a9d09d61a5c64c94d70032187444e86df28c24a8c260801d034e386c6b6907e860b1bb4121801f113a07ac20091dd2c7a084c00f8b3b1902535c3c283050736177436780ab28f2174c3ef42e3913a0b8a200c1ab14ed0e6e3fa8854861f0a4c85242e39902090c00f878929ae006430e83051d920b8c87d8fd50a565504225883b08020ffc34d85231a82117417a80931736130490e9159052646e2171c3c90fe643ec14ec2e30a55090e30e801f0032119c27183fd060a103c025cc8d1a8100a66018437087a2e3a00fcd41060a187400c8c810052090c187801f00960a7401a8055169e131487d94e526010a7672c829d1c9d01c62c28070861f00a400c8a030c3a0c3c31e86ed0d7e1b04aa7848d277a35b2187c2430052007c64087b1140618741878ec90c6606c495a8cdf19ea2a7408f873d1afe25041cd463da1f600a400f8c810f12535c00c861d0fca19bc0e8869b0d2e0dac99e8d9d113a1304314c2f522150c7e0e081d11689090e182861d003e082c81240298c3a00a400f820b206500a600f820b005102e60d584db084100a6014831f19023b247ea87e3003e280c30e830f060a18a410281ab048635040d5841d0dda392c95a803500a257dc924811100f61554812829321363c1405c90a68c53227400c861d0c4b139c260902c863f007c30e8305063e18940e68e4b10ed1896229831f8c3a0c14646887680530c1430e801f0052323472581cd089900a644e801909c6280c30e8305005208b4852831f219d177e2d3810b106113ee0e681cb02bd13363769080899753040df8e7c878f0f1c40844c59d9200d4688870927f253947c64323802e002c32188110d3e0642077c8390c862042014c0190051007e00f889d099a320407796fb0e123b2487d8fd51932535c3c280191406187418286ed0996131419144cb98064b7c17a89491fde438c1e990f0898b1bb441c87e4864727641928839064642cc84e8333066e0cd486790d9098a3e62192c2951a810c8e4ec8839063e426c1908323064a) (q (ReplayFast.packedGroup 6 0xfb41ee8f3105ae1d5c19982a71eae3d64601908b00123d421eec3b707de0a642a483dd0f82368a1f7cf4313e60fbc16c82e122ea259c8b943ef9e8627cc7ad8f3112ce0b5c46543b991da25e4473893d0a921dac3ba8da2876f3d0c4f991791ebe0b548f4970102da0fbc38d91f680130edc1dc800887df0b548f4896723de300c3fc83bd0a9e0ab48098f650dfa1c04005800f14760f34437893b08aa0fb4479929d04f645241448a9b06ae3eec35091f487bb15244cb899b127a229c3b580b512ed0f5638095d487a3128c611439987ba5362158cd671abe0f5c691428f851e317424c8c2c851f127c2488c3c851b33d46b382db1ab50976b5685bc83c730f45458a3c83931b9424f8a0e82bb035c50a41238d2e192c7a48f5481af344c43e94ac81631274003409b8ece1f6203cc8f90559019e3788d031a0e160c682402f805e18bc550402f81ae19cc333802f193220fa031c6330c5e24bc406402f81ae0974319862f0c6a19cc33a802f013601040c8960d0796019c03c82090392018c9528479083d018e36386c50d861f9c207908f0162018a04dc123013600bc06b862f00424aec36286330c6a19cc33a8b3b0796057401e82ff2bea3ecc8c08d310dfe0b5cb4b81b082bb2cfc091c09b005e18bc01092bb0c6618d417e826714d606c416c8d0319e6160431c8d08813700bc31780212576026c4b78a34813718bc01092bb1bda1b0c31a86b5008206440338079041216f417a407981ae1b1c35a81e32c32088a033c0d70cea199cb80828e805f035c0178dcf1b86019c60182fd0d3a0f5485c8df880cf00bc35a84870d8e019c0d88225077a0ba2033cddb1b86035c6e7862f00424aec6f686c30d6a16f436386c5054a116c24584f5160900be36186b50c5e008495d84870b7a035c36386c500f24a940d88123091625540ae973500ce026c01787571baa36fc6e587fd08b60f44253402fae6a4a940d880d7005e16341588dc71b7a37741ea8bf510b23772033c62f00424aec033415da54a06c459f812398060bf41de871b05b21c5a03cc0d70c5e18d433a866700f201040ae839902ba1b0c35a862f00424aec24385bd0d8e1b141f782e90362122c4b5812300cf340c6808cfd00ce116cb1d41238d8a1b1c174848b036219cc33a80d7083a1b0c35a862f00424aec2de8123051a37544b98dca851b19cc33a841d005e1634158828d1839048e36286c705d2122c31780212576035c0d8851909e61ff435a86c70a92048a1f7c0790ce619d406b841d0d861ad431780212576121c2de8841115223c485c83ef0a120b846ea8ddd0b1a0f545ea45098c5e008495d8d0300ce30742848c1a82bb01e436186b50c5e008495d84870b7a0ef406b970102ba5cd4317802125761b1c36282e90362122c28c850b0a1219541588cfd00ce116c6204655ae6a18bc01092bb12b90ac604d929f115622c494e89a705621e0422d88611b890576b9a862f00424aec4198dd480f31ad424386c700f2121c36186b50c5e008495d85bd01ae19543398675083a18bc01092bb180605746e58cff19ce34bc6e6858d0a9205ec55e415d82ba10a44b8894d19f925c61e983ef1a4d25363178021257636fc6728dc10b1a152455e415d8c5e008495d894d12e205ec1e9815d1b7d25c63178021257634cc69a8cdd0b1a152460c494d8c5e008495d8d0319e605ec0ae48f199fe0b846e348a99b7a0b8467e48419b1a0b8467c448784ba1b1c36286b5007a2104454961904ce122c24392a50146279c03148a985fe0854842898890830bfc45481b111e2085485c884105ae08544a648418ce6199c06b8841115206c46e18a071bb637e422d885b189d23c645481b105fe00f43178021257623c48ae8a3491e30bfc13382d712e122a617f803d04ba4a9405188f111521bfc8c2806292e30bfc01e862f00424aec8ae8d3081af035c4b849898d8e1b142458487069a5a5a4b8c9710e3643ec3398667107525c6363862f0c6a1ad459f80410322072c111496b8e52307a4aac9551bb60b646804967958a0bf2010c8af004113ce2798cf0929b08246a44519929a375428c8d00929b19cc33a841d12ce25ac4308973129a33f44b88cf892e736fc6c8897188b60fbc604496b9bde2534684496799fe25346e548338ce619d420e8667108237bc6e58dbf1b2237ac43083ef106630a24aec6730cce21046ea8ddd1b8e37646808d8d0b1a20cc14b8b7292ab0b5c16a8d06929b00bc2c68b191929249606180228ffb37bc4308dd480cf34044308d0880431ff452f87fd0042019c2a186330c6a1ad44928c031df6006417881b117ba0f3404b87170a3202ea492c6b500ce1b1c010822490271b1c36286330c6a122424584db07951ff633386710ac91c5e6798d0907b633f205dcd371bf20f6c6e140979bde34cc1ed8dbe804319c433395190c6a18bc020819100ce150c12e86c70d8618cc33986b5039a07241de8efb0de609b46638223124a1bf438982f1113a025c058960d01761c5c010881325c502ee6f78d09017637e238bcc030c5e2f943fe84251a89146604d8c9e80f35c0411240678ce2199c03382ff14be1592033c6710cce54644a686710cce157c0a3806704ba4a9c01e86350ce619d4061802301020154b1288c308a6110c6e88da91b9a01e438b8d8a80cf5b6c0338518929b) (ReplayFast.packedGroup 6 0x113414e869f0ce619e4410882302ce40d467d903910b20d341a5846f176230520b3c44d074239a40f887d5041e082c10981d301f2059c23783cb002e0a2c1594167874239a460183a3005a344c1da806d03f2186ca18949d27e202d4246835302cd03e6601885308ee09a479b8f0b07b63cca017cd4121f60e841d1802d000203e4114880b0df61f5473486970c5e00bc421827d19f6083caa8825503a608c4998883d056509f60f886df0c5e3b241a58477057e0b0438887430a7614fc33b85370c4636d4367859713f900be7648837005e0b047e142298d2e568c15a40f98c5e344c07c810d2b46350408bd0f3206235d4225883703a608c441e8d4a821b095481840f99cd207c434b810d1d8a03e489185632592157a086cec90ac203f42f08a2504f903f6b6f86072d9503e636f8ec91d8a145428d80f901fa338c54b827c81fb18bc3759485117a29042aa40f98dbe146c28a8e6903e218bc76490291aca095410787f303324fc44f940e7821a1212000c3a1055a160407380011442193c34c84528003039c07c83a1074603f41338745077a39a40f8821f0dc2000c00040fd81ce03e41d083a3005a39a412a81d7055a003c2c083bd14be2b1407e90fb04aa075c13387450b02297c5628d131806112c14e867d0aca350455081f900da045c4008e1305b23b3208bcc851626147c63582f5016a382a07ed0fb089603f45f6867d053903f687d8d1318061e546a081f900da39bc71283db1cfd03e61d0854f0e02297c562802d07460d341a5824717d603e4336867d0aca43ec336864f077a297c5628825089a4f9c07e8c93182a32145b18b1312fe135428f82f51d6903f613387450b020ef452f8d13180603f4a4e8779016a32e477440fd98063504689951b154207e4094968b100201b475e40f98b020ef452f8ac5180603e414e844b08420954a3286ad1c8a38dc1ed8e2081f3113c75c845281cf0e842a7870104ce1d142c083bd14be2b140168c0307460c74004834d06962fac20b8f6501ce03e48e3821302f2331c9e78be51bf503e612a907b20f240fc0a08e3881cf153c38086fd1f7e20aa017c02f13e500b6016825f01f9026608b8f8480e33b247e1844b053900be1079028805b03f46018d41086e0e840f5802f054203e40169029041e27cc1a6834b21de42841a7824b173a19bc34084b521ba0fcc4218228805b00bc07e8c031a8210dc02f83a3063a1ec43e887d521ea43e4879887d111e40a4107820b1e1a3fa4016807121e20b9c7ce85c3022e026407384ff0ded0b9e1aa935f1aa103e61508d41074207ac376802f01fa3b241d1844d08a64e740d58b9d09be2094b30820f0416084c06c834f06aa0d7407c8421076639a423983c505ce25ec1fd83350aa21dc43678fc528f10cd679b8c0302f62a82173cc03086e123c3fc899907ce004c6d087d712262194444947d0bd622fc5f38a7e856705b40b3838305b23ac484d402f81fa017c9c583a11cd207c409b82b30a9e1bfc156800d005e03f46a083a30dda0a84226966108a64e745ce8825042603641aa80b908e61b3c2bd82410c3621f44448aa103f229fc3688af485673efc87d41378dbe144a07ec05f01fa04dc593425b82f6503a09bc05f297a03f61d188851806350421b83a103d61bb424780fd026e06bc12d844d08a64e740d58b9d09be5984412820b01b20d5407c8421076639a41e182b312220f9c1f287f902f625ec55042b380d23b2460188cf11762ffc5f38871154232ec2fa86051941096e1d08c031a8210dc07e813700d20acc0f584dd04b630ac25e90ef14be3a6a12dc1ab173a0d545d2825a826f0a849ed80fd81fa0a8456840fd874207ac6018d41086e0e8c0d7806905ce0cd42298e69173a03f49ce82130416083c0d581af1d92300c1e18cd51b2e20146628513026e56046ff8521016a32ca19ac1eb173a0d5426f81ab083e20944358cd285cf309c0d7844d1a8201a40d78c03086e0e8476483a31cd2137466a9295198a1b7c68d8513041e082c7868e4f016a024c74f8cb2856739a41d042a7884622dc22081ab26550a869b383591285095e72583a10fa20d4412b88c502da0e0c107903284af05b412b829911c2394472482d91bfe083c7184257a1360b5c16c92e51e0a083c81041c3852e0a84723416da15a448414c8e5a82cf3c5c071cf05053237fa04ecaad190d013e027845e8057297c63d800902ce3c14071801300aa0c646018cf52aa21d5c0b6802b04ae0ec41d3835506a63b44788809d00064fa479683d31e161fbc0b9827704aa07540e1961f082231dc1538455150e0aca153cac90aae1f5a13bc24b11ee100212bcc7b029e000a015c31d067a00aa0b6ca5f00120c646018f2507c23b74105800282cf31ec0b68735052e300c3ab871502ce095c768835d06b2004c78883f104ee23b449587b884af0a5c38a804f0f82200a0b3c29707520e9c59987b1027210ec0b38ed082db0c7419a802b9da204e41d3400993e60b9c7a183b7001205b4b80802b1e620b5c7ab402b85b20b848b94009876e0fbc7a189f3001200ac16c912d0a9e1bf454d899d1f5d00ae7918f31180616041de854f055a3d8c77186fd0e02002c00783db14760a2454d8f5112760d5c76a83cd253a3d8422a86a080130edc1f7802b09fa1c544f982570e6a01340a083b904f6)))) (q (q (ReplayFast.packedGroup 6 0x23c19a82a700020e8487d852b0e521aac1a9c24718050cd61538a4321f50376067878b293a35040fc8a0100de38c2047c353054e1c0400083a307420fbc06e87d50e421c943c391b321f63004601832b000e350404783351a9503761f783a10c920d6c1ac834d00020e8c1d087d711be001c6a08c03093a128c5898a4b01ba33ec63a843113aa25fc47043ef869a00041d08c0307de0c643ea83f1a97e0cd400343ef89ca21bc1de87030aba089208bc4e5022d0f9e2d2803f2bdd0f9624984a113c50a9e15390fa87bb300c1e6c49d07a10e0e1c1892283531e2c2d881a8876f0d2c1db8d4b1cba13b41e2c865190e5b2452643b7869a0d2c1ab438390ba13b44be435786ae443a155c34d069e58f2153c3a11806000405883a11806000400388b318060e84000854f054e113400384a307060a841d182ab0faa292c60a8b13192613541d4834d06b2237c67d80dd03a62f2c470861512fd0ea6434910f205a0d2c0e98357a14a0a6472942ab86ae0a9c22683a10a9e300c1d08001000e128c1508c151626324c26a910d06a65cbc155903087070e846018001000e128c6424357867a300c19ac3a1094612741d18356854f0e8460182a707460cd419e849d09460d5e525827d19090cf60008006866b0e842a7882d00020c7419a8351069a0d2c87987d521de0cf48f491eb23ce225c4328748867b0e840008c030a9e43cc2958c1f0faa224c19a834b1d920e8c24e83d111660b04aac8d511f86329219ac6ab0faa43ca153cc0307420004123c00703ab127425186311165059e625887d18a5045e1989186816b444487e82e11e2100be003802d893a300a015cc91005d00260048437087610945a6400993262d842158b4a800300240008c0300560a84a9088b6805700b40008d4121f6300c2138029266209a2004cd41005a300c0008427005630444c983a100120e8c08b81d52e02108c68982a1041e2bf40948c0d016a048443995308057300c000843f074200241d1811704165c04211802d1a260a8410782470696059c2be80b519ee3c5c76e8f0707c23c743a0802b1e31091e1078c03087e048405a8167a662320c588812918d104865528f16822f300c45b825503d62e7426f8355054d0436340916d279500260048d40809f11bc7344009809e0d546018001084e10f40168009180607ac1508b9d116d013e0008c03009e0a8445b84df054d013e0008c03084e10f40168009a1f62e3c1868268800300041d1802d1a263b2408b810d009e04840048351069a0d3c3eb947b0ec215fc07e41218002045c086804f074239a4acf8bfd21f500260008117021a013c0908009074207ac37683a3005a344c764820f042627cc73490fb09ba367c2ba8a4301fa4b3c7e192de824300040f581ab173a137c1aa8ba5083d013e15083a3005a344c226804f2cc203f208bc001054200241d081eb074600b4689837f0faa1f4c08b844d273a2e7426f820f01b20d3c1aa80131b4221945b28c8715761a3c15986ef2692186c636411780020a8408b8009005a0e8c04986ad1c9d045e3ea800100120e84999861b022e1194916411783d61bb4107821313e60d341a7824b0cea4fc4734410d80020a8400483a3005a00bc879804f85420e840f586ed089a114c9ce81ab173a137c412869b04160d541ae842110761f5c3f78a2f133100be04986ad1c5d006e5129574801300041d081eb0b021d14133801b0a9e00b41d187070bd600bc06c834f06b2002402785811a260dfc09b82a108a6209441d869b0d5a04b42e688bf130e504c550404fa6ce1132017c2670e8a160452f8ac503d62e74017834d048e092c4a7866f0d025194226813710761aba017c1eb173a10b4004401b87420d441ae835b00122e74125844f0d020a72000c3a1005a0e8c00087ab06ba0d440178d1318e22c3c06e87970fa61f44642895118ca09047d28f9705b2006c768402f80021eac3e9835d06a21f443cb83a3005a344c1d0837f1796451c2fb80dd197e1dcc7e34001800243ea00dc20f0035000601780011541006e00d9034800300b4601810d190a1b64400802d190e2c3c1d08e69000200bc0278117206240dc69f903910ca1f5c816874109b21b840b38268822f0e8c0168d130002013c1d0802f1a82321c5878255041e084c99882692d16045c3eb81670a563c740e981211cbd059e73481f1091e326440e8c8510921dbcb7d886310a226e44e2931f2512273c63896b50b861b9a08bcd73022e447a086c3a1074600b4000804f1a82344c13e9031021a43cc107816684fb181c2fb860103f22f2cad3949c82cf1a7c6018d1303a6059c6b98f15022e02d488f949d100204a458941678c0e17dc0fc94311795013e1d08d410faa000401683a31cd2013c12a820f2662059c4f9834d069611bc62f826882cf0e843ea8e69009e083c1d1825503e2059c41b8839038a074c13e955105660d4c41e8231159a12da13ec3a10faa39a402783a3005a344c1a6834b02da3974107827d19263214589886502523c44173c0b5293909f6734951b0ef2527430d851f03f25a2c0368e5284d31a2432e8c10809f0c7481b9033206a33ec3988755069a0d3c1a5846f205a3e148108bb1009e1ee20b3c3a10faa0e8c2958e6902ce112c41284d904aa20ec67d866f069611bc2104167874239a429587d5005a) (ReplayFast.packedGroup 6 0x300c03d813f234e0b4c65c8f771efa119c01883e11ee63d0c1908a5f1c220704795829100ea3dea0e0c3ff10dd04fe2c0807b158a300c79e8f3f1dbe0f6c1f08f2f1e86119c52f886f07fe18f203dcc0305a20b7c03d409d8f2203bc39087370f1e1d841a1407ba32201ec7ff820b20a901ee562918b07c20f6c8bc917114be39ec437918f07da0ffc51d913312761cd414c88f32a01011664087e10fb2523c1b8836906de01ec3ec836f06d20dc43d287970fc217aca4787a901b220dc3fc800b001a07043948efb008a29e401e81f310120c5c5508581013a04fc0cf9465038a041c0fc8aa7293a3ca44b1895728b6120c12f8bca813b123c6018423089a108404e81ab288e08e40838aa7293a245c0bd8b8f055f017c9c58a82827f1f641b7836906e2523c3f0883900f6002c00681c11df65cd40ee813f055d070654f803308b901ee6a085eb2bbe2a7c22e807b013e5aea0dfc20b042a0d2a0d3c02b104d03be3618c1f1932184a039cef90b0a43340e787de80ab0f1c41b80ef042a082c19e8055039a0c340e0973508ba0d4c6a0883d153e557464c868280ab0cf4102821504320c2c95a8efb00aa2a7c00c87211cd20d0c3c792cf00e61d0202ac33d00aa0d9c2348e572d5101565c983c7042a081419e830b006a01541058035106e3b242268421034e29040df87a11901015677d8ec9194e0154226808b06d60a041ff834d06c61f14640434d953e0064390836d1cd10c2e19e82050416085410c834d217239a4640845d06a60d0c54f82f9259e1c843c98073861601cc3ef846d039d0d4e267836106a30554418815d9a26017c0ae434d867a085400c834d2e6a2a7c1b196a8869b0cf4b9a845c869754841ca844c867b00ac640432d93ba108218fcec90a061902185c30b003212ac73440739d9201cc3d481f306d901ce0158ec906ea01cc2468bb905020c7c226407380e650f217cc1b11ab60b4467a42ab8ec200643c98c0305f211bc39282130432171a153c3a700560ec2150c46908de11d449042978056009c1d342478ece1f0c7e194fe8443394472f83d91c990846439871083ab13749b341a98dbe002c0c780b08243568c0c59123146e335a06ec75f10e902c610e822128e62f1a047d0df0565018e6018c7927622ad2029c03729d900ae047802b00a632b487d402b80a600ac00083a30742023c031825500f10276a32865726161082031c1ab0555014e029833c80c3018404e8a5900d22b0a029c02b0742300c32484a3092e127461c802b00020e8404783bd09b258ac3f3402f807a46da016d127220e0b5c862402b811e5b14017800107460e840318255005622841a8802d0f1620bc049402d805e0e8c03183a10002095401588a106960d4418e8e310fae0f9c81a9033205e0504810402b811e00041d1806304aa001c01783a10fa21f54058834f1c3a014c06e912903e200fc3ed85630d6e1794016802a81bb00bc04780b100a60d3c3ea87d107460004a0d835280a7387413087d500020e8c1d08b6f03524d2c3c3805303e2114c3de40b18faa0e8c01783a1016206a487d40b1805e02c42d887d500020e8c0318255000e38c42b180dc81630e841d18001005e018c12a87d50162001c8b291b30f1638c406e85630e5e354c01f8677178e38cc0cc40dd87460e8401686ac816340c43c387230f16158c06e4063811e07ac01783a10356137cb1e83f906ba0d54155800100c623a41be8c0280c71bb40d584df07460aacb1e8ec9005e4e74108820907420d741aa966100021f540318453104a108460181d5024220ec3b8869b048e1fd47e280b10055091e10892cf0b6659ca090c839024107564098b3a82431c8410882090dda4b3c0f984cd170e05c2031c9290c2e105c3908063259e07ca081c8e11ca102760308c5100de0e2a04cc66d0cd6572a017c3a107460004081802f03aa0954067402f820600bc1d1834f013a1f540ea82552062048404c8eea83ab5b1404741218746344a04ec00107420e8c0818247013a293c1a58121011e4cc443b409d869a0e8400080b50746040c123834b06a200bc0479331013a1c6443b4121882a224c1968297215a0b84090410383d600040ea834f06320e8400081eb03aa0d641a78947020600bc1d187d10faa24fc1e294be83ab2e74047402f87420004017411789da001a047c117054e023c87d844d1485023e150833d022e075404780010742300c22688b7093a1aac1e8834d069e4e52150c117214643ea0eac08f05420a9c87d87292e11045e150808f83aa0e8432482a703aa1c941d0808f0dfe000443782ad077a003408b962b2589091e12a8b2883ab07541538001048e0d2c18c872106b5091e60181d5011e0a9c00083a107521c8405a831906a2091c449838308990ea660181d5011e0a9c380800107420cd4226835b016a0c641a88383949e0df60038d4109da128c4be8e5c86b70a9c0008701066a113c2268c0307460e843e887d51802345c1ad83f1069e179c1a9435b866a0734610893286a7001c1db8d4083ab023c15387010dfa00041d183a103aa1f44390878723660a2c601832b225246dc1be41d583aa300c226808f00020e846a0800707521274251849519250cd64a08d6918050756047800107420cd400083a11806001c0ea838321ed0cd61a990ee822f0b2408b408f869a)) (q (ReplayFast.packedGroup 6 0x1a7c64080bf0312061410c82150416226c764852b039a0c3493e811f005639c2186ca9f056600acb0542698d3e19cc41d41798d3e05fc0bc86730aa105fe33c883a82f300dc44e8d41190202fc10c81f111361a7c76492cf02f214ac01582a70fa21f540e68d2924fa27640988071180213a439181f906762bec1f34179817e06240c28219042a082c01b889d03362274764927d057e3f7c08f40bf817e300c01b889d02f2094c2e3417998060a9c5858d41071e0fba05fc03703e22274ad1889b08e611bc23396f726ce02fc107821304a60a9c0ae8a291d960d0c6a08aa103320e3c82740bf806e227405f811f854e0fc46a040bf806e2274640846f2b46226c05d8cfb154226e41e5800f089231ba01bc89b006e0f241878eb2806f02fc01b889b180605e4126811e82f300dc60180bf0b8d047e19884e5046d03ae21b842704d102fe10c820b006e226c7648637176501d61ab8d40806f39a400c889b1d92099c17e852b006e072c0e68219030a0624b0981d10dfa1bfc38086730cf221544f88637066213940bc815d09f6055473885d30f5e5aa201bc69f006e094c03a93e7107501d6295803704a639a417882fd1136213c13380191d92020c03e829d04da2f1c37f821f132a320405f93b50fb203ac4d840379cd20bf444d884f00323b246408075006e1f6408e84e509c63b3c4a14075ab46226c427869f15421ec473482f105fa22bc1338019035e300c6f8833109ca057408e807510020c3203ac32106e605fc08f807482ff3ad475e817f1d290dce7ba83db1ea50c867158391200905e60e581cd0a1905d6198850d02b904769988e691a82021c10982010416083c9b3815d0d3e0cc408e8175115e05e45508739022614ac32281d317da07e40368eb51d7a18e47154113915e0bc41c98efb2bbe1d6461886330016003414581df0dd615bc36785dd0962044a0efc8d70f5d05d6734801918060c541b694a903a6117208ec3c906423aca043c69f023a021c10a827102ea077c1e48321a8c20c3e380870d00e105d608e8087042a09c464082671cd25ab406180d10032350410393670d3e3b24601836d046e56d441b80230fc205d40d086232b76149411a82f51bbd04769b393310661021e9b3815d0a1a04741908e690032320418782f126621f841cd87ab0f5254c41b994eb03b6021cb67439b93b24c5cb2e430fa6ce05747348019023a0c8418a8907061e59744ec430f80320c541b190cf1a820c3c8874321a6ce451a043cd41003232043f0933102ea021c4578559062a0a4ea54845c82eb00643f0861b0186081c3218174810f1a7c89187391a824d9c9988331003232043f087b11806021c37f87010f5e0f2418e83210e5a191441d82f100422fb433c81cd0e8e488c1cd829322ce46fc1d3875323710e6e898915922b61d4c79343218d3e20dc394914f06c60c82043c69f22461ce46a0801919021f849988087103e20dc60f87af00aa01147a296e106e60bc4190d0cf04ae0c3c0e385570735021e322807117da1d9c043832082eb0064764821506120344061821b040e502401190170c6a06740ba8ae315aa1b3a22bc1cb23ad11564f0849b13d510fe21f84551d6d009621f802508ab486c2a49220887f10fc75a854b243910fe2a38c32887734fc69d8202885b10b4843906505b63bfa216c42d05c24102216d05d05be3bd2215d66900d259fa212ce1d090216ca20fc6cd0d821b1c35d847f0ffd1046051938e881f436c1f08fe4880320244bd43fb9fae41dc1e9906c87f302bc26243f38dd6562a027ce6918060fcc30688a30436013a1fbcae100be2d8a1f9cc030c1a11bc0cd43f1abd240941f7c38d1a250f1e7a283ef078e1f92027c04f1a7e212c3a043ef8d661ad43f243e7a156443c19990c0878f1b1c10f42d99cee0b6470543c584164d44a2989f887631ae400c81ab03d632241d88315043e423cbac8420877328a41ce803105a50b06990846f058243fc05c40058eae00121dbcf811f360f6c7d443b1841e51b493843a999c631920e1c1c3294106660b18198864309b418a430b8d2e1cec72141c18b52188a05dc6e126ae1b2c0f896d280f73a5c1654075a3820f6c8cb403187da2b1452f83fd038200c403a80bb05b245a477b916b1cda0a6403d40bb9e422be47a58f471c0a01ee02683b926dd01d616f863c80632b1405d807b1c020c2c79e8f7b1eee38447958321006201d2169c39d18060b4c11c807b19710b4e1ce83a905b20b4c1d343a99e7e0f6c7b440bb9e9a47147478a490cbd025e05d8717012e0b7c2c684ad18c50e9e7a08f4f07b63b821d1cf1305b242f20f2cc03027e1edc3d983db03c90e866f381dc872b005ca90946d03490e2ea878ad887070ed42308299224a3fcc1ed90e681cf11bc84880e686fb1a7c0cf801e86df1bb4a8b84e51ad90db619884e503c10d76129818925b10d6e12986df12d21a6492695a486b3300c22b85c686ab1b84b5585bc86971fec02f8be483bf077c0d18a76861b0fdc90f922523121d4c7ba430ba94a3dcc1698f3485a3098c9f340a181424a1418a425d8dc209720e8c0412a8220ec0e8819085231b4434382a91571097e051909122f65a9a027c04f145107968d38ffa82830c7415f814107b607947134141a33244d47408141233508e68ea900b07b6467209fcac50b02) (q (ReplayFast.packedGroup 6 0x1f440f8889d1a82276403b847708d244e46c08d6d068a343203bc03700ee1eec03a836b065d01de72e833906d6444a03ac03718061eec1b583ff0fca20e41db8345046d000e015889d00ea22bc38d89272e025474322800300ee2fb429881f880eb00ac44e82a717de07c401b8d3f00ea40d400184770a7a14cc43a80031a7e300ca4e8aa10ef234ec2628fc902f6020e1578ab880eb34fc0158825006e01d42a887d1043249f44ec808306d6408c0539036810727648119021066e40da03ac7d50056227415380bb00ea1c84201874104f219dc7a281451aa501d660185c707fe0ff423789d9205a408c1999020806f4cc401b8075165e003caef9461033a005cb7b80830d3e227404382a702ba35040578d5d2c3e392c01b807528c2227434f8083010e0a9c0ae80af165e003caef8d410156432c41b8d5d19020674b7b87ef1d9230840508c6110cd021ea30889d165e003caef819d08de1fbc764818d04a65bec67d4083806e01d4998946108ce4d9a03ac0370d3e0304b9a8efb1be201d40ae80870106112c2728087010603ac1098201006e030445797350e52153c1c987092246006438d826700ea112c64081130fb103ae01b80870182020c77d871b04ce01d422580ea810700dc04180c0823b1ae43f68bf2821b13940ef40eb89ca05d2060cc8101d6030400c8075021a46d401583150fb20d9c08e410d818222740868087089613844568d41026a074c816413588961a7c1ab8d6d1a5104360608087089622742fe40eb818201d410780eb1d92085410380d101865ab4ada80232812189c09a903081d703ac0608303003201d4043844b0fb22274272811c81d7083c060869f1d9208546f880d10186250c9b885b71bd103060438075054e00dc06080550396073410a80eb0dda1bacaae85de81d7021c06081cd006e015403a82a708961a7c694845c818339a40f88075006e0304075872119321d04370810d043e16cc2d887ed101d04360438075018200dc07587410dc232643908e6903e20a9c41b844b0d3e3b2412681c503a608c45bd883d1c96169c25d83f7072e40ea075cc81010e01d4153844b0fb203ac0e98293145103ae0438075054e112c34f80eb03ba068480b845c81d700dc0438075054e1f843ec80c11cd207c441b869f038e01f40198d3b0141030673482a70dda05740578d5c8143106490b407d9e8a087cba586b50e7208d45344075806e021c41b869f1d92030403a807d04a607c49ab8d9b103e100c640802b0b261f643f087a901423d1410f810d0d6a0762050c253018e02f40a383a080fb01d401b807d01071ca42a7889c80fb01f403a869f1d9203048078037010e112c129889d03e24d5c6cd854103ba56d469481a11f4e56bc40f95b5131613a424682c7015200340aa87bf27be028203ecec9010e01d403e808309520304ada844b169e074c04480371df61a7c8078df712d23e9cba695af01433b2425484e9091a3a1427489d905ea442c853833f1f4101d634f8ec90182403c01b8087089639a41298a3301420cc407583c700ea3bec041807d011237dc4b493770c5101d619880751cd228cc129871b2bbe057c0aa956d02cb186464040eb810e00dc1298e69003228cc1cf80eb021b01140aa40eb873e3b2477d808300fa2ebc5e382b71329030601b80870d3e3b24b9a8055039a04c4060844b115a138434f8d6d1a5201d2060c037010e0814764869f0262073402a97350896227427480c10d7e12340b28ce11a810306043844b006e0154274889d031608641028215039a5cd434f8d29018249f424687ed2df60acc6a040c1ae6a19c460f80ef0c821c9c17a8d6e81433b2427184e500aa403a043d331006e3b24043835b0142207c34f8253288a0d74aef81311f6e04345eb80eb09d211a40608403067a2a7a086c35d2bbe094c764835b27d637dc6a093df05ea02ac87840eb81422274043835d1d921a7c1299445178e00dcaef81311f6e32046a0887301560a5c6b28d6307f20d32055c0eb18050286043869f04a6511401b835d2bbe3b24098835b18064cc41b6836f0662139410c8bd71ad6320401b95df1cd200643cd8c310141021e01b869f1902021c01582a7113a04341058189043208140c2818b186205e437693671286067c9e38dbb1e1e138c055874c82f3021c1538037113a04341058c8100561c6c32984e705c5043604382a7113a320401580370e361a7c601928f0ca60db2043c69f190221cc01b8c03010e099c457837d0e52007c2a781db2e6a0bc4891815d0cea19ec34081a3113a080410996e106621394089824306ea178a043c69f10e6300c043928f26460574057836d104a299c0d182710ca6107413f835f153e08ac00c40af913a0e3c6a040878d3e021c08691d6810f32040bc80870cf205fc96f9722810f00dc0c5889d1862006410a8315030a081410c818904163b24787889f015e16dc99887d909ca021a0bcc18b042a05e434f88731cd211a45339531064905fea9a8d4082f300dc2c0869f153e1c846e941418fc20444311948f106102fe4008c84806f226c34f8c03006e22740f880bf04ce22bc1de874510de297c156854f1be20a74322800b001a1bf49f38bed0516084c1298c81054e057442281e50f9a11a46a081f9071e01b411c81411d2502fe34f817f006e22746a0826902f2) (ReplayFast.packedGroup 6 0x3a45cd82f50cde1a04828807c815f367433a8054813b012c03989d905d6175c802405583d61bb402a4097806e01cc02582f1012e09543124097980600dc03981d9012e2a840bd804b0982139c44f82f100320bdc1758a310a660bd403e85230a4a00348a8407d9bbe40646f0820500ab0864a298458809701cc07590fb00aa00dc025842300e60bc400c82eb18061f6407c83630d36350472580650dc652740ec8aa10c9a07e202ac04b00e6006417587d90fc2025c4088037089a204441b803706c60d9c02a87f9084601cc15b82f100320bdc1758ec9180601f41968421032606ac6a08e4b00ca10c401c835503b22a84a4e817b0d1606e444a896d289501f64088839106e0d8c483805500e60bc417b82eb02e64da45ce8d411c9610c403e409780e603aa025c07305e2006417587d906c6012a039ce69012e01cc04e80011901027604e8ac521724574394800d0d29027629e8e6908ee11d487d8037013a21d440f82c728a639a423b853d08ea21d40ed84771a460a841098fc8813b43ec734846f00e600dc6018d3f04163584001844c80e739a487d817f013a01d43b08073054a1c847648fc3006e3264201876f041605dc2c087f91806123c6a0801307d6244c47e82e5015e0e041c68d1313b2187ca2480550c3a03c44368d65006a5394265409d82fe160478f807382fe034c390876108061b8472b847719323be404e8163101e43ec40481db013a034c77c817f1932395c23b87610806073c2c08ff102c63fbc9c9873702223fcc039850f1f01034e04e817f0b02034c5fd8e69033a20440edcc03006e2a840bd81d9971e06b6a46947c833b11dc23a817f1d9243ec405880910ea32040d3853c822339a40bf858101a63c2404e811108d22a04278847708ea3b746018ec9190243ec01b8b8f0fb205ec55088750dbe15e43d4853c82233b7467a8c030ec23be472b840321f611a423b8163006e27f43328f10813b05fc2c080d319ee034c0bf85810dd61b0437686b31aba0b7c6be87611cae100c04e90fb08d21ec410f80371ada095427881110c3e35e43ef90cd270e34341948d54831b1b4434382a881a7034c0bfc0971cd1034e10a8c8102fe160405185851cd2207c0f8820f01a6100c64c8d3f0b65034e734817f102200dc40f87b5041e16043ec88e50f56013c41b844d08d211bc10d80a31d92108419686750cf6034c9f8417f9902085431785810146161473481f10436083c0bf90fb11b2202469f81f10b0a3b244de8199034d05fe390880b07aa1f643f0928b0b3612c20aecec9166e1a5c108409788de11a487d889d012e05fc640882500061f6441d917d0cad025e87d8097000605fa04bcc810ec243ec04b889d006e11bc601818d0e4648ac0ae82c728a62c2c4ec83811a81057687d818d0f0e0aac07c809708d243ec44e803708ee11d423786670cd219bc94593f10b261eac3ef8a6f049609540ae82e706b106363b090fb113a11bc23b87f708ea3b243c98fc30dc220ec2a892870cd226f40e791628317000c0bc4097812e43ec44e8037124e14ac07c844d0cda0b0204bd0fb08de22743a28ac5245600dc601818b0416083c1098c8104aa4ac4493802b0b2603e404b866927e1062e44e892721f611a444e8a5f08de00dc133852b01f2113432b800306a505fe87d80372e1105e62278037089905d60c886a500862fb209ac67d1f861c9c5f640f9806e0ad2075d0fb045243ec44e86970df600dc64080190c5e3b244058c3713b203ac271822d022604d417e8d410026113407c8273228904d687d889d0032320476486fb101630dc4ec80eb045a518427186df18061f6409a8837168e081410083fa826b43ec0758697006e4b52089cc2b096503ae00c8c811d9243ec37d880b186e227436f8697006e18bc4128d4117e6210c07c87e501d6101c0d581ad09820d5c4d58a3124cd03e644e86ed277a139c6b640eba1f61a5c41286df0df632045f98d4100323b244058c3713b2227401b862f0d06333c07c80eb0fae1f643cd82eb060626ac72e816d0f76176c02e83f302160ec43238887293a044c19b90bd0b1a3c1a089cf050b1a429a07cc1eb1d76139c20d40eb8e762722073c7d9035649c4a90948f0f5d0306412883a801300245e98b3d08662fa205dd12b128d02c62d2803f225102ae05181ff2d4e16a4b2440a78946127464540a1854e31ca04dc3e3093a128c63a8c6b192e3172047c49d094631f2043c09b062d020e7538db5016101de10e81ed044501d639087611cf1019e41a88db05c20b5c79c4027806e009c22640538d2e5c4a014cd4b029e40c2013ce690007320401b80031f7e22741538027002700a46a04003805622741538bef006e108c001820f041604f40a9814f00ee35044ec805300ce14cc30486c30d7a14f42b8807500261ebc39e82b280cf2274153802b0006083c105821302a6053c03b803717de108c02980671a8207c476480830d2e1f5c04385672d42002c0069507011d021e33b830a81072094041869b10761f5c40f87768107209460193f720a2129471f80f90cce19a415980e70705019e44e9581256235dca4e82f500ce446c6b8927d0745014e6a08c03115e1c6c09b82ad00a6090455081f905ea527404386f50105021e4008779245101de44e82a70006053c09e8213041600ac41287450aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x23442b58957130a504cac88cba80231a2c601817b091e0fac48b8915293a235430d8bff00d607e2007c0030002012c5628581001e004401880270416084c1ce83b90ca2076c22840318022003c0188001158a448c01b80030b02012c60281cb05a60ee4511813f06961eda018c0110006000400787d903d609349b39665291e0dc40188183210a1bf43d740318002000c2c0804b073a0b4c018908a804f000c02588f48023099c000400f800216042dd40038002000c87d818b1f7d000e0008e6905f900060138001009228cc0258a2900020124063821b019a000c0078b6921f6004402784eb1072027431096a0809f012487d821b00f6000c5288192802335040008049019a0044045955d0e810126013804903e2012c54f8f710031012603d800300965d2c0138a9f00324c440ed90fa804f003c00090fb1902009c0244001a1f600dc03d80030096300c0778019113a32040ec8001153e081c10d96ad018634ec02780eb0c862a84618817b1a421b3a027d0fb006e013c077804b0032000454f96ad293a076444e807b0006003c2118c03091e25ec0458aa10766048c345817b0dae40b47ee8fcf07d22164278846a809f03bc025801900022a7c06180d1113a43ec03d800f1d920e94325804f01160ff40bc404f8022003c022845d080a138a000c0ef190227b487d803703b2227403d80030022003c2118c03091e0c0c00081791a8201a4027809728d2079c1fe949d15420ed4345817b0ff2245a077c07b023d022e03d8003125901ee03d80030022300c060824d03b23504034808b154205ec711408b811603aa060c24f13d9022e045807b049e0a9a045c07b03d61bb4001801100963b24045820f153e0be487d8c810426076c967897b2b021004af387410e22168c53a845c8117000c025820f262101ee10790fb006e09540258c8121f601240078e6903160d0c54f800300224c440ed897b0e822974a16847108b90126025817e8007082c0078179009243ec00c8e69042a012c00140498222082c0258cfb009243ec007804b042a2a7c10c820b002222740ec8c81154e0004b6389ed02f23504034804f03560f1434b807b0181013e008808a8093012c10a8a9f04160044024889d03b23204000879b1a8227b4034804f0117139c2608e3c809f003c0258215153e0124640817903561e6c4f681d91a8201a400090fb002203ac1e2881700221a4417a8e548093082c0ae40118022003c027804880a700d4029404f81de022c0258e69009d05fe00c879b175d03be44e801104160854007804b02f2000e001819a8117003c00881cd0096082c10a808b054e066a008d0fb001e00440bf80370ff201942118c0301de5ab4075817383b25274550817b273e512a077c011041e012c67d801101de081c10d820f02fe3b2439085a10b6239a43ac880f0e1234fc70a40ef801e00440b9821b02fe20e476480ef0e42100c4dc870b190224d413c40ef8022083c0ae409d96d22954201401182fe003c41b8839006e1fe40c0809d0032066464086e10f361b8c077861b002227a435e88fa833300dc60180eb03b232046a0949d1542512c3cd896d13da225412d418182fe012c54f801906861d040258a9f00320d0c0bf8c990dc206047b881f108da06644fe81db262106060258a9f003239a40258a9f003205fc64c800f107220dc1a189a30e423b240f88181033a07cc1a6419d8dc205fc0078839006e1c241df8814809f0064027417f82fe43ec4bd819383b63f220bfc04b041e05fc0a78a9f00324c4487d897b03b505fe03990fa82e702b41814123801e0ff4141409d804e003a027cbaf0f363202007c00f0b75004e0e18d50801f43ec0278037013a32043cd8173001e162c00993a3011703ac50d401382e6003c2c5809d009e32043cd8303006e006404981d913da52740098d4100d23a8c74e858d1c0d003e0b9809d1902013c3cd889d006e300c09194612546209400b800f25be022c9bb958103b227b46a08c571541048e000804f0f36227401b817f25be024c091417f98062094757811313b210d40f04173813a3204027879b060600dc00c8ec90dc205cc049861b0a3a4b7c410850482e7013c3cd8037024707644f680131a8201a4727407b913a0064323901500f5027604e86690cf2210a04ec04f113a03ac40f95fb009e012c00c8315040e086c78780c32d5a190c640404f813a048c10a820f009d0276091804b18062a7c829834302fe08ac04e817282ff012c091894882e73b2c20783e11ed905760258cfa8247320414b8013022300dc87d40e9990600dc55a40d383ae20e422940af82c6112204ec1810e420272056c145054d0276a21815d18b501ce01b852901f1012e039889d0095025e0d591dc80fb20942df407b9d92082c0c781870245012e640804b21f50156056807a809701cc0758097006e012c04e866700aa027434d81f9180600dc0ec8aa102f6012c6a0801300de02bc04e869b012e01cc025807d09c606ac01b82f100320bac3ec87e10a561ac492b934908b902be039801905d620e414a8e292a121f6204ec09700e6012c03e84e3006e0bc417580c1103e540c1658e99053652ec22e407d812e07ac02589d9113e01f411681ab04964774a818ac70426207c94580c080fb012c01b8097015e300c03981d9154205ec00c809d1462) (ReplayFast.packedGroup 6 0x52fa0a0c00128c504fe0008d1c827700045ef412380022cd208fc0011711044600083188213000455541078002088a081c001044903e6000821c802300046398aab024a55dc00840ef8002461c88480b481d703a421b843d078103a62648b550715039e00081b114c20b5467a40e5800221ea067c001019d038600090fd1fda0f5c87040c98002113c5bf40c580022dfa060c299058502fe00081eb235d02c6000821d2d7e4402055c14710f1029620f8424811b000410e82230d6a183a028c05129760422045c0a9047e11ec22c40758002051c4848c72800f43ec000872100ea2e8485c8bdf0ec23f0c04687930dc2455c003954d0ff2300c1ee84a3093a07c4a4182bf190a147c58987c903aa344c0ec827d011617cc2cc808f1c2a36d429f84c2811b000485c807517be1d8439087930dc2455c003828d2a9a2e84162853d03de26f40139139002a00343f690fb13b23f0c22b81d918065bec251849d0c8e178496185b50c3e1f3c30d8d13011a07e41c2806b1d21022e86982db1e2901d685c808b0e421d8403a94390f2616ac2d080a50f521f7a052c209014642e47f5843a8143000408b85ce813b000451980cd028a05340a49181018e3b2460189370a4e027204fc0c71d9202f40a481330c9605340158a3300e6460460180cd0002001c251849d190a31ac5de8b1319f6039429e85e518ea03842f78fa280e700046018a331d921bfc039802b2d2e052432488a1000205140a68149019a28cc3918937013b001c03dc4a3093a32146358c5d0bf2447457d8e2e80e7027403986210fc21c94391807b0ac5027604e8a3318060334059876f0e421c8c04f85eb0c4218640008007293a43ec0fc84a3093a48ac63a8c7d1f560f8c2ca409f80021c8c390876f0dfe28cc05e82c7180603343ef87970f56001ca4e90fb094612749158c0118ba31d44408c7c813b1f84b6a8a3302960102039c0011466001c04e872500e502760008a331806127425180cd18ba321463585f92596052c031408b8412018a03dca330286018a039d6af176d018e000919280bf0824020400f801e43ea027c0a31379012e00d8d12809300045944045972a328201bcd7b05c233d2007c00f005b0a9c3f040278d761b1c0f88890803b0004050400f80020284000800f18063b243e9802b004e20ec89e86730cf200742d286e1018a166c308872d137a3f0c016876d000e2ee42518497176a314c3cc8c42803b000441d88211806209419594970c8a00ac60395ef003a46dc052879511be17a400389310946082493886e4804f003c32287d30d36009c062809f014a28e2013c6970d3659e439686690cce003c015802700021aec0ff89bd1141009e000869f0d3619a4333800f0a56300ca4b86450fa600ac2f580370b52301c00e8623216a00ec49880452d2e14f40138ccb2d4e0912022c0010d3e1a5c0818007093a128c022848907fa2a8408982911909011624b84a30d3e1a6c0f140378002300c003849d07a20004007802b211214ac6018ec90fa600dc5dc90eb118e1dc201bc001098d003e0008aab2aee0494058872d001e1a6c3ec80a317f244143d481f10f563fac0e0400f8002003c0008931006e00743ca40418002287a01bc00112622aac09295770c22196c0558a1e80630004003402787fa11e41e7870d0591006630c87dc8023097c50f400f8412287a001c2750003320400080030e8a0062001d0fb00061f643cb87e1006e00440078001180622bc01380651df601cc29594972456596c57586190276108c93881d9154207e4a4e817b2e8a104a013c001115e000c3ec80370022003c44e8309004e0104b9a820504322cc4136852b245603e493986fd0dfe05e40c894530cd200c4a8386570022003c44e800301ce139a018c001008209b437f821900061f64008800f113a0c2476487ab037e583c0648351154e041a013c001115e5604008800f06120d5401b80312bbe19145f680268063000445795810022003c1848355000600dc018965b004d00c6006800b002200040078309115e0d5400189ed10620504a47869b2746042402280f8804f00044578c0303b207e45508d4105ea05ec0378e2c802343ec00187d9042608040008ec9002214ac3948b4710861a5c55080030fb21f84109820100223b24000852b0e522d1c4218669001e307c105888b07261fb436785d10ad605c434b92df0ff200dc41687970bd61ec4601802700624f0c024843903b1012662c8c8518e2018c29785c48063300c1e9817b02fa00c427c8ab101d22064559403180020c24001804b233a3d048cc803122c1009e00187d90fc2084c10080111d9200042958729168e210c334800f183e082c44583930fda1b3c2e887090ec600dc18487b1004d00c62c6929f0e3a1d5c3bf40278096300c0ec87af02f60c747fe90111dc61d4c8094011806e000c3ec87970fc2003c0008c03084607640758aa102f61a2c0088027257607e4018949d0c3e184412e89ed0ad601ac0d988050b9a23347398c748063300c247891725ba02fa013c03703b22a843458c0302f6108c247861b0d36527448b87f901f1004600780eb154200dc0ec842300061f8402f9537018200443fc80270d3603e2013c00f01d62a8460180030fc20044400817b0fb21e5c2f58001257607e4486806b293a06cc308825d119a)) (q (ReplayFast.packedGroup 6 0xac7ea8a9d10860014226828108b9035634b86df1d925604891844d05021d0c29f80831b6a082415b813a8197300c764804d29ae3f54060c83b2a821a7c03840b19466094c0af40819a8207640fc82f500de10f474e40719a82076421e8146809b00ac06a81e7056e3f4c03880051d92300c3ec87ab06d20d9c1b180b1010206bc4a193310662518401880c103360134b9a83d7203a38ac7c1901b2032267477340c194665ab4179862301c2519491d8bd6816300ac76488af0e4e066c1028c370df657b2040c02b01aa079c3ec836706d202c40408bfd2c7902c608a80c11d92032c015800501aa079c7e987d906c6300c07580e904ae5894b9a80b1028d04560608ec9019600ac06a81e70fb20d8c1b383691fa60ae4002813528ca4e8cb1e844d01d210844b7825681833b24065802b000a01c406a81e705723f4c3ec87ab06d20d9c1b18c03018228c409a9465274658f422682550842410c82f896f12723502060c5eb018228cc16f40c180620a3c154819b0182577cb9a8aa1043e099c0588d13049e07a2060c19b03de5cd414783210552030470081151c2d0356295842300561f643d58071000a3b2460180d50306188430f8a3303320da40cd8155115e094c0658172828f07640a381f882e700c41478d4103b2051e03782f881ab0354322852b028e0d8c0b986230d361594457845c82e75ab40cd88af016228b40e041478212073c457971904b1035629581eb01020dc41b480f326ce035413282b48103250c0f58b9d089901d612a81da80e300ac3f04005805605cc3f081730056300c3d880750d3e0204ad1889b227a54c43ec852b0f4a1eac13c81cd03a601c40a396ad0e26188c54c85430e5a5b6c018819107c63f747e68fdb1f9e00147e54191a132415c8339047000a425a040c07502e600ac77d81e703363f4cb56802b1df6066c0a380a318063b243ec93310bb21eac1b394611286188c198808117ae038203ac1730056300c764807514621a6c2ac87d92976032c50d82b51df6079c0cd8369269600cc00b8ec91df6079c7e9836725460b940c884310281032e37d922b1016069a03ad3490126032c5198075033603e477d922b26a505ce3c28ec91faa05cc421869705cd05ce17587cf0f123b247ea94d702e62a7404c96fb10721b7c5ec880f2246163c226827f2c5d026689e8099053905ce17587cf0f121e147648fd500561bec0b980b704f2071c03882fb0066030c275953b05c505ce37d84231d923f54a6b8065180608c434d883b0ff205ca118d349012608c451980f885d71e243c28ec91faa535c0328c0305d60bc470793310df60b9c21182f7107638fc34d8031051e0be60ec949d0c9a2a8217bc4230df61fe4032817285cf14ac2758efb05cd0bc601587de85d700ac3ef87890f0a3b247ea8c031c1e0a7437d84eb1df60b9c22681cd03a60502173cc031d9221b4118819085cb07ac53e42e3978e3daa16fd6ad0c4508f611e82d285af042c0e48f8b07ae3dfcb9a8f84823f07c408f42d58752180454b42d3893e59b211ec49f0922311c147849f09220b0c62041e983d2126461a82c3185d021e3c2808684573f540438fc2809b3a548ed91df1ea6450c8f0858d009907de31987091526392a0fad45f03ea08f4973856903ee08aa166c1491a7d0b263828944858f127436f8bdd058b127c2488166818305dc45980c10922127c5a98a9517ba05ec36f8b7c818322cc0bb8a8d16c605ec24c8b5d0f8e2d42026c04d01810aa68de8e870a9246e20f4c1e9187108c605b935282eb18d40108b3b055219040ba422f82d605d2108c5350dd659643d6874306c210342f4926f089a0844126823083d32ae46428b1303d208ba014c0291a710b0e67683e325b90b0601888ff12021d4448e932507ea0f5ca11863f10be3212137d0450b1a3bb2000c00104dd0afe0008a088567000444c40bb800202ea158c0010859021e0008086810700040414077800201da03cc00100f106a600081a8855f000449b42ad800224fa08bc001022d0aae0008a888553000415842a180020cd214bc001148908860008220851b0004146412580020492033c00100cd0a56000881285270004498412180020482141c0010f3909f600086a684f30004527411b8002046a05ac00101690946000825084eb00043f8427180021f8a134c0010f91099e00088f884bf0004374425d8002111a125c00111d109160008882848700043f542418002211a11fc0012201032e00080ca847300045cc423780021f9a11ac0010ef508b60008ea6845700044da42298002454a112c0010599088e0008444843f000427b421d800226ba10dc0010e9d08660008e6a842b0004733421380022e82108c00114a5083e000873e841700046c742078002472206ac00101a9081600083108403000418d41ff8002251a0f7c001145507b6000873283cf000418941e5800210520f1c0012789078600091ae83bf0004a4141dd80020f7a0edc0011431075e00084b883ab000465541cf80020c5a0e5c0010df1070e000947e83830004b9b41bf80022f6a0dcc001248906c60008b8c833b00048b7419b800231ca0ccc00122a9064e000962a832300041cc418b800258520c1c00122990606000954c82ff0004977417d800256520bcc0012a7d05c60008daa82bb0004abb414b8002) (q (ReplayFast.packedGroup 6 0x3b2401f862f02421b7c0d48187045a140c3d1855f17da54dca7e862111f62f24685403f980600c424e87f9007e08b4020818503120c7a020cc81154200c42768c03093a3b240ec9351010211344b2805f14660e54a9b403f9902085c35a86b3180600c424e88370d3600140098d410fca5cd405b8fd1204100be849907907b241bc817816f04c60742001c6e10d6e0104001802f0f221f443ea824518061794018849d094632146358c750bde40c2017c0410dbe00bc01f881f235a33ec19e9696807f00bc02086491902027c007402f81f20ef4024400380821b84047803f04ce420c37f89df000604cc017403f811e0104370804919f604ccaf78217069e277c01f83ad0eb2003a047c0410dc21b7c4dc824529c2300cb7d80cf0062085c1358c6f011d010605c80410c920ac205cc0e50dc21e443b082450f2609f4039827d16de0dea040c0051806004c02581f926a6018415a8685152201c4370856f29ae046c04089d901d2035c05c83892a522ae42e58c7481d32b4c66a8cc914fe3304303941301be153205cc0d729120e1c557887d1975020650e8b91152a2d8c59c8b77173e2aba030caeb002603ac025c69b0569004e002881f0026535cb7d95c90e12012c3cd806129261ebc3e24061ae6a1e6c9a896fb0e120a249a9845c809700149a880132df61c2414494d72b921c84b9a881f28a6300c50d80b905960acc2b181f91a8200046a5823d0095004eb9a819b0f3600149a8881f28a65cd408882cb01721bf414487270e02300c009923308f20184370820d25ce041408f80310f5e07247c989d91f1e0d047c34061822211e40f880051806041c12a82771aae524c92c8070802700149a880b90dfa0a240f88a1b2e6a02040838061106e004c6a04081800a02e43938a1b18061b84106813525ae11349d180808173286cb9a881f000a4d446018ec9102a316c7e18709051203a4370820d289e047405c8135822a047ea498070823b1134086411585ae00c2086c1dd180503a67648fc303e2041c030cc0304aa02e42268031116e4b7c72780610d5a21f424f842b17050386159814a81bb1acc3768255020d035615382e88197158c0fc40c1897e5032055c00519010296370817f019a187cb5240a38312031c07c409b92863e240be80fb17ad0266015913880bf0344492404d89b608da023c0470c3e4ffc0cd80310ed209843c38fc30d92064c0038043009a3f1489e95410d364252023c19b0062064c0038047009b21441ee404783261da413087871f861ae47e2816108fa077c22b949704aa4e54866879f0ee100ee5a98c431896387c620401983ce20ea002c02b000a006445783bd0b0204dc3a2864904722a8200cc0050056300c01d80190062011c120819b0ec21c841e6879303e21b8408140478056001401d801918063b24018849d008e1c840268d41071e344c06380cd1372383c40a87c51c75013601580050076006402387210062300c7648d5d1fca0f5c86487ef1c1e1f7c2d587ef1d761c8476483cd09d61c2c3c98bb901b9011e0028031005600ec601810902ba04946a083cd03e2011c1eb804d219212043ec87e106c616a4055845c809b300c01580050076011c1eb849d00323b2416e838f21d2344c3f78073034d011e7f282dd1fe90066601897b008e066c084800f05562a8405180310032596c066809a808f300c10e8c030062011c24e8293059e017c1f18d831b0a0134863405f8062300c023849d0526348c4148d25009b1d8405287931a8201cc2ea404783c60f8c10e82db1db900ee002802b0076001c023403b8056001401d804780be066a01dc00518063b24018803b0f0e1e0c1e68fc303e20a7471f82511c1e026201dc005005600ec60180c10a5600ec601866d04c60ad40ea95a3039a35040c582f50442446414f90d080773b2434d803b000e20ec15a8645227a2084ad18fc52b9214ac0e68bec8077066c084965b0fc200ec30d9128800b00ac7648005009a535c7ea87850f12032c34d886d286220ec60f80d5089a0384023858b1aee1594b258677153a1bec3f694530af6080c09d845d1a820dac1b08bc104aa3652023c02b08ba35041ff827f08165574341804701a2030c1714047805604ec15b836305c61f7c2a9804681c301343c28ec9019621b406a844d1faa1a6c41d87f929ae001460188af2e6a04742b195811aee09242f58d41006252740ec8aa10be6512c0bd82d312da291c44a940e81ab3b240268fd501961a6c41d800528621e14436878929ae00ac998871f01aa37c407088af0de65324505856500160034086883d15e50386998869b1076307c764845d1a8220f40fb955d102a5c3409040d58d3620ec7648641030a115c0c48503036208d2065c04d0f121e147648fd5000a00ac06580d50f521eac3e78e0f0df603a434f933101620384086c1f31d921bcca6497350016003408f8df11b920432074d4d701d503560158ec9000a0134a6b8fd501961e2460f87df01aa03a437d80eb80e2300a074c7090d3e4cc48eb80e92c4a1bcca64973501f2002c12981c50516188c1f9837681d34cc434f80e183ee350206ac04d0f123b240658c1f1faa535c002802b153a205436f86971646210c06a8b8708c6080407c810300161b040709331038a587c22e40e19d92032c0268789102a1a5c36f94d71646) (ReplayFast.packedGroup 6 0x41f483c89c1209900be0188c8118061274023830100562b9417f88af050635044ec8c2b01f20704139802f04de5272023cc81022e087c812802b008e40846a089d904e630aa023cc03018a032441e844d000a1a7c142951f050e06849bc88231119010e640800513b200c4601849f19aa350424e89ed1d922b3c02180b301a25ab4061800b008a18bc36f8697008e503c0bb8af712f6100412a880b03ce1bb47de82470fb1011e034821f119a234c9448919117e030442681272a6e25d4089404599622b3c6018cc300e2096c02588cf0ff21d44a25404393da00c46408c031a82127c5678069000a276466a81f1093a045c10f80dd002a23344699289123222fc060884d2a6e044c99084db01b2049c5f38027198602040bd823f203a161c658402789b606ac412862f0dbe1a5c65b841b17ba145cb09865b0221005601889ed281e096c0bb82c71541002e4f680311902300c24f8acf00d200144ec8cd5093a087c76480b305da0bfc06896ad1962002c09781270bd601142f880d901b6559c0258cbb2a6e3c04a498535175a57b43938572801727b4034811711724a2448c80c1109a54dc089804d156e136c7294009801209e407c80350426013c22684530396209402981ed0016008403f80151d0a02a40b5816f2c9a53f42bb83650659008647d86c101b9005613c81cb01f200d4109815b00fe155c09f822f0bfe01da005c1cb009e03e400480350dda025c96b952111f6002c14d4009842603e401080270dda07ac08386b50012013c0548043089e11340c2818926ce2f5c56d80ff001618ec00a8821104610bc3e18c810f121f62021c04f004e008407c809725ae002a013c009008e008410980f9009e02a4013810117ae02ac22940278042013c02380f9002a010c01381df0dbe4d447fb816502bd011e01080f90012011c02a81c304ba05bc1218fd32ada010c0df4055808e077c36f8009004203e402780a906ca043c0219350808f011c004802101f2013c22982430156009a023c0090042084c07c81850312010c027836528de27b4286833124a243ea021c02101f206140c4804f1d0a017400a802703be07c4359808d05a209742048961089d009e10396812a050026010804f001203e4005847902190056112881b0335002e590819c8013320400a84ef0042084c07c8c03009e02a40048db517ae009c22188b72e6a57fc41295fc8013002c02d805900860024095844080871d7492788b6804f008402780a91806005410980f917ae110c45b8097004e3fdc03a827d1fa5009e010815f0c3215dc03e40158042084c07c81fb13da057c00a8027027e32040218047181e03cc0fa8060809f075c133813a808f186402180a9000a043a021c6030275009e00a81fb13da008407c800b002e49e402c802701e2493c0214015802a07ec4f68213027e13bc1d7401583f627b401080f90016005c93c802701e20054021c1bf03ae0154091401583f627b401080f100b6005400584ef042603e4ad28fc106462f948a591a914da47b41938b32804f008402d825d082e009c4f683310a19009e010805b082e097400b800b042651bc08988ad20ee23ac821402182aa20c44f6401d854e0c1a000c0bd24f23b2406383a50c9603cc80f813301ea2e046098fbd027e03345198001044e06f40314001803a585c8c086fd0dfe158c3d781f90d46156c00080a71805007631a86ed04ea042404591ab08f2085c9b84011800e15ba007c00100ce23242a2854b05b23b0a003c0070d761b1c36086cd001e00442d88ac5027607c43ff4011801e2b1400381f10021003e562801d001e00ac00386cd0d961b0436386bb01ee013c0f884e70142092a00ec00f0056001c360887f0bd62b1401380e0801f00ac00385b1158a07ac0f880a109ce02ea006c3e508a9001e0078ac5000e187c2d1801c800f43ec0078ac5001a001c010402d852e07940b682e101c500860c0819b051a058a003c00d158a0a9c01580210a7a098400786e10a6605fc081928b0e461e0c7e1883b183e001a010c00f01ce04442ce81630b5a4a2c33c883b02fe001c081400d801e201c0108ac5001a0a9c01890fb07ba00ac4ec88510fa20ab439186c50d7e1ae4967817f032604f40a78043008e00b4a8687ba801b003c403802100561c8c35c8261037a44ac0068bb910a243ec0078047227a040c3238814808f1a6c687402da27a26dc2314021801e2b1409d804721f5003e0668ac50b62003c2d280210c8e00b2010c5b1001e008439387ed102900862d88083004204941538083011e008631780212575023e2d88125029234ea041c5b10b3e16bc98f86cf158a05741668ac502ba00ac60186ed021600c424e8a0f1a1900b63708103019a00b2003c4630b16186c1048647008607f404180af000e19dc96f954b2e71020e0bc81110132066a02fcc81000a017c2c586e12d5a186c8bf822880bf20dc6408177000a27643fc8c0300623b24a4986db00be17ac3108d1301062a849e18c85190e31c45af885d0932215c48180df186a044c96b8115021613ac7c840838d3618bc09086df0352061c1168f550a06042c5078bed1a1623ea02fcc810db65274211869b02ee158c2af8065039a14e40ec81b3119e1d44a258aa10dbe020a01fcc81180600c424e86db190200c4601849f093a20dc34d9493000a)))) (q (q (ReplayFast.packedGroup 6 0x2a8434b8cb71a7a09b40028c93001a0004111861f0702434a006c1af0006276464089ed012626b45fb8bcb0c2215bc1538e8a800f000c4ec80ed24ee1b540028c92800702ac87d4001800200ac3cd800309ce02840188007015a05348ca800d10d22b14010400d8f36000c015800109ce0284003814d015a0524018800d055e07e45c3843e800f00ac07787d10faa02ec383802480071e6c0038003003204445628079029e054c0074019800e027a001c00700561e6c29e853303e20004601809f124e05e487d8d41006200144ec84a3006e2c4c64984d7016a13a423e918310ea4cc403880030c42053c00c400780561e6c3ea802914ae06f43b09439000e1e4c3918c03006243ec00e8c01148609e403d40078dc2001c2084029aa3a1e6c0188001005600a42748c03093a128c5898c85042a00b4b62801c805b01cc04e402983e206e43cd8031000200ac601849d09462ef45898c851926085426b879300e607fa012cac5230a008601280ca803f1344a598bbe8003093c000401982221f5c8be802c801f158c00781f880031e6c00080f9077a0064010800104e21b7c07c879b0222098464e89df181e4b5c386881f089a0a8200cc00101f209a43cd8019048a303c00f4021804249e4015927103560a144a1800101f21e6c014858f077a00b46a040298f3600049388157128649e407c93d90122012433f866f158a157a010c0010faa055c3ea8145027209c493c826901f249c44a186df298219bc33f8fac803f1f543cd824f003e04e40d281eb01f200d4091401f82ae5384067401d80621f54015879b180600142518c6b190a00740a7801f004217e42f7872303f22f2c7808792804300c42b1807b1805007e3ea802b0f3603843b0879314f600a46a0401d848a033c3b0881b037a1e4c0ab8bc3180243ea00cc7050e1e084c164879b0f19005600382228017002c30f8c808017033445782bf0b7244bc2804005806232041418c03093a127c00c80050f3600ac4f6802121f635044ec801519aa002ca9b82550c564cc4089401783e200ac3cd801d05de4cc412f84e9032608da005cc8118060064018849d000a1e6c01090fb1a8200ac4ec801513da127c08b8ec90dda0934021800b2a3a0bbc3ea94d71faa0a5402295410d2e1b7c421821b089a1f942c589c30996136c1ab401593da00c424f849d190221f400b824d035a01a400f949d2d5a1b84a6b96c7002a330446985f7117e2e9a00fc5890c025acc089898d26422304746401790fa27b408b821f190254dc12a80db0a3e1a7cb7a86d30cc2180457a8cc11cc607e4a91812c800b007c10f81170506005c8d1801900623204601849f093a3b2401090fb1856001427489d90476093c1268fb513da06b406f8197006621f4660856f057a527401786d3289a07e2019c1ad0062127487d849f1902335465d82bd005e07e40768d40805f185443687e0804300c41628c02803f00c46018491093e059c0188c03093a43ec412821f022e0a0c00b91a302e2006426d9537003e008465b93310a562a84b8d81ac803f087c08b8283002e468c26d9537180643ec71f85fb0ff22a844b281d921961a7c0d1801e8043320441292df18063b2401094d7153a3994439869700e100867648021102a14aa010c1f1104a4b7c34b86dd0dbe1d94591819a802f43ec0108017089a1a7c6408d41000a006408b821f049a13a48de8db31b620c143f2913a8043005c64d8018802f43ec00c80311902300c24e8117043e00146a08021002e00bc1048033238240341fe919e80670f641f1900507fa4002017c0d32c4a392caae84051b621f9200bc44b104a300c764814300662b2c9a58255012652ec52096ad2642005c02b86ed012a012c3028174804300c46408c03093a35042258825000a0064764802f041a02043178697196e063cb09819b29ae010401f803b02a20082020c6970096082c979403b8d2e18bc2c5880910ce1f7c39d8a750abe2b8c265402f80623204601849d089606b42488d41104a001400c849f022e0a0c10f8ec9032600bc0cd813b29ae1e24a4e80410ff2034c60f803f00ca011c55086fb2afe1b7c54e80390a4e15645ee821114ea00ea023d44b25222ffa020cc03009625ec0a3403f81a6307c725955d0fc900be6018031115e5604550817b200a10141fe8ff920020f648068efb20120a64713401980623204601849f093a1ec408b8283043e006401f802f009900fe0188c03093a006487d8047022e00fc01e82ff01f100fe6408031180612743cd90fb0032011c6a0844b022e013c01f8d191c7a0ff471b83d91c625cd4722403f990200c4601849d0f36013c87d869b286243ec00c803118061274023844b00961fe401f86470081013e87d80190062300c24e80470896024c50d804b0c8e00fa023c8250506087c640905b1a8e351496f879b03f235044f6806d1c72024c90b803524f500f60a083fd205900be1f6905b20be0ff42029059207a0f64812906705e6089c77d90632092419471a87570e2a09ec7ec877c8033011c0188c811806127408b8283043e00bc82d905f089a113c34f800509d2138c0cf958f009a00f4179826d0dfe089c00280190fb2523c4d8404d843e0a0c004905a805f011c45780311902300c248849d0f620a0c17f879b06020354026844f005e5cd407c404d9de6) (q (ReplayFast.packedGroup 5 0x1a1434b869f154207649d8817b12da17b444a8c7113ee2c3c0ca81b4802332046018031000e001464284a30002279487d87e11faa01946408003180600c40038005190a002c00481f9094628cc87d8843084609e417c80311902300c0038005190a128c0008a3321f620ec77d884304f2000c005800913ca1b7c55f803b1a8100266408c030062001c0028c85093230d40f884a3146600044f2800321f61a6cb2d87c50c4246c4043822b0eee21b441d8efb0e3e019403f8085084604ec0ec844d0576201401189dd1542061c1e14007800643ec64089ef000e07e434d80110002596c3e2862118021d6c3bb800b1f8621b4032807f010a0224a4e87931076230c211950703b2350451987f91a721a3c00485ef049e00340ca81bb119e1d446018005089a512c5e583ab1541004600289ed190243ec00381f90d36000c4ec8c03002a1bac30a94312afa019400c8113002252743698601003e07646a0872b115e09cc854401f88524d3a00cc0390d362094998883b11f61c9c60f401593da43ec00189d900622f2c2fb80df002a044c9988d4103b226b40348511025a54a445f885f130e4daa00ac00313b227b406f8c81180643ec00381f90d3627bc00a8aa10dbe00640ec8429032e007ca4e95050c36145408c8378803f27b434785f70da65acc763898113062614032895712a623442c881b7016605dc10d40198006276406f800703f2083cb37800d293a05a4316401593da17dc601800313b200540c681d9003200761c48d40803317dc00189d92bb6003437686d107da037c6408c0321f6001c0fc869b13de00c40cf9367049a196425784e31a8202fc2138273293a15b400c8c9310ba216c1608347054a0a5400e96430a5a1a0c7ea915f106e452200ec95b12b224741eb83f480331f2c48285c8802b27b400189d92bb600341f68c0321f6001c0fc869b00620e142518291033e093432c8d41054e08945f040078006320400385eb0bf2181ca4e89ed00170004066800b002a04ec0cd8223272606f2007c9431be2345407c40078d1a150c4f7800313b243ec640800703b2003c002820f001a086489189ed0032044c00f8663114a52740088bca80331b7c22581a326365bbc09487e8801f43ec00381d90d3e27bc00189d91542504c4c688c11a82003c0068943026203644f689ad2829003e00381d915423504a09898d1182003c5508543006232041298c0301460b0c052949c801f000c4ec89ed135a036ca0a400daa6e451a003cd410a8601bc0038113001a4dac4c28c0311a201bc87d843d1b2606cc283817702f65604550400da1f6209400189d919021b5436986d1293a) (ReplayFast.packedGroup 4 0xc4ec80010e9627b2004c007001200146434009800a350400886eb0062001c642885d0006276426982730002002415383ed21f6320400a81d90d3e34a46018499001630d4274801722b5002e64090fb0016300c34f8031000e321442d8423000627646a08273000227b44f28f890136250c10786b701b203ec5508bd705820d243cb824d0b82003a00ac00b07da242a008c00113da001c00189d90062321463888571205002e00189d91a8209cc0008009054e0fb400389e521f600c46408c03000a109c642885d0016076430591491faa475a005c007000a321c601842700062764004837f000227b4034884d123e23bc151400987da00044f680070006276487d8031180600146428c8710ae216c6a0890f135a240c2138c710dd600240ec844d00d237f2004c3ed0d3e34a462a909d228213a477d97351be1000600389e5000627640188c81180600146428c8710ba217c42b8499186a00240fc80010bd6187c30c949d18e214bc3cc891b26b22744608895f20e22fbc4718219161e07640ca84d7290d000600481f91902300c0188007000a32142518a33190e000400189d9001602c44a5815903b2093c06c8693161e065426b823311ba23440da806f1a81002e6408003180600c40038005190a002ca4e800903f2217487d80650022))) (q (ReplayFast.packedGroup 3 0x3e87d80090226209400092df2662024a006c8b50add002e0038c8721f600240898825000227b400189d918e2002c00692df03f203f4a1d895f1182019400189d9000227b45d38d40801b002c0038c87190a43ec00481130002000c4ec80310896024c0288c03009612642518efb186a4c84006825509ae017c01e400b800e321c00189d918e21e6400089ed01be3214004811321f600c4005844b1a82076460189ad00d2126461a800f293a0b541dd945a801f07c40188c811806128c0f096ad29ae1aa412a80dd0236009c009400b8006276400089ed000e31c464390fb0012044c41292df03f250ec4af88c11a82) (q (ReplayFast.packedGroup 2 0x14ac4218697001a006c83893f71d863afc3ea801d1d1100360058007190a00c40068c808023320487d800b001e205c00481132662001c642882513ca000c0188c030932128c61a856f057a01c434b95410dd618bc4048cb70fca1c443d396c0801f002c37580090226000487d8c81001e112c04980192925) (ReplayFast.packedGroup 1 0x5001e002c0188007190a217487d80090226209400089ed00062764640933103b2205c0fc801100d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35147 : (runProg 6 (evenMask 217) (s35147,get4 s35147 0) p35147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h18 h64 h78 h84 h90 h96 h112 h116 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2965,Z7227,(R u1 Z3 1)⟩,⟨(R u78 Z700 78),Z4742,Z7773,(R u78 Z700 78)⟩,⟨Z1389,(R (R Z5648 u90 90) u126 126),Z1389,Z1389⟩,⟨Z2064,Z6717,Z2064,Z2064⟩⟩,⟨⟨Z176,(R u64 Z3276 64),(R Z7362 u16 16),Z176⟩,⟨Z980,(R Z4927 u96 96),Z980,Z980⟩,⟨Z1510,(R (R Z5779 u96 96) u112 112),Z1510,Z1510⟩,⟨(R u107 Z2240 107),Z6818,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z345,Z3539,(R Z7455 u18 18),Z345⟩,⟨Z1134,(R Z5256 u126 126),Z1134,Z1134⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6066,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6929 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3758,(R Z7600 u116 116),(R Z484 u14 14)⟩,⟨Z1202,(R (R Z5409 u84 84) u112 112),Z1202,Z1202⟩,⟨Z1950,(R Z6340 u18 18),Z1950,Z1950⟩,⟨Z2759,(R Z7038 u18 18),Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u107 Z3028 107),(R (R Z7293 u16 16) u18 18),(R u65 Z30 65)⟩,⟨(R u78 Z720 78),Z4799,(R Z7803 u116 116),(R u78 Z720 78)⟩,⟨Z1412,Z5695,Z1412,Z1412⟩,⟨Z2094,(R Z6748 u16 16),Z2094,Z2094⟩⟩,⟨⟨(R u65 Z225 65),Z3339,(R Z7401 u18 18),(R u65 Z225 65)⟩,⟨Z1009,(R Z4988 u90 90),Z1009,Z1009⟩,⟨Z1534,(R (R Z5809 u112 112) u126 126),Z1534,Z1534⟩,⟨(R u45 Z2299 45),(R Z6843 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z366,Z3578,(R (R Z7479 u18 18) u116 116),Z366⟩,⟨Z1150,Z5300,Z1150,Z1150⟩,⟨Z1775,(R Z6172 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2553 113),Z6947,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3811,Z7643,(R u107 Z547 107)⟩,⟨Z1231,Z5475,Z1231,Z1231⟩,⟨Z1979,(R Z6430 u116 116),Z1979,Z1979⟩,⟨Z2812,(R Z7075 u18 18),Z2812,Z2812⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3102 u116 116),(R Z7311 u16 16),(R u65 Z69 65)⟩,⟨Z767,(R Z4860 u96 96),Z767,Z767⟩,⟨Z1429,(R Z5730 u126 126),Z1429,Z1429⟩,⟨Z2195,(R Z6773 u16 16),Z2195,Z2195⟩⟩,⟨⟨Z277,Z3399,(R (R Z7418 u18 18) u116 116),Z277⟩,⟨Z1083,(R Z5024 u112 112),Z1083,Z1083⟩,⟨Z1581,(R (R Z5852 u126 126) u127 127),Z1581,Z1581⟩,⟨(R u109 Z2321 109),(R Z6864 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z389,Z3639,Z7510,Z389⟩,⟨Z1166,(R (R Z5344 u84 84) u90 90),Z1166,Z1166⟩,⟨Z1833,(R Z6242 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z6971,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z594,Z3866,Z7665,Z594⟩,⟨Z1280,Z5551,Z1280,Z1280⟩,⟨Z2003,(R Z6514 u116 116),Z2003,Z2003⟩,⟨(R u64 Z2851 64),Z7139,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3176,(R Z7336 u16 16),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4884 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1487,(R Z5761 u96 96),Z1487,Z1487⟩,⟨(R u43 Z2223 43),Z6793,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z320,Z3465,(R Z7436 u18 18),Z320⟩,⟨Z1115,(R (R Z5206 u84 84) u126 126),Z1115,Z1115⟩,⟨(R Z1619 u96 96),(R Z5972 u18 18),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6905,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z406,Z3691,Z7567,Z406⟩,⟨Z1186,(R (R Z5379 u84 84) u96 96),Z1186,Z1186⟩,⟨Z1885,(R Z6308 u18 18),Z1885,Z1885⟩,⟨(R u113 Z2714 113),Z6998,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z615,(R Z4514 u96 96),Z7708,Z615⟩,⟨Z1323,(R (R Z5609 u90 90) u96 96),Z1323,Z1323⟩,⟨Z2043,Z6604,Z2043,Z2043⟩,⟨(R (R Z2892 u116 116) u128 128),(R Z7188 u18 18),(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2975,(R Z7233 u116 116),(R u1 Z18 1)⟩,⟨(R u78 Z708 78),(R Z4749 u126 126),Z7778,(R u78 Z708 78)⟩,⟨Z1393,(R Z5661 u126 126),Z1393,Z1393⟩,⟨Z2068,Z6722,Z2068,Z2068⟩⟩,⟨⟨Z185,(R u64 Z3280 64),(R Z7367 u16 16),Z185⟩,⟨(R Z985 u84 84),(R Z4940 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1516,(R Z5783 u96 96),Z1516,Z1516⟩,⟨(R u43 Z2244 43),Z6822,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z349,Z3546,(R Z7459 u18 18),Z349⟩,⟨Z1138,(R Z5266 u126 126),Z1138,Z1138⟩,⟨Z1742,Z6094,Z1742,Z1742⟩,⟨(R u113 Z2512 113),(R Z6934 u18 18),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3762,Z7610,(R u78 Z496 78)⟩,⟨Z1207,(R (R Z5413 u84 84) u126 126),Z1207,Z1207⟩,⟨Z1960,Z6356,Z1960,Z1960⟩,⟨Z2773,(R Z7056 u16 16),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3045 107),(R (R Z7297 u16 16) u18 18),(R u1 Z37 1)⟩,⟨Z724,(R Z4821 u112 112),Z7828,Z724⟩,⟨Z1416,(R Z5705 u126 126),Z1416,Z1416⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6754,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3359,(R Z7405 u18 18),(R u65 Z232 65)⟩,⟨Z1051,Z4994,Z1051,Z1051⟩,⟨(R Z1545 u14 14),(R Z5823 u112 112),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u45 Z2308 45),Z6849,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3601,(R Z7484 u18 18),(R Z375 u16 16)⟩,⟨Z1154,(R Z5308 u126 126),Z1154,Z1154⟩,⟨Z1781,Z6182,Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R Z6954 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3818,Z7650,(R u107 Z556 107)⟩,⟨(R (R Z1249 u84 84) u96 96),(R (R Z5508 u126 126) u127 127),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z1984,Z6454,Z1984,Z1984⟩,⟨Z2820,(R Z7080 u18 18),Z2820,Z2820⟩⟩⟩,⟨⟨⟨Z88,(R u45 Z3108 45),(R Z7320 u16 16),Z88⟩,⟨Z775,(R Z4865 u96 96),Z775,Z775⟩,⟨Z1433,(R Z5742 u127 127),Z1433,Z1433⟩,⟨Z2202,(R Z6780 u18 18),Z2202,Z2202⟩⟩,⟨⟨Z285,Z3418,(R Z7423 u18 18),Z285⟩,⟨Z1093,Z5032,Z1093,Z1093⟩,⟨Z1585,(R (R Z5862 u126 126) u127 127),Z1585,Z1585⟩,⟨(R u109 Z2325 109),Z6871,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z393,Z3653,Z7527,Z393⟩,⟨Z1173,(R (R (R Z5350 u84 84) u90 90) u126 126),Z1173,Z1173⟩,⟨Z1853,(R Z6258 u16 16),Z1853,Z1853⟩,⟨Z2650,Z6976,Z2650,Z2650⟩⟩,⟨⟨Z602,Z3875,Z7674,Z602⟩,⟨(R Z1302 u90 90),(R Z5570 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2020,Z6536,Z2020,Z2020⟩,⟨Z2856,(R (R Z7173 u16 16) u18 18),Z2856,Z2856⟩⟩⟩,⟨⟨⟨Z158,Z3237,(R Z7343 u16 16),Z158⟩,⟨(R (R Z931 u84 84) u90 90),Z4891,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1494,(R Z5765 u96 96),Z1494,Z1494⟩,⟨(R u107 Z2227 107),Z6800,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z328,Z3501,(R Z7440 u18 18),Z328⟩,⟨Z1122,Z5224,Z1122,Z1122⟩,⟨(R (R Z1623 u96 96) u127 127),Z5994,(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6913,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z429,Z3712,Z7571,Z429⟩,⟨Z1190,(R Z5384 u84 84),Z1190,Z1190⟩,⟨(R Z1889 u116 116),(R Z6316 u18 18),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u113 Z2725 113),Z7003,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4576 u96 96),Z7737,(R u45 Z634 45)⟩,⟨Z1330,(R (R Z5614 u90 90) u96 96),Z1330,Z1330⟩,⟨Z2048,Z6630,Z2048,Z2048⟩,⟨Z2916,(R Z7192 u18 18),Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2995 u90 90) u126 126),Z7250,(R u65 Z22 65)⟩,⟨(R u78 Z712 78),(R Z4779 u112 112),Z7785,(R u78 Z712 78)⟩,⟨Z1401,(R (R Z5667 u96 96) u112 112),Z1401,Z1401⟩,⟨Z2078,Z6727,Z2078,Z2078⟩⟩,⟨⟨(R Z191 u84 84),(R u64 Z3284 64),(R Z7379 u16 16),(R Z191 u84 84)⟩,⟨Z995,(R (R Z4947 u84 84) u112 112),Z995,Z995⟩,⟨Z1520,(R (R Z5787 u96 96) u127 127),Z1520,Z1520⟩,⟨(R u43 Z2250 43),Z6826,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z353,Z3564,(R Z7464 u18 18),Z353⟩,⟨Z1142,(R Z5274 u96 96),Z1142,Z1142⟩,⟨Z1755,Z6120,Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z6938 u18 18),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3769,Z7628,(R Z509 u90 90)⟩,⟨Z1215,(R (R (R Z5417 u84 84) u126 126) u127 127),Z1215,Z1215⟩,⟨Z1965,Z6374,Z1965,Z1965⟩,⟨(R Z2784 u126 126),(R Z7064 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3065 64),(R (R Z7301 u16 16) u18 18),(R u1 Z44 1)⟩,⟨(R Z748 u16 16),(R Z4830 u90 90),(R Z7843 u116 116),(R Z748 u16 16)⟩,⟨Z1421,(R Z5710 u96 96),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6764 u16 16) u18 18),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z244,Z3380,(R Z7409 u18 18),Z244⟩,⟨Z1067,(R Z5012 u96 96),Z1067,Z1067⟩,⟨Z1573,(R (R Z5830 u112 112) u126 126),Z1573,Z1573⟩,⟨(R u45 Z2312 45),Z6853,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z380,Z3616,Z7493,Z380⟩,⟨Z1158,(R Z5328 u84 84),Z1158,Z1158⟩,⟨(R u43 Z1804 43),Z6198,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2576 49),Z6961,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z579,Z3825,(R Z7655 u116 116),Z579⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5522 u96 96),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z1988,Z6462,Z1988,Z1988⟩,⟨Z2840,Z7098,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z3150 109),(R Z7325 u16 16),(R u65 Z115 65)⟩,⟨Z808,Z4870,Z808,Z808⟩,⟨(R (R Z1462 u90 90) u96 96),(R Z5751 u127 127),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨Z2206,(R Z6784 u18 18),Z2206,Z2206⟩⟩,⟨⟨(R u78 Z290 78),Z3434,(R Z7427 u18 18),(R u78 Z290 78)⟩,⟨Z1098,(R (R Z5050 u112 112) u127 127),Z1098,Z1098⟩,⟨Z1589,(R (R Z5866 u112 112) u126 126),Z1589,Z1589⟩,⟨(R u45 Z2330 45),(R Z6886 u18 18),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z397,Z3671,Z7533,Z397⟩,⟨Z1178,(R (R Z5363 u84 84) u96 96),Z1178,Z1178⟩,⟨Z1863,(R Z6278 u16 16),Z1863,Z1863⟩,⟨Z2654,Z6982,Z2654,Z2654⟩⟩,⟨⟨Z607,Z3881,(R Z7679 u116 116),Z607⟩,⟨Z1308,(R (R Z5586 u126 126) u127 127),Z1308,Z1308⟩,⟨Z2025,Z6562,Z2025,Z2025⟩,⟨Z2870,(R Z7177 u16 16),Z2870,Z2870⟩⟩⟩,⟨⟨⟨Z162,(R u64 Z3268 64),(R Z7349 u16 16),Z162⟩,⟨Z936,(R (R Z4896 u112 112) u126 126),Z936,Z936⟩,⟨Z1498,(R (R Z5769 u96 96) u112 112),Z1498,Z1498⟩,⟨(R u107 Z2232 107),Z6808,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z332,Z3517,(R Z7446 u18 18),Z332⟩,⟨Z1126,(R Z5234 u127 127),Z1126,Z1126⟩,⟨(R u64 Z1634 64),Z6022,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2490 49),(R Z6920 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3718,Z7584,(R u65 Z446 65)⟩,⟨Z1194,(R (R Z5392 u84 84) u112 112),Z1194,Z1194⟩,⟨(R u109 Z1924 109),(R Z6324 u18 18),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2744,Z7007,Z2744,Z2744⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4588 u96 96) u127 127),(R Z7759 u116 116),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1365,(R Z5619 u90 90),Z1365,Z1365⟩,⟨Z2053,Z6658,Z2053,Z2053⟩,⟨(R u113 Z2930 113),(R Z7196 u18 18),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u43 Z3002 43),Z7265,(R u65 Z26 65)⟩,⟨(R u78 Z716 78),(R Z4793 u84 84),Z7792,(R u78 Z716 78)⟩,⟨Z1408,Z5672,Z1408,Z1408⟩,⟨Z2085,Z6736,Z2085,Z2085⟩⟩,⟨⟨(R u1 Z195 1),Z3322,(R Z7393 u16 16),(R u1 Z195 1)⟩,⟨Z999,(R (R Z4981 u90 90) u96 96),Z999,Z999⟩,⟨Z1526,Z5792,Z1526,Z1526⟩,⟨(R u107 Z2272 107),Z6839,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z359,Z3572,(R (R Z7469 u18 18) u116 116),Z359⟩,⟨Z1146,Z5288,Z1146,Z1146⟩,⟨Z1770,Z6134,Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R Z6942 u18 18),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3795,Z7636,(R u43 Z531 43)⟩,⟨Z1223,(R (R Z5468 u96 96) u112 112),Z1223,Z1223⟩,⟨Z1972,Z6414,Z1972,Z1972⟩,⟨Z2807,(R Z7070 u18 18),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3094,(R (R Z7305 u16 16) u18 18),(R u65 Z65 65)⟩,⟨Z756,(R (R Z4836 u90 90) u126 126),Z756,Z756⟩,⟨Z1425,(R (R Z5715 u96 96) u126 126),Z1425,Z1425⟩,⟨Z2175,(R Z6769 u16 16),Z2175,Z2175⟩⟩,⟨⟨(R Z269 u14 14),Z3392,(R Z7414 u18 18),(R Z269 u14 14)⟩,⟨Z1072,(R (R Z5019 u96 96) u126 126),Z1072,Z1072⟩,⟨Z1577,(R Z5842 u127 127),Z1577,Z1577⟩,⟨(R u109 Z2316 109),(R Z6858 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z385,Z3620,Z7503,Z385⟩,⟨Z1162,(R (R Z5338 u84 84) u126 126),Z1162,Z1162⟩,⟨(R u107 Z1819 107),(R (R Z6233 u16 16) u18 18),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),Z6965,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z589,Z3848,Z7660,Z589⟩,⟨Z1258,(R Z5544 u96 96),Z1258,Z1258⟩,⟨Z1992,Z6484,Z1992,Z1992⟩,⟨(R u64 Z2845 64),Z7112,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3169 64),(R Z7332 u16 16),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4875 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1468,(R (R Z5756 u96 96) u112 112),Z1468,Z1468⟩,⟨(R u43 Z2214 43),(R (R Z6788 u18 18) u116 116),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z300,Z3460,(R Z7431 u18 18),Z300⟩,⟨Z1105,(R Z5197 u84 84),Z1105,Z1105⟩,⟨Z1609,(R (R Z5871 u126 126) u127 127),Z1609,Z1609⟩,⟨(R u45 Z2335 45),Z6895,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z402,Z3682,Z7539,Z402⟩,⟨Z1182,(R (R Z5374 u84 84) u96 96),Z1182,Z1182⟩,⟨Z1876,(R Z6300 u18 18),Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z6993,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z611,(R Z4216 u96 96),Z7693,Z611⟩,⟨Z1314,(R (R Z5593 u90 90) u112 112),Z1314,Z1314⟩,⟨Z2032,(R Z6582 u116 116),Z2032,Z2032⟩,⟨(R (R Z2888 u116 116) u128 128),(R Z7181 u16 16),(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨Z166,(R u64 Z3272 64),(R Z7355 u16 16),Z166⟩,⟨Z959,(R Z4900 u127 127),Z959,Z959⟩,⟨Z1503,(R (R Z5774 u96 96) u112 112),Z1503,Z1503⟩,⟨(R u107 Z2236 107),Z6812,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z340,Z3525,(R Z7450 u18 18),Z340⟩,⟨Z1130,(R (R Z5246 u90 90) u127 127),Z1130,Z1130⟩,⟨(R u64 Z1643 64),Z6046,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2496 49),(R Z6925 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z463,Z3735,Z7593,Z463⟩,⟨Z1198,(R (R Z5403 u84 84) u112 112),Z1198,Z1198⟩,⟨(R u109 Z1936 109),(R (R Z6332 u18 18) u116 116),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2754,Z7023,Z2754,Z2754⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4708 u112 112) u127 127),Z7769,(R u109 Z663 109)⟩,⟨Z1383,(R (R Z5641 u90 90) u126 126),Z1383,Z1383⟩,⟨Z2060,Z6694,Z2060,Z2060⟩,⟨Z2946,Z7203,Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2970,Z7229,(R u1 Z5 1)⟩,⟨(R u78 Z702 78),Z4745,Z7774,(R u78 Z702 78)⟩,⟨Z1390,(R (R (R Z5652 u90 90) u126 126) u127 127),Z1390,Z1390⟩,⟨Z2065,Z6718,Z2065,Z2065⟩⟩,⟨⟨Z178,(R u64 Z3277 64),(R Z7363 u16 16),Z178⟩,⟨Z981,(R Z4932 u112 112),Z981,Z981⟩,⟨Z1513,(R (R Z5780 u96 96) u112 112),Z1513,Z1513⟩,⟨(R u107 Z2241 107),Z6819,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z346,Z3540,(R (R Z7456 u18 18) u116 116),Z346⟩,⟨Z1135,(R Z5257 u127 127),Z1135,Z1135⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6074,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6930 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3759,Z7601,(R Z485 u14 14)⟩,⟨Z1203,(R (R (R Z5410 u84 84) u112 112) u126 126),Z1203,Z1203⟩,⟨Z1955,(R Z6342 u18 18),Z1955,Z1955⟩,⟨Z2763,Z7045,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u107 Z3033 107),(R (R Z7294 u16 16) u18 18),(R u65 Z34 65)⟩,⟨(R u78 Z721 78),Z4805,(R Z7810 u116 116),(R u78 Z721 78)⟩,⟨Z1413,(R Z5696 u126 126),Z1413,Z1413⟩,⟨(R Z2097 u112 112),(R Z6749 u18 18),(R Z2097 u112 112),(R Z2097 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z3351,(R Z7402 u18 18),(R u65 Z226 65)⟩,⟨(R Z1010 u18 18),(R (R Z4989 u90 90) u126 126),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1537,(R (R Z5810 u112 112) u127 127),Z1537,Z1537⟩,⟨(R u45 Z2301 45),Z6844,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z369,Z3589,(R (R Z7480 u18 18) u116 116),Z369⟩,⟨Z1151,(R Z5301 u126 126),Z1151,Z1151⟩,⟨Z1778,(R Z6174 u18 18),Z1778,Z1778⟩,⟨(R u113 Z2554 113),Z6949,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3813,Z7644,(R u107 Z548 107)⟩,⟨Z1237,Z5484,Z1237,Z1237⟩,⟨Z1981,Z6434,Z1981,Z1981⟩,⟨Z2816,(R Z7076 u18 18),Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3103 u116 116) u128 128),(R Z7312 u16 16),(R u65 Z70 65)⟩,⟨Z772,(R Z4861 u96 96),Z772,Z772⟩,⟨Z1430,(R Z5736 u126 126),Z1430,Z1430⟩,⟨Z2197,(R Z6775 u16 16),Z2197,Z2197⟩⟩,⟨⟨(R u78 Z281 78),Z3401,(R Z7419 u18 18),(R u78 Z281 78)⟩,⟨Z1089,(R Z5028 u127 127),Z1089,Z1089⟩,⟨Z1582,(R (R Z5855 u112 112) u126 126),Z1582,Z1582⟩,⟨(R u109 Z2322 109),Z6865,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z390,Z3641,Z7514,Z390⟩,⟨Z1167,(R (R Z5346 u84 84) u90 90),Z1167,Z1167⟩,⟨Z1837,(R Z6244 u16 16),Z1837,Z1837⟩,⟨(R Z2626 u116 116),Z6972,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z596,Z3868,Z7667,Z596⟩,⟨Z1292,(R Z5554 u112 112),Z1292,Z1292⟩,⟨Z2006,Z6518,Z2006,Z2006⟩,⟨Z2852,(R Z7140 u116 116),Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z139,Z3183,(R (R Z7338 u16 16) u116 116),Z139⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4887 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1488,(R Z5762 u96 96),Z1488,Z1488⟩,⟨(R u43 Z2224 43),Z6794,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z321,Z3467,(R Z7437 u18 18),Z321⟩,⟨(R Z1116 u18 18),(R (R Z5207 u84 84) u127 127),(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R (R Z1620 u96 96) u127 127),Z5978,(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6907,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3707,Z7568,(R u1 Z408 1)⟩,⟨Z1187,(R (R (R Z5380 u84 84) u96 96) u126 126),Z1187,Z1187⟩,⟨(R Z1886 u116 116),(R Z6310 u18 18),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨(R u113 Z2718 113),Z6999,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z616,(R Z4546 u126 126),Z7728,Z616⟩,⟨Z1326,(R (R Z5610 u90 90) u96 96),Z1326,Z1326⟩,⟨Z2044,(R Z6610 u116 116),Z2044,Z2044⟩,⟨Z2893,(R Z7189 u18 18),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2986,Z7234,(R u65 Z19 65)⟩,⟨(R u78 Z709 78),(R Z4750 u127 127),Z7779,(R u78 Z709 78)⟩,⟨Z1394,(R Z5662 u127 127),Z1394,Z1394⟩,⟨Z2069,Z6724,Z2069,Z2069⟩⟩,⟨⟨(R Z188 u84 84),(R u64 Z3281 64),(R Z7368 u16 16),(R Z188 u84 84)⟩,⟨(R Z986 u84 84),(R Z4941 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1517,(R (R Z5784 u96 96) u126 126),Z1517,Z1517⟩,⟨(R u43 Z2246 43),Z6823,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z350,Z3553,(R Z7461 u18 18),Z350⟩,⟨Z1139,(R Z5267 u127 127),Z1139,Z1139⟩,⟨Z1746,(R Z6108 u16 16),Z1746,Z1746⟩,⟨(R u113 Z2513 113),(R Z6935 u18 18),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3763,Z7614,(R u78 Z498 78)⟩,⟨Z1209,(R (R Z5414 u84 84) u127 127),Z1209,Z1209⟩,⟨Z1961,Z6362,Z1961,Z1961⟩,⟨Z2776,(R Z7057 u16 16),Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3047 u127 127),(R (R Z7298 u16 16) u18 18),(R u1 Z39 1)⟩,⟨Z741,(R Z4824 u126 126),(R Z7833 u116 116),Z741⟩,⟨Z1417,(R (R Z5707 u126 126) u127 127),Z1417,Z1417⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6756,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3372,(R (R Z7406 u18 18) u116 116),(R u65 Z233 65)⟩,⟨Z1063,(R Z4997 u112 112),Z1063,Z1063⟩,⟨(R u78 Z1553 78),Z5825,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2309 45),Z6850,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3613,Z7489,(R Z377 u16 16)⟩,⟨Z1155,(R Z5310 u126 126),Z1155,Z1155⟩,⟨Z1782,Z6186,Z1782,Z1782⟩,⟨(R u113 Z2558 113),Z6955,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3820,Z7652,(R u107 Z557 107)⟩,⟨(R Z1250 u84 84),(R Z5513 u90 90),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1985,Z6456,Z1985,Z1985⟩,⟨Z2823,Z7086,Z2823,Z2823⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 Z3115 45),(R Z7321 u16 16),(R u1 Z89 1)⟩,⟨Z776,(R (R Z4866 u96 96) u126 126),Z776,Z776⟩,⟨Z1449,(R (R Z5745 u112 112) u126 126),Z1449,Z1449⟩,⟨Z2203,(R Z6781 u18 18),Z2203,Z2203⟩⟩,⟨⟨(R u78 Z287 78),Z3420,(R Z7424 u18 18),(R u78 Z287 78)⟩,⟨Z1094,(R Z5042 u112 112),Z1094,Z1094⟩,⟨Z1586,(R Z5863 u112 112),Z1586,Z1586⟩,⟨(R u109 Z2326 109),Z6872,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z394,Z3654,Z7529,Z394⟩,⟨Z1175,(R (R Z5353 u84 84) u96 96),Z1175,Z1175⟩,⟨Z1856,(R Z6260 u16 16),Z1856,Z1856⟩,⟨Z2651,(R Z6977 u116 116),Z2651,Z2651⟩⟩,⟨⟨Z603,Z3876,Z7675,Z603⟩,⟨(R Z1304 u90 90),(R Z5571 u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2021,Z6542,Z2021,Z2021⟩,⟨(R u64 Z2858 64),(R Z7174 u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨Z159,(R u64 Z3265 64),(R Z7344 u16 16),Z159⟩,⟨(R Z932 u84 84),(R Z4892 u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1495,(R (R Z5766 u96 96) u126 126),Z1495,Z1495⟩,⟨(R u107 Z2228 107),(R Z6801 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z329,Z3505,(R Z7442 u18 18),Z329⟩,⟨Z1123,(R Z5225 u96 96),Z1123,Z1123⟩,⟨Z1627,Z5996,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6917 u16 16) u18 18),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3713,(R Z7573 u116 116),(R u65 Z434 65)⟩,⟨Z1191,(R (R Z5385 u84 84) u112 112),Z1191,Z1191⟩,⟨Z1890,(R Z6318 u18 18),Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z7004 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4582 u96 96) u126 126),Z7738,(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1333 u18 18),(R (R (R Z5615 u90 90) u96 96) u126 126),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2049,(R Z6634 u116 116),Z2049,Z2049⟩,⟨(R u113 Z2921 113),(R Z7193 u18 18),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2996 u90 90),Z7253,(R u65 Z23 65)⟩,⟨(R u78 Z713 78),(R Z4782 u126 126),(R Z7787 u116 116),(R u78 Z713 78)⟩,⟨Z1403,(R Z5669 u96 96),Z1403,Z1403⟩,⟨Z2079,Z6729,Z2079,Z2079⟩⟩,⟨⟨(R Z192 u84 84),Z3317,(R Z7381 u16 16),(R Z192 u84 84)⟩,⟨Z996,(R Z4949 u84 84),Z996,Z996⟩,⟨Z1521,(R (R (R Z5788 u96 96) u126 126) u127 127),Z1521,Z1521⟩,⟨(R u43 Z2251 43),Z6827,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z354,Z3568,(R Z7465 u18 18),Z354⟩,⟨Z1143,(R (R Z5275 u96 96) u126 126),Z1143,Z1143⟩,⟨Z1756,Z6124,Z1756,Z1756⟩,⟨Z2522,(R Z6939 u18 18),Z2522,Z2522⟩⟩,⟨⟨Z512,Z3773,Z7630,Z512⟩,⟨Z1217,Z5423,Z1217,Z1217⟩,⟨Z1967,Z6402,Z1967,Z1967⟩,⟨(R Z2785 u126 126),(R Z7065 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3067,(R (R (R Z7302 u16 16) u18 18) u116 116),(R u65 Z62 65)⟩,⟨(R Z749 u16 16),(R (R Z4833 u90 90) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1422,(R Z5711 u96 96),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z247,Z3385,(R Z7411 u18 18),Z247⟩,⟨Z1068,(R Z5014 u96 96),Z1068,Z1068⟩,⟨Z1574,(R (R Z5831 u112 112) u127 127),Z1574,Z1574⟩,⟨(R u109 Z2313 109),Z6854,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z382,Z3617,Z7497,Z382⟩,⟨Z1159,(R (R Z5330 u84 84) u96 96),Z1159,Z1159⟩,⟨Z1807,Z6206,Z1807,Z1807⟩,⟨(R u49 Z2577 49),Z6962,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z586 u16 16),Z3830,Z7656,(R Z586 u16 16)⟩,⟨Z1254,(R Z5532 u96 96),Z1254,Z1254⟩,⟨Z1989,Z6464,Z1989,Z1989⟩,⟨Z2841,Z7101,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u109 Z3151 109),(R (R Z7327 u16 16) u116 116),(R u65 Z116 65)⟩,⟨(R u78 Z814 78),(R Z4871 u112 112),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R Z5752 u126 126) u127 127),(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R (R Z1465 u84 84) u90 90) u96 96)⟩,⟨(R u43 Z2210 43),(R Z6785 u18 18),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨(R u78 Z291 78),Z3436,(R Z7428 u18 18),(R u78 Z291 78)⟩,⟨Z1099,(R (R Z5056 u126 126) u127 127),Z1099,Z1099⟩,⟨Z1590,(R (R Z5867 u112 112) u127 127),Z1590,Z1590⟩,⟨(R u45 Z2331 45),Z6889,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z399,Z3672,(R Z7534 u116 116),Z399⟩,⟨Z1179,(R (R Z5371 u84 84) u126 126),Z1179,Z1179⟩,⟨Z1864,(R Z6280 u16 16),Z1864,Z1864⟩,⟨Z2681,Z6984,Z2681,Z2681⟩⟩,⟨⟨Z608,Z3883,Z7682,Z608⟩,⟨Z1310,(R (R Z5588 u90 90) u96 96),Z1310,Z1310⟩,⟨Z2026,Z6572,Z2026,Z2026⟩,⟨Z2876,(R Z7178 u16 16),Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z163,(R u64 Z3269 64),(R Z7351 u16 16),Z163⟩,⟨Z941,(R (R Z4897 u112 112) u127 127),Z941,Z941⟩,⟨Z1499,(R Z5771 u96 96),Z1499,Z1499⟩,⟨(R u107 Z2233 107),Z6809,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z334,Z3519,(R Z7447 u18 18),Z334⟩,⟨Z1127,(R Z5241 u90 90),Z1127,Z1127⟩,⟨Z1636,Z6034,Z1636,Z1636⟩,⟨(R u49 Z2491 49),(R Z6922 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3719,Z7588,(R u65 Z449 65)⟩,⟨Z1195,(R Z5394 u84 84),Z1195,Z1195⟩,⟨(R u109 Z1925 109),(R Z6326 u18 18),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2749,Z7012,Z2749,Z2749⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4702 u112 112) u126 126),(R Z7761 u116 116),(R u109 Z657 109)⟩,⟨Z1371,(R Z5626 u90 90),Z1371,Z1371⟩,⟨Z2054,(R Z6674 u116 116),Z2054,Z2054⟩,⟨(R u113 Z2934 113),(R (R Z7197 u18 18) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u43 Z3015 43),(R Z7267 u116 116),(R u65 Z27 65)⟩,⟨(R u78 Z717 78),(R (R Z4794 u84 84) u112 112),Z7797,(R u78 Z717 78)⟩,⟨Z1409,(R Z5678 u126 126),Z1409,Z1409⟩,⟨Z2087,Z6739,Z2087,Z2087⟩⟩,⟨⟨(R u1 Z200 1),Z3325,(R Z7398 u18 18),(R u1 Z200 1)⟩,⟨Z1006,(R Z4982 u90 90),Z1006,Z1006⟩,⟨Z1528,(R Z5795 u127 127),Z1528,Z1528⟩,⟨(R u107 Z2276 107),Z6840,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z360,Z3574,(R Z7470 u18 18),Z360⟩,⟨Z1147,(R Z5290 u126 126),Z1147,Z1147⟩,⟨Z1771,Z6136,Z1771,Z1771⟩,⟨(R u49 Z2527 49),(R Z6943 u18 18),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3799,(R Z7638 u116 116),(R u43 Z532 43)⟩,⟨Z1224,(R (R Z5471 u96 96) u126 126),Z1224,Z1224⟩,⟨Z1973,Z6420,Z1973,Z1973⟩,⟨Z2809,(R Z7071 u18 18),Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3099 u116 116) u128 128),(R Z7307 u16 16),(R u65 Z66 65)⟩,⟨Z758,(R (R Z4837 u90 90) u127 127),Z758,Z758⟩,⟨Z1426,(R (R Z5716 u96 96) u127 127),Z1426,Z1426⟩,⟨Z2176,(R Z6770 u16 16),Z2176,Z2176⟩⟩,⟨⟨(R Z272 u14 14),Z3393,(R Z7415 u18 18),(R Z272 u14 14)⟩,⟨Z1076,(R (R Z5020 u96 96) u127 127),Z1076,Z1076⟩,⟨Z1578,(R (R Z5845 u112 112) u126 126),Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z6860,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z386,Z3632,Z7504,Z386⟩,⟨Z1163,(R (R Z5339 u84 84) u127 127),Z1163,Z1163⟩,⟨(R u107 Z1827 107),(R (R Z6234 u16 16) u18 18),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R Z6966 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3849,Z7661,(R Z590 u16 16)⟩,⟨Z1270,(R (R Z5546 u96 96) u112 112),Z1270,Z1270⟩,⟨Z1993,Z6486,Z1993,Z1993⟩,⟨Z2846,Z7133,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3171 64),(R Z7333 u16 16),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4878 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1471,(R Z5758 u96 96),Z1471,Z1471⟩,⟨(R u43 Z2216 43),(R Z6789 u18 18),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z308,Z3462,(R Z7432 u18 18),Z308⟩,⟨Z1109,(R (R Z5198 u84 84) u96 96),Z1109,Z1109⟩,⟨Z1610,(R (R Z5872 u126 126) u127 127),Z1610,Z1610⟩,⟨(R u45 Z2337 45),(R Z6901 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z403,Z3683,Z7542,Z403⟩,⟨Z1183,(R (R Z5375 u84 84) u96 96),Z1183,Z1183⟩,⟨Z1878,(R Z6302 u18 18),Z1878,Z1878⟩,⟨(R u113 Z2708 113),Z6994,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z612,(R (R Z4296 u84 84) u112 112),Z7705,Z612⟩,⟨Z1317,(R Z5595 u90 90),Z1317,Z1317⟩,⟨Z2035,Z6586,Z2035,Z2035⟩,⟨(R Z2889 u116 116),(R (R Z7183 u16 16) u116 116),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩⟩,⟨⟨⟨Z167,(R u64 Z3273 64),(R (R Z7357 u16 16) u116 116),Z167⟩,⟨Z960,(R Z4901 u126 126),Z960,Z960⟩,⟨Z1506,(R Z5776 u96 96),Z1506,Z1506⟩,⟨(R u107 Z2237 107),Z6814,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z341,Z3528,(R Z7451 u18 18),Z341⟩,⟨Z1131,Z5247,Z1131,Z1131⟩,⟨(R Z1646 u16 16),Z6050,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2505 49),(R Z6926 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z475,Z3737,Z7597,Z475⟩,⟨Z1199,(R Z5405 u84 84),Z1199,Z1199⟩,⟨Z1939,(R Z6334 u18 18),Z1939,Z1939⟩,⟨Z2755,(R Z7027 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4730 u126 126) u127 127),Z7770,(R u109 Z664 109)⟩,⟨Z1385,(R (R Z5644 u90 90) u112 112),Z1385,Z1385⟩,⟨Z2061,Z6713,Z2061,Z2061⟩,⟨Z2958,Z7215,Z2958,Z2958⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2971,Z7230,(R u1 Z8 1)⟩,⟨(R u78 Z703 78),(R Z4746 u112 112),Z7776,(R u78 Z703 78)⟩,⟨Z1391,(R Z5653 u96 96),Z1391,Z1391⟩,⟨Z2066,Z6719,Z2066,Z2066⟩⟩,⟨⟨Z180,(R u64 Z3278 64),(R (R Z7365 u16 16) u116 116),Z180⟩,⟨(R Z983 u84 84),(R Z4935 u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1514,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1514,Z1514⟩,⟨Z2242,Z6820,Z2242,Z2242⟩⟩,⟨⟨Z347,Z3543,(R Z7457 u18 18),Z347⟩,⟨Z1136,(R Z5258 u96 96),Z1136,Z1136⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6078,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6932 u18 18),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3760,Z7602,(R u78 Z486 78)⟩,⟨Z1204,(R (R (R Z5411 u84 84) u112 112) u127 127),Z1204,Z1204⟩,⟨Z1956,(R Z6344 u18 18),Z1956,Z1956⟩,⟨Z2764,(R (R Z7053 u16 16) u18 18),Z2764,Z2764⟩⟩⟩,⟨⟨⟨Z35,(R u107 Z3035 107),(R (R Z7295 u16 16) u18 18),Z35⟩,⟨(R u78 Z722 78),(R Z4812 u127 127),Z7813,(R u78 Z722 78)⟩,⟨Z1414,(R (R Z5700 u112 112) u126 126),Z1414,Z1414⟩,⟨(R Z2099 u112 112),Z6751,(R Z2099 u112 112),(R Z2099 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3353,(R Z7403 u18 18),(R u65 Z227 65)⟩,⟨Z1042,(R Z4992 u96 96),Z1042,Z1042⟩,⟨(R Z1540 u14 14),(R Z5815 u127 127),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2305 45),Z6846,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z372,Z3591,(R (R Z7481 u18 18) u116 116),Z372⟩,⟨Z1152,(R (R Z5305 u112 112) u126 126),Z1152,Z1152⟩,⟨Z1779,(R Z6176 u18 18),Z1779,Z1779⟩,⟨(R u113 Z2555 113),Z6950,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3816,(R Z7647 u116 116),(R u107 Z551 107)⟩,⟨Z1243,(R (R Z5501 u112 112) u126 126),Z1243,Z1243⟩,⟨Z1982,Z6440,Z1982,Z1982⟩,⟨Z2817,(R Z7078 u18 18),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3104 u116 116) u128 128),(R Z7316 u16 16),(R u65 Z71 65)⟩,⟨Z773,(R Z4862 u96 96),Z773,Z773⟩,⟨Z1431,(R Z5737 u127 127),Z1431,Z1431⟩,⟨Z2199,(R Z6777 u16 16),Z2199,Z2199⟩⟩,⟨⟨(R u78 Z282 78),Z3412,(R Z7420 u18 18),(R u78 Z282 78)⟩,⟨Z1090,Z5030,Z1090,Z1090⟩,⟨Z1583,(R (R Z5856 u112 112) u127 127),Z1583,Z1583⟩,⟨(R u109 Z2323 109),(R Z6869 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z391,Z3649,Z7523,Z391⟩,⟨Z1168,(R (R Z5348 u84 84) u90 90),Z1168,Z1168⟩,⟨Z1849,(R Z6254 u16 16),Z1849,Z1849⟩,⟨Z2636,Z6973,Z2636,Z2636⟩⟩,⟨⟨Z597,Z3873,Z7669,Z597⟩,⟨Z1293,(R Z5565 u127 127),Z1293,Z1293⟩,⟨Z2017,Z6526,Z2017,Z2017⟩,⟨Z2853,Z7142,Z2853,Z2853⟩⟩⟩,⟨⟨⟨Z141,(R u64 Z3220 64),(R Z7339 u16 16),Z141⟩,⟨Z928,(R Z4888 u127 127),Z928,Z928⟩,⟨Z1489,(R (R Z5763 u96 96) u112 112),Z1489,Z1489⟩,⟨(R u43 Z2225 43),Z6796,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z323,Z3498,(R Z7438 u18 18),Z323⟩,⟨(R Z1117 u18 18),(R Z5222 u90 90),(R Z1117 u18 18),(R Z1117 u18 18)⟩,⟨(R (R Z1621 u96 96) u127 127),Z5986,(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6908,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z411 1),Z3708,Z7569,(R u1 Z411 1)⟩,⟨Z1188,(R (R (R Z5381 u84 84) u96 96) u127 127),Z1188,Z1188⟩,⟨(R Z1887 u116 116),(R Z6312 u18 18),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u113 Z2719 113),Z7001,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z617,(R (R Z4570 u96 96) u112 112),Z7733,Z617⟩,⟨(R Z1328 u18 18),(R (R Z5611 u90 90) u96 96),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2046,(R Z6612 u116 116),Z2046,Z2046⟩,⟨(R u49 Z2898 49),(R Z7190 u18 18),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2993 u126 126),Z7236,(R u65 Z20 65)⟩,⟨(R u78 Z710 78),(R Z4768 u84 84),(R Z7782 u116 116),(R u78 Z710 78)⟩,⟨Z1395,(R Z5664 u96 96),Z1395,Z1395⟩,⟨Z2072,Z6725,Z2072,Z2072⟩⟩,⟨⟨Z189,(R u64 Z3282 64),(R Z7370 u16 16),Z189⟩,⟨Z988,(R (R Z4942 u84 84) u96 96),Z988,Z988⟩,⟨Z1518,(R (R Z5785 u96 96) u127 127),Z1518,Z1518⟩,⟨(R u43 Z2247 43),(R Z6824 u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z351,Z3557,(R Z7462 u18 18),Z351⟩,⟨Z1140,(R Z5270 u96 96),Z1140,Z1140⟩,⟨Z1748,(R Z6112 u18 18),Z1748,Z1748⟩,⟨(R u113 Z2515 113),(R Z6936 u18 18),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z500,Z3764,Z7619,Z500⟩,⟨Z1212,(R (R Z5415 u84 84) u126 126),Z1212,Z1212⟩,⟨Z1962,Z6366,Z1962,Z1962⟩,⟨(R Z2781 u126 126),(R Z7059 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3052,(R (R Z7299 u16 16) u18 18),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),(R Z4825 u127 127),(R Z7834 u116 116),(R Z746 u16 16)⟩,⟨Z1419,(R Z5708 u96 96),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6757,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3375,(R Z7407 u18 18),(R u65 Z237 65)⟩,⟨Z1064,Z4999,Z1064,Z1064⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z5826 u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u45 Z2310 45),(R Z6851 u116 116),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3614,Z7491,(R Z378 u16 16)⟩,⟨Z1156,(R (R Z5312 u126 126) u127 127),Z1156,Z1156⟩,⟨Z1784,Z6188,Z1784,Z1784⟩,⟨(R Z2574 u116 116),Z6959,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u107 Z558 107),Z3821,Z7653,(R u107 Z558 107)⟩,⟨(R Z1251 u96 96),(R (R Z5520 u90 90) u127 127),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z1986,Z6458,Z1986,Z1986⟩,⟨Z2832,(R Z7090 u116 116),Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 Z3117 45),(R Z7322 u16 16),(R u1 Z91 1)⟩,⟨(R u78 Z804 78),(R (R Z4867 u96 96) u127 127),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R Z5746 u112 112) u127 127),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨Z2204,(R Z6782 u18 18),Z2204,Z2204⟩⟩,⟨⟨(R u78 Z288 78),Z3432,(R Z7425 u18 18),(R u78 Z288 78)⟩,⟨Z1095,Z5044,Z1095,Z1095⟩,⟨Z1587,(R (R Z5864 u112 112) u126 126),Z1587,Z1587⟩,⟨(R u109 Z2327 109),Z6879,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z395,Z3656,Z7531,Z395⟩,⟨Z1176,(R Z5360 u84 84),Z1176,Z1176⟩,⟨Z1859,(R Z6262 u16 16),Z1859,Z1859⟩,⟨Z2652,Z6978,Z2652,Z2652⟩⟩,⟨⟨Z605,Z3879,Z7676,Z605⟩,⟨(R Z1305 u90 90),(R (R Z5579 u112 112) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2022,(R Z6550 u116 116),Z2022,Z2022⟩,⟨Z2859,(R Z7175 u16 16),Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z160,(R u64 Z3266 64),(R Z7345 u16 16),Z160⟩,⟨(R (R Z933 u84 84) u90 90),(R Z4894 u112 112),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1496,(R (R Z5767 u96 96) u127 127),Z1496,Z1496⟩,⟨(R u107 Z2229 107),Z6806,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z330,Z3506,(R Z7444 u18 18),Z330⟩,⟨Z1124,(R Z5230 u112 112),Z1124,Z1124⟩,⟨(R u64 Z1629 64),Z6005,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6918 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z437 65),Z3715,Z7574,(R u65 Z437 65)⟩,⟨Z1192,(R (R Z5389 u84 84) u127 127),Z1192,Z1192⟩,⟨(R u45 Z1892 45),(R Z6320 u18 18),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2731,Z7005,Z2731,Z2731⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4584 u96 96) u126 126),Z7746,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1360,(R (R (R Z5616 u90 90) u96 96) u127 127),Z1360,Z1360⟩,⟨Z2050,Z6638,Z2050,Z2050⟩,⟨(R u113 Z2924 113),(R Z7194 u18 18),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2997 u90 90) u126 126),Z7257,(R u65 Z24 65)⟩,⟨(R u78 Z714 78),(R Z4783 u127 127),(R Z7788 u116 116),(R u78 Z714 78)⟩,⟨Z1404,(R (R Z5670 u96 96) u126 126),Z1404,Z1404⟩,⟨Z2081,(R Z6732 u16 16),Z2081,Z2081⟩⟩,⟨⟨(R Z193 u84 84),Z3318,(R (R Z7388 u16 16) u116 116),(R Z193 u84 84)⟩,⟨Z997,(R (R Z4950 u84 84) u126 126),Z997,Z997⟩,⟨Z1523,Z5790,Z1523,Z1523⟩,⟨(R u107 Z2270 107),Z6831,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z356,Z3569,(R Z7466 u18 18),Z356⟩,⟨Z1144,(R (R Z5276 u96 96) u127 127),Z1144,Z1144⟩,⟨Z1768,Z6130,Z1768,Z1768⟩,⟨(R u49 Z2523 49),(R Z6940 u18 18),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3793,Z7634,(R u43 Z519 43)⟩,⟨Z1218,(R Z5430 u127 127),Z1218,Z1218⟩,⟨Z1969,Z6406,Z1969,Z1969⟩,⟨(R Z2786 u126 126),(R Z7068 u18 18),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3070 64),(R (R Z7303 u16 16) u18 18),(R u65 Z63 65)⟩,⟨Z752,(R Z4834 u90 90),Z752,Z752⟩,⟨Z1423,(R (R Z5712 u96 96) u112 112),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z263,Z3388,(R Z7412 u18 18),Z263⟩,⟨Z1070,(R (R Z5016 u96 96) u112 112),Z1070,Z1070⟩,⟨Z1575,(R (R Z5837 u126 126) u127 127),Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z6856,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z383,Z3618,Z7501,Z383⟩,⟨Z1160,(R Z5332 u84 84),Z1160,Z1160⟩,⟨(R u107 Z1815 107),(R Z6214 u116 116),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),Z6963,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3837,Z7657,(R Z587 u16 16)⟩,⟨Z1255,(R Z5540 u126 126),Z1255,Z1255⟩,⟨Z1990,Z6466,Z1990,Z1990⟩,⟨Z2843,Z7108,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3153 u126 126) u127 127),(R Z7328 u16 16),(R u65 Z117 65)⟩,⟨(R (R Z828 u96 96) u112 112),Z4872,(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1466,(R Z5753 u96 96),Z1466,Z1466⟩,⟨(R u43 Z2212 43),(R Z6786 u18 18),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u78 Z293 78),Z3437,(R (R Z7429 u18 18) u116 116),(R u78 Z293 78)⟩,⟨Z1103,(R Z5194 u84 84),Z1103,Z1103⟩,⟨Z1591,(R (R (R Z5868 u112 112) u126 126) u127 127),Z1591,Z1591⟩,⟨(R u45 Z2332 45),Z6891,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z400,Z3675,Z7535,Z400⟩,⟨Z1180,(R (R Z5372 u84 84) u127 127),Z1180,Z1180⟩,⟨Z1867,(R Z6296 u18 18),Z1867,Z1867⟩,⟨(R u49 Z2682 49),Z6988,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z609,Z3884,Z7683,Z609⟩,⟨Z1311,(R Z5590 u90 90),Z1311,Z1311⟩,⟨Z2028,Z6574,Z2028,Z2028⟩,⟨Z2882,(R Z7179 u16 16),Z2882,Z2882⟩⟩⟩,⟨⟨⟨Z164,(R u64 Z3270 64),(R Z7353 u16 16),Z164⟩,⟨Z956,Z4898,Z956,Z956⟩,⟨Z1500,(R (R Z5772 u96 96) u126 126),Z1500,Z1500⟩,⟨(R u107 Z2234 107),Z6810,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z335,Z3521,(R (R Z7448 u18 18) u116 116),Z335⟩,⟨Z1128,(R Z5244 u90 90),Z1128,Z1128⟩,⟨(R u64 Z1638 64),(R Z6042 u18 18),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2494 49),(R Z6923 u16 16),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z455,Z3721,Z7590,Z455⟩,⟨Z1196,(R (R Z5398 u84 84) u112 112),Z1196,Z1196⟩,⟨(R u109 Z1930 109),(R Z6328 u18 18),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2750,Z7014,Z2750,Z2750⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4704 u112 112) u126 126),Z7763,(R u109 Z659 109)⟩,⟨Z1381,(R (R Z5630 u90 90) u126 126),Z1381,Z1381⟩,⟨Z2056,(R Z6676 u116 116),Z2056,Z2056⟩,⟨(R u113 Z2937 113),(R Z7198 u18 18),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u43 Z3018 43),Z7268,(R u65 Z28 65)⟩,⟨(R u78 Z718 78),(R (R Z4797 u84 84) u126 126),(R Z7798 u116 116),(R u78 Z718 78)⟩,⟨Z1410,(R Z5685 u126 126),Z1410,Z1410⟩,⟨Z2088,Z6742,Z2088,Z2088⟩⟩,⟨⟨(R u1 Z206 1),Z3326,(R Z7399 u18 18),(R u1 Z206 1)⟩,⟨Z1007,(R Z4983 u90 90),Z1007,Z1007⟩,⟨Z1530,(R Z5801 u127 127),Z1530,Z1530⟩,⟨(R u107 Z2277 107),Z6841,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z363,Z3575,(R (R Z7474 u18 18) u116 116),Z363⟩,⟨Z1148,(R Z5293 u112 112),Z1148,Z1148⟩,⟨Z1772,Z6140,Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R Z6944 u18 18),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3800,Z7639,(R u107 Z542 107)⟩,⟨Z1226,(R (R Z5472 u96 96) u127 127),Z1226,Z1226⟩,⟨Z1975,Z6422,Z1975,Z1975⟩,⟨Z2810,(R Z7072 u18 18),Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3100 u116 116) u128 128),(R Z7308 u16 16),(R u65 Z67 65)⟩,⟨Z761,(R Z4857 u126 126),Z761,Z761⟩,⟨Z1427,(R Z5723 u126 126),Z1427,Z1427⟩,⟨Z2177,(R Z6771 u16 16),Z2177,Z2177⟩⟩,⟨⟨(R u78 Z275 78),Z3394,(R Z7416 u18 18),(R u78 Z275 78)⟩,⟨Z1077,Z5021,Z1077,Z1077⟩,⟨Z1579,(R (R Z5846 u112 112) u127 127),Z1579,Z1579⟩,⟨(R u109 Z2319 109),Z6861,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z387,Z3633,(R Z7507 u116 116),Z387⟩,⟨Z1164,(R (R (R Z5342 u84 84) u90 90) u96 96),Z1164,Z1164⟩,⟨(R u107 Z1828 107),(R (R Z6235 u16 16) u18 18),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z6967,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3854,(R Z7662 u116 116),(R Z591 u16 16)⟩,⟨Z1278,(R (R Z5549 u96 96) u126 126),Z1278,Z1278⟩,⟨Z1994,Z6498,Z1994,Z1994⟩,⟨Z2847,Z7137,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3173 64),(R Z7334 u16 16),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4879,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1477,(R (R Z5759 u96 96) u126 126),Z1477,Z1477⟩,⟨(R u43 Z2218 43),(R Z6790 u18 18),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z309,Z3463,(R Z7434 u18 18),Z309⟩,⟨Z1110,(R Z5201 u84 84),Z1110,Z1110⟩,⟨Z1612,Z5962,Z1612,Z1612⟩,⟨(R u109 Z2360 109),(R Z6902 u18 18),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z404,Z3684,Z7544,Z404⟩,⟨Z1184,(R (R Z5376 u84 84) u96 96),Z1184,Z1184⟩,⟨Z1881,(R Z6304 u18 18),Z1881,Z1881⟩,⟨(R u113 Z2712 113),(R Z6996 u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z613,Z4337,Z7706,Z613⟩,⟨Z1319,(R (R Z5596 u90 90) u126 126),Z1319,Z1319⟩,⟨Z2038,Z6594,Z2038,Z2038⟩,⟨(R Z2890 u128 128),(R Z7184 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨Z172,(R u64 Z3274 64),(R Z7358 u16 16),Z172⟩,⟨Z962,(R Z4902 u127 127),Z962,Z962⟩,⟨Z1507,(R (R Z5777 u96 96) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2238 107),Z6815,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z343,Z3531,(R Z7453 u18 18),Z343⟩,⟨Z1132,(R Z5248 u96 96),Z1132,Z1132⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6058,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6927 u16 16) u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z479,Z3741,Z7598,Z479⟩,⟨Z1200,(R (R Z5406 u84 84) u126 126),Z1200,Z1200⟩,⟨Z1943,(R Z6336 u18 18),Z1943,Z1943⟩,⟨Z2756,Z7032,Z2756,Z2756⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4732 u126 126) u127 127),(R Z7771 u116 116),(R u78 Z698 78)⟩,⟨Z1387,(R (R (R Z5645 u90 90) u112 112) u126 126),Z1387,Z1387⟩,⟨Z2062,(R Z6715 u16 16),Z2062,Z2062⟩,⟨Z2959,Z7217,Z2959,Z2959⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2972,Z7231,(R u1 Z16 1)⟩,⟨(R u78 Z705 78),Z4747,(R Z7777 u116 116),(R u78 Z705 78)⟩,⟨Z1392,(R Z5658 u112 112),Z1392,Z1392⟩,⟨Z2067,Z6721,Z2067,Z2067⟩⟩,⟨⟨Z182,(R u64 Z3279 64),(R Z7366 u16 16),Z182⟩,⟨(R Z984 u84 84),(R (R Z4939 u84 84) u90 90),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1515,(R (R (R Z5782 u96 96) u112 112) u127 127),Z1515,Z1515⟩,⟨(R u43 Z2243 43),Z6821,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z348,Z3545,(R Z7458 u18 18),Z348⟩,⟨Z1137,(R Z5263 u112 112),Z1137,Z1137⟩,⟨Z1731,Z6086,Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R Z6933 u18 18),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3761,Z7608,(R u78 Z492 78)⟩,⟨Z1206,(R Z5412 u84 84),Z1206,Z1206⟩,⟨Z1959,Z6350,Z1959,Z1959⟩,⟨Z2772,(R Z7054 u16 16),Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z3041 107),(R (R Z7296 u16 16) u18 18),(R u1 Z36 1)⟩,⟨(R u78 Z723 78),(R Z4816 u96 96),Z7815,(R u78 Z723 78)⟩,⟨Z1415,(R (R Z5701 u112 112) u127 127),Z1415,Z1415⟩,⟨(R Z2101 u112 112),Z6752,(R Z2101 u112 112),(R Z2101 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),Z3357,(R Z7404 u18 18),(R u65 Z231 65)⟩,⟨Z1045,Z4993,Z1045,Z1045⟩,⟨(R Z1544 u14 14),(R (R Z5816 u126 126) u127 127),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u45 Z2306 45),Z6848,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3598,(R Z7483 u18 18),(R Z374 u16 16)⟩,⟨Z1153,(R (R Z5306 u112 112) u127 127),Z1153,Z1153⟩,⟨Z1780,Z6178,Z1780,Z1780⟩,⟨(R u113 Z2556 113),Z6951,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3817,Z7648,(R u107 Z554 107)⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R Z5502 u112 112) u127 127),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z1983,Z6442,Z1983,Z1983⟩,⟨Z2819,(R Z7079 u18 18),Z2819,Z2819⟩⟩⟩,⟨⟨⟨Z87,Z3105,(R Z7318 u16 16),Z87⟩,⟨Z774,(R (R Z4863 u96 96) u112 112),Z774,Z774⟩,⟨Z1432,(R Z5741 u126 126),Z1432,Z1432⟩,⟨Z2201,(R Z6779 u18 18),Z2201,Z2201⟩⟩,⟨⟨(R u78 Z284 78),Z3415,(R Z7421 u18 18),(R u78 Z284 78)⟩,⟨Z1091,(R Z5031 u112 112),Z1091,Z1091⟩,⟨Z1584,(R Z5861 u127 127),Z1584,Z1584⟩,⟨(R u109 Z2324 109),Z6870,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z392,Z3652,(R Z7526 u116 116),Z392⟩,⟨Z1169,(R (R Z5349 u84 84) u90 90),Z1169,Z1169⟩,⟨Z1850,(R Z6256 u16 16),Z1850,Z1850⟩,⟨Z2649,Z6975,Z2649,Z2649⟩⟩,⟨⟨Z599,Z3874,(R Z7673 u116 116),Z599⟩,⟨(R Z1301 u90 90),(R Z5567 u112 112),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2018,Z6534,Z2018,Z2018⟩,⟨(R u64 Z2855 64),Z7159,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨Z148,Z3229,(R Z7341 u16 16),Z148⟩,⟨(R (R Z930 u84 84) u90 90),(R Z4889 u112 112),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1493,(R Z5764 u96 96),Z1493,Z1493⟩,⟨(R u107 Z2226 107),Z6797,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z324,Z3500,(R (R Z7439 u18 18) u116 116),Z324⟩,⟨(R Z1121 u18 18),Z5223,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R (R Z1622 u96 96) u127 127),Z5990,(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6909,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3710,Z7570,(R u1 Z414 1)⟩,⟨Z1189,(R Z5382 u84 84),Z1189,Z1189⟩,⟨(R Z1888 u116 116),(R Z6314 u18 18),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u113 Z2720 113),Z7002,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z618,(R (R Z4572 u96 96) u112 112),(R Z7736 u116 116),Z618⟩,⟨(R Z1329 u18 18),(R (R (R Z5612 u90 90) u96 96) u112 112),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2047,Z6620,Z2047,Z2047⟩,⟨(R u49 Z2902 49),(R Z7191 u18 18),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2994 u90 90) u126 126),Z7244,(R u65 Z21 65)⟩,⟨(R u78 Z711 78),(R Z4774 u96 96),Z7783,(R u78 Z711 78)⟩,⟨Z1397,(R Z5665 u96 96),Z1397,Z1397⟩,⟨Z2076,(R Z6726 u116 116),Z2076,Z2076⟩⟩,⟨⟨(R Z190 u84 84),(R u64 Z3283 64),(R (R Z7378 u16 16) u116 116),(R Z190 u84 84)⟩,⟨Z994,(R Z4946 u84 84),Z994,Z994⟩,⟨Z1519,(R (R Z5786 u96 96) u126 126),Z1519,Z1519⟩,⟨(R u43 Z2249 43),Z6825,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z352,Z3563,(R (R Z7463 u18 18) u116 116),Z352⟩,⟨Z1141,(R (R Z5272 u96 96) u112 112),Z1141,Z1141⟩,⟨Z1754,Z6118,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z6937 u18 18),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3765,(R Z7623 u116 116),(R u78 Z503 78)⟩,⟨Z1213,(R (R Z5416 u84 84) u127 127),Z1213,Z1213⟩,⟨Z1964,Z6372,Z1964,Z1964⟩,⟨(R Z2782 u126 126),(R Z7060 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3063 64),(R (R Z7300 u16 16) u18 18),(R u1 Z42 1)⟩,⟨(R Z747 u16 16),(R (R Z4828 u90 90) u96 96),Z7837,(R Z747 u16 16)⟩,⟨Z1420,(R Z5709 u96 96),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6758,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3378,(R Z7408 u18 18),(R u65 Z239 65)⟩,⟨Z1065,(R Z5002 u96 96),Z1065,Z1065⟩,⟨Z1572,(R Z5828 u112 112),Z1572,Z1572⟩,⟨(R u45 Z2311 45),Z6852,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3615,Z7492,(R Z379 u16 16)⟩,⟨Z1157,(R Z5323 u84 84),Z1157,Z1157⟩,⟨(R u43 Z1789 43),Z6194,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,Z6960,Z2575,Z2575⟩⟩,⟨⟨Z565,Z3824,Z7654,Z565⟩,⟨(R (R Z1252 u84 84) u96 96),Z5521,(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨Z1987,Z6460,Z1987,Z1987⟩,⟨(R Z2839 u127 127),Z7097,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u45 Z3121 45),(R Z7323 u16 16),(R u1 Z100 1)⟩,⟨(R u78 Z805 78),Z4868,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R (R (R Z1461 u84 84) u90 90) u96 96),(R Z5750 u126 126),(R (R (R Z1461 u84 84) u90 90) u96 96),(R (R (R Z1461 u84 84) u90 90) u96 96)⟩,⟨Z2205,(R Z6783 u18 18),Z2205,Z2205⟩⟩,⟨⟨Z289,Z3433,(R Z7426 u18 18),Z289⟩,⟨Z1097,(R (R Z5049 u112 112) u126 126),Z1097,Z1097⟩,⟨Z1588,(R (R Z5865 u112 112) u127 127),Z1588,Z1588⟩,⟨(R u109 Z2328 109),(R Z6885 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z396,Z3660,Z7532,Z396⟩,⟨Z1177,(R (R Z5362 u84 84) u127 127),Z1177,Z1177⟩,⟨Z1862,(R Z6264 u16 16),Z1862,Z1862⟩,⟨Z2653,Z6980,Z2653,Z2653⟩⟩,⟨⟨Z606,Z3880,(R Z7678 u116 116),Z606⟩,⟨Z1306,(R (R Z5580 u112 112) u127 127),Z1306,Z1306⟩,⟨Z2023,Z6554,Z2023,Z2023⟩,⟨Z2869,(R Z7176 u16 16),Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z161,(R u64 Z3267 64),(R Z7346 u16 16),Z161⟩,⟨(R Z934 u90 90),(R Z4895 u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1497,(R Z5768 u96 96),Z1497,Z1497⟩,⟨(R u107 Z2230 107),Z6807,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z331,Z3512,(R Z7445 u18 18),Z331⟩,⟨Z1125,(R Z5233 u126 126),Z1125,Z1125⟩,⟨(R u64 Z1632 64),Z6007,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2457 u16 16),(R Z6919 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z440 65),Z3716,Z7576,(R u65 Z440 65)⟩,⟨Z1193,(R Z5391 u84 84),Z1193,Z1193⟩,⟨(R u109 Z1918 109),(R Z6322 u18 18),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,Z7006,Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4586 u96 96) u127 127),Z7750,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1362,(R Z5617 u90 90),Z1362,Z1362⟩,⟨Z2051,Z6646,Z2051,Z2051⟩,⟨(R u113 Z2928 113),(R Z7195 u18 18),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2998 u90 90) u126 126),Z7261,(R u65 Z25 65)⟩,⟨(R u78 Z715 78),(R (R Z4789 u84 84) u96 96),(R Z7789 u116 116),(R u78 Z715 78)⟩,⟨Z1407,(R (R Z5671 u96 96) u127 127),Z1407,Z1407⟩,⟨Z2082,Z6734,Z2082,Z2082⟩⟩,⟨⟨Z194,Z3320,(R (R Z7390 u16 16) u116 116),Z194⟩,⟨Z998,(R (R Z4951 u84 84) u127 127),Z998,Z998⟩,⟨Z1524,(R Z5791 u112 112),Z1524,Z1524⟩,⟨(R u107 Z2271 107),Z6833,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z357,Z3570,(R Z7468 u18 18),Z357⟩,⟨Z1145,(R Z5287 u112 112),Z1145,Z1145⟩,⟨Z1769,Z6132,Z1769,Z1769⟩,⟨(R u49 Z2524 49),(R (R Z6941 u18 18) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3794,Z7635,(R u43 Z522 43)⟩,⟨Z1220,(R Z5435 u90 90),Z1220,Z1220⟩,⟨Z1970,Z6410,Z1970,Z1970⟩,⟨Z2787,(R Z7069 u18 18),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3082,(R (R Z7304 u16 16) u18 18),(R u65 Z64 65)⟩,⟨Z755,(R Z4835 u90 90),Z755,Z755⟩,⟨Z1424,(R Z5714 u96 96),Z1424,Z1424⟩,⟨Z2155,(R Z6768 u16 16),Z2155,Z2155⟩⟩,⟨⟨(R Z268 u14 14),Z3390,(R Z7413 u18 18),(R Z268 u14 14)⟩,⟨Z1071,(R Z5018 u96 96),Z1071,Z1071⟩,⟨Z1576,Z5840,Z1576,Z1576⟩,⟨(R u109 Z2315 109),Z6857,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z384,Z3619,Z7502,Z384⟩,⟨Z1161,(R (R Z5335 u84 84) u112 112),Z1161,Z1161⟩,⟨(R u107 Z1818 107),Z6218,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z6964,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3845,Z7658,(R Z588 u16 16)⟩,⟨Z1257,(R Z5541 u127 127),Z1257,Z1257⟩,⟨Z1991,Z6478,Z1991,Z1991⟩,⟨Z2844,Z7109,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3162 64),(R Z7330 u16 16),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4874 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1467,(R Z5754 u96 96),Z1467,Z1467⟩,⟨(R u43 Z2213 43),(R Z6787 u18 18),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z296,Z3439,(R Z7430 u18 18),Z296⟩,⟨Z1104,(R Z5196 u84 84),Z1104,Z1104⟩,⟨Z1592,(R Z5870 u127 127),Z1592,Z1592⟩,⟨(R u45 Z2334 45),Z6892,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z401,Z3680,Z7536,Z401⟩,⟨Z1181,(R (R Z5373 u84 84) u96 96),Z1181,Z1181⟩,⟨Z1870,(R Z6298 u18 18),Z1870,Z1870⟩,⟨(R u49 Z2688 49),Z6992,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z610,(R Z4214 u96 96),Z7685,Z610⟩,⟨Z1313,(R Z5592 u90 90),Z1313,Z1313⟩,⟨Z2029,Z6578,Z2029,Z2029⟩,⟨(R (R Z2887 u116 116) u128 128),(R Z7180 u16 16),(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨Z165,(R u64 Z3271 64),(R Z7354 u16 16),Z165⟩,⟨Z958,(R Z4899 u126 126),Z958,Z958⟩,⟨Z1501,(R (R Z5773 u96 96) u127 127),Z1501,Z1501⟩,⟨(R u107 Z2235 107),Z6811,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z336,Z3524,(R Z7449 u18 18),Z336⟩,⟨Z1129,(R (R Z5245 u90 90) u126 126),Z1129,Z1129⟩,⟨(R u64 Z1640 64),(R Z6044 u18 18),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2495 49),(R Z6924 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z459,Z3733,(R Z7592 u116 116),Z459⟩,⟨Z1197,(R (R Z5401 u84 84) u126 126),Z1197,Z1197⟩,⟨(R u109 Z1931 109),(R (R Z6330 u18 18) u116 116),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2753,Z7018,Z2753,Z2753⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4706 u112 112) u127 127),Z7764,(R u109 Z660 109)⟩,⟨Z1382,(R Z5640 u90 90),Z1382,Z1382⟩,⟨Z2058,(R Z6682 u116 116),Z2058,Z2058⟩,⟨Z2942,(R Z7200 u18 18),Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u43 Z3019 43),Z7288,(R u65 Z29 65)⟩,⟨(R u78 Z719 78),(R (R Z4798 u84 84) u127 127),Z7801,(R u78 Z719 78)⟩,⟨Z1411,(R Z5692 u127 127),Z1411,Z1411⟩,⟨Z2091,(R Z6743 u116 116),Z2091,Z2091⟩⟩,⟨⟨(R u65 Z221 65),Z3328,(R Z7400 u18 18),(R u65 Z221 65)⟩,⟨Z1008,(R (R Z4986 u90 90) u112 112),Z1008,Z1008⟩,⟨Z1532,(R Z5807 u112 112),Z1532,Z1532⟩,⟨(R u107 Z2278 107),Z6842,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z365,Z3577,(R Z7477 u18 18),Z365⟩,⟨Z1149,(R Z5296 u126 126),Z1149,Z1149⟩,⟨Z1774,Z6160,Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z6946,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3810,Z7641,(R u107 Z545 107)⟩,⟨Z1230,Z5473,Z1230,Z1230⟩,⟨Z1976,Z6426,Z1976,Z1976⟩,⟨Z2811,(R Z7073 u18 18),Z2811,Z2811⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3101 u128 128),(R Z7310 u16 16),(R u65 Z68 65)⟩,⟨Z764,(R Z4859 u96 96),Z764,Z764⟩,⟨Z1428,(R Z5724 u127 127),Z1428,Z1428⟩,⟨Z2178,(R Z6772 u16 16),Z2178,Z2178⟩⟩,⟨⟨Z276,Z3395,(R Z7417 u18 18),Z276⟩,⟨Z1082,Z5023,Z1082,Z1082⟩,⟨Z1580,(R Z5851 u127 127),Z1580,Z1580⟩,⟨(R u109 Z2320 109),Z6863,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z388,Z3635,Z7508,Z388⟩,⟨Z1165,(R (R Z5343 u84 84) u90 90),Z1165,Z1165⟩,⟨(R u107 Z1830 107),(R (R Z6236 u16 16) u18 18),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),Z6969,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z593,Z3861,Z7663,Z593⟩,⟨Z1279,(R (R Z5550 u96 96) u127 127),Z1279,Z1279⟩,⟨Z1995,Z6506,Z1995,Z1995⟩,⟨Z2850,Z7138,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3174 64),(R Z7335 u16 16),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4881 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1480,(R (R Z5760 u96 96) u127 127),Z1480,Z1480⟩,⟨(R u43 Z2222 43),(R Z6791 u18 18),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z310,Z3464,(R Z7435 u18 18),Z310⟩,⟨Z1111,(R (R Z5203 u84 84) u112 112),Z1111,Z1111⟩,⟨Z1615,(R Z5970 u18 18),Z1615,Z1615⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6904,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z405,Z3688,Z7562,Z405⟩,⟨Z1185,(R (R (R Z5377 u84 84) u96 96) u112 112),Z1185,Z1185⟩,⟨(R Z1884 u116 116),(R Z6306 u18 18),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u113 Z2713 113),Z6997,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z614,Z4338,(R Z7707 u116 116),Z614⟩,⟨Z1320,(R Z5600 u90 90),Z1320,Z1320⟩,⟨Z2041,Z6602,Z2041,Z2041⟩,⟨(R (R Z2891 u116 116) u128 128),(R Z7186 u16 16),(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨Z174,(R u64 Z3275 64),(R Z7360 u16 16),Z174⟩,⟨Z979,(R (R Z4903 u126 126) u127 127),Z979,Z979⟩,⟨Z1509,(R (R Z5778 u96 96) u127 127),Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z6816,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z344,Z3538,(R Z7454 u18 18),Z344⟩,⟨Z1133,(R Z5253 u112 112),Z1133,Z1133⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6062,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6928 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z483,Z3756,Z7599,Z483⟩,⟨Z1201,(R (R Z5408 u84 84) u112 112),Z1201,Z1201⟩,⟨Z1949,(R Z6338 u18 18),Z1949,Z1949⟩,⟨Z2757,(R Z7037 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z699 78),(R Z4741 u96 96),Z7772,(R u78 Z699 78)⟩,⟨Z1388,(R (R (R Z5646 u90 90) u112 112) u127 127),Z1388,Z1388⟩,⟨Z2063,(R Z6716 u18 18),Z2063,Z2063⟩,⟨Z2962,Z7223,Z2962,Z2962⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35147 ok35147)
