import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s16759 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8781587002582412951560) (lf 155653) (lf 155653)) (lf 11476983951) (lf 1007691) (lf 3424585)) (node (lf 9731940491) (lf 11585104751532957909018) (lf 8929278100447367282850) (lf 9663963152)) (node (lf 10671546503) (lf 8560226109437932765320) (lf 9372026984762366017742) (lf 954846689523925016)) (node (lf 10773348921001831055364) (lf 132505178595473) (lf 17248944352) (lf 13690830912))) (node (node (node (lf 9463472261) (lf 140750643003460) (lf 9463472261) (lf 9463472261)) (lf 35737416572945) (lf 6510321741) (lf 3424597)) (node (lf 13892722831) (lf 35738356228145) (lf 6912794663) (lf 13087522846)) (node (lf 7969822190145161576596) (lf 59928551661581) (lf 7852679219) (lf 475164)) (node (lf 22542605918217) (lf 1728707) (lf 3326229) (lf 123158993305676))) (node (node (node (lf 13355786375) (lf 7674674288259443916838) (lf 13355786375) (lf 13355786375)) (lf 132503030800529) (lf 1843423) (lf 3490145)) (node (lf 7674638247921714299016) (lf 117111747322053) (lf 1049465172316979368) (lf 15033983072)) (node (lf 1302559) (lf 8781650092566125297806) (lf 2056315) (lf 10603675678)) (node (lf 6789194545579406164104) (lf 729111) (lf 3522847) (lf 15033401440))) (node (node (node (lf 110511187435657) (lf 1153049061109858372) (lf 110511187435657) (lf 110511187435657)) (lf 2007189) (lf 9445746397716005191840) (lf 3219847)) (node (lf 117108257235091) (lf 6912794631) (lf 16175177957) (lf 113259361976336)) (node (lf 123705863905425) (lf 44535388905489) (lf 14093884496544902398014) (lf 123156577386536)) (node (lf 1450149) (lf 1777753) (lf 3359031) (lf 6125057697579801018376)))) (node (node (node (node (lf 1106053) (lf 1153025967607234572) (lf 1106053) (lf 1106053)) (lf 16040419471) (lf 1810635) (lf 3244363)) (node (lf 13758472325) (lf 4362592315) (lf 7315693605) (lf 89620398686232)) (node (lf 10330573028832560988180) (lf 1663051) (lf 62129856913457) (lf 113259898847256)) (node (lf 15369314469) (lf 132506252353741) (lf 3252619) (lf 15033172032))) (node (node (node (lf 13221601413) (lf 7674593222366639472676) (lf 13221601413) (lf 13221601413)) (lf 1369129474381381648) (lf 8389369941) (lf 3424599)) (node (lf 1187857) (lf 175926223028272) (lf 15503777959) (lf 1597498)) (node (lf 1269787) (lf 130305886822541) (lf 68727329415253) (lf 139646432968732)) (node (lf 57727649128487) (lf 64327403610133) (lf 3522841) (lf 8855392031758801862734))) (node (node (node (lf 40133315338247) (lf 7010591507102250238000) (lf 40133315338247) (lf 40133315338247)) (lf 11289920815357025861650) (lf 1843297) (lf 3228003)) (node (lf 3422724115) (lf 117111747289221) (lf 7315742763) (lf 1597564)) (node (lf 10551960982613777367054) (lf 44535523156041) (lf 8523833459) (lf 109961766567966)) (node (lf 1400875) (lf 974919) (lf 3162407) (lf 17046683772))) (node (node (lf 1006739467) (lf 4228325415) (lf 876645) (lf 3441021)) (node (lf 14295441557) (lf 1646665) (lf 62129856897103) (lf 9664692240)) (node (lf 123156108083344) (lf 62128917192777) (lf 141304358953199) (lf 524346)) (node (lf 1941669) (lf 6510288969) (lf 3506491) (lf 6494001586253917896712)))) (node (node (node (node (lf 1597575) (lf 855785095008075832) (lf 1597575) (lf 1597575)) (lf 16040583311) (lf 2056403) (lf 3457357)) (node (lf 43432789811215) (lf 8523358271) (lf 15906709733) (lf 13087473688)) (node (lf 101715631349911) (lf 13893214411) (lf 141303419347177) (lf 10201563160)) (node (lf 6912532487) (lf 123709085524113) (lf 3457287) (lf 112163608428616))) (node (node (node (lf 7231862348606289805445) (lf 8560081973902582349860) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450153) (lf 8389369885) (lf 3473755)) (node (lf 44533509398541) (lf 565315) (lf 132506789404873) (lf 1597504)) (node (lf 3959644171) (lf 8707854109071898132620) (lf 16443547861) (lf 13825064988)) (node (lf 26940786647049) (lf 134704470204565) (lf 3473693) (lf 13825441870))) (node (node (node (lf 40134926082057) (lf 7674701315354766327856) (lf 40134926082057) (lf 40134926082057)) (lf 1466517) (lf 1585320401457348688) (lf 3342701)) (node (lf 15944596496403) (lf 8412634141899923931268) (lf 1941613) (lf 83572547584016)) (node (lf 8191075032088930599054) (lf 53331750412361) (lf 17114816747) (lf 123155906297886)) (node (lf 1400971) (lf 1777863) (lf 3244331) (lf 855774095529721892))) (node (node (lf 5033517067) (lf 11437512784544570589206) (lf 1892581) (lf 3359103)) (node (lf 2080579607) (lf 99135754527527676485861384) (lf 140203907735759) (lf 1143997876691763224)) (node (lf 417827) (lf 114912858317001) (lf 9445881521099733975230) (lf 13825065018)) (node (lf 12819243179) (lf 14564368585) (lf 3408193) (lf 7674638242969750470664)))) (node (node (node (node (lf 1409392645) (lf 1071961175657136190) (lf 1409392645) (lf 1409392645)) (lf 1071961176731369614) (lf 2056347) (lf 3440975)) (node (lf 87420906365063) (lf 69823216705567) (lf 16443547845) (lf 1597468)) (node (lf 119307817394313) (lf 44535388921925) (lf 8892402629997261095088) (lf 10603446300)) (node (lf 1035920284480454790) (lf 8855446076609906966672) (lf 3408145) (lf 13422788680))) (node (node (node (lf 79187223900077411688054791) (lf 1153025969217847332) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 16174686377) (lf 794719) (lf 3375457)) (node (lf 114909770817677) (lf 1663171) (lf 128108474212521) (lf 13826023502)) (node (lf 10478164980977407000588) (lf 100948774286038799349235726) (lf 974951) (lf 1015836)) (node (lf 57728186064937) (lf 9002984002601856041108) (lf 3408159) (lf 9372026969911710318676))) (node (node (node (lf 84122371432581) (lf 1153035866567475262) (lf 84122371432581) (lf 84122371432581)) (lf 2007225) (lf 141302345441441) (lf 3178869)) (node (lf 46730922074117) (lf 5302198343) (lf 68727060930637) (lf 9664151568)) (node (lf 8191210140077751713934) (lf 53331750412305) (lf 14020088513050675347548) (lf 11274764328)) (node (lf 1400997) (lf 2023623) (lf 3244337) (lf 140750239719486))) (node (node (lf 15944059559941) (lf 3825541145) (lf 1892547) (lf 3473791)) (node (lf 188423) (lf 128107668906181) (lf 17114718443) (lf 83567179153432)) (node (lf 1466531) (lf 123709085573321) (lf 141304358904033) (lf 1015866)) (node (lf 12819243151) (lf 14564270233) (lf 3522881) (lf 7674701293364533772296))))) (node (node (node (node (node (lf 548869) (lf 9002947931467330224136) (lf 548869) (lf 548869)) (lf 16040419495) (lf 614427) (lf 3490121)) (node (lf 112709673787531) (lf 11585104751532957843482) (lf 1876069) (lf 10939924496)) (node (lf 1253401) (lf 8560262138234951729288) (lf 1974385) (lf 10201071640)) (node (lf 1315106069256880132) (lf 123709085556937) (lf 3162371) (lf 112158508154944))) (node (node (node (lf 10000343173) (lf 140751448309840) (lf 10000343173) (lf 10000343173)) (lf 62126769446953) (lf 8389402717) (lf 3473749)) (node (lf 10671480971) (lf 1441187619047669808) (lf 16577798375) (lf 11275624488)) (node (lf 7969822186296669536392) (lf 100344827939109294114947140) (lf 16443662515) (lf 139646432919580)) (node (lf 57727112241189) (lf 1990867) (lf 3375385) (lf 131955086458956))) (node (node (node (lf 13356032135) (lf 8560118003799113007142) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 1827023) (lf 3514795)) (node (lf 7674638256168252850316) (lf 125907840344261) (lf 1080992019110232232) (lf 16107462768)) (node (lf 10551960965571011592206) (lf 8781650092566125265038) (lf 8523849851) (lf 1144001175226892318)) (node (lf 8560118009301034123428) (lf 680007) (lf 3178789) (lf 139653010145376))) (node (node (lf 110512261177481) (lf 1098979476094877844) (lf 9445746397716005126304) (lf 3375485)) (node (lf 14295408787) (lf 13893181639) (lf 16175177933) (lf 116557896908816)) (node (lf 88521290481808) (lf 62128917192781) (lf 14093884496544365527102) (lf 131952670539816)) (node (lf 1450125) (lf 6510288981) (lf 3424567) (lf 6493992579054663139336)))) (node (node (node (node (lf 1597573) (lf 8781505941087655018510) (lf 1597573) (lf 1597573)) (lf 12819161231) (lf 2056413) (lf 3293515)) (node (lf 918813498284261508) (lf 35738356244511) (lf 7852564549) (lf 10200834072)) (node (lf 84628054252196339615170568) (lf 5302231115) (lf 62129722695729) (lf 116558433779736)) (node (lf 1351813) (lf 123709085556881) (lf 3293443) (lf 16107044928))) (node (node (node (lf 11074183301) (lf 8560036937906308562980) (lf 11074183301) (lf 11074183301)) (lf 1369155863667154984) (lf 6241820701) (lf 3490135)) (node (lf 26939175854093) (lf 1441187619047669808) (lf 62129454243913) (lf 524323)) (node (lf 2080612379) (lf 8707854109071898132676) (lf 68727329300565) (lf 13422362652)) (node (lf 57728185999399) (lf 64327135043605) (lf 3375389) (lf 116562057658446))) (node (node (node (lf 22541666230281) (lf 7674674293757002055728) (lf 22541666230281) (lf 22541666230281)) (lf 16308920467) (lf 12986944728738600517712) (lf 3309923)) (node (lf 10403094675) (lf 125908377182341) (lf 7449960523) (lf 17046986878)) (node (lf 86441664369572064459407374) (lf 53331750412365) (lf 8523833451) (lf 112160789856286)) (node (lf 1342130966965346338) (lf 581655) (lf 3211559) (lf 630578720192692232))) (node (node (lf 2885787659) (lf 4228276263) (lf 942181) (lf 3473789)) (node (lf 14295408773) (lf 99135754527527676485877828) (lf 69826572574799) (lf 139647641436176)) (node (lf 303139) (lf 53331750363153) (lf 141304358953151) (lf 139646432968762)) (node (lf 1941645) (lf 6510288921) (lf 3522875) (lf 7674593206973476683784)))) (node (node (node (node (lf 1597579) (lf 936853186835775550) (lf 1597579) (lf 1597579)) (lf 855780697633505422) (lf 1728667) (lf 3490125)) (node (lf 9961376916589078724614) (lf 69823350956063) (lf 16443580645) (lf 286748)) (node (lf 88520954912905) (lf 15772262603) (lf 132507057856689) (lf 139648178307096)) (node (lf 10847144904496058220550) (lf 132505178546321) (lf 3178765) (lf 113263120072776))) (node (node (node (lf 1105927) (lf 1153018272636338212) (lf 1105927) (lf 1105927)) (lf 1450129) (lf 15101305045) (lf 3490139)) (node (lf 10035389073414974177288) (lf 614467) (lf 132506789404841) (lf 13423370312)) (node (lf 10671579283) (lf 8707854107422429315212) (lf 2023543) (lf 14227767324)) (node (lf 57727649128485) (lf 9003002018649834406084) (lf 3490077) (lf 139651802185806))) (node (node (node (lf 84122371432583) (lf 1153025970023153712) (lf 84122371432583) (lf 84122371432583)) (lf 2007219) (lf 1585320401457315920) (lf 3342703)) (node (lf 46731190509587) (lf 8412670170696942895236) (lf 68727060930667) (lf 9663905808)) (node (lf 8191210140627843104918) (lf 62127843434569) (lf 1711436586065756268) (lf 131951999451166)) (node (lf 1925291) (lf 2023641) (lf 3309867) (lf 950363986791481392))) (node (node (lf 10403045515) (lf 1515577) (lf 1990885) (lf 3383707)) (node (lf 1677910023) (lf 128106595147973) (lf 17114734831) (lf 86871619387416)) (node (lf 1351843) (lf 123709085573325) (lf 9445881521099197104318) (lf 14227767354)) (node (lf 12819243175) (lf 14564368537) (lf 3440961) (lf 8560081958509419560968)))) (node (node (node (node (lf 2483134469) (lf 140750240350270) (lf 2483134469) (lf 2483134469)) (lf 1071961176731336846) (lf 9224371956932425629850) (lf 3457359)) (node (lf 9731956871) (lf 8523341855) (lf 15369543845) (lf 10603487262)) (node (lf 119309428072601) (lf 44535388921869) (lf 9445818464107209818288) (lf 11274616860)) (node (lf 1384489) (lf 8855446076609906933904) (lf 3457297) (lf 139651399532616))) (node (node (node (lf 9597689991) (lf 6789194543922755797030) (lf 9597689991) (lf 9597689991)) (lf 16174686353) (lf 778319) (lf 3408225)) (node (lf 114909770817673) (lf 1613893) (lf 132506789159081) (lf 14228414548)) (node (lf 1279072873654468628) (lf 100949364644900102929432590) (lf 17114783987) (lf 17046683676)) (node (lf 57727649128457) (lf 9003002017000365523092) (lf 3440927) (lf 14228095060))) (node (node (node (lf 92918464454789) (lf 1153051259730493502) (lf 92918464454789) (lf 92918464454789)) (lf 16443187349) (lf 141302345375905) (lf 3252619)) (node (lf 46731190509573) (lf 6912811079) (lf 13429734148749317144652) (lf 9664200720)) (node (lf 88521357598865) (lf 62127843434513) (lf 1711436585663037532) (lf 11274813480)) (node (lf 1400973) (lf 1630359) (lf 3162419) (lf 7674476113383164837896))) (node (node (lf 42333143965709) (lf 12416524441) (lf 1892515) (lf 3506559)) (node (lf 10268893331) (lf 128106595131529) (lf 140203773452495) (lf 10201022488)) (node (lf 1315073083908046852) (lf 132505178595529) (lf 17249059056) (lf 17046683706)) (node (lf 16040583345) (lf 1007709) (lf 3547567) (lf 7674728314962298044424))))) (node (node (node (node (node (lf 90119) (lf 1153035862943596552) (lf 90119) (lf 90119)) (lf 12819193999) (lf 1007643) (lf 3539273)) (node (lf 9731940485) (lf 11585104749883086422042) (lf 7047258149) (lf 9664225296)) (node (lf 10330428896601853558792) (lf 8560262142083443769480) (lf 62129856946281) (lf 109961363914776)) (node (lf 1384613) (lf 132505178579145) (lf 3187075) (lf 13825065024))) (node (node (node (lf 13221568645) (lf 6494001601647080685604) (lf 13221568645) (lf 13221568645)) (lf 62125695639569) (lf 6510321693) (lf 3490133)) (node (lf 10671480967) (lf 1441187619047669808) (lf 15638257831) (lf 13087604776)) (node (lf 7969822190145161576584) (lf 100344237589254090412032012) (lf 9224480056519836713138) (lf 116553870213148)) (node (lf 31339370061863) (lf 1728659) (lf 3408153) (lf 13691224140))) (node (node (node (lf 1122313) (lf 1153025969620500522) (lf 1122313) (lf 1122313)) (lf 3959840787) (lf 2089183) (lf 3539297)) (node (lf 7674638256168252850312) (lf 117111478853765) (lf 1080992018976014504) (lf 16107724912)) (node (lf 10551960982613777399830) (lf 8781650092016033906830) (lf 8389615723) (lf 10603724830)) (node (lf 8560081976655523119240) (lf 679959) (lf 3195173) (lf 16107143280))) (node (node (lf 110512261243017) (lf 4228325427) (lf 9445746397715736690848) (lf 3391869)) (node (lf 10268876933) (lf 13490512007) (lf 15906676941) (lf 123154966773776)) (node (lf 123156108132504) (lf 53331750395921) (lf 14093884494345342271550) (lf 11275305000)) (node (lf 1941681) (lf 5973385289) (lf 3359035) (lf 7674584199774221926408)))) (node (node (node (node (lf 1204359) (lf 855780696961564720) (lf 1204359) (lf 1204359)) (lf 16040583335) (lf 1810587) (lf 3375437)) (node (lf 1171471) (lf 69823350956091) (lf 7852564517) (lf 10939990040)) (node (lf 10330573028832560988168) (lf 7181295691) (lf 62129722499121) (lf 123155503644696)) (node (lf 1876133) (lf 132505178579089) (lf 3350935) (lf 1015872))) (node (node (node (lf 13221666949) (lf 6789194542823244169252) (lf 13221666949) (lf 13221666949)) (lf 1369155862660448272) (lf 8389369933) (lf 3359067)) (node (lf 26939175854089) (lf 175926222979120) (lf 62129454227529) (lf 1335360)) (node (lf 3959660571) (lf 8117504253868195217548) (lf 1675407238955417700) (lf 13690830876)) (node (lf 57727112241161) (lf 102762089264516544363790356) (lf 3391773) (lf 123159127523406))) (node (node (node (lf 40133852274697) (lf 8560118009296671146032) (lf 40133852274697) (lf 40133852274697)) (lf 1515699) (lf 12986944728738600517712) (lf 3178861)) (node (lf 7748434236364146507923) (lf 8412670172896167502018) (lf 7449960491) (lf 17047249022)) (node (lf 88521357615247) (lf 62127843434573) (lf 8523833403) (lf 113260301500446)) (node (lf 1342130965958639626) (lf 974871) (lf 3162411) (lf 87970326142988))) (node (node (lf 5033271307) (lf 4228276247) (lf 876647) (lf 3506557)) (node (lf 1237015) (lf 99135164195684672269221896) (lf 69826438291535) (lf 83567178907672)) (node (lf 319523) (lf 62127843385361) (lf 141304358887615) (lf 13422362682)) (node (lf 1062946280492531852) (lf 5973286937) (lf 3350935) (lf 8560036922513145774088)))) (node (node (node (node (lf 7158066364012550996100) (lf 1044939577892864062) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1071961176731369638) (lf 2056395) (lf 3359055)) (node (lf 87420906365067) (lf 4228341791) (lf 15638241477) (lf 1335324)) (node (lf 101715094446217) (lf 13758980235) (lf 141303419314385) (lf 86865311154204)) (node (lf 11342766215) (lf 132506252353681) (lf 3293453) (lf 116561655005256))) (node (node (node (lf 2617319431) (lf 7674674287159932289060) (lf 2617319431) (lf 2617319431)) (lf 1974449) (lf 15101305037) (lf 3539291)) (node (lf 10035389090457605750792) (lf 1614019) (lf 132506789388489) (lf 13691543628)) (node (lf 10671579275) (lf 8707854109071898083468) (lf 8523800679) (lf 15033171996)) (node (lf 57728185999397) (lf 8117540287063797563540) (lf 3522845) (lf 123159530176596))) (node (node (node (lf 92918464454791) (lf 1153035865627951152) (lf 92918464454791) (lf 92918464454791)) (lf 1515685) (lf 141302345474209) (lf 3441009)) (node (lf 15944596496389) (lf 8412670172895966150788) (lf 68726792478797) (lf 86871082516496)) (node (lf 8191210140627843104910) (lf 44535523123217) (lf 1711436586065756252) (lf 10604216350)) (node (lf 1450155) (lf 1777815) (lf 3326251) (lf 140751649767472))) (node (node (lf 1155085) (lf 4362543145) (lf 1876163) (lf 3408255)) (node (lf 204823) (lf 128107132035269) (lf 16175194319) (lf 756688304174596120)) (node (lf 1368227) (lf 132505178595533) (lf 9445881518900173848766) (lf 15033172026)) (node (lf 11879637135) (lf 15101272265) (lf 3473729) (lf 7674647250169005228040)))) (node (node (node (node (lf 2483200005) (lf 936856485370658884) (lf 2483200005) (lf 2483200005)) (lf 1071961176328683662) (lf 1810525) (lf 3375445)) (node (lf 10671497359) (lf 17114325151) (lf 7449944167) (lf 10940039198)) (node (lf 6789122479188201341064) (lf 59928551710733) (lf 9445818464106941382832) (lf 4295442460)) (node (lf 26940786663461) (lf 696403) (lf 3522833) (lf 113263388508236))) (node (node (node (lf 10134560903) (lf 7674638259462424887334) (lf 10134560903) (lf 10134560903)) (lf 11879653521) (lf 1040479) (lf 3440993)) (node (lf 114910844690577) (lf 46734412161093) (lf 1080992019110461640) (lf 14228676692)) (node (lf 1279072873654468620) (lf 8781650092566125297862) (lf 17114783975) (lf 92369580261406)) (node (lf 128104984289447) (lf 729171) (lf 3473695) (lf 139652204838996))) (node (node (node (lf 92919001325701) (lf 1153052359242137662) (lf 92919001325701) (lf 92919001325701)) (lf 1351829) (lf 9445746397716005191888) (lf 3449251)) (node (lf 10182981044251920580612) (lf 6912860231) (lf 16175177963) (lf 109960827043856)) (node (lf 123705863954585) (lf 53331750395977) (lf 2089087) (lf 112161460944936)) (node (lf 1941675) (lf 2023575) (lf 3195187) (lf 7674485120582419595272))) (node (node (lf 9887797105876965343236) (lf 12416516248) (lf 1925283) (lf 3539327)) (node (lf 10671562903) (lf 8560262142083443769540) (lf 17114718439) (lf 900803493190172696)) (node (lf 1315106069458231330) (lf 132506252353743) (lf 17249059040) (lf 954873077803057216)) (node (lf 16040468623) (lf 761883) (lf 3178821) (lf 8560226073697495678984))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 936836692819181580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16040583339) (lf 104576584825608356753915930) (lf 3162443)) (node (lf 13758505101) (lf 1564735) (lf 7852630117) (lf 13087408144)) (node (lf 10330573011789929414664) (lf 8560262142083443753096) (lf 62129856946225) (lf 112160387203096)) (node (lf 11342749829) (lf 114912724066449) (lf 3227907) (lf 14227767360))) (node (node (node (lf 10000375941) (lf 6789149506826970382372) (lf 10000375941) (lf 10000375941)) (lf 62126769446929) (lf 6241820749) (lf 3359063)) (node (lf 13892837519) (lf 175926223028280) (lf 16577781927) (lf 1335354)) (node (lf 7969822190145161560200) (lf 100344827939109294114947084) (lf 2007157) (lf 524316)) (node (lf 26940786663433) (lf 1744981) (lf 3424537) (lf 139651667968076))) (node (node (node (lf 22541129293831) (lf 1153019372953288752) (lf 22541129293831) (lf 22541129293831)) (lf 7718002739) (lf 1826975) (lf 3162467)) (node (lf 7674638256168252833928) (lf 125908377247941) (lf 7315742795) (lf 1335420)) (node (lf 10551960982613777399822) (lf 1712209) (lf 8389615675) (lf 1144001175226941470)) (node (lf 8560118009301034107016) (lf 778263) (lf 3227941) (lf 139654083887216))) (node (node (lf 7379382255801213173892) (lf 3825623079) (lf 843877) (lf 3416479)) (node (lf 117108257235077) (lf 8486430125394151096454) (lf 1957999) (lf 131951059927056)) (node (lf 123156108132496) (lf 62127843418129) (lf 141304358985975) (lf 139649252048936)) (node (lf 1351821) (lf 5973385241) (lf 3391803) (lf 8560027915313891016712)))) (node (node (node (node (lf 1335431) (lf 936845490254381104) (lf 1335431) (lf 1335431)) (lf 16040386703) (lf 2056415) (lf 3391821)) (node (lf 43431850270727) (lf 4362592287) (lf 6778560549) (lf 10201096216)) (node (lf 10330573028832560971784) (lf 99740291179273090748661770) (lf 13577312604388730732592) (lf 131951596797976)) (node (lf 2751782919) (lf 132506252353737) (lf 3547567) (lf 17046683712))) (node (node (node (lf 13221798021) (lf 7674638258362913259556) (lf 13221798021) (lf 13221798021)) (lf 1369155863667154960) (lf 6241755165) (lf 3391835)) (node (lf 26939175837705) (lf 1597507) (lf 62129453998121) (lf 548928)) (node (lf 3959676955) (lf 8707800064226900869260) (lf 1675403390463279188) (lf 1080977167783411740)) (node (lf 31339370061861) (lf 102762974726248130400632852) (lf 3440925) (lf 131955220676686))) (node (node (node (lf 40134926016521) (lf 1153022671488221232) (lf 40134926016521) (lf 40134926016521)) (lf 1466533) (lf 1585320401457348696) (lf 3244397)) (node (lf 1220629) (lf 7822338331541218279556) (lf 9224444023324234301610) (lf 139651063988348)) (node (lf 88521357582479) (lf 44535523155985) (lf 17114816755) (lf 116558836432926)) (node (lf 10994736881380117200906) (lf 103367511432038938879508502) (lf 3195179) (lf 104464342736958))) (node (node (lf 2885804043) (lf 11437512784544570687510) (lf 106994141370981130044981282) (lf 3539325)) (node (lf 1677910035) (lf 99135754527527676485877768) (lf 13503584177088541573222) (lf 10200776728)) (node (lf 352291) (lf 62128917192721) (lf 9445881521099734106334) (lf 13690830906)) (node (lf 11879669927) (lf 15101272277) (lf 3375425) (lf 7674611221371986198536)))) (node (node (node (node (lf 1089541) (lf 1062953976402378814) (lf 1089541) (lf 1089541)) (lf 1071953479747289230) (lf 1663131) (lf 3408207)) (node (lf 9731956875) (lf 8523341883) (lf 16443613413) (lf 548892)) (node (lf 101715631349897) (lf 1679437) (lf 141303419314353) (lf 918821190502694940)) (node (lf 15503532199) (lf 8265082710607389065360) (lf 3244303) (lf 123158724870216))) (node (node (node (lf 2617368583) (lf 8560118002699601379364) (lf 2617368583) (lf 2617368583)) (lf 11879653521) (lf 14832804045) (lf 3318163)) (node (lf 10035389090457605734408) (lf 1630403) (lf 132506789388457) (lf 13691805772)) (node (lf 1279038238836817932) (lf 100949364644900102929465414) (lf 1040503) (lf 16107044892)) (node (lf 57727112224777) (lf 9003002018649834406036) (lf 3359007) (lf 131955623329876))) (node (node (node (lf 92919001325703) (lf 8781587032269226901566) (lf 92919001325703) (lf 92919001325703)) (lf 1515669) (lf 123709622460577) (lf 3482023)) (node (lf 46731190542357) (lf 1630279) (lf 68727060930661) (lf 92368640737296)) (node (lf 8191210140627843072142) (lf 62128917192783) (lf 1711436586065690716) (lf 139648580960286)) (node (lf 15906250923) (lf 2023635) (lf 3211569) (lf 936853181668393022))) (node (node (lf 15944059559947) (lf 4362543129) (lf 1876131) (lf 3441023)) (node (lf 253975) (lf 114912455598217) (lf 140203773485263) (lf 92369177608216)) (node (lf 1400995) (lf 114912858316945) (lf 9408965512754617893054) (lf 16107044922)) (node (lf 16040468647) (lf 15101272217) (lf 3506497) (lf 7674674271766769500168)))) (node (node (node (node (lf 4630814725) (lf 1044942876427747396) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 6510321749) (lf 3391829)) (node (lf 113810124972175) (lf 17047216286) (lf 7449927719) (lf 10603749406)) (node (lf 7969714099905612644488) (lf 59928820162573) (lf 9445818463007429755056) (lf 113254932627484)) (node (lf 31338833174565) (lf 1745107) (lf 3227925) (lf 116561923440716))) (node (node (node (lf 11208302727) (lf 8560081975002093977638) (lf 11208302727) (lf 11208302727)) (lf 16174686353) (lf 778271) (lf 3473761)) (node (lf 6493974569610265067656) (lf 97926681115943859833552900) (lf 1080992019110461608) (lf 15033720928)) (node (lf 1279072873654419468) (lf 8191291231262545068174) (lf 139654554599654) (lf 86865714036766)) (node (lf 128104447402121) (lf 974937) (lf 3490079) (lf 131956428636256))) (node (node (node (lf 92919001391241) (lf 1153035866970128452) (lf 92919001391241) (lf 92919001391241)) (lf 2007205) (lf 8302034753247350751392) (lf 3187075)) (node (lf 10268876947) (lf 5302181895) (lf 15906726093) (lf 112159850332176)) (node (lf 123705863954577) (lf 62127843418185) (lf 14093884496544902529118) (lf 116559507521576)) (node (lf 15906201741) (lf 9076798002143725928598) (lf 3227955) (lf 7674512142180183867400))) (node (node (lf 9887797112474035109892) (lf 34638576115755) (lf 1990851) (lf 1597475)) (node (lf 10671546515) (lf 7969930299079227113608) (lf 17114718415) (lf 918817891968090136)) (node (lf 10773348921001831055364) (lf 123709085573265) (lf 141304291786976) (lf 13422362688)) (node (lf 12819194023) (lf 680011) (lf 3408201) (lf 8707800026287440527368))))))
set_option maxRecDepth 524288 in
private def p16759 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdc3f74001800a1fd400f88030a42079c3f2848d02d605ec3f780170fd607d40de87dd00de073c2e8865b0b8e177c12480010305007e0f387e5003e12243ff81d700061fe400287f503021f740fa85da8303000c0c081e70fca007c24287fd09121ffc0468497043906f60f781f711661fba0c0c0030ff200143fa81f70bb505ee00287f500061fe401bc1ef0bb5007e40280030ff2007c3fe84930a2e09643fb8269037a1faa00fc1e50ffe007c00187f9000a1fd40f387e502d6148c0da87ef04fe0ec40e5401780061fe4002826b0fe9000e00b80030fdd005e00b81e70fca07c40ff87f1033a1faa001c01703ce1f940b580030cb617440fc87f1033a1fac106820b08d1000e00b80050fea079c3f2816b0b8e192401b818103e607ec3f58801033e133424f87f70006200c0ef817b0ffd000e0b585210006060a0efc1e70fca05ac0ef4181806e171c00b81e70fca1fc40d781810fed077e12d88a10fbd06060f387e502d6060c00e82570fbd05ee16a8182806f005c0f387e5091a200c01b87f1035e007a01bc01703ce1f940f987eb033e007e12c87f6802f079c3f2816b002e1fac0ff820d04161fbc40087dd08ce174432d85c70011005e00b87ef03ce1f9400480370b861f7432f821108d5000e001846e802f00143fa82071002127c45585c90cbe170c004c1e70fca05ac0bd817d002e007c00e801b091212343fd87df0fb61ffc4018329112900160f387e502d609343fb80090fe206bc0c085c30cbe17240ef87eb041e1fe400287ef040a0cd43ee4005841e1fe40ef87eb0302170c32f824d0fee079c3f280090fe206bc00280370ca1083e0ef87eb049a22c20efc1df0ff206042e1865f0b9a079c3f2816b03fe083410584690fdd077e0c085c50cc2175c2e1865f0b9a09343fb81e70fca00243f881af02d60a8411481df0fb602ac3ee820f040220043f784cd04a5077e00487f1049a1fdc15081e70fca06bc0c085c30b8a197c33085cd0bae08ac0ef87ef0a261f74107846c8a2706042e1865f0b9a079c3f2816b00de073426481eb0ffd077e004820303be218a236c1e70fca05ac4008863099a073403581eb0fb5060612687f703ce1f9400487f1035e06020fcc1fb1166079c3f2816b03f211b2129c06b039906060f387e502d6094c12888030fbe123400e8180892f144c24881bd894a06f425f446d915a1f72234c8010fba119e26688ac8013119c3f581d50fde07cc004446783aa1fbc12687f703ce1f940cf800903f21f7401bc03702d611a40c9846708da05f424b88ac88d305ac2e485cb0cbe19842e185cf02fa11a4456400983ce1f940b581e503c61ffc00487da88af0f441e98456915b01bc0e6458988660eda291c1ef03e222b43f54497914e170a004c4c900d622bc00442e585ca0052247c65b0b8e060a1d8c5d10cb6171c0be42d5892e079c3f28017003e007400d87fb0fbe1f6c15a83b105a911ae4008005893e1334002400980d6079c3f2801b02d6170c00481cd08d2060a004c5c303ce1f9400d816b0ba216242ef80090fd6060c0bd8489033a1ffc0f287f08013170c0f387e500361fe445a87fd00121fd4252817503ce1f940b5818302f6120c244848d091e066c3ff88030ff6148c15a848109ba12fa004c8b50ffa12940ba85c303ce1f9400d816b04fe060c0bd846b09061224246848f033609243ff88030ff603240cc87df0012225427184be916b170c0f387e5003605ac24281828087010c0cc400582de17242e68193000a0732459c4cd1001160e2c18006916309a43fb433584d200dc3fc8335032522ae0b6819304d600dc3fc82050fb90cd624f833485ab0ca416a45db84d61faa2d4c2650fed163e32f85da8b0b04342c785a8866b081c4004321882a0cc2133c2b505a907a602183de83cf079c3ed825d0fbe093c3fa80c904be200c290817104aa1fdc19a81d903d2062c0c687ef0ffe13240358487039a17342e885850b12193432c85df049222ac13387f90fd622c418b83210ff60ad416a83a70a5d22c63ff84db041a218a457c5850b9a0732328c80104221f722c6c58d0ca1229632684da839713240e54335914a22bc19a48ab84fe22aa457c2550fee099445548ad84d21fe2452c7eb114a22ae12787f48b27229c2c9449b856a00bc24d82d091530ad4017849b05a5229e32f85cc914b095413387f68bbb19842ee433583e61fe2197c33508120cba2cac6370b29193e32788a38cb6171a450c489003a060a44fc5890c9211ba44ec43307de117a44dc6730b6d226624a84bc88af110422c84570ade105419e44c588820fd41c8845e8987131423884c28fcf06a40ce87e685f311041b98311067d0bce17c82f307bd225e4388159060f04d400a4301860e0f441804895856a0ec424c82d491270fe4091489187f20492447c6670c3d223621583ad0272222e310865d0b5d22262d688878cce18ea442c30b0649220e13d80e9024522061e683c70ac121fe22182e306220dc419f487d85c60d0a43dc2e308820de419f487988820e0c21a845c90ef16dc33985a290eb1584439c5bf0c8619ea093c12d0501047609383d5023921c607f813302b121be24984bc90db10fc095886b851e219a434c43907c6107c227486781ee0512432c43908761eb2431c8010ffe141c3f8444b87d6112a0bfc16b02fd) (q (ReplayFast.packedGroup 6 0xb3615a82cc85a70ad416940cd874a03320ccc1750331118e220846288c31104230445f8882117a22ec44108b90eee1cf83ba876b0e7c1da43b9873e0ee2167c2b5059d0b4615a82d0867f110c19f446588821192173c2b705cd0d062218340867b110c19e434388860d0a1a2c443068915de22285768adf11142b74573888a15ca0abc44702ad0546223815082a7111c0a94155888e05522b8c4450ae115d6222857491930fd446445138a76144a43cc3f510f121c6223887082b3111c0ac48cd8286100c19c444b87d610e408685c50895130618883308947128c26048cb8bce16e209ac44702691fe61848075066116de2db86730ff1232622084350706117a32ac43108d916a609585a88c03195430048c78cda184e321861283bf11040ef41f383e6183a102c12b027507d60fa82ea813310e41024095812a026400a444f8872113a462c15d0241199633386650aa9230e21f80f10289230621580d708d922fe06784a8917b033c090417b82f60a92445c65d0c010eb61ce80d708da222c1d6487790ee043245dc64508da16d62fd85b4917303f40ad8061023d219e095886690fb13d443e46718ce610f433885609163111427988b084d3111413448b78c7219cc33880c58a9a10f414b80c48feb04b414c822d845a0f041df87f4818b14dc2b0405382b603f4223823b013a03140a8805300b204cc18348b582b622ce07e8447081a02740a8461f8882057c30f48b1853a15ca457c447081a0a740a9487d888e029c43e4625873a0eb22d3c6250b4d22b61ca816283df035c0f748ab839617c2450c42b1005227616c82ee8cab197432a44c582c2131243ac28f10e9225613a82230555162e00386370b15224613a82aa90eb109409585c1887e1702433c43f0536219a2d6c63b0cce16b409e46258cba21d230ac6430c4916762fd859c821f19cc30a4105821e0f040824887880a0fec09d48778b7e17ca1d9c39f0765005e1cf801690eb17cc156410987ce0422431c0fd088e056c0a881250242025406f87de8c83190432185f70559201611082ac9007035c09d4523887e148a1dbc39f076d060614580f1054e06040fb480183f217c23ffc2990feb10f43fa4203887a080a3fec0eb01c600523fdc4f30b01084621c84230a8608423fcc5ab02791fde2d986430cd91fd643a81448fe30fcc09047ef82f60aa23f5c0cf02751f9603088908fbf016402980148bcf199c2f345e18ce617823eec4f90fb5189e3398627079d1f6e29d853d0901066e147819b094d1986220838f07ea11722fcc5fb0bf1194633c861b8cae186a324c04d0219188611382ac8213035c08445a9887e0a6c2d442118ac20844227461f872a118a2f1c289054d0ede07483b68bbf013400045db87020d0a0efc43507121172019c13b0066077a2ecc0330ce116a62a185a910cd175e1f4836b0899081621282048b9f02740b4427f8bde17dc33986430b6e190413f81448b130e7c2c445c1840a03c432281450bf617022e6c4350716117a2e4c65d0bc5171e21283eb040a04242e2c63d0b7f19742d345a990e6081a2cbc6670cca155a2c7c54303fd14962a681fe8a47066c0a241ff852207fc105417b82f619c2117c22f0b6d145e2a8854f0901144e1d1854f0a4914361cf8437076d12a61cf83b687670b041d944a781ee07da24bc423087217bc31c8663055211442868556891f0e7c1d9448d8c861902242c0f5021111b6096813a88d704ec234c1cb0b49010e09580f100860512233c87702110ec607881f6866b111414e84f30ae90ca62db867305ab17bc154427f8782113a135c4f909fa1202134c4f30add096e2a3855484a710e443486390ce616dc433422d887a08b2117c6730c71077e21e81de845b113c31c867303bf16dc33881de845710c404941e78862079a09ac135012a05420f7c3e7073a07ba114c869043b0a9c32086430bed084631c820f8ce619c2106c543041710f429b82910ac1081e21e8537053615820f3c29303cd08161f5844e840715840ffc6710ce617bc15340938a6e0a4404941fb85c60c120fcc6670cc907de21f828b025e05120fac61f03e7199c2ff41f18cba1882049c43d0a86024c2b086650cce19d20f7c3af0212187c33385a483cf10f42a180930cca199c2dc867503bf05141e6856083bb188432e85af0275075e4438664839f190c2df41cb8cce16b20dec28f10da066e15381818b6e05ee33985ee8127150c2aa406f825621b4021c13b006f16dc019c6730b55007e220889c803b04d40a94017886e0b041da40098952129c1ef400582ea12a4021400383a61202000c0030ff200143fa85a9000200143fa81e70fca05ac12b87df003a032412c8803091a14840c182490b1e170a000c0030ff200143fa827f0fde005c10182010002007c3f881e70fca1f6c3ee80ab006e1ffc2448863003605ac004822f091e1762004c1e70fca000c00b87f9000a1fd413f87ef0402000400f87f10fb61f740558009033606cc3fe84a5006e1ffc2448069003605dc0b5828b033200cc04981831146165a01bc7f9000a1fd413f81dd0fdd002600480010fe2000c3fc80050fea09fc3f7801704021f7400f87db0156080c2e286610bae08b40ee8862803f000c3fc80050fea09fc0ed87ee802f000c3fc80050bb61fd2000c0030ff200143fa800104fe) (ReplayFast.packedGroup 6 0xfbc219848e897f0ae415b837f01420cfa17ec2b5056e11e423a83f507220bf417f8063097d0ac615a83f301d20ed20d8c3e50d7906b61c9861c834306b40d082b1105606c43f64623853215841e681448c3b0ad415b806107f20bfa300c38105720adc48541a1835a1fcc41881a1107d16b620f85ad0899143e1a9889d0c02143a0fac2d9085e0fb415e80d70c4a07d430e810f0c45156e21983b48aa7154c1fd855a845f1144117814680ab015425c47478c7611322cfc59f0ba106fe0df877c89bf12940cc429b8536137c3a3477d894a00fc0cc473f899205ba327c5370ffd17361f4877c85370a6c14b873e82db10c42a387f4806b00d40b644df852a1daa24fc4cd02dd05b624f816c892b137c240444d87c624320bfc3f708c1006e244801b0c9e136a00dc01b02fd0bee1fb81610b990b4e17d8495004a0b4a065c3e906a21132039c0cb00e600523f0c3e9128d19c61f481cc86d313ac133853711c501661f9805901ce047a0ddc425043a113a0dbc3e906d219c20d6c1ad036606a40dd87e0835b06b40db81a30fd106b60d687e2801f003c00887da8fcf0dcc22e43fd83961f9a0d6c1ad104904fe21983ef08c104de09b83fd027d25261e98334805f1084226402b805600bc1da4931926218ea4a3c423089925162348654860b0e4c25d8304893313cc2ba857307a614f420583b50952126428b439980f60d8405943078736005c1cc402986860d041ed841702b1005e1f88016804f009c01483b4812b03fc04a810181fe055c0aa8101060d026e3ed8574812f025c04d80149287145c3eec5710fba15ca180c0630601084629b821081ff04cc07f81528caf04cc32b49418c760262325c4150ae5099e1af830b05b2099a311c35f0616192c3114939886a24e2233c0d707ce04ac233493f8cea031249ec09d02ad24a621a892892770fd41c8846483df10ac07a81ee92730e2c231491389b2244a49bc07b085e04f2489c5470aad208615e88208297244c0a546298c5219b22edc2d90bb50c0625d8393060124d61ea846088cf03c423388c28bb701342ed42178a02085a499c70b07d61ed2498c60f064d19c6338844c925f0af4312492d885210b43cf492b86fa118a494c38908c5249e0968431027924961b78450840b10941024923825a04f2490c8a702dd11ae23581068ce319c431c491f8b6617a22e3c0d70b8d2476323891b83f216e248cc3e50c4519962a385270cc9161e44f8586922f222404c491586fa13d428e49138b7a0cea488c40908b9243e2798574865b0aec196490d883e1132485c4f10679242644d88e69173226c45c4651825e0a642a6822c897306540e042c389720b0c17e44fb825e194227bc4fb09ee1202483c2e707bd1ffe07b87fe920b024446848e98b56226c08788e9028517ae14085eb0cdd240e246844e92030b8c19e465f839607e432f48ff88020c9a47ec66d11f7123422848f98616182a47bc029059d23d62c1864c8663105c19848f382b2220e05180a500290dd61ba83111105229623788a4898f131c30548f180be0472477c3d107b6048a476c5370ce523ae07e812491d30f2c19c430385760c0a473c295025e22e2472c3d90689238e30d86790ac9194614c88c28c0f10f407a85370c0e19ec2af4337866e19442af45db81e2024408385bf0bb523861ee815291bf222c17748dd91160bb246dc3cb02192366046815891af0c9c46ac6110b61234e01d8066919b19dc07a83ce8b7b186c2de4631811a02ca30cc3ef0c61176e2dd86190bb5081e14d88cd040d22fe29388be862b0c5419648d185b20ce2467c025059d233633d81cf0291225e0508340911b03c40958142910713d41a04623857a189419186110c451f9e31d844c83eb109c15e81f50c4907ce17581f3064519ce2a185608ccf105c1a2465f910e155232ec49905a1196e188833c8caf03fc06646538b1618b2325c505066d191e218825a8c8704342df863d039918de1858336859b0c8c200855684cf13ac19b4189892a0b320c3c189030e099a31ac023004a0ed2319c0cf077118c6219845c8c5f13442ab460d869a136419183370bf7043c30645db887623322e3c4390b8d010e21f804284ff10e413f45d7888e225a229c39d1119110e22185da857f10e42eb42b1834e1f9a124c3f31105051e21f8146839b10e4229419382e209220b6c16d032505be0b781cc82fb0ac415f416b82d605f20c1c16b03050ce621d8338875f0e741d74451887211422b0c43d0ac1052e21f814a828710fc0a14149887e05222b1c43d0ac5157e21e855e867710ec19d433788760cda2f5c5fb0bd518a632186288c0f190c30345b38c8616ca301c6430c05001e32d80068b3f196c2cf40398cae00e2308c6570c21166e32b859a879f19741e746098cce1822307c6670c1d182e339860a8bcb19cc2f245ed8bda194a2c8c6370b2111be32f846e861f197c18745838cbe160a237c64708dd18b6325846e880f18d4203462b8c62101a314c633080d182e31684068c1318bc20343cf8c520f3a303c62b079d0c3e303830e8b23182c18745878c120c3a01cc5910071001e2c380068fff153409787fe917303dc0a2c43f0289113621c844c87670fc421b83b290fb03f40a94565887a1592435c43f10d5173622085cc874b0fe445c437b86f621f200ec4470039))) (q (q (ReplayFast.packedGroup 6 0x160c2fe817c81c7038c4414147885e01ec0a3422d825608b22b0c5ab0396083c31d8561077e113a174c2e9057a0d8440388f71039243e02e8122915f03f40ae88ae868313fc1a04303825601ec1a78302902f0614437450580be048a20ac5bf121d0f6e1ec82fe804703f40114345853a029c2bb841508320d141ed8158843b087404c4485902e141424242eb8a0a0baa0a5c2d906aa02440a5411b82ba215a088c11b02220f7a31bc10f041e18dc1e4855e92c710d44b141278a8e049a4cdc97b0551240e1df89029333083c10649978c8e033c121852704c526560ae80fd0af222be457817e92fb150c3e9434186e60d024bac25d03d9008e0ae83f70046263a498c54d0fa5008e011815287f3108c1f5897b07f114fe2a3853e8fab260447647d384ee07fa2b6c7d30ada1f52065c3e905b2032a42ec6350cb900be1a5802f081218e22e7c1530b9e056242bc3f708c90cbe271832e8c93032406e448590ae206422d885c88bb10640ac43f984ee178a1c3c27709090cfe0af893a864b0e441fa845c862b05840bf42c187da192215bc4d90862150c13385970c2d03862178589091e033c15d8325026d020e1bf833e805701841fc84370582005c1c3802b05fe038415b808306290b4608e82d1003d24be216892e845f04ac117492f86160d2c26c893108a1049621a895480e70b744be4023824a048401d802300e5230e1f980e7125d0ff6216807b07fa249a1e5c35911c90bbe1e083cb05dd0ede1f983b690e70a4c2a1856310e6230a483c431039607e432a882d04b520de2d586630caa191c416c0cf12e906a641688370352209a004c009120d264e29b8270932310841b28450881310ec21088f8867f027c3fa815f0812103419f83db02a1263e07e815d02ad263614887ef0419218e14780f702560ca230ec863026618724c5c2270c8224924c4c425089d261e06b804291cb108c2284743851e1d0a3fac15f0fe91fce1f287f2845b108c11641f5869a07d2267c8e50ae90c4e18984ce930b108c4a3895c92ff108c4bf4623825e083c44d854d0c4525a64b4864493070dac3384981841e125a4bcc2b9056a0cca4b7c5430aad14b64b7852c80ab08dc02a48fb8846107c3dd462d809618b246ec8fb0cf518b613c810c896b14a4295862c896309ec4bc4481896a12c424042c7858e23722b2c5650c710d06188834092ff075c2ab497980ca224a164c2c90769190e1b5804d0c852376272833286e30c441b8890081970d4446e80ca812f08dc04b497384f625ca1d7c0d7075d252e03a8978893701d44a543bb89520eec1f8849a92fb0b7c32945198412146232ec3b50cba12a24bdc9030bed00ae1fc80e700551fae3f584a892f302fc063808d068e0ce24bbc27f054d25d629385888fef0b641a482ec8b8308cc05f426992ae118c1e9840b04d10c063fb855684830a542e04097812e02fa07dc06309760c0412080fa8b83108c2e048cb91960a0a455c2a9115604f24b9c05d01ca04724b8c38b003d25be237865890f7102443d496d8a620b1c1dd496b871a030a4b4c5f9055123fe11382a889e310d41c4845e8967024411384b288fb089c048847c858b018c063402b858a18d4013802b00610ca61948144867b0f0c278837d0812102c19e83d90add235626c843100f60d9c09e85b10b6a184433788fe864b0c2c46a832492cf10a412d49138a8e244c2aa4965844e02443f1496386e6117a4b0c391003d257e163848e91bb237431e495d8846113a494c5791251256e18e8556859b10b416648e98fee04f2181c091061623a409e42d785ae0c0a4acc2230559255e1ca857908c9235e03d88d7126d24ae185892a8b7b134428d414981220c2c0a443c587ea0de422e4149829216f44954147869e22120a1c091061610b421f812f0516151c0a381430b720f14304492b869e0ce2482c361061624122c4c3ef0b110b961fa82e306f20bfa15bc2b705c9243e2f982aa921b166c05a44578af2243a1e1c57909e20df4495845708b9050e21f830b01220d3c4868143078618242dc49558af219824a9c2bb0a4e123a3b5c37f003d17762a185470ed5172e185890a8327172c2ee81928ff715c43fd857692a30c2c087860b078618da2f5c051021914fe2f5825a833300240cc447f88f211fc29f8186842f05d410b447788ee11ec25e481f88ea11e425e4565841e159217bc2bd103d0b4617b863505a121be0e381c1094a21ba4a7c54f083525361a5802e912f240c3364381870213d444b494b869622124a3c1d704b524d626e84808c630114318485f857a217a497c635023d1d0e14882890e85244e40082a883f70fd41bc81fa921b0c2c04881430b7a0ce247fc55707f623fa2a9c4d90aa512ce097847d85161f8a1d0c4b3096e145a10bc47b02ee11f410b4187856e0e841ef40818102021400a40fb830e071a066c0fb0199242e1ce84270c11238e07487ff84f623c20aac15502ae103449a434382ae05541ea840d08bd028605084ff06851fd61bf845f07a20f5419f841702a11fce213892e8fdb10b4489420781ee081a2c8c2b30b210c3e159830e83cf04ac0f347e7886a1f9a2adc3ef0ab51fa612182850392093c0f6422d8a860a4c11647e38652051a3bec89b087e151c0fb812f078a182a306c30b085a183230ec15b01fa049409a87de891f) (ReplayFast.packedGroup 6 0x6a648e88e6834b10bc0d2840308020c0449b41a5885e01ec19388d70c2210143358556834703dc01b419f886e0b220cec19f033a06a40d281ab1061067e0cf81b3035e06d441f419f904e20940dc882a833b06740d1819e845f1094117434589fe0d121dcc7ed0b250eb627f80fd053a029c1a2815907b2199a1a1c15f07160d0a09cc16107ee255a06dc42b00f2036c09c4385830a09ec0e0435584f614121a8c39510450cbe1aa85da860709cc45e404981fa012215cc3d50b9d0ad613b85a7070d0ac62168636816719142ce80b2855f09d44c54267895e22720d6c3eb0b89002e00586a8830f033c293826682d7056c07e816a8117056c07e87e480230a24455400b80221ac435c81870d7a002c360841f0d32022c362835708a218e431d86451136072c2fc846d019e0a241a882a9044e1a1a045c12d030e1af415a808b0d0e0d642d6807500f61adc1c2832e811706b434889171181004e144892080171ae43588011030e1af41578691073a1a64215800b05621b12005c699025a002c00981ad08421a1c36486b70116151c0ae87cc85631a64096850305fa1a1c158815d08fa1a82158c699025a232435b81b10d910abe00886b90d62061c35e83e711ee1a620c3c2b5030e1b042ad848f019e149c364869904cf10c432a85b50cde096a0c3c1870d3204b436482b10a8e1adc204834b077a23941fe863b0d0e07e40d687ed0d89061e3488187019e0fac364842312ba22ec34c418787e20ad41da83b90d3210742938099128e1b220b5c29d127901260ad893c80230124008881f0d720abc2c081870d8a1b0433f86b311f61b2435e83570fc2151c31d81cb03f2096c2ab852b0a52134c13384af0956142c352846f030a170c0b582311065099e15a88610756195434c41878d8a1ae415a82b90d821acc36483570fc2151c211863b03f21fb42ab86b709a210dc4bc832b010e0e6a024c011103e1ac435c80490d8a061c34c86910d9209dc07a85e3108617c448386bc830f1fc435986990d921af41a9812d08560a241ce81b10d6e10d417d8687044e061c4b286a0830f0fdc220815d01fa061c0bf85690ad6205424281e5101906c62a3843b061618a2024c0110d8a1ac435c86b30d321b34096854d126a19e430d82670d6e012435081b10fa61a420d8c441134d012649a867b039e0a3427d89650d220bec34340118d621ae402486b300221a62045c6b70d0e1b240a186a0802300444d680110362040c15a808b0ab6098424741b1885e0d2418583030d9e04b416c843b0d2205843f881b10d7a0e7415e890b0c5617fc30b8611047e16dc17643038af20e5430c885706061a4435e86250d6e1a840af89388607186442b808b885e06c434886bd057a0eb2008c12d0876002c00980110842022c35b8687061610bc03d89370d920c0c2d585470d421f34305815d00ce1a4402687ca88430ad415c89a280931acc35886b90d820fa40248421129a18e431d8645039617e434c812d08da24dc067889b0d0e0d4647385e30d4209d413b86a50d22056c3ff40498d6e1ae436089ad06a20fa4281843b055e1a640968425039a18ec0e581f908da04f400c80750d0e01dc33f86c90a8e15542ab84e3090e25e421b86bd073a0eac069860901960c3402488f509b526b615a89a90d6d26ae14e809d043126a61c68087065d0ac621b82b0934f03f41fb847e92e3057c4b849a5872a057c00f49a3886a0e24271832a91bb237406249a183f20a0c2c9c5470862249c32a8557003201ac03e85930e7d1f36054843b062e0c2c217893700f6022c2d587cd0c151b3e2a685470d9d24d6146893488130d2c204863911c911a649b8469058124d62a684eb0ac5060613b818091ef230406b88f70b5d2486097825291b309dc42146598aae091c03584c9090e14be29789210cb1213606b83868fe310cc158440f8822103c1ef460d827a02cc09488d889c3138449a458785b20af430642db85b20b6c2c347ef8616182c2d5893688a704b41f682bd00f6035c229452d81d21fc21dfc95d077e19ca245c7ef01890dd60538374833f067c42643af875e1594245852c843b09dc10e433d8af20cf24cfc395003d20d641a899093330e5402943c1889e0f040fb4637869a13642a1896f09d618dc33148b98a4e0eda314c6290fd9222607e884b813a0542420c2270c420aa41398287004520f64cc86628bfb1fbc2b145b7808a17f2102c37f10ad07a6217807b025616dc435400983d200220f7c27703dd051645c8662806f04ac1028037028920d64448936905f04ac43382cf0b7120a6414884b1082067441a4829907a20bc0d28828907b067c0d7883c820f11a4083499d84ee261e07a8843918211a4084483b81ea105613b8415058106ce42181b310750b3e0e58936805b00b4167462d81ea18b242bc16110ad252e2158986922310bc18148ad827e22b430c45c58b8a0e1a448c2211121240615385f311ef16fc1c342ef8be6222c2df82ef0581231e44185d6910301d4491481d92e60052403c3f506f22444480464b8cea16e42a6888103ed119e147827708cd189621580d70516010a16ac2930c460b522fec2d90616252c442433b85b20d5419d456581ae189204ac5650131009e04e8095004e18d405f4583918e155a1d7c42b075d038e07580e2899f192c267417d80ee)) (q (ReplayFast.packedGroup 6 0x61410bc127132e1952092c25503d902d611f81251352138c1554097809e025c3c380b509e615e419e800b0e161eac3b9812d01ea09dc14482170bfe1eec2dc85bb113610c42a381cb0bce16fc2f78281124e0a8c121821f06520e241ca879f00f61b8a194c1f908761aec28e851b09a2124427184dd0ab21e7c3ed8527061615bc2898609074212041de875f0bd61e5210bc57904ee03d43b9812d11620cd420583d312aa187c0ef87950dc611a43cf40b58f7a1c2c3c389310ee5025e38584ad0f0d013e3db8519042e0fdc2248787012e1d3c25f8773025a013c3de854d051a02d437182270bfa0aa427585f10f56072c4b1852e816b03f417d8083013a1e7c3d5815106d210342628794809f1e1c28c8217012e1d3c3b98449097e0fdc35e86bb02d60a741d686e3004611f44c787ab0f76089c139840d011a0d6c2a782ad08be1e7c2fa83830b3616143ca80b5009e1d7a04bc78710da226c2f780f7051e04ac35e86bb112a1d7c02a86e3011f089c1944055830a09ec0b0808f00be01544b980df012d085e3c385190f6a085c212836308a218e444d886d0e9e083c2cf87bd041a1eea2cfc16b075a1b8c3d5807b125e1eea2c2c15d07ee11f4206845f068e263c04685f50b3602d402285848b1b017c0b083f70b0b09ec47540978102025a008c12d0021152639f859f0c9114be49b879e8a3f09dc0de42f9814e0be228cc7870f761edc38582770ee613de218812d0a8e0a242f185ef0be217940e581f9024e0a0c49386470aae091c264806b09ae14ba256c7b509961dca243c4d10ff10b8e0c287d085870dc417182c309ed02de1b680b687ff116c06043fb8c2201441b3c5850c09069626c836703490cde1f682d909d614dc19b43438b521ef2169c09d0685085e0648732832702c422840ef81fe220c0ab40c985a61dcc06481930f3e1e1c144821707f61b8c21283ad01de1edc1ff845087f703240b58192842f0a2421282170dc60ddc0bd87b886ef0a242a6827e842f03f4043815b026a027411980c302a202fc1bb81330016085c3ef41a7830a09ec11881a68783109449242d38ee61e7c0c980c90a06040c09684250f0e0a243dd854705a61b8c1ba87ab05df0f2c31c863b0bca072c0fc846d027a155c323801905db121c17742d389c60e3411f89a9010e056c169897505d90bbe14182810992163432442ed89c60e3411f89a902b60e94176427f825a109410588dd0ac219f409e85f90c0d03260648772845f04b4212828b04fe0aa4177813d016202ac11742ef8b56072c44d863b07810bb616982aa81931e1c3a780c90f750b4e06380c305a61462155c8a903d908261c684e313520b4c28f41a78fd2098a0c9c70b0ee6132c3c3417d841207b20bdc22712d22492082c38d00a503ce07e801d103903be1b783590f510356148827707d6035201ac549034e064c01a40d582f60aac1fd897a816f18842fa859b0be616fc113804d05de0b0408280b705da12b407780f301aa05f2232c15f0c3e0e54206846507aa212a30bc40b1161181e05882a887ff089c4b4417b841609dc0bd4303854e0c0c32a42d792560b5c44242ef809a0bbc1564337866e0ffc303461187da0144133460187ee057407e811e86bb0d74338411587e6045442e45ff91ce1d3a2e5c43b0b95082606082090a3517b644181008bb704bc46588e68bab121c45245938b261cf22e9c4230fda0d8c47e45a1852e08422c9c7590ec2108c14a812f01ee1c6c01b88e704a6033c2dc889b0ebe072c0fc8639027a108c2a38647089e23942ab852707c20c7c286875c81bb151c095829510da16e42f3828303f2072c3f68863044e164a064c0f7052a00dc47385b90bce049c06481cb124e00642a3812b0506226c31c81f908620fe424b88e504a6096c2ab831f01ba121c264858d89b616342d0440586ce13642024545910e155a263c545098e155a2aac3b3002e149c06785548b8b02d4154808d050e175a059c0b308990efe107848d077d170e14782890e8116de3ba88690ee5165e14487768b2b088c11086e68b231d643ad873d0ec2004c3af458b84ea15422c1c27b121d1596097828b12ed1556218865e85db0fb444585bf11b60bb22a8c6f704ee1d6a280c00b12861402202c403080a160c193454f825a2352285c5310951142649983e307ce1c3204dc54f0aa209ac04d4507825a10c447486468a0b05d40bb821489f7141c2cb44ef87d22612274c46f128109060978240899b109415f44cb87d609dc14481ba82e30a2447f407182e204b421184390396179c0fc8609126e0a0c2aa85570566132c038816f0a42121c2e885d30baa227c2c8858d09d2136a0bfc15d02fd12fe3da815d0e9d12ae48f8126893f1f7c08f449d8c760f2a23ec0fd02ba054a237c4310a82102c0e581f9027622fc2aa44278be20aa2210c05f046e071a20fc12d0361023e0b088f080ff141c180407d8a9a0a341538203120617da034c0690b2a01f403f808f01a6162a20ec5030af50e6e258839a87b3060c1ec85c287fb133424f8509093a17542f684ee87b3229c39f4365819e1fca1b0c36110bd07364bf81cc865f0d941fe430587da190a180c43112dd0b261f6832e838b0f9c2b241b9897e002a04fc09f0fe906d6300800a836710ec4a841af884e2462031c063060906ae0e181170389) (ReplayFast.packedGroup 6 0x152c1d741ab851205ea0c1c57903bd049613a81bc816b0b6425788df0be5000e05a800307ee049407985c3035608540c188630ea615e419e81df04e1060e05a83f70442060c2bc833d03be09c4095886d037a16e413981cb0bce07e449b87a50ede0a8c3ae427188560e743aa87410e9a1d2c096854708761fba0c1c7770f8a1d4c0c1886d04f606142dc82658396179c28e42158b861b6436a86e910da06f42dc82730a3200220d5c1390d8a1b0c3a98055037a09d43b140f382ba05ac1d688af053a002c2bc898f01fe1b0c37380a5035603cc0c14125800602d4215839d024a170c10a8251044e218c154869b0d3e1d543a085ef0be217cc0968547122600442a785e5039607e4294852b00ea01dc03c874b024e0a0c2368557086a09141d484d109a61cfc2e88007113e03e429c82e1079e10ec260874c84a31b6436a80dd0dd1085628180a9046608040ea805f03c205d41c2420184ea088c0de875507721d020f0c27b00aa061423a847905fa12f421041d58e7a1d9406e8758824b05740b583ad115e0a74005898f014a049411381ab0d4e1b1c144880d03aa153c46486b483ab1a9c144847b02ba0fdc23e840d08be0d1c20980fd0a06111423b82e707be20542b481e5090906ae0ae83f7053a11f4206845f068e263c04683ad0016156401180e504e618041568045121a17d2092c0ff0a06073436c86830dd20ee407985950dad04662728494819b0f4c1ee8354800710ac00180b307c6113c2e1822904e618ec0fc81cb0c72179444d8003074e21b413a87410b220614240875481671d4443681bd0b7209cc13a81cb0bce07e43b081850eea02c624087c0803721b4248873c800710ac00187c107c6006c4cd82890ef1006e00180b502d610ac3e083e3089e18ec0e586e90c7a222c31c810f0bca0eb407e82270442006c096892308da01dc05780b10156033c3b2855d09621ec43cc828911a2227419d840107fa0a0a00dc0b30eed002613a86d68007006c14e80b508560e9c11a8009019a0aa42f785f10bee17940fc848d10d216dc001812d0a8e004413a82830aae01d442481c909a20492066c009016a05ac1d6801b03aa10ac03583e3089e19142fc82ad051209d40594009816a05ac1d6829d003613cc0ea82350a0a002c215839d0442046400183e3089e08a405986390c7609cc2a385e5039607e4093892308da085c12180710156033c0c586571106202a001c29d09e608d428283ad001603f422287610eea09ec0c28009030a09ec14e84f3046a14141d6800b01fa0f4c29d853d0362000c2708559032a175c0a68201110607b406f80cd00ea090c2558926823302d40b583ad00360754110806b051202ce14e84f3046a14141d6800b01fa11143b8875906b209ec0c280b3001315dc2088419074221f40d581c70232019400440b3830a09ec14e84f3046a14141d6800b01fa0f4c29d853d0362138400181950bae0234441820101be07b40918075008a02ca001c2350a0a070c10a84b700050756215839d0dca1b6437081cd07c6113c09685470c7218ec017846880d70a243ba401b853a02d41d6816b01fa160400d827104a2099442981d503c207940f188451072216c404806b091201e41ec4265885602d40b582710b2e0a243ba82af0eb1094605a823110a6165c13d884f051209943ba884706de09441cd885484e31b6437383b9039b0a2436c401b8b2a006c0c186d6803702d42c0859510ca10ac1ce827b030a09c411387bf0eee165c3d783e3089e0cbc096854710720d6431c81cd0c1616b4186801a84e310ac37286d907c6113c31c851b0c7506c607285828307089c2ca8762816b0aac38882ab030606c4379886d0b72072c147812b0a120cf4384842b074e04f403a82710df6151c2ed85cb039202d438342718de60cf438481630da224a448887068363142419e8709087615e4215839d09e60a7422b88b10df611741e98541025a02740ef86d10fde1c1a0c1c2ab0e1e1bec0c186f303230374388418385561bec3878509053a1c44096842b073a06c436882270a8e0a24096868b0d1e10ac1ce80110552244c03c80770bde17c42f985290a5617842f281cb03f2049c141846d0aae0914264873f07521744451889f000e060c29c80f903220b8413883cf05c6162a0d8c08305a61c240d8870685570aac07a85c312961612155c509055615e414e845711620f4c20581df12aa0ad606b83e701ea09dc1c388430b4a1dbc3b6888f0fe50aae2ba829d0a12035c1f380f504ee0ca415588430b2e0ad426c86d905a61dba260c3730981161646c87408aeb09dc4c387788a1315d41d3850908561c3422786450bf218ec0fc81cb0c72179438886fb0bc609cc297858a8aeb03d413b85c70b09156614e834501fe002c2f64345853a0d1405383dd02ad0f561e983d50ab1086e14e821a88bb15d42b983dd08b9167e14e82188b0b210c3ba4137885604dc49180d70df515662b8841902a5151613b82750de909ae27f800b04d514be0c284808a3b07e410b451b8bca072c0fc848081df0a740774519839613762f381f9054512b620681508773151c09682a90bde17c42f281cb03f20ee4141408f81ee0a3c04742b5844e0ad2248c27512b11206144821688d317940e589a08653035c1f3842b070e16940e581f90a890aae13b89008547)))) (q (q (q (ReplayFast.packedGroup 6 0x2e60258003009e03a42c083f3020603f40b5829d075a0c1c00581910172026c35386c700f21a0a04dc09b0fb902e614e85310a161434205840d01aa15cc0ac836f044e02e20c8c0030eea1f0403c86e4830f1d540c3874a81ab1ba40c386de817307f442a404b809602e4379870f03221bea05cc2ed10ea0bb402584cb0e81012e02580b901aa0bc421287130da21c3c15786fa85e3012c01ac0d5099600d206ac70d0eea24c43e1404b81720bc4212804b0da21c3c0d586fa80970bc402584cb0eed012e17880990c7a16fc1f58003009e02e40b4834504ee03d426580d5021a1b64183804b06de089c40782310eb10bc6001804f017205a41a2829d0d7e1efc37287ad0ab20d6c075830700d6204a05cc0b905da00d426582890e261c4438782c78a9a260406240358df600d43bd40b9853a0274001804f05da109421c858108ba13fc27e84f905e204b426582890d1a1c44384870f0fb2206c280854706ae174c24b860b10b21c1c18480b9086e0b1a178c4f909fa13fc14e84250006013c35386fb0a0204dc04c8531019e18ec0e581dd0ae2102c20c82b9095107761e983dd03ba173a176c7750e1a1efc09087c085d3136430781f906460b9e4a9855285c305843b542cf84be07b215ac54309f621ca133c2670dc5064e212812b10da16e40e5813d113618e40c9886284cf20d406441a1800a0682109c34911a1061e212818681cf039c0cf41ad8a8e04b42128439035906f60de82730335038629380e083ff241c17e41ef86da177a06ac0cf01d604dc344855881a3149c28640798512151c0968431044e0044154807700f217bc2f885e5039607e409382830caa15242ab4095884a114431c863b021e0ce41cf8403061211bc20d409380f6101446a4019884a0a4421e85430b1e024c10682110ac2151433a820f077a11b4491812d11ba179c0fc84970c120064180831b05d900d604c863d0b7e18e410785e107d614dc148827701ea035409b899304160254137810d01a200d20eec40d02521faa0dcc15b111106b62f181bb0be217e41de81cb03f2101c4ad8926830f0d8c228863b0396183c0fc85530a4e13642ab82cd110e0aec3194177802e061c1d9417582ea05dc1094137835a0262090c00304ee13da061c42b03b902c615d832a80df0e5442b404987ee01ba001c00304ce012403fc64f0ef1012613385a90007000c3aa8267052201242458778809301fc058815d07ee0124113804904ce02c43bc87c5025a03142788675059e1e92001c0030e82099c2c7820d01f209cc33a82f10e79000e1338291000602c403f83f701fa110423f815d0856163c10682730cea0b9c09088eb03961a9c07282e080ff099c29b8291056a01fc33986fb0b1e19d413982f10b1501fe15a871080df0e54459845e809301fc024806f04ce193c36c406f84ce01bc0de864f04ea1d62037c0b102c210ac3ff80cf00dd0126058807f07ee099c21580490daa1a0c34386d901fa05742a680c503fe19d41398009039623ac090897305c1012605883f702c2030c024839508be22cc3aa404981861d5405881b902c20bec1fb82670b1a020c0248889050e103426281370a9a1ddc3b7877106d21db209bc1ff04e609d4351861c818702c40b083f704ce000c21580c3072a117c20688890d421a7402a80f90e79030e0b0857b018622cc18a40c385f61d2c3a9857b0c6e08143a6407f80fe099c149894b0c9e1bea03fc1ef00fe099c058839504760ba437d86f3013a057c0618075018a176409b42e984ce0ad64be857480ff01fc0f7c6d10d0a1a040f7826680ff099c15a86f30e821d4c03f8754856b000c2bd80b108560e740af8083067e24e415a86fb0e221c3c384841f0e0d07be4be81ee84cf000c133875705d21bac3bd886d10c606f42dc822104e6072c2f381f90ece061424087c885d3000c133875708ce1c4c0588161000610ac03781bd019e09cc13a88f10ecd099e058800308560e9c1ce877b025a0c7437583290e260fdc0ae82670f8e13c43d387c9126e01ec2a385ab06761ecc1be82e906f61e6a133c0b100060ca4389815d07ee03f418e86eb0ef604b436586cd085621042f885f30396222c2368937019e1e9c3008121086a258c464804504f6117c3d9879b0ece0d1c1f28266867710ec47c432b86120caa194c003133a1dea18ec0030ef604b436586cd016210ac1ce80830f6610ec4ce871307ee0bec30e87a704e60c2c2f185ef0c16151c3e4430389da157a114c741045a1de2101c12b025a1d02058c0b1045221a431c820f07c60a4410880c50ef102c611482910a6e1dd42a680c5040619d413982750396179c0fc8761030a02c2114c0030ef60a243e187c910d208a431c863b04e609d42f281cb03f214bc3b34217924e0c744b7419b90da16e40fc85e70396066c10b8275030a164a17ec67504190bc60e582e3851a031426e867485c303f406780df02260b8a155c275100903e62a182aa800f001c44f80f905c20f3a173c6750cfa072c2fc830285c704ec441812902a109c643d83c4842b0dcc32d41ef887a0e7407a83e70a6e09c42d18627052209dc2f08993094207bc13785210b4a223c107842b042a082a157c28d02f50aae13a81fe8547180c178407f8a86230414685ab0b6a0ee4107866f00fe158a0eec1dd0fe509c61f3884c842b) (ReplayFast.packedGroup 6 0x1d5409288e30ec9006e0048433098a05841f7801b025603a442e811d023e09cc07685c30a45006e218800902c2007c1a382e10e961a743a9874d06160ba42dc85f103c2006a015c02b0a3e1c4a055c00900fa0bec04ac2510dcd01f602c806b00fa1bec06e86f280fb147c2e180a10e81005e00b8261076501ae3aa851f0e2101663a9851f0e1d012e12b804a80af1c1428f874880a703ac0cf404b84b2162201ac233018100ce03d842f01261ddc3d78507069e0382014c0a709ea0df4014402b886204ac14981e70a86149c2c480cf0065006644d8836801300243ba805300321f0401587c3051a00d4110876104f60614132893e805700ac00487750f82151c218812d0032000c3da83f300a6012c03580570ea207a443585db0f4216e40e4850d09c608d40e58881059d015e004806b00561f042188775025a006400187b507e6014c36086bf01fa0a7401a82210ec212c413d81b10492015c0c28797118e175c02282650cae02342cc8243073202e429f4035805600243e084310eea04b400c80030f6a0fcc02988ab122601ec05c402b8012000c06487b48013000c01580090ee604b413340098012006401a80fd0ef201643bd829101f208443ac80e9096202ca02cc0090ef200ac36c86a90d4e006401a80fd088e0fcc21280c9075a0a743b88359079618ec32281cb0bf216741558759049212c40d8804500ae1db430688c70b8a0b6403d80ab02661dbc21b8094801300ac02c800900fa0ddc3e4407d8096109401a805900560024096883500fa032406a407d86f60dd43c887a706d62372004c4250dd60734374854d00fa158413982e3001101660648059006a00641d6812d07e6109441a80d505121ec43d28359086e005c22883b50f3218ec15d83e90196072c4cd80af12450356096883500320fcc21281030096140c001854701aa1e7414482ee81ab143400b852704b619b424682bf07961e4a064c0e90031016601a829d00320eb409680fd07e600ac21281cd0dd21b842a380e900b21b7c0d6834b081200243eb84b1072d016628680170a4e1b7412d83e9112d00d601580350e82064c36c4035840600641f9802b084a03a401a86d50eaa20d43a5850d002e149c3a4825b03ae0afa01ac5c3005610942b2822f04e6066c374402b80b200640a8802b019210942b2803504ea164c3b24035884a0324015856504e6006407485c307e6012c01a835501da07dc44d8639089e0fa40cd8798805703242e180190d3a1d5406a873d04ea06ec0d683e900561d2a06ac755084a0064025803504f61d241f4844f0a3218ea064c4250032012c3a0877910da049444d85930c7200d422780b387d21db202cc04b00061dcc144800301920c5c3dd81ad04e609d43af818501f609943ca863b06b9014e372804b0032000c3da80b307e61afc36080fd00a604140ad88890726016420680d181d21972015c02b0e9102b61858212806b018407483f304f623bc031403181fa056c09a849e803300c401a870d0e26109437d828d0a9a158403e827300061c441718018806b00c401a407184ee1c42018c04b01a200c40388165021a0354056410d81aa08ec08640d5824e0352038c04b026e0a240388239053a08ec13e858b02d2204209bc03101a21bec093c09904ee1902018c21f01a200c4144807102ca043608680ac80e3012c068828909e60a740c88547026e05ec09381c902ce167c0b480a710321f3c10e86d10e1201c424e4191843a1c420bdc12d0a8e04dc141416789e626aa09bc547084a000c04b85e90bca12342d986630132113c22889230caa096c2ab83e1063e033c293850d0e0d020620c82b909d100c60188080815b087437981930da100c62e1803105420a1c0b4821f01a210940018097009613cc1a285050df607343b885590132088407a835901d618e431d8759060a112c087860f0eda011405680af07e2005c25d82d70edd00c60188080821b109410e86f3024a04ac43686f70b72226c0e58639027a113c22883e900ea0d1c16287048103034410e86fa80630a84143804b036a087c06884250006025c37d85c30d4e0fac04c84f3013a086c07a81370c7618f44388219019e183c2df810d008a07440e980310eb2001402884430eda1dc41c983f1002e0bfc060876f0576126a018c185032e0654040801500620b2c3ed85170aed035614786f281a31c343e0877500d602862a3812d086209dc00182a70bde17c42f281cb03f20a0414189230cb2096a025c0a101a21efc3e3804b0ea608b43e2404b814203443e387bf0096000c02782910eee153413f81510dcd034606880a10afe1d0c14f881b02ce0354212823310a6088c0bd822900fa153432882730ac20754171875482f71d5c3bd80dd0f91034602580fd0142000c02783f301d20344212815103220a240bd81bc82a303f404e815b02a214b42068259076d06f614486eb058e1ba20c8c77b0ef2061e14885430fa903463e187c101f226343b0822706aa1b9205cc0d10f41028602580a10eee000c027859701d216043e280b9037a1d4a05cc7bf02d60a741d686e7060e1ebc1ac88588143012c05c85c301aa10940bd8003009e03a41f982510402075413d823700be23bc0c3886d113618e4228834706ae02843b880dd0f61061e001804f030e005c40b850c81ab1dd43a880dd0f81)) (q (ReplayFast.packedGroup 6 0x51205fc055034a1b6c095842d0ed21fb4331866d113616cc446813d011a01d411983ff017d04d63a281350e05053e04e814f00aa01c43a2857b02be1ac41198084829f0154080c7810e4e069436d409d80e21e2c02ac09d029e000c38c805500060bec37780e7800603ca02ac003013a1c640dd80ef029e0a3c001872d0d2a1a6439081b301ce19bc37785f900aa225438d409d829e03bc0cd81ba810b0a7404e817d02ea0214080419b82be06c404180030e62057c396830b069a000c39684d9085a066c0d941b1810e05f20a7c14f036201c42bd81bb00061b4c3908719044e04bc14587e312ca02341a08730837701c4092414f80e215ec0d88125026a000c22086d30e421bbc11381710be60a2407a85bf082a1cac4648383002e1ccc1f3862d0e3606ec39880b906e207ec43f82e50ada15a40a782f283770d6c14e823110a106c60778071036106d600186d30e42023c38c41b38e5a1fb439041b1824a06b600181ad0e4205c600181710da506b600187210be207e400187ed0e59067e38b87ed0e29066e3368613064e01d40be40e3907a038a0ccc4d903f20b9c0c9c60f03f20b320c8c0f50b4e0b02071c4d901c5060e47f84d90be207e4071417d813a17020bdc0030e7504de053873081df000c39c40c3811a2342038c57901de1e343c7872700e204d409b40718f1a1e3c0b481670f021c0c393878f0a861e1c3b480d7073a10c40968655018616ac2d7877f067607c43c28071004d010e021876882d31c0c3c7816502cf1c9c3c68095812a1da20b2c78f087a1e342a187270f0e035c21a83890f1a10c43b484e3025a055432a40b18b5e16d40f8866f0c5e02c20aac5af0b6a07c405840ef82aa04d400187190af2000c39d800301dd055600186ef0e7215e44be873a82a310f429b88cd041904de2d48744826b05741fb860104ae23aa099c0970e4900fe01f8198824f1e2c092c0030e6d04863c480030e69047e2058320823b1034198410d842a0f443f3404982ba0122082c15f013a0a740aa40fb81f60a24148872281f71c7414b872881f31034205829d11c215c2024c0fd009103ce0c0872081df193c390408f825e023a076c2b10e6103ae39080e78fda246c1d840e3885a25ba06ec25f04ba0eea021c0030532037402140e18006037621784310f05035600187810f161dfc0fa87848193027406440b1873a009c058840681970fdc06540d18ab60fbc21982d0819703f446240c9847e021c4b540c192221e1205cc43503ca078c26040b78f0a13ac0d940b3809a1dfa057c5430a8e1dea055c353066d029600187448147000c3c440a180061c0a04fc78b09b21e0203fc1dd0ff501f6135821880f3093432b407185760b92016c8cf005a1802035c0d70185015e0ae83f700ad00ce0b5803280b3138c104808702f900ce01981b90af6103418a4057886a13c42bd817e809312b40bf403382b60122013c42b0389007e15982da80230a643254009876e09642964003800600443dd80110006002400f879f012e013c3b9812d004e1b8c0f489370e9e16ac107820d132a1ef2013c0270012000c008809707ee013c35d86bd12ae1ef4106867b039e21b44cc874e804f00440018009003e1e7c04b8449097e05840f486e2803f025c1fb804f0892060c27887bb068612fa00dc29d0135006614e84f30932038c22e40118036002400c8057003e1e943bc842f00f6004449182270b56072c10785f1018a178c3e480f300e1007e02b8019001210cc1f78033004e03f40ae817f1186007c2bd838f01a1009e013803380ae006400d800900b21fc4219817f0af2057407e88c3075a03bc01986b480b3002400d8057003210cc14e8059078615e4279800b08ba028c052806b0d4e1a3414480a080d71ff424c4059886201ac049805880d71c1c3d181210edd015e00c801b001210cc1f7800300ae040c07e87f102ba05fc07384f10af603bc35386c700f21b0a02bc057004e01c43bc85250f91009e00480270e2607fc37d4027804e25f4050877a80af006c00483ef0306015c38887790f8a03d41448227082a005c3cc405780ae016638787770b2e028202bc01b0006089c02b80790df5015e00d800904ee03d415685f10be6241c2df82c10aaa1db2015c53112bd006600c801b001200ac43681e90b721e94483876e80570064015801b001210cc3aa874b0e8201ec45c85068033015c015800907de00640c1805900d601fc3e4406b90da16e400485a9120e1dea00cc0090ea61f143bb801910d9016600484330eaa1d5c45c822a80af006c113802b0206000c431875500f21d02015c01b001202a40b1801f00ae01ac09f802b0af20162035c22700d6218c21880930e95015e004838900b2089c00480a902c6232418b800300ae218c34d869f0de609dc05b402785120a443bd401b8036002401387f100fa1ba4341815d086603f446180ef0db21bac04ac0c5041e20da03ec009086605fc4d2816b0af5009e00d80270dd21b4436c81cd0141009e004843307de269404f815f001604fc2bd829d046602740ba80268037006c004807d012a02ac36a86e90b521baa055c161133d025603e801b00120fbc0c1833d02721b8436f86d50dd21b64185842f0efa20da03ec01b001222b42bc802b801201ac01586f312fa1d5a00dc0ab00fa025400481610036) (ReplayFast.packedGroup 6 0x22a402c40238a8602441034021825603c401d401d800200740118021000221e40128163027e04cc381872701ae1b6c3bf878505921d12012c0210e06000400e80210e4e002c43c878d0d5a1b6c3b4877f009a03d40e2801b005604ca011c4ff021900860108003000221e439581270da61bbc11382770321008600e80011252077c4a48162803b10d4000801d002a1e3c0108015000221e43c685dd0f161c0c3bf80ab0f09008600a8168803b0dcc3f3846307a20be40b14015800603bc39d8543001f000c0104001801e03bc0078003008215e407d8001008a1a4c34b873b0e4202bc105867503f2008c00e815f0106269406487310e6624b4396896712de14ac26a8033002a1bba00ec00f008215e4001873b041619f42fc8675111e1b4c448871b003a00863e986ee803b01042bc800f0006000400e80570e661cb413d80208047000c3278718802b0a3413b853701ea083433b85c904de091c12285bf0cea150c1ce83e70b960544085813105ba0b7c06c8652801f1e34393800f00460054012870300821e3c02987810052059c04b4029800201143b480d7073a150c218812d00a2071432a8675079a16ac339833b050e00a43c24053801e008c02080250e06059404a878e804b003c0118015003a00943c787870f021da449f8051825a150c21e8431039607e410b890a8083003c093402580ae0056393800f002a008e2bc8126802b1d142d4878e801f003c001841d002a008c38c815f0d2a1ce40008721051200940d9866f0bf2225438d805b0ab1009614e82d2802b003c00186d3044e005437787390002011439081ad004a0a2441d83e7007b1cac00b8732804b05c413b80f510ed003e3c68727001e014401180150862000402287450ed2057c09680f5038a025c1f7843312e2258442e80250efd003e0288023002a00040228441083a1ab43a286b10ed21b6c080812d086a03d401d8097073e0fbc31a805302ee00ac03388d308b600f402083df0ad6159c2b4853d0a76003c0ac81190626076c08e4051802a1c0a011c023000603cc028401180060504038812f056a0042028c02300060054377403b87ce228406b8106804b033c1f6846a80471c9c0008015008a1e34381876901e2071404b8909106d005600a80ef002a1e3200ec0fd02ba10cc00440158002011400a805f00c20bec00e88cf02c20bec011800303661ccc38d872b0e5a19b415e83e506be12bc15140238a06130c3c0875b0efe1e1c25782f6803b058417d80610866045402a4015802a10cc1db80e904b2032c0434015810e140c000857b002a000c36987210e66089c144801d0e5a06cc336866f0c2a17e444a82a50e3609cc010c06501960d94395401d844e000c0ae83f70206011421a88c912c6117c3958731068e0f9400e829d00a10076001827304f60a9405a871a802b140c2bd808700021c9c3c386db086200540498780802b1b6c0ae88c90efe0f9414e83f702ba258c3c288c90efe10d435686b101fa01140ab801d02a6008c07f803b002a105c13d8021004a1d6c1998225095e134428740878a0606d439387450202069400fc5030e4e1dfc36d801f0e8901c616a82a91002067a02ac3f7086603a428580d0806b10b43f981af03e2100433485568003015439380550f1a01c402a80b1026a000422d8455006a02c4000815f026a01c4043403582be1e343a28035010b04ac21f804f0212151c3b44001816204d40598103013a0004041800b04f2154411e8084800302c409a805500e21e340008087824e01543a280bf0f0100061c580871192031c05c8001024d04d6058809d04e6015409a815f03821c0a09ac0b100aa01c438182fb0f1a049c0a28744816302c40be4109873a10ac06b8155027607ac2d585af0c1607c4184832d004d02c60588108816701c42bd40b180aa1b6c0388055013a052c2bd80b308aa116422d878b0862024c0a08441026a1da43c080f504f21d6c058804f002e07bc3bf40b18a8e1ab435881c50162013421d877f0f0a21fc0a681bc81671e2c0a080b3009e014e1f7843101261ab40298780816710c404981350ed21e0407a88c9016607120a5c05502961c9a0e2c3e701ae041c32a414b8212015436d843100aa01c409387450126052c3c041c187ee23aa028c6950d32008c37740018efe1e141a98237000201443ad41bd85860c441d1894e83770a5c37c419b8336123a0d8c6ff002e1bf2029c0530ab1066e0e381c105ea129444c414f81fe17b204ec09d021301543c6409d829e0154038817d013a0bec381838b086a042402789710e8a00d617d870307161da40438837113622340468034813b01c40be809d029e015436d819b026a052e0d2877f003f1da41b680f7025610fc3558431086a0c5c2a388e7052a06a42dc85bb1136072c2f381f9111620dc09d813d0502155c02783a9075601d403b824709a2135c269839d098218243c2801f05d6052a0d2c4350706005c027839d0ed204ac21f84310a8e239c2dc81cb03f2182409e84870aad066e02a86db02fa01c40a78055034a1dfc07a82c10b4a072c0fc876903361954323882d009d069621a8383002e013c084c7690a8e02c41e38108833703d4084c0d7128a0422058c12d0862035c058865482fb0154393415582aa200a0a7c14f013a015439381458f0204ac3b487ed052a))) (q (q (ReplayFast.packedGroup 6 0x1ac435683a1097622c43bf851100321332016c769025a1e342a3842300160954016874511ce0a542dc85db0392072c09e807503f208d431781ec805b093412c802504f6095c12a87690016195c07e875b0f1a000411a83ad02d61e1436d802d000e0a7407e84450ff6104420c8153022e0684088402d8db61e14096878d0056001e29983d306b204b42a384230d5e1aac21c883508a21e0431c863b0c7a14340e581f90f0e04ec09e80db0c8e0e741f180d300ee14a4295800680570a7435886ad00020cd43fd85110a2a106441a88f30f02022408f4027849e20a2005c00100161e2200fc3e30b99002e00580250f1a1e2c3a28769025e0a5439381a311ce094c0d480cf0b721e1c29381f907e614343f68780803b009c14e87e90cae144c131818b1106007200cc5470c76072c31c85e5025a04f432a8075019e069a005c02500021e243c6878b0b021c9c0058768802300043c484230d621ab41f980e9003e1b6c04983c10f0218ec332850c8017151c096842308721ac435786ad0d560a7400c809b02d61e14238847309061b6c04983c10f0218e431d863d0c7e002c08c85e5039607e43c389270caa036c2ab825b073a0f8c008807500da033c06984d30a4e14a40d380070eb60f341e48539096a194c034818f008e00e2013c17902e6098a012c02500021e22012c7270f1a1da4096842500021c0c04c82410c761d140e581f9053a2284323802b0a4e01fc000808080470e340124021874a095c045401f82b603f41f980e90a5a01e401840078bca182c18680070ba205bc142828304da01cc1e7401d82ea06340ec807c802b000439a8869130600f2008c39d08521822005c0e9086e25b2000c00b002a004400e80010042007c0b08315040a00b442b813f08160d1c07080030f161e04014809f0f0a1dfc027830b05b20af41f28587035e07cc27380cf095e15bc066875a8043007c01a8021002a002c001801d00021e2c381804f01e2186409f843301ba012c1a3839106fe02f405d877f0f0a008c1f6875b04f20fea010c015006a007c00e8011000204ac00187810e06252c01d802111420a1c3bf80450b5e0fd4192839103e2102c013857105760f6a01ac01f002a000c0088001020a1d1200fc01500061b6c00f80350052007400a80e10125007e005812680330a7427f80a7099d002e00e801500060384008833d00021e0401487850ed210ec185800b0082010c1ca81390c321c0c024809680170054001801d0f02004419e8785061610ec3b486ad005203840058001003e1c0c0248019005501262a3812d073a101c2da88a08087000c06086da8083029400a4035802a000c00e8780802b0144000804d008624ec09f801500821ce439981270e4e1cac26c835f057a00d40c980cf009217c43ff871b051e2252028c001009a010c008839504d1010e393804300a20052029c2750e350136026805302c2005439c80410e4e049c07586ee80a7013400a872700a305040da8126809b010c0b08049802a1c8439381810ddd010e39c872700220cf400a80410e421b4c0a18730802b005438c800100220a7407c83d508c1007e0088001115d005600f87270e721c640208011003a00040ae86d30dde06b4093861701ea09dc34a8699067a1984398872b009a005415e80190e65010600e872c807704ac03540338a8e04b4305402d8722215a00ac3ed06ce1fda008c01100061e3c00e8781002a1b6c000878d005a1e1c30c8391072a0dfc019402d8022000c00080150db600743c0878f0f1a00ec01687028077000c0b0806f040a24ec019c1270f0a0adc3bf402d8022000c3c7801d002a1b6c00080d700861d14041833f08ca0352011c86f0335007e0af87188023005400e80010e4e1b4c39d872d003e1c64014842d0e420044377806f040a03b40934011825e0a4c008887305aa188c09384e7043e198c1ca85bd12dd007e00e872d0e760054369872700020cfc0af80830e561cc41a4873901c60d440934015803a000400a801f0e4e1e04054878d0046186409f815d0e8a24443c2837d0059008e3c787270f021e1c011882f0e8900b6080812680471e34393842f0236012404680230126049a011c38f06fa1dfc3c282bd015a17ec0a3401f8002005400e80030e5a1cec014801f0c3204fc1a3815d0e320a4c0118127044e06642134023871e0df4395873105b224140a4861b079a19e4339401f80520074001872d003e1c6414980230306049a011c00300021ccc00e872d046a008c398837d09ea2454403818906c21caa00fc00100520074001872d0092007c09382b1026d007e000815d02361ccc00e872d071e1cac0168820802b00543c787690a9a1c0c00e878100021c9c09689370b5616bc2d885b503e2166c00f877f08a604cc0b3878e803f1c9c217843d0e06007c0998619068e0e3c1bc80b7024d007e03d842f073a009c203833b05760c643c282710c620b9200ec03b006610d4000801d02fe0c5443c80290006007a019c7270002007421a83150da600cc000801d07ee1f9c0ef80410e3e023c3974041806600ec25987208077000400e83f703be049a019c001003a10d40bf8718803b007405086ee803b000400e893902be0e2c30c843510f200a40128033000602143a240338e4e039c38c402b812e1cca014c73900061e32012c23f1352) (ReplayFast.packedGroup 5 0x8400480010afa000c2a38023037204a420b83810e66000c1ce83e30e5a00bc398400f8e4e05b43a2812d000e140c007801304ce16841f486db0efe20d400b8780802704b42a3842308720e741f18869130a18e431d86af0d561b6c294852b041e00cc0e581f9065e04f44b784c709b6175403b864d0a6a0c0c187400f801603f40ad8021001e002645a8008801f007c2d0400b80160014007800307f21bc2007c00b000a1e3a005c547001e004c2a384230dda04b40dd8561002a084446e813d12de0f8c1f4831f0015005633183bf0cd9004e1f585a0800f00040038120802300040514007800e00a2005c1b10e01001e003800b030e0492005c0070006001439d4007800a001c14d878f11da19ec0e7872710ce1d12003c769024e001c2a3800508461e3c14b8537018a06dc33d848d0022002c38180210efd004622687870e4e0044381400b86de1b6a003c00507d6001c108878e800f0a5c3c74005800e001400180010e69001e00280030e42002c369800d0c72226c00384a70e31003600a89910e59001e00380050006002c36987210052108c14e83ad0e620f2c1ac86390c7619142f2810f03f217e412d8527001a08d407e854700061a6434a82891122178c38d8273030a004c07280df029e231c08984b8802703f413184b104861cac14081290806030c0ac400d800a000c00586d30e4200a421181ab0e6d002e00280030e4200a4003816b0e32108c2b282730516151c00180530026239c02f873311360fcc0748639092e23bc4ae812700c60fa43954007800a000c377802907f21c82002c0010f121e343b48727000a1d14211812d11ce16e40e5813d113618e40fc829501ee00dc0678547131206a422888690aae0f842938787063e14343c04005804a03f401687690f1a002c2228235075a05ac3c286db06b200643ad801d000e149c12f800d033a001400d83d307ae00fc091401b853a00043fd840f07c22612006c0250f1a1da40b586db075a1e141ac801d000e097c005802d00321d6c11a80fd0d621ab4249800d0036128c28a8893037e20a200ec0cf01d219543c381cb0e8d001e012816b0db60eb43c2802d0ed21e340038025075a1e140b586db06b2002c11a829d0ed204b43c6854708461ac400087fb081620d422883b70f0218e43c384e30bca16b403a801c801b0094005878d0ed200b400c875b075a1e140b586db06b208d407e812d066a00ac28a800d0cae137c013401981fa00642938261096213bc3bf4019830a05ac36d8235053a03f421186b10d5a00c40e181c7032e065402e8065029e231c3bf81130cae092c26684e1003100c60b586db0846)) (q (ReplayFast.packedGroup 1 0xc0028720800f1da4002c009000a001c0bd4009800a1e3c003c423001e000c3288719000e003c00186d3116e0032003c00b01fa003c003800502b6) (ReplayFast.packedGroup 0 0x14800100061cd40088003800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16759 : (runProg 6 (evenMask 217) (s16759,get4 s16759 0) p16759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6319 := (m.poolC false [17, 30] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h78 h86 h87 h90 h91 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u94 (R u90 (R u86 Z1550 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1556 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1563 86) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16759 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6871,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u87 Z1186 87),(R u45 Z2309 45),Z3654⟩,⟨(R u86 Z276 86),(R Z1489 u30 30),(R u113 Z2521 113),(R (R Z4037 u60 60) u124 124)⟩,⟨(R u107 Z556 107),Z1886,Z2834,(R Z5015 u96 96)⟩,⟨(R Z907 u26 26),Z2085,(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z5765 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7382 u16 16) u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1218,(R u45 Z2331 45),Z3710⟩,⟨(R u87 Z336 87),Z1630,(R u49 Z2591 49),(R (R Z4244 u60 60) u124 124)⟩,⟨Z614,Z1962,(R u49 Z2902 49),(R (R (R (R Z5145 u60 60) u78 78) u93 93) u124 124)⟩,⟨Z992,(R u109 (R u107 Z2139 107) 109),Z3420,(R (R Z5829 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7525,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1246,(R u109 (R u107 Z2409 107) 109),Z3762⟩,⟨Z402,Z1768,(R Z2678 u124 124),(R (R Z4700 u60 60) u124 124)⟩,⟨Z724,Z2046,Z3105,(R (R (R Z5265 u60 60) u93 93) u124 124)⟩,⟨Z1036,(R u43 Z2214 43),Z3467,(R (R (R Z5866 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨Z185,(R Z7826 u64 64),Z185,Z185⟩,(R u94 (R u90 Z1352 90) 94),Z2484,Z3868⟩,⟨Z489,(R u43 Z1804 43),(R u86 Z2773 86),(R (R Z4886 u60 60) u124 124)⟩,⟨Z821,Z2062,(R Z3234 u64 64),(R (R Z5409 u60 60) u124 124)⟩,⟨(R u94 (R u86 Z1132 86) 94),Z2242,Z3572,Z6779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7015 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u87 Z1190 87),(R u109 Z2315 109),Z3665⟩,⟨(R u86 Z292 86),(R u27 Z1573 27),(R u49 Z2529 49),(R Z4078 u93 93)⟩,⟨(R Z588 u16 16),Z1890,Z2847,(R (R Z5039 u60 60) u124 124)⟩,⟨(R u90 Z924 90),Z2089,Z3322,(R (R (R Z5780 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7405,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1222 u22 22) u23 23),(R u45 Z2335 45),Z3719⟩,⟨Z353,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2617 113),(R (R (R Z4544 u60 60) u93 93) u124 124)⟩,⟨Z618,Z1988,Z2952,(R (R Z5156 u78 78) u96 96)⟩,⟨Z996,Z2171,Z3439,Z5839⟩⟩,⟨⟨⟨Z148,Z7644,Z148,Z148⟩,(R Z1279 u26 26),Z2435,Z3769⟩,⟨(R u1 Z414 1),Z1775,(R u49 Z2688 49),(R (R (R Z4724 u60 60) u124 124) u126 126)⟩,⟨(R Z749 u16 16),Z2050,(R u45 Z3117 45),(R (R Z5282 u60 60) u124 124)⟩,⟨Z1042,(R u43 Z2222 43),Z3498,(R (R (R Z5872 u60 60) u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R u27 Z1365 27),(R u49 Z2491 49),Z3876⟩,⟨(R u90 Z501 90),Z1837,Z2793,(R (R (R Z4901 u60 60) u124 124) u126 126)⟩,⟨(R (R Z829 u78 78) u96 96),Z2066,Z3242,(R (R (R (R Z5714 u60 60) u93 93) u96 96) u124 124)⟩,⟨(R u94 (R u86 Z1139 86) 94),(R u43 Z2247 43),Z3595,Z6794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7354 u16 16),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u87 Z1194 87),(R u109 Z2323 109),Z3675⟩,⟨Z309,(R u27 Z1579 27),(R u113 Z2549 113),(R (R Z4112 u60 60) u124 124)⟩,⟨Z597,(R u109 Z1918 109),Z2877,(R (R (R Z5054 u60 60) u124 124) u126 126)⟩,⟨(R u27 Z956 27),Z2093,Z3345,(R (R Z5793 u60 60) u124 124)⟩⟩,⟨⟨⟨Z87,Z7429,Z87,Z87⟩,(R u87 (R u86 Z1228 86) 87),(R u45 Z2339 45),Z3738⟩,⟨Z369,(R u49 (R u1 Z1688 1) 49),Z2660,(R (R (R Z4580 u60 60) u96 96) u124 124)⟩,⟨(R u45 Z638 45),Z1993,(R u90 Z2992 90),(R (R (R Z5175 u60 60) u78 78) u124 124)⟩,⟨Z1001,Z2201,Z3455,(R (R (R Z5850 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨Z161,Z7661,Z161,Z161⟩,(R u94 (R u90 Z1339 90) 94),(R (R Z2459 u16 16) u64 64),Z3817⟩,⟨Z460,Z1780,Z2734,(R (R Z4748 u60 60) u124 124)⟩,⟨Z772,Z2054,(R u109 Z3145 109),(R (R Z5304 u60 60) u124 124)⟩,⟨(R u87 (R u86 Z1071 86) 87),(R u107 Z2228 107),Z3521,Z6319⟩⟩,⟨⟨(R u1 Z213 1),(R u27 Z1385 27),(R u113 Z2506 113),Z3880⟩,⟨(R u43 Z519 43),Z1863,Z2821,(R Z4920 u78 78)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2076,Z3260,(R (R (R Z5735 u60 60) u93 93) u124 124)⟩,⟨(R u87 Z1176 87),(R u107 Z2270 107),Z3615,Z6823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7374 u16 16),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u87 Z1198 87),(R u109 Z2327 109),Z3683⟩,⟨Z331,Z1588,(R u113 Z2556 113),(R (R (R Z4180 u60 60) u78 78) u124 124)⟩,⟨Z609,Z1944,Z2889,(R (R (R Z5070 u60 60) u78 78) u124 124)⟩,⟨(R Z986 u91 91),Z2099,Z3393,(R (R (R Z5814 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨Z113,(R Z7467 u64 64),Z113,Z113⟩,(R u87 Z1234 87),(R u45 (R u43 Z2383 43) 45),Z3758⟩,⟨Z394,(R u113 (R u65 Z1723 65) 113),Z2670,(R (R Z4664 u60 60) u124 124)⟩,⟨(R Z693 u16 16),Z2018,(R u43 (R u27 Z3019 27) 43),(R (R (R (R Z5190 u60 60) u78 78) u124 124) u126 126)⟩,⟨Z1007,Z2205,Z3462,Z5859⟩⟩,⟨⟨⟨Z178,(R Z7807 u64 64),Z178,Z178⟩,(R u94 (R u90 Z1346 90) 94),Z2480,Z3842⟩,⟨Z474,(R u43 Z1789 43),Z2748,(R (R (R Z4856 u60 60) u93 93) u124 124)⟩,⟨Z776,Z2058,(R Z3183 u30 30),(R (R (R Z5370 u60 60) u93 93) u124 124)⟩,⟨(R u94 (R u86 Z1126 86) 94),(R u107 Z2238 107),Z3547,(R Z6625 u64 64)⟩⟩,⟨⟨Z258,(R u27 Z1421 27),(R u113 Z2513 113),Z3884⟩,⟨(R u43 (R u27 Z532 27) 43),Z1877,(R u87 Z2828 87),(R (R Z5002 u93 93) u96 96)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2080,Z3298,(R (R (R (R Z5750 u60 60) u93 93) u124 124) u126 126)⟩,⟨(R u87 Z1182 87),(R u107 Z2277 107),Z3619,Z6857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6872,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u87 Z1187 87),(R u45 Z2310 45),Z3658⟩,⟨Z277,(R Z1490 u30 30),Z2522,(R (R Z4038 u60 60) u124 124)⟩,⟨Z565,Z1887,Z2840,(R (R (R Z5018 u60 60) u96 96) u124 124)⟩,⟨(R (R Z908 u22 22) u26 26),Z2086,Z3317,(R (R Z5766 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7387 u16 16) u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1219,(R u45 Z2332 45),Z3712⟩,⟨(R u87 Z340 87),(R (R Z1646 u16 16) u30 30),(R u113 Z2603 113),(R (R Z4302 u60 60) u124 124)⟩,⟨Z615,Z1964,(R u113 Z2928 113),(R (R Z5147 u78 78) u93 93)⟩,⟨Z993,(R u109 (R u107 Z2140 107) 109),Z3432,(R (R Z5832 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7526,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1254,(R u109 (R u107 Z2419 107) 109),Z3763⟩,⟨Z403,Z1769,(R Z2679 u124 124),(R (R Z4710 u60 60) u124 124)⟩,⟨(R Z746 u16 16),Z2047,(R u45 Z3108 45),(R Z5267 u93 93)⟩,⟨Z1037,(R u43 Z2216 43),Z3488,(R (R Z5867 u60 60) u124 124)⟩⟩,⟨⟨Z186,(R u90 Z1357 90),Z2485,Z3873⟩,⟨(R u90 Z495 90),(R u107 Z1815 107),(R u86 Z2776 86),(R (R Z4891 u60 60) u124 124)⟩,⟨(R (R Z824 u78 78) u96 96),Z2063,(R Z3235 u64 64),(R (R Z5412 u60 60) u124 124)⟩,⟨(R u94 (R u86 Z1135 86) 94),(R u43 Z2243 43),Z3575,Z6781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7149,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u87 Z1191 87),(R u109 Z2316 109),Z3668⟩,⟨(R Z295 u78 78),Z1575,(R u49 Z2530 49),(R (R Z4109 u60 60) u124 124)⟩,⟨Z589,(R u45 Z1892 45),Z2853,(R (R Z5044 u60 60) u124 124)⟩,⟨(R u90 (R u86 Z926 86) 90),Z2090,Z3325,(R (R (R Z5783 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7406,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1223 u22 22) u23 23),(R u45 Z2336 45),Z3722⟩,⟨Z356,(R (R Z1650 u16 16) u64 64),Z2634,(R (R (R Z4577 u60 60) u96 96) u124 124)⟩,⟨(R u45 Z622 45),Z1990,Z2963,(R (R (R Z5162 u60 60) u78 78) u124 124)⟩,⟨Z998,Z2175,Z3451,(R (R Z5840 u60 60) u124 124)⟩⟩,⟨⟨⟨Z158,Z7646,Z158,Z158⟩,(R u90 Z1290 90),(R Z2456 u64 64),Z3773⟩,⟨(R u65 Z437 65),Z1777,(R u49 Z2693 49),(R (R Z4726 u60 60) u124 124)⟩,⟨Z750,Z2051,(R u45 Z3119 45),(R (R Z5289 u60 60) u124 124)⟩,⟨(R (R Z1064 u22 22) u23 23),(R u43 Z2223 43),Z3500,Z5953⟩⟩,⟨⟨(R u1 Z200 1),(R u27 Z1371 27),(R u49 Z2492 49),Z3877⟩,⟨(R u90 Z505 90),Z1858,Z2795,(R (R Z4902 u60 60) u124 124)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2067,Z3244,(R (R Z5716 u93 93) u96 96)⟩,⟨(R u94 (R u86 Z1141 86) 94),(R u43 Z2249 43),Z3596,Z6800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7371 u16 16),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u87 Z1195 87),(R u109 Z2324 109),Z3677⟩,⟨(R Z321 u23 23),Z1582,(R u113 Z2550 113),(R (R (R Z4177 u60 60) u78 78) u124 124)⟩,⟨Z602,(R u109 Z1924 109),Z2879,(R (R Z5055 u60 60) u124 124)⟩,⟨(R Z959 u23 23),Z2094,Z3372,(R (R Z5799 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z7433 u64 64),Z88,Z88⟩,(R u87 (R u86 Z1230 86) 87),(R u109 Z2356 109),Z3739⟩,⟨(R Z375 u16 16),(R u49 (R u1 Z1697 1) 49),Z2661,(R (R Z4612 u60 60) u124 124)⟩,⟨(R u109 Z657 109),Z1994,Z2999,(R (R (R Z5180 u60 60) u78 78) u124 124)⟩,⟨Z1002,Z2202,Z3456,(R (R Z5851 u60 60) u124 124)⟩⟩,⟨⟨⟨Z172,(R Z7666 u64 64),Z172,Z172⟩,(R u94 (R u90 Z1340 90) 94),(R (R Z2460 u16 16) u64 64),Z3825⟩,⟨Z466,Z1781,Z2736,(R (R (R Z4765 u60 60) u78 78) u124 124)⟩,⟨Z773,Z2055,(R (R Z3180 u30 30) u64 64),(R (R Z5307 u60 60) u124 124)⟩,⟨(R u87 (R u86 Z1072 86) 87),(R u107 Z2229 107),Z3524,Z6462⟩⟩,⟨⟨(R u65 Z231 65),Z1413,(R u113 Z2508 113),Z3881⟩,⟨(R u43 Z521 43),Z1866,(R u87 Z2822 87),(R (R Z4934 u60 60) u124 124)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2077,Z3261,(R (R (R Z5740 u60 60) u93 93) u124 124)⟩,⟨(R u87 Z1179 87),(R u107 Z2272 107),Z3616,Z6824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7376 u16 16) u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u87 Z1199 87),(R u109 Z2328 109),Z3684⟩,⟨(R u87 Z332 87),(R u27 Z1591 27),(R u113 Z2558 113),(R (R Z4241 u60 60) u124 124)⟩,⟨Z610,Z1947,Z2890,(R (R (R Z5085 u60 60) u78 78) u124 124)⟩,⟨Z989,Z2100,Z3395,(R (R Z5815 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7502,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u87 Z1237 87),(R u45 (R u43 Z2393 43) 45),Z3759⟩,⟨Z397,Z1731,Z2673,(R (R Z4682 u60 60) u124 124)⟩,⟨(R (R Z694 u16 16) u30 30),Z2021,(R u107 Z3037 107),(R (R (R Z5191 u60 60) u78 78) u124 124)⟩,⟨Z1008,Z2206,Z3463,(R (R (R Z5860 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨Z179,(R Z7814 u64 64),Z179,Z179⟩,(R u90 Z1349 90),Z2481,Z3854⟩,⟨Z477,(R u43 Z1792 43),(R Z2757 u22 22),(R (R (R Z4865 u60 60) u96 96) u124 124)⟩,⟨Z808,Z2059,(R (R Z3184 u30 30) u64 64),(R (R (R Z5379 u60 60) u96 96) u124 124)⟩,⟨(R u94 (R u86 Z1129 86) 94),(R u107 Z2239 107),Z3553,Z6725⟩⟩,⟨⟨Z262,(R u90 Z1453 90),(R u113 Z2514 113),Z3885⟩,⟨(R u107 Z542 107),Z1879,Z2830,(R (R (R Z5009 u60 60) u93 93) u124 124)⟩,⟨(R (R Z904 u22 22) u26 26),Z2081,(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z5751 u60 60) u93 93) u124 124)⟩,⟨(R u87 Z1183 87),(R u45 Z2300 45),Z3620,Z6863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6873 u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u87 Z1188 87),(R u45 Z2311 45),Z3660⟩,⟨(R u86 Z285 86),(R Z1491 u30 30),(R u49 Z2526 49),(R (R Z4039 u60 60) u124 124)⟩,⟨(R Z586 u16 16),Z1888,Z2841,(R (R Z5026 u60 60) u124 124)⟩,⟨(R u90 (R u86 Z920 86) 90),Z2087,Z3318,(R (R (R Z5771 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7399,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1220,(R u45 Z2333 45),Z3713⟩,⟨(R u87 Z343 87),(R (R Z1647 u30 30) u64 64),(R u113 Z2605 113),(R (R Z4304 u60 60) u124 124)⟩,⟨Z616,Z1965,Z2942,(R (R Z5151 u78 78) u96 96)⟩,⟨Z994,(R u109 (R u107 Z2141 107) 109),Z3433,(R (R (R Z5835 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨Z141,(R Z7611 u64 64),Z141,Z141⟩,(R u27 Z1266 27),(R u109 (R u107 Z2420 107) 109),Z3764⟩,⟨Z404,Z1772,(R Z2680 u124 124),(R (R Z4712 u60 60) u124 124)⟩,⟨(R Z747 u16 16),Z2048,(R u45 Z3113 45),(R (R (R Z5274 u60 60) u96 96) u124 124)⟩,⟨Z1038,(R u43 Z2218 43),Z3489,(R (R (R Z5869 u60 60) u124 124) u126 126)⟩⟩,⟨⟨Z187,(R u27 Z1361 27),Z2486,Z3874⟩,⟨(R u90 Z499 90),(R u107 Z1819 107),(R u86 Z2779 86),(R (R Z4895 u60 60) u124 124)⟩,⟨(R (R Z826 u78 78) u96 96),Z2064,(R Z3236 u64 64),(R (R (R Z5415 u60 60) u124 124) u126 126)⟩,⟨(R u94 (R u86 Z1136 86) 94),(R u43 Z2244 43),Z3589,Z6787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7335 u16 16),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z1192 87),(R u109 Z2317 109),Z3671⟩,⟨Z300,Z1576,(R u49 Z2531 49),(R (R Z4110 u60 60) u124 124)⟩,⟨(R Z590 u16 16),(R u45 Z1904 45),Z2856,(R (R Z5048 u60 60) u124 124)⟩,⟨(R u90 (R u86 Z927 86) 90),Z2091,Z3328,(R (R (R (R Z5786 u60 60) u96 96) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7424,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1224 u22 22) u23 23),(R u45 Z2337 45),Z3733⟩,⟨Z359,(R (R (R Z1651 u16 16) u30 30) u64 64),Z2640,(R (R (R Z4578 u60 60) u96 96) u124 124)⟩,⟨(R u45 Z628 45),Z1991,(R (R Z2968 u26 26) u60 60),(R (R (R Z5169 u60 60) u78 78) u124 124)⟩,⟨Z999,Z2177,Z3452,(R (R Z5844 u60 60) u124 124)⟩⟩,⟨⟨⟨Z159,Z7647,Z159,Z159⟩,(R u94 (R u90 Z1334 90) 94),(R Z2457 u16 16),Z3810⟩,⟨Z455,Z1778,(R u49 Z2694 49),(R (R Z4728 u60 60) u124 124)⟩,⟨Z752,Z2052,(R u45 Z3121 45),(R (R Z5295 u60 60) u124 124)⟩,⟨(R (R Z1065 u22 22) u23 23),(R u43 Z2224 43),Z3517,(R Z6037 u16 16)⟩⟩,⟨⟨(R u1 Z201 1),(R u27 Z1372 27),(R u49 Z2495 49),Z3878⟩,⟨Z512,Z1859,Z2804,(R (R Z4911 u78 78) u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2068,Z3246,(R (R (R Z5722 u60 60) u93 93) u124 124)⟩,⟨(R u86 Z1144 86),(R u43 Z2251 43),Z3613,Z6801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7372 u16 16),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u87 Z1196 87),(R u109 Z2325 109),Z3680⟩,⟨Z328,(R u27 Z1584 27),(R u113 Z2551 113),(R (R (R Z4178 u60 60) u78 78) u124 124)⟩,⟨Z605,(R u109 Z1925 109),Z2883,(R (R Z5062 u78 78) u93 93)⟩,⟨(R u87 Z968 87),Z2095,Z3378,(R (R Z5804 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7447,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u87 (R u86 Z1231 86) 87),(R u109 Z2357 109),Z3741⟩,⟨(R Z378 u16 16),(R u113 (R u65 Z1714 65) 113),Z2666,(R (R Z4638 u60 60) u124 124)⟩,⟨(R u109 Z659 109),Z1995,(R u43 Z3016 43),(R (R (R Z5184 u60 60) u78 78) u124 124)⟩,⟨Z1004,Z2203,Z3458,(R (R Z5854 u60 60) u124 124)⟩⟩,⟨⟨⟨Z173,(R Z7677 u64 64),Z173,Z173⟩,(R u94 (R u90 Z1344 90) 94),Z2477,Z3828⟩,⟨Z470,Z1782,Z2742,(R (R Z4781 u60 60) u124 124)⟩,⟨Z774,Z2056,(R (R Z3181 u30 30) u64 64),(R (R (R Z5310 u60 60) u124 124) u126 126)⟩,⟨(R u94 (R u86 Z1123 86) 94),(R u107 Z2230 107),Z3525,(R Z6490 u64 64)⟩⟩,⟨⟨Z247,(R u27 Z1418 27),(R u113 Z2509 113),Z3882⟩,⟨(R u43 (R u27 Z522 27) 43),Z1875,(R u87 Z2823 87),(R Z4941 u93 93)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2078,Z3262,(R (R (R Z5744 u60 60) u93 93) u124 124)⟩,⟨(R u87 Z1180 87),(R u107 Z2273 107),Z3617,Z6833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7377 u16 16),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u87 Z1200 87),Z2329,Z3707⟩,⟨(R u87 Z334 87),(R u87 Z1618 87),(R u49 Z2576 49),(R (R Z4242 u60 60) u124 124)⟩,⟨Z612,Z1953,Z2891,(R (R (R Z5138 u78 78) u93 93) u96 96)⟩,⟨Z990,(R u45 (R u43 Z2103 43) 45),Z3399,(R (R Z5820 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7506,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u86 Z1239 86),(R u45 (R u43 Z2394 43) 45),Z3760⟩,⟨Z399,Z1742,(R Z2675 u124 124),(R (R Z4684 u60 60) u124 124)⟩,⟨(R (R Z695 u16 16) u30 30),Z2043,(R u107 Z3042 107),(R (R Z5205 u60 60) u124 124)⟩,⟨Z1022,(R u43 Z2210 43),Z3464,(R (R Z5861 u60 60) u124 124)⟩⟩,⟨⟨⟨Z181,(R Z7816 u64 64),Z181,Z181⟩,(R u94 (R u90 Z1350 90) 94),Z2482,Z3861⟩,⟨(R Z483 u26 26),(R u43 Z1801 43),(R u86 Z2764 86),(R (R Z4873 u60 60) u124 124)⟩,⟨Z810,Z2060,Z3211,(R (R Z5394 u60 60) u124 124)⟩,⟨(R u94 (R u86 Z1130 86) 94),(R u107 Z2240 107),Z3555,Z6742⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z1464 u91 91) u96 96) u124 124),(R u113 Z2517 113),Z3886⟩,⟨(R u107 Z545 107),Z1884,(R u87 Z2831 87),(R Z5012 u96 96)⟩,⟨(R (R Z905 u22 22) u26 26),Z2083,(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z5755 u96 96)⟩,⟨(R u87 Z1184 87),(R u45 Z2301 45),Z3632,Z6869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6926 u16 16),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u87 Z1189 87),(R u45 Z2312 45),Z3661⟩,⟨(R u86 Z289 86),Z1572,(R u49 Z2527 49),(R (R Z4040 u60 60) u124 124)⟩,⟨(R Z587 u16 16),Z1889,Z2844,(R (R Z5033 u60 60) u124 124)⟩,⟨(R u90 Z923 90),Z2088,Z3321,(R (R (R Z5776 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7401,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1221,(R u45 Z2334 45),Z3716⟩,⟨(R u87 Z346 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2616 113),(R (R (R Z4542 u60 60) u93 93) u124 124)⟩,⟨Z617,Z1967,Z2946,(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124)⟩,⟨Z995,Z2155,Z3434,(R (R Z5836 u60 60) u124 124)⟩⟩,⟨⟨⟨Z147,(R Z7642 u64 64),Z147,Z147⟩,(R u27 Z1267 27),(R u109 (R u107 Z2421 107) 109),Z3765⟩,⟨Z405,Z1774,(R u49 Z2687 49),(R (R (R Z4722 u60 60) u124 124) u126 126)⟩,⟨(R Z748 u16 16),Z2049,(R u45 Z3115 45),(R Z5276 u96 96)⟩,⟨Z1041,(R u43 Z2221 43),Z3491,(R (R Z5870 u60 60) u124 124)⟩⟩,⟨⟨Z189,(R u27 Z1362 27),(R u49 Z2490 49),Z3875⟩,⟨Z500,Z1833,Z2787,(R (R Z4898 u60 60) u124 124)⟩,⟨(R (R Z827 u78 78) u96 96),Z2065,Z3238,(R (R Z5416 u60 60) u124 124)⟩,⟨(R u94 (R u86 Z1138 86) 94),(R u43 Z2246 43),Z3591,Z6788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7337 u16 16),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u87 Z1193 87),(R u109 Z2320 109),Z3672⟩,⟨Z307,(R u27 Z1578 27),(R u49 Z2532 49),(R (R Z4111 u60 60) u124 124)⟩,⟨(R Z591 u16 16),Z1913,(R Z2866 u64 64),(R (R Z5051 u60 60) u124 124)⟩,⟨(R u27 Z944 27),Z2092,Z3339,(R (R (R Z5787 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7428,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1225 u22 22) u23 23),(R u45 Z2338 45),Z3735⟩,⟨Z365,Z1678,Z2647,(R (R (R Z4579 u60 60) u96 96) u124 124)⟩,⟨(R u45 Z634 45),Z1992,(R (R Z2970 u26 26) u60 60),(R Z5174 u78 78)⟩,⟨Z1000,Z2178,Z3454,(R (R Z5847 u60 60) u124 124)⟩⟩,⟨⟨⟨Z160,(R Z7651 u64 64),Z160,Z160⟩,(R u94 (R u90 Z1338 90) 94),(R (R Z2458 u16 16) u64 64),Z3813⟩,⟨Z459,Z1779,Z2731,(R Z4732 u126 126)⟩,⟨Z755,Z2053,(R u109 Z3143 109),(R (R Z5300 u60 60) u124 124)⟩,⟨(R Z1068 u23 23),(R u43 Z2225 43),Z3519,(R Z6261 u16 16)⟩⟩,⟨⟨(R u1 Z206 1),(R u27 Z1383 27),(R u49 Z2505 49),Z3879⟩,⟨(R u43 Z516 43),Z1862,(R Z2809 u23 23),(R (R (R Z4918 u60 60) u78 78) u124 124)⟩,⟨(R u49 (R u1 Z849 1) 49),Z2069,Z3258,(R (R (R Z5729 u60 60) u93 93) u124 124)⟩,⟨(R u87 Z1175 87),(R u107 Z2269 107),Z3614,Z6812⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7373 u16 16),Z35,Z35⟩,(R u87 Z1197 87),(R u109 Z2326 109),Z3682⟩,⟨(R u87 Z329 87),(R u27 Z1585 27),(R u113 Z2553 113),(R (R (R Z4179 u60 60) u78 78) u124 124)⟩,⟨Z608,Z1943,Z2884,(R Z5065 u78 78)⟩,⟨(R u87 Z969 87),Z2097,Z3385,(R (R Z5808 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7448,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u87 Z1233 87),(R u109 Z2360 109),Z3756⟩,⟨(R Z379 u16 16),(R u113 (R u65 Z1720 65) 113),Z2667,(R (R Z4640 u60 60) u124 124)⟩,⟨(R (R Z692 u16 16) u30 30),Z2017,(R u43 (R u27 Z3018 27) 43),(R (R (R Z5187 u60 60) u78 78) u124 124)⟩,⟨Z1005,Z2204,Z3460,(R (R Z5857 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,Z7805,Z175,Z175⟩,(R u94 (R u90 Z1345 90) 94),Z2479,Z3830⟩,⟨Z472,Z1784,Z2745,(R (R Z4796 u60 60) u124 124)⟩,⟨Z775,Z2057,(R (R Z3182 u30 30) u64 64),(R (R Z5311 u60 60) u124 124)⟩,⟨(R u86 Z1125 86),(R u107 Z2233 107),Z3546,Z6605⟩⟩,⟨⟨Z249,(R u27 Z1419 27),(R u113 Z2510 113),Z3883⟩,⟨(R u43 (R u27 Z531 27) 43),Z1876,Z2827,(R (R Z4949 u60 60) u124 124)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2079,Z3263,(R (R (R Z5747 u60 60) u93 93) u124 124)⟩,⟨(R u87 Z1181 87),(R u107 Z2275 107),Z3618,Z6842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7378 u16 16),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1201,(R u45 Z2330 45),Z3708⟩,⟨Z335,(R (R (R Z1621 u91 91) u93 93) u96 96),(R u49 Z2588 49),(R (R Z4243 u60 60) u124 124)⟩,⟨Z613,Z1959,Z2892,(R (R Z5141 u78 78) u93 93)⟩,⟨Z991,(R u109 (R u107 Z2129 107) 109),Z3415,(R (R Z5825 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7507,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u86 Z1243 86),(R u45 (R u43 Z2395 43) 45),Z3761⟩,⟨Z400,Z1756,(R Z2676 u124 124),(R (R Z4698 u60 60) u124 124)⟩,⟨(R (R Z697 u16 16) u30 30),Z2044,(R (R Z3047 u91 91) u124 124),(R (R Z5258 u93 93) u96 96)⟩,⟨Z1025,(R u43 Z2213 43),Z3465,(R (R Z5863 u60 60) u124 124)⟩⟩,⟨⟨⟨Z184,(R Z7822 u64 64),Z184,Z184⟩,(R u94 (R u90 Z1351 90) 94),Z2483,Z3866⟩,⟨(R u90 Z488 90),(R u43 Z1802 43),(R u86 Z2770 86),(R (R Z4880 u60 60) u124 124)⟩,⟨Z812,Z2061,(R Z3232 u64 64),(R (R Z5405 u60 60) u124 124)⟩,⟨(R u86 Z1131 86),(R u107 Z2241 107),Z3557,Z6758⟩⟩,⟨⟨(R Z272 u22 22),Z1477,(R u113 Z2518 113),(R (R Z3962 u60 60) u124 124)⟩,⟨(R u107 Z551 107),Z1885,(R u87 Z2833 87),(R Z5013 u96 96)⟩,⟨(R Z906 u22 22),Z2084,(R (R Z3315 u96 96) u124 124),(R (R (R Z5758 u60 60) u96 96) u124 124)⟩,⟨(R u87 Z1185 87),(R u45 Z2306 45),Z3653,Z6870⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16759 ok16759)
