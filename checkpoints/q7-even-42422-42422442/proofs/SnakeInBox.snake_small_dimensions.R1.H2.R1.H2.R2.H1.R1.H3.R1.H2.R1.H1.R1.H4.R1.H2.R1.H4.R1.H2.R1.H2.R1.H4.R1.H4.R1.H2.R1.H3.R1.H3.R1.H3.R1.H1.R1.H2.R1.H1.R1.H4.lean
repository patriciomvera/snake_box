import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s36858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020088513050675216444) (lf 1153029267886997542) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1135014319085289502) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592317) (lf 7822230229749414133804) (lf 4362592317) (lf 4362592317)) (node (lf 794719) (lf 7674512142180183867400) (lf 794719) (lf 794719))) (node (node (lf 84122371432581) (lf 3178761) (lf 8560226102284798001212) (lf 84122371432581)) (node (lf 3154468903) (lf 8855247882485865283600) (lf 3154468903) (lf 3154468903)) (node (lf 119311039013001) (lf 1135012667536113728) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257863) (lf 855774093314916364) (lf 15638257863) (lf 15638257863))) (node (node (lf 139279) (lf 3260741) (lf 139279) (lf 139279)) (node (lf 64325524299827) (lf 112160789856286) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843434573) (lf 1004407180038225934) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127393965) (lf 1099009158747635724) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893333) (lf 3449251) (lf 10268893333) (lf 10268893333)) (node (lf 12819194011) (lf 113263120072776) (lf 12819194011) (lf 12819194011)) (node (lf 103367511432038938879508502) (lf 1071972721737187378) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 1153051256911921172) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335431) (lf 139104664527037) (lf 8781496949281563050026) (lf 1335431)) (node (lf 1908873) (lf 1144024269602144328) (lf 1908873) (lf 1908873)) (node (lf 97926681115943859833552900) (lf 819750796135940142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 8560054936911655288840) (lf 876611) (lf 876611))) (node (node (lf 2885804043) (lf 3293461) (lf 8560172060188781084734) (lf 2885804043)) (node (lf 105015105904807) (lf 927820696129224720) (lf 105015105904807) (lf 105015105904807)) (node (lf 1679437) (lf 1080980466855444564) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860028488) (lf 1071947978161569804) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 114358941237384) (lf 3211601) (lf 114358941237384) (lf 114358941237384)) (node (lf 12685058197) (lf 11543511084) (lf 12685058197) (lf 12685058197)) (node (lf 62128917192721) (lf 1062965520469164052) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090799) (lf 8781451897892126474254) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87421577519247) (lf 3506559) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658900736126696718380) (lf 131955220676686) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1777753) (lf 140750105501756) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 7674611236765148987428) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630683653) (lf 141304358985967) (lf 9003083058147849257002) (lf 4630683653)) (node (lf 1417261) (lf 100065222246416) (lf 1417261) (lf 1417261)) (node (lf 5302198343) (lf 7527172400960118521908) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 9002866866674037407752) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603766799) (lf 3309863) (lf 9003056050843736145988) (lf 25840603766799)) (node (lf 3154485265) (lf 10201333784) (lf 3154485265) (lf 3154485265)) (node (lf 130306960662733) (lf 1004417075240370184) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 1062947375842476044) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190675) (lf 3440993) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819292339) (lf 139649654702126) (lf 12819292339) (lf 12819292339)) (node (lf 1080978823360118928) (lf 1004417077119418404) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9372026984762365821102) (lf 7231862348601457147924) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6510092313) (lf 13087653934) (lf 6510092313) (lf 6510092313)) (node (lf 35738356211743) (lf 16912449656) (lf 35738356211743) (lf 35738356211743)) (node (lf 761931) (lf 1044949469739343952) (lf 761931) (lf 761931)) (node (lf 8523800631) (lf 1153024869706203172) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208302727) (lf 1157564759124345024) (lf 8781695112063214223410) (lf 11208302727)) (node (lf 7315234829) (lf 711647912404434960) (lf 7315234829) (lf 7315234829)) (node (lf 57729259986953) (lf 7527172407557188288576) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 801718802353078284) (lf 16443613413) (lf 16443613413))) (node (node (lf 113811198713999) (lf 3309875) (lf 1153051262549065832) (lf 113811198713999)) (node (lf 63225610018867) (lf 7379562404179991855128) (lf 63225610018867) (lf 63225610018867)) (node (lf 131405666967755) (lf 122608297689100) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623227781164) (lf 936856480001851404) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 3691241495) (lf 3244397) (lf 3691241495) (lf 3691241495)) (node (lf 1581237) (lf 116560447045686) (lf 1581237) (lf 1581237)) (node (lf 119311307415701) (lf 1004406082405629994) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363565) (lf 8707709960891962720276) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88255274414894044026257412) (lf 14228414548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691307167) (lf 900806793335734302) (lf 106115691307167) (lf 106115691307167)) (node (lf 1728667) (lf 140753461993582) (lf 1728667) (lf 1728667)) (node (lf 8523833459) (lf 1153052357497307172) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 155655) (lf 141304224768237) (lf 8781713119864653971494) (lf 155655)) (node (lf 15503646887) (lf 918828887084392492) (lf 15503646887) (lf 15503646887)) (node (lf 17248559295) (lf 7527136367765052981292) (lf 17248559295) (lf 17248559295)) (node (lf 1827023) (lf 6125057697579801018376) (lf 1827023) (lf 1827023))) (node (node (lf 110511187370117) (lf 3326217) (lf 1153035866433257532) (lf 110511187370117)) (node (lf 4228243495) (lf 7600923328666862616592) (lf 4228243495) (lf 4228243495)) (node (lf 8560226109437932765320) (lf 9298077857433082495048) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 1062939679260966924) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361882121) (lf 3293511) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538661720085) (lf 131951999451166) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192783) (lf 1071972719321268238) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 7674512145478718750734) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14563877001) (lf 3187075) (lf 14563877001) (lf 14563877001)) (node (lf 855787295240175770) (lf 13422755912) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2023641) (lf 950363987596787772) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 6272640672762163413028) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1597579) (lf 9445872513900345131196) (lf 1153025969620500522) (lf 1597579)) (node (lf 10994736874783114616866) (lf 1144030866671910996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 125908377215173) (lf 9298113871936450363438) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 8707664918298619166728) (lf 1990885) (lf 1990885))) (node (node (lf 11476885643) (lf 3359007) (lf 8707908142365311565886) (lf 11476885643)) (node (lf 131404458746027) (lf 1080943083460100112) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535388872717) (lf 138546787582048) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 846770192460890124) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3422740499) (lf 3473749) (lf 3422740499) (lf 3422740499)) (node (lf 16443154581) (lf 139649520484396) (lf 16443154581) (lf 16443154581)) (node (lf 114912858317001) (lf 140752454844436) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735759) (lf 8707709957593427836942) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 999903581552459926) (lf 918841536031588368) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559221) (lf 14227865684) (lf 12953559221) (lf 12953559221)) (node (lf 5973385241) (lf 950367286265937982) (lf 5973385241) (lf 5973385241)) (node (lf 139104664330421) (lf 6936777502612443775012) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221568645) (lf 140204578824383) (lf 7674692309255023198258) (lf 13221568645)) (node (lf 7315234859) (lf 113259361976336) (lf 7315234859) (lf 7315234859)) (node (lf 13893181639) (lf 98964100350004) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 8560226073697495678984) (lf 7047258181) (lf 7047258181))) (node (node (lf 81604190059559036492267526) (lf 3244331) (lf 1153052359644790852) (lf 81604190059559036492267526)) (node (lf 7583686673) (lf 139648178307096) (lf 7583686673) (lf 7583686673)) (node (lf 1062963875027697860) (lf 140751649439752) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846250155) (lf 882808885621522444) (lf 16846250155) (lf 16846250155))) (node (node (lf 117110136316053) (lf 3162467) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819292327) (lf 112162266251316) (lf 12819292327) (lf 12819292327)) (node (lf 696403) (lf 1071972720797663268) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 1153011674492731412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 319523) (lf 13087719478) (lf 319523) (lf 319523)) (node (lf 69823350956063) (lf 6715398556030482104350) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007691) (lf 140751650029648) (lf 1007691) (lf 1007691)) (node (lf 17114783927) (lf 8560172045895129923620) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208417415) (lf 141304157569216) (lf 1153051258925187122) (lf 11208417415)) (node (lf 59927477723149) (lf 6641602564839673528336) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729796874249) (lf 8855337980866691924032) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 140747017928716) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955783) (lf 3424567) (lf 1153052362329145452) (lf 113810124955783)) (node (lf 11289920812058490978322) (lf 8855301930079440338968) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 131405666967695) (lf 127558314950668) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639757) (lf 140750642249740) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10268893319) (lf 3285391) (lf 10268893319) (lf 10268893319)) (node (lf 105565331554456) (lf 138550679928886) (lf 105565331554456) (lf 105565331554456)) (node (lf 134705007206549) (lf 1044951123436044330) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363537) (lf 8781505944386189901844) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12148056197) (lf 16107462768) (lf 12148056197) (lf 12148056197)) (node (lf 12819292319) (lf 927828391100006430) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956932425629850) (lf 639585914816921608) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599019) (lf 9002776811174164250662) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105067180221) (lf 1153055656166457382) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 954870335600754742) (lf 11208532105) (lf 11208532105)) (node (lf 581699) (lf 918828888426643500) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 8781388844198808289288) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13490069641) (lf 3260685) (lf 1153049060572987452) (lf 13490069641)) (node (lf 7449600047) (lf 7527172381168909221904) (lf 7449600047) (lf 7449600047)) (node (lf 1663051) (lf 927853679867445324) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 765703198936973324) (lf 1908841) (lf 1908841))) (node (node (lf 5435957257) (lf 3457353) (lf 5435957257) (lf 5435957257)) (node (lf 11363716799950764670996) (lf 95669054717996) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 62127843418185) (lf 950350790772703252) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574827) (lf 7010501416418004992014) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671579275) (lf 3416479) (lf 10671579275) (lf 10671579275)) (node (lf 1126003272882405530) (lf 116561923440716) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1728663) (lf 950373883201585212) (lf 1728663) (lf 1728663)) (node (lf 66528306159669) (lf 7674593222366639472676) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 1089541) (lf 9445872510601273245884) (lf 1153029268155433002) (lf 1089541)) (node (lf 96218878664843) (lf 5829855753602429288464) (lf 96218878664843) (lf 96218878664843)) (node (lf 117111747289221) (lf 7084369478396991160372) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 7674692286165279014920) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3227941) (lf 1153051259730493502) (lf 42334217707533)) (node (lf 131403384938639) (lf 95667712540696) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 122604673400840) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 1044928579017981964) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013723795) (lf 3408215) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 109962840309806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912858284177) (lf 1004396186398179364) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773485231) (lf 9002947934765865107470) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080579601) (lf 10939990040) (lf 2080579601) (lf 2080579601)) (node (lf 16980091061) (lf 139652204838996) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 140752455188542) (lf 8120901705) (lf 8120901705)) (node (lf 1103514964915290292) (lf 1153019372147982372) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 882795696851320965) (lf 9445881521099197104318) (lf 8707718984583891894322) (lf 882795696851320965)) (node (lf 33538124898317) (lf 9664659472) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893165191) (lf 7379562420672666271798) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 1153035862943596552) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3211569) (lf 9003056057440805912656) (lf 87420906365067)) (node (lf 7583834129) (lf 711652310450946072) (lf 7583834129) (lf 7583834129)) (node (lf 1695823) (lf 116009617113100) (lf 1695823) (lf 1695823)) (node (lf 68726792478797) (lf 1071960072789655564) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 954862087250813074) (lf 3342691) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642742935) (lf 131953475846196) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 950352991003951142) (lf 1728659) (lf 1728659)) (node (lf 7584211049) (lf 7674611227969055965204) (lf 7584211049) (lf 7584211049))) (node (node (lf 1368227) (lf 13087801408) (lf 1368227) (lf 1368227)) (node (lf 69823216607263) (lf 7527082316872943042590) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810635) (lf 1099005866588143720) (lf 1810635) (lf 1810635)) (node (lf 1693419988264583272) (lf 8707800041680603316260) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 8560145037491505184828) (lf 9739988966106397196292)) (node (lf 130304812884133) (lf 8855211853688846254096) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 927847082797678656) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 882786895388639244) (lf 7986815079) (lf 7986815079))) (node (node (lf 7600842263877932630150) (lf 3244349) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16308936883) (lf 954846690329395224) (lf 16308936883) (lf 16308936883)) (node (lf 8781650092566125297862) (lf 17181696012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823949) (lf 1098992666072973324) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671546503) (lf 3482023) (lf 10671546503) (lf 10671546503)) (node (lf 16845889725) (lf 113262583201856) (lf 16845889725) (lf 16845889725)) (node (lf 9003002018649834406036) (lf 140751649718314) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314385) (lf 1153029266679037972) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 125906229502117) (lf 16912769148) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 9298113863140357341214) (lf 17114325151) (lf 17114325151)) (node (lf 8389402717) (lf 882780298318807048) (lf 8389402717) (lf 8389402717)) (node (lf 2089211) (lf 8781451911086266007590) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335429) (lf 141304224653533) (lf 7231970447087142141994) (lf 1335429)) (node (lf 15637733513) (lf 1080969474624847936) (lf 15637733513) (lf 15637733513)) (node (lf 1613893) (lf 7822230230848925761582) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1153012773199069192) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3293455) (lf 9003083068043453907004) (lf 1006739467)) (node (lf 61026049810471) (lf 918813495263854608) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 1080977167783559246) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820872) (lf 882796790993436684) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9731948680) (lf 3359055) (lf 9731948680) (lf 9731948680)) (node (lf 16443154611) (lf 109962706092076) (lf 16443154611) (lf 16443154611)) (node (lf 62127843418129) (lf 950363984912433172) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438094895) (lf 1153011674090078222) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 138552156323916) (lf 68723839311925) (lf 68723839311925)) (node (lf 2023623) (lf 1062965523153518652) (lf 2023623) (lf 2023623)) (node (lf 66528305913909) (lf 1153012775078117412) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1409392645) (lf 14093884496544365527102) (lf 9003056036550084984874) (lf 1409392645)) (node (lf 11745452171) (lf 86871082516496) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 7379562419573154644020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1153024867827154952) (lf 1925283) (lf 1925283))) (node (node (lf 9887797121270329483274) (lf 3162407) (lf 8781587035567761784900) (lf 9887797121270329483274)) (node (lf 1071952929991475342) (lf 109961363914776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323595) (lf 1004406080123928584) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 140748897206284) (lf 7449960491) (lf 7449960491))) (node (node (lf 46730922074117) (lf 3473755) (lf 46730922074117) (lf 46730922074117)) (node (lf 65424633258023) (lf 11677728814) (lf 65424633258023) (lf 65424633258023)) (node (lf 132505178579089) (lf 950363985986175012) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773255855) (lf 9003083042754686468110) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6509813777) (lf 13087522846) (lf 6509813777) (lf 6509813777)) (node (lf 139100905971885) (lf 17046683744) (lf 139100905971885) (lf 139100905971885)) (node (lf 14564270233) (lf 140751649931332) (lf 14564270233) (lf 14564270233)) (node (lf 8121147507) (lf 8560136017098110894116) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 2617368583) (lf 141304359002305) (lf 8560226096787239862322) (lf 2617368583)) (node (lf 3020201997) (lf 6715326490739862650896) (lf 3020201997) (lf 3020201997)) (node (lf 44535120453701) (lf 7527172402059630149686) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1153052355618258952) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387271) (lf 3162419) (lf 1153052360450097232) (lf 96216999387271)) (node (lf 11216124835161132335120) (lf 6715389545532692463640) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 100948774286038799349235726) (lf 116010422517772) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 936853181466918924) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1237015) (lf 3309929) (lf 1237015) (lf 1237015)) (node (lf 12282405017) (lf 105565330604086) (lf 12282405017) (lf 12282405017)) (node (lf 102762089264516544363790356) (lf 1071972720931880998) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584194641) (lf 8707664924895688933396) (lf 7584194641) (lf 7584194641))) (node (node (lf 10773132750418740527108) (lf 13691805772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575583) (lf 7600923336363444011038) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 1099008065611399276) (lf 2056415) (lf 2056415)) (node (lf 1693419988130267224) (lf 8707908128071660404772) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 84122371432583) (lf 3318163) (lf 8560172059089269456956) (lf 84122371432583)) (node (lf 129754989961386) (lf 9371729694952907980816) (lf 129754989961386) (lf 129754989961386)) (node (lf 114912455598217) (lf 954868682172563520) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 747687700647411724) (lf 7986798631) (lf 7986798631))) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 98966650126366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092016033906830) (lf 950352989393338382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057627309) (lf 1099005860212703244) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (node (lf 12684976283) (lf 12885884992) (lf 12684976283) (lf 12684976283)) (node (lf 729159) (lf 950367285460631602) (lf 729159) (lf 729159)) (node (lf 1153054011731804368) (lf 1153035863748902932) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10846928735012479320070) (lf 878307491057238046) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 140200551768223) (lf 6641611587432091074604) (lf 140200551768223) (lf 140200551768223)) (node (lf 14832804045) (lf 140746615259144) (lf 14832804045) (lf 14832804045)) (node (lf 68727732084797) (lf 8707709970787567370278) (lf 68727732084797) (lf 68727732084797)))))) (node (node (node (node (node (lf 90117) (lf 14020088513050138345532) (lf 1153035864956862502) (lf 90117)) (node (lf 12282355879) (lf 810742501865848876) (lf 12282355879) (lf 12282355879)) (node (lf 532543) (lf 810742497369554988) (lf 532543) (lf 532543)) (node (lf 778319) (lf 8707529810309797806088) (lf 778319) (lf 778319))) (node (node (lf 9731907717) (lf 3211529) (lf 8707800054874742849596) (lf 9731907717)) (node (lf 4228243499) (lf 9371765723749927010320) (lf 4228243499) (lf 4228243499)) (node (lf 128107132035209) (lf 7600977402648716738632) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 882795691481792524) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435957263) (lf 3293509) (lf 5435957263) (lf 5435957263)) (node (lf 29140480991253) (lf 113260301500446) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523155985) (lf 950367283044712462) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007368016167116) (lf 140753461166092) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893321) (lf 3473785) (lf 10268893321) (lf 10268893321)) (node (lf 16845889707) (lf 116561655005256) (lf 16845889707) (lf 16845889707)) (node (lf 1777875) (lf 1098994319501459506) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 9003083046053221351444) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1597575) (lf 139104664395965) (lf 9002857878166480322602) (lf 1597575)) (node (lf 127554490237064) (lf 927853686511222860) (lf 127554490237064) (lf 127554490237064)) (node (lf 117111747322053) (lf 864786794020339758) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 8707628889501600137224) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403045515) (lf 3375385) (lf 1153029269497610302) (lf 10403045515)) (node (lf 96218744414351) (lf 9298086833846011674640) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388921869) (lf 9298239993616737894484) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404873) (lf 1098969576328445964) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13959831688) (lf 3293521) (lf 13959831688) (lf 13959831688)) (node (lf 16443220149) (lf 131952938975276) (lf 16443220149) (lf 16443220149)) (node (lf 101553901283135817486237712) (lf 1071972719723921428) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203907735783) (lf 9002812826777043746830) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 105014032031895) (lf 13087408144) (lf 105014032031895) (lf 105014032031895)) (node (lf 1423205656265465900) (lf 13825409102) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 6510288981) (lf 140751649865788) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 8560054952304818077732) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630814725) (lf 141304358953199) (lf 1153052357899960362) (lf 4630814725)) (node (lf 3020251173) (lf 105562780467216) (lf 3020251173) (lf 3020251173)) (node (lf 6912860231) (lf 7600977391653600460852) (lf 6912860231) (lf 6912860231)) (node (lf 1876069) (lf 1153025967338799112) (lf 1876069) (lf 1876069))) (node (node (lf 43432789811215) (lf 3326247) (lf 1153049061109858372) (lf 43432789811215)) (node (lf 7583686701) (lf 131951596797976) (lf 7583686701) (lf 7583686701)) (node (lf 130306960629957) (lf 1062965519663857672) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 1071954575231434764) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235091) (lf 3473761) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388647) (lf 100067638165556) (lf 12282388647) (lf 12282388647)) (node (lf 1080978823360086160) (lf 1044951123033391140) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9372026984762097385646) (lf 7674584206371291693076) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6510092305) (lf 12080930868) (lf 6510092305) (lf 6510092305)) (node (lf 69823350956087) (lf 17046683768) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007709) (lf 1062965524495695952) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 7674701308757696561188) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10134610055) (lf 141304291885248) (lf 9003056040948131495986) (lf 10134610055)) (node (lf 33538124849165) (lf 8855148803294062952464) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874309) (lf 7600959383852160712768) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 846754799297871884) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911371) (lf 3391797) (lf 9003083092232709718120) (lf 96217938911371)) (node (lf 11289650596080848748562) (lf 7527136356769936703512) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 114912858300559) (lf 116011630624780) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091627) (lf 1044942872669356044) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3691175943) (lf 3309933) (lf 3691175943) (lf 3691175943)) (node (lf 12953493657) (lf 12214599734) (lf 12953493657) (lf 12953493657)) (node (lf 134704738771093) (lf 950363986388828202) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107217) (lf 9002857866071852417044) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12148121765) (lf 14228676692) (lf 12148121765) (lf 12148121765)) (node (lf 140200686117039) (lf 8855337962174994251806) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056395) (lf 140753462091886) (lf 2056395) (lf 2056395)) (node (lf 8523833451) (lf 1153055656032239652) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 548871) (lf 141304224768189) (lf 9003074048749571244070) (lf 548871)) (node (lf 15503515783) (lf 819754091852234787) (lf 15503515783) (lf 15503515783)) (node (lf 17248559293) (lf 7527172396562072010796) (lf 17248559293) (lf 17248559293)) (node (lf 2089183) (lf 7231862342004387381256) (lf 2089183) (lf 2089183))) (node (node (lf 13490004101) (lf 3178765) (lf 8707908141265799938108) (lf 13490004101)) (node (lf 3154436111) (lf 864770299735310352) (lf 3154436111) (lf 3154436111)) (node (lf 8560262138234951729288) (lf 927851480844189768) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 1071946878649925644) (lf 16577781927) (lf 16577781927))) (node (node (lf 139277) (lf 3342663) (lf 139277) (lf 139277)) (node (lf 64325524299813) (lf 10604183582) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750412305) (lf 1098994317085540366) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298226494919463764140) (lf 9002677718788222386190) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 972861642219094152) (lf 3219847) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004373065187498) (lf 138551887888456) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1777815) (lf 1004407183125233724) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 6936723459416915230756) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335443) (lf 9445872513900345000124) (lf 7674728333653995716650) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 131954482544752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111478853765) (lf 1080959575597514798) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 1153019370268934152) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3277089) (lf 8781695118660283990078) (lf 13624500363)) (node (lf 131403384971407) (lf 9298239956233342550032) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132727140365) (lf 1135039055815180400) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175145189) (lf 855777391849848844) (lf 16175145189) (lf 16175145189))) (node (node (lf 10134659219) (lf 3490133) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 98967723868206) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178595533) (lf 950350791846445092) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735727) (lf 9002857862773317533710) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 999903581552459918) (lf 107212048367632) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 131955623329876) (lf 12953559213) (lf 12953559213)) (node (lf 6510288969) (lf 950373883335802942) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980628) (lf 7674647265562168016932) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074183301) (lf 140204310388927) (lf 8707709977384637136946) (lf 11074183301)) (node (lf 33538124898341) (lf 116557896908816) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503794375) (lf 1135006070466150452) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 8707800026287440527368) (lf 7047258149) (lf 7047258149))) (node (node (lf 81605370723237347941498886) (lf 3309867) (lf 1153055658179723332) (lf 81605370723237347941498886)) (node (lf 4362444817) (lf 7084261376612771282968) (lf 4362444817) (lf 4362444817)) (node (lf 1062970472298815690) (lf 116008409006092) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15772246187) (lf 936852081955274764) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283269) (lf 3195235) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292311) (lf 113261777895476) (lf 12819292311) (lf 12819292311)) (node (lf 1745107) (lf 1098994318561935396) (lf 1745107) (lf 1745107)) (node (lf 62129856946257) (lf 8707610881700160389140) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 352291) (lf 12885426211) (lf 352291) (lf 352291)) (node (lf 34638307647519) (lf 7084333437505344225310) (lf 34638307647519) (lf 34638307647519)) (node (lf 1007643) (lf 140752455336016) (lf 1007643) (lf 1007643)) (node (lf 16577781943) (lf 8781532974780047196196) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13356032135) (lf 3162371) (lf 1153052358436831282) (lf 13356032135)) (node (lf 103915460059301) (lf 7527046280379342618640) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135754527527676485877828) (lf 7600977398250670227520) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 738671705165299724) (lf 15369543845) (lf 15369543845))) (node (node (lf 113811198828687) (lf 3506487) (lf 1153055660864077932) (lf 113811198828687)) (node (lf 11289920813158002606098) (lf 864774699392434200) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 113813078204559) (lf 129756532932620) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127639725) (lf 1044949469739221004) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12282175639) (lf 3408241) (lf 12282175639) (lf 12282175639)) (node (lf 12819341491) (lf 139650191573046) (lf 12819341491) (lf 12819341491)) (node (lf 134704470204565) (lf 1062965521945559082) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 9002866873271107174420) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15369412773) (lf 16107724912) (lf 15369412773) (lf 15369412773)) (node (lf 17114325175) (lf 8855364983772758523934) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 738665108095467528) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 1153014974235623462) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1106053) (lf 141304224719085) (lf 7674647268860702900266) (lf 1106053)) (node (lf 15637733541) (lf 100066497855542) (lf 15637733541) (lf 15637733541)) (node (lf 1614019) (lf 8855355984270085161004) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1153011673687425032) (lf 843877) (lf 843877))) (node (node (lf 13490135177) (lf 3293453) (lf 8781713131959281877052) (lf 13490135177)) (node (lf 7449468943) (lf 900799096754339856) (lf 7449468943) (lf 7449468943)) (node (lf 5302231115) (lf 8855365009061525962828) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 801731996492808204) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957257) (lf 3375437) (lf 5435957257) (lf 5435957257)) (node (lf 12685058227) (lf 98967589650476) (lf 12685058227) (lf 12685058227)) (node (lf 44535388905489) (lf 950352989795991572) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574799) (lf 7231862345302922264590) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302683) (lf 3441021) (lf 1302683) (lf 1302683)) (node (lf 1126004372394033306) (lf 13690994764) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1827015) (lf 1044951124644003900) (lf 1827015) (lf 1827015)) (node (lf 68727597867093) (lf 8560036937906308562980) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 872488965) (lf 2089087) (lf 8560226092389193351210) (lf 872488965)) (node (lf 129204361732267) (lf 7084234350616960499728) (lf 129204361732267) (lf 129204361732267)) (node (lf 125908377182341) (lf 7527091336166825705524) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 8560136001704948105224) (lf 1892547) (lf 1892547))) (node (node (lf 9887652990688889487364) (lf 3260709) (lf 1153052359242137662) (lf 9887652990688889487364)) (node (lf 131404458745999) (lf 98966247473176) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 950349690455752712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 1062942977795899404) (lf 1925227) (lf 1925227))) (node (node (lf 12013756563) (lf 3424599) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 112161863598126) (lf 1499191) (lf 1499191)) (node (lf 132505178595473) (lf 950357388916310052) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452495) (lf 1153035863346249742) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 4362330137) (lf 10201096216) (lf 4362330137) (lf 4362330137)) (node (lf 16980091053) (lf 16107044960) (lf 16980091053) (lf 16980091053)) (node (lf 8120901657) (lf 950373883738456132) (lf 8120901657) (lf 8120901657)) (node (lf 9298262528114529304756) (lf 7010609514903689986084) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1105927) (lf 9445881518900173848766) (lf 1153025970157371442) (lf 1105927)) (node (lf 59927477723179) (lf 138548129792016) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503777927) (lf 7822284278442500816950) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 8707908112678497615880) (lf 7852564549) (lf 7852564549))) (node (node (lf 96216999387275) (lf 3244337) (lf 1153049061915164752) (lf 96216999387275)) (node (lf 1369129474180087824) (lf 8855148807692109463576) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 61028331806735) (lf 122606686879756) (lf 61028331806735) (lf 61028331806735)) (node (lf 59930564993069) (lf 1098981670956531724) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7822230218758660702340) (lf 3178857) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 12080578612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 950357389050527782) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 1153014973027663892) (lf 7584211025) (lf 7584211025))) (node (node (lf 1400995) (lf 13423108168) (lf 1400995) (lf 1400995)) (node (lf 11732696719620923899950) (lf 7084369466302363254814) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 2056413) (lf 140753059340392) (lf 2056413) (lf 2056413)) (node (lf 1693419988264583256) (lf 8781587017975575740452) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 8707718990081450033212) (lf 9740205138888510980100)) (node (lf 103365704237220) (lf 6641611572038928285712) (lf 103365704237220) (lf 103365704237220)) (node (lf 128107132035271) (lf 8855365002464456196160) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 936830091722391564) (lf 7047274567) (lf 7047274567))) (node (node (lf 7600842271574581174410) (lf 3277117) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12282388627) (lf 9298239960631389061144) (lf 12282388627) (lf 12282388627)) (node (lf 8191291231262545068174) (lf 950340894765252622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823917) (lf 140751447654412) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282224791) (lf 3506545) (lf 12282224791) (lf 12282224791)) (node (lf 12685041835) (lf 116561118134336) (lf 12685041835) (lf 12685041835)) (node (lf 9002984002601856041108) (lf 140752455024682) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011731837160) (lf 8560226080294565445652) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 8412526040113556504708) (lf 16913031292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015642808479) (lf 1080950779504492574) (lf 105015642808479) (lf 105015642808479)) (node (lf 6241820749) (lf 936823494652559368) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 1153019372282200102) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597573) (lf 141304224653501) (lf 7674692304856976687146) (lf 1597573)) (node (lf 1351817) (lf 1135014321366990912) (lf 1351817) (lf 1351817)) (node (lf 46734412161093) (lf 8855247898978539700270) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 6936741458422261956616) (lf 942183) (lf 942183))) (node (node (lf 1812045835) (lf 3178773) (lf 1153052359107919932) (lf 1812045835)) (node (lf 61027123585067) (lf 8855355968876922372112) (lf 61027123585067) (lf 61027123585067)) (node (lf 15772278987) (lf 1144027563506270286) (lf 15772278987) (lf 15772278987)) (node (lf 13282196226605860044900) (lf 936839987327189004) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 114358941237384) (lf 3440975) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322573477) (lf 112161729380396) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192777) (lf 950367283447365652) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 8707610878401625505806) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2080563215) (lf 3408255) (lf 2080563215) (lf 2080563215)) (node (lf 68723839311917) (lf 139651667968076) (lf 68723839311917) (lf 68723839311917)) (node (lf 1630359) (lf 1062952873400983612) (lf 1630359) (lf 1630359)) (node (lf 68727329169461) (lf 6567806592340562624548) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483134469) (lf 14093884494345342271550) (lf 1153049059365027882) (lf 2483134469)) (node (lf 15772016811) (lf 94567664025616) (lf 15772016811) (lf 15772016811)) (node (lf 8412670170696942895236) (lf 7822284277342989189172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 7231979435594699227144) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121270128132100) (lf 3211559) (lf 9002947964452679057476) (lf 9887797121270128132100)) (node (lf 1071961176664260750) (lf 112160387203096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 936823494854443016) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 846774590507466764) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578646) (lf 131953073193006) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 132505178546321) (lf 1004407181514620964) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017742) (lf 1153055654555844622) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6510092319) (lf 11544059948) (lf 6510092319) (lf 6510092319)) (node (lf 1135012671898681516) (lf 16107110512) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 119311240331416) (lf 140752455237700) (lf 119311240331416) (lf 119311240331416)) (node (lf 8523817079) (lf 8707709969688055742500) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 4764852231) (lf 141304358904001) (lf 9002947954557074407474) (lf 4764852231)) (node (lf 7315234853) (lf 7379409277394614468624) (lf 7315234853) (lf 7315234853)) (node (lf 57729259987013) (lf 7600977392753112088630) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1153055654153191432) (lf 16443580645) (lf 16443580645))) (node (node (lf 113809185431687) (lf 3195187) (lf 1153055658985029712) (lf 113809185431687)) (node (lf 1369155863667130384) (lf 7822194189957278826520) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 100949364644900102929465358) (lf 116011093688332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 1062953972912341004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080579607) (lf 3342697) (lf 2080579607) (lf 2080579607)) (node (lf 1581239) (lf 109963377180726) (lf 1581239) (lf 1581239)) (node (lf 102762974726248130400632852) (lf 1098994318696153126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161873) (lf 9002812830075578630164) (lf 7584161873) (lf 7584161873))) (node (node (lf 10773348927599370608674) (lf 13825064995) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114341567) (lf 864777996316704798) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 140753327775852) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 1153049058962374692) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9731907719) (lf 3350935) (lf 8707746011679214305340) (lf 9731907719)) (node (lf 1062952877763674276) (lf 6715425569931664982032) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 9298113881832055013440) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 765702099425329164) (lf 6912794663) (lf 6912794663))) (node (node (lf 9346855575561) (lf 3178821) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 100066161770526) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 950357387439915022) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 140753058463756) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1677910037) (lf 3375481) (lf 1677910037) (lf 1677910037)) (node (lf 16845873323) (lf 138551351017536) (lf 16845873323) (lf 16845873323)) (node (lf 974937) (lf 950373882530496562) (lf 974937) (lf 974937)) (node (lf 1153054011597586640) (lf 8707908119275567382548) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10847144912193109418018) (lf 918841536971112478) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9371810785588483047582) (lf 7527055302971760164908) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16980353237) (lf 6051171642093026263048) (lf 16980353237) (lf 16980353237)) (node (lf 68727329366077) (lf 1153024869840420902) (lf 68727329366077) (lf 68727329366077)))))) (node (node (node (node (node (lf 155653) (lf 14020088509751603462204) (lf 9003056034351061729318) (lf 155653)) (node (lf 11745419399) (lf 918828887084204067) (lf 11745419399) (lf 11745419399)) (node (lf 532541) (lf 8855247897879028072492) (lf 532541) (lf 532541)) (node (lf 1040479) (lf 9002677715489687502856) (lf 1040479) (lf 1040479))) (node (node (lf 110510650499205) (lf 3227913) (lf 8781587031169715273788) (lf 110510650499205)) (node (lf 3154468879) (lf 7379562399781945344016) (lf 3154468879) (lf 3154468879)) (node (lf 8560262142083443769540) (lf 918844281589432392) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 936838887815544844) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140957193) (lf 3342661) (lf 1140957193) (lf 1140957193)) (node (lf 64324987412517) (lf 116558836432926) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412361) (lf 1044951121556996110) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167084) (lf 140753863868428) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268876937) (lf 3506553) (lf 10268876937) (lf 10268876937)) (node (lf 12013887643) (lf 13422559304) (lf 12013887643) (lf 12013887643)) (node (lf 1827033) (lf 140751649783858) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 1153052356423565332) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1204363) (lf 139104127525053) (lf 1153024870108856362) (lf 1204363)) (node (lf 1400875) (lf 1135023667417153620) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 927837187193028654) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 1153014972222357512) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3424537) (lf 8560226103384309628990) (lf 11476787339)) (node (lf 131403384971431) (lf 9371873810140984098832) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 1135039055815114848) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 140748628738060) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (node (lf 12148056213) (lf 11543707692) (lf 12148056213) (lf 12148056213)) (node (lf 101553901350691461298454544) (lf 1098994317488193556) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192058063) (lf 7231970431693979353102) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 105014032031887) (lf 878288798419763216) (lf 105014032031887) (lf 105014032031887)) (node (lf 1423205656064065580) (lf 138552290541646) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 5973385289) (lf 140750105600060) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461525) (lf 8707628904894762926116) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000343173) (lf 141304358953151) (lf 1153055656434892842) (lf 10000343173)) (node (lf 4094009387) (lf 109960827043856) (lf 4094009387) (lf 4094009387)) (node (lf 5302181895) (lf 954862083492184116) (lf 5302181895) (lf 5302181895)) (node (lf 7315726437) (lf 7674728314962298044424) (lf 7315726437) (lf 7315726437))) (node (node (lf 43433863553039) (lf 3162411) (lf 9003074065242245660740) (lf 43433863553039)) (node (lf 4362461201) (lf 10201530392) (lf 4362461201) (lf 4362461201)) (node (lf 8707854109071898132676) (lf 1071972718918615048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 140749434142732) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283283) (lf 3490145) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388631) (lf 105565196386356) (lf 12282388631) (lf 12282388631)) (node (lf 1080978823225868432) (lf 1062965521542905892) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9372022478413690945710) (lf 8707601874500905631764) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1297071879068254224) (lf 13087703092) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 35738356146207) (lf 139654889193596) (lf 35738356146207) (lf 35738356146207)) (node (lf 680011) (lf 1071972723750453328) (lf 680011) (lf 680011)) (node (lf 16577880247) (lf 1153025969217847332) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208351879) (lf 1157564759124345024) (lf 1153049059901898802) (lf 11208351879)) (node (lf 59927477723173) (lf 9371657637358869921808) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 7822320312737077985344) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 936826793187459084) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124955787) (lf 3424565) (lf 1153052362060709992) (lf 113810124955787)) (node (lf 11289920813158069854242) (lf 7600923333064909127704) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 131405666967751) (lf 122608700391436) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873101) (lf 1062957271447273484) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268893331) (lf 3342701) (lf 10268893331) (lf 10268893331)) (node (lf 1482905) (lf 131953610063926) (lf 1482905) (lf 1482905)) (node (lf 134705007206597) (lf 950367284923760682) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363561) (lf 1153024868632461332) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11611185285) (lf 1335392) (lf 11611185285) (lf 11611185285)) (node (lf 140200686117023) (lf 918821191845249054) (lf 140200686117023) (lf 140200686117023)) (node (lf 1663131) (lf 140753864646772) (lf 1663131) (lf 1663131)) (node (lf 17114833147) (lf 6567806593440074252326) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 155659) (lf 139105067245805) (lf 1153051258119880742) (lf 155659)) (node (lf 8486322024707295297670) (lf 819754092724666420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922748) (lf 7822320301741961707564) (lf 140750441922748) (lf 140750441922748)) (node (lf 1826975) (lf 7674584199774221926408) (lf 1826975) (lf 1826975))) (node (node (lf 10268844169) (lf 3195149) (lf 8781695117560772362300) (lf 10268844169)) (node (lf 7449468967) (lf 8855301925681393827856) (lf 7449468967) (lf 7449468967)) (node (lf 8560262142083443769480) (lf 8855365006862502707272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 1098968476816801804) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957261) (lf 3408201) (lf 5435957261) (lf 5435957261)) (node (lf 64325524299797) (lf 138549069316126) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843434513) (lf 140751649488910) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007367613317292) (lf 6125057700878335901710) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (node (lf 1126004373065187482) (lf 139651399532616) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1728711) (lf 950367286131720252) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 7010510435711887654948) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 9445872513899808129212) (lf 8560172049193664806954) (lf 1597587)) (node (lf 10994736873683535806474) (lf 1144052856904466556) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 125907571875973) (lf 1144009971320225838) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 7010609499510527197192) (lf 1876131) (lf 1876131))) (node (node (lf 909820593553129611) (lf 3178789) (lf 8781713133058793504830) (lf 909820593553129611)) (node (lf 105015105872015) (lf 86871619387416) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 116009886015530) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 882798990016725004) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403094675) (lf 3539285) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 100067235512366) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912858316945) (lf 1004393987374891044) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507191861423) (lf 1153024868229808142) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 999903581552427150) (lf 1135014318145765392) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 16980123837) (lf 14228062292) (lf 16980123837) (lf 16980123837)) (node (lf 8120967257) (lf 1044951124778221630) (lf 8120967257) (lf 8120967257)) (node (lf 1135041812513980596) (lf 8707664933691781955620) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13221666949) (lf 9445881521099734106334) (lf 9002857882564526833714) (lf 13221666949)) (node (lf 24741897609229) (lf 9664462864) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512007) (lf 1080962874669400116) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 8781587002582412951560) (lf 7852630117) (lf 7852630117))) (node (node (lf 81605370723245044590043146) (lf 3326251) (lf 8707908152260916215888) (lf 81605370723245044590043146)) (node (lf 7583834157) (lf 7526983234382605828120) (lf 7583834157) (lf 7583834157)) (node (lf 1062970472097464516) (lf 116009482878988) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234301610) (lf 1044938474622779404) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 810731505810817156) (lf 3228003) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577454263) (lf 116560312827956) (lf 16577454263) (lf 16577454263)) (node (lf 1728707) (lf 140751649669156) (lf 1728707) (lf 1728707)) (node (lf 7584211053) (lf 9002758786880050085908) (lf 7584211053) (lf 7584211053))) (node (node (lf 417827) (lf 12886237248) (lf 417827) (lf 417827)) (node (lf 69823216672815) (lf 783713203023888414) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608356753915930) (lf 1062977069569114216) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365750) (lf 1153029267752779812) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 1153055656971763762) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 7600833256674315042832) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 918839883542921280) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 765693303332175884) (lf 1892455) (lf 1892455))) (node (node (lf 6420178585566483398790) (lf 3178813) (lf 1153055660998295662) (lf 6420178585566483398790)) (node (lf 12282405043) (lf 8855355973274968883224) (lf 12282405043) (lf 12282405043)) (node (lf 131405532717199) (lf 134154579509260) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307900154029) (lf 1062963868517138444) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546515) (lf 3441009) (lf 10671546515) (lf 10671546515)) (node (lf 12819341483) (lf 109964048269376) (lf 12819341483) (lf 12819341483)) (node (lf 9003002018649834406084) (lf 1071972721200316458) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 1153025968144105492) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15369281669) (lf 1335416) (lf 15369281669) (lf 15369281669)) (node (lf 12819226783) (lf 927828392710619166) (lf 12819226783) (lf 12819226783)) (node (lf 6510321749) (lf 765686706262343688) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 8560090982201348735014) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1138821) (lf 141304224719069) (lf 8560090984400371990570) (lf 1138821)) (node (lf 1368201) (lf 1135007172595253302) (lf 1368201) (lf 1368201)) (node (lf 1630403) (lf 954857687056285740) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 6936723444023752441864) (lf 876645) (lf 876645))) (node (node (lf 7379382255801213173892) (lf 3326221) (lf 9003074060844199149628) (lf 7379382255801213173892)) (node (lf 34637770743847) (lf 8855337954478412857360) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893214411) (lf 1080976068271931468) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 846767993437601804) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 663569) (lf 3391821) (lf 663569) (lf 663569)) (node (lf 12148170917) (lf 100067101294636) (lf 12148170917) (lf 12148170917)) (node (lf 62128917192781) (lf 950357387842568212) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 7674584203072756809742) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269907) (lf 3506557) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 131955086458956) (lf 1548349) (lf 1548349)) (node (lf 2023647) (lf 1044957721713770556) (lf 2023647) (lf 2023647)) (node (lf 68727597867061) (lf 8707610890496253411364) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 2483101701) (lf 14093884496544902529118) (lf 1153035865225297962) (lf 2483101701)) (node (lf 11611234443) (lf 684626314640162832) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172896167502018) (lf 8855256909476329340980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 8707709954294892953608) (lf 1990891) (lf 1990891))) (node (node (lf 9887797105876965343236) (lf 3309861) (lf 1153055657777070142) (lf 9887797105876965343236)) (node (lf 855780147877691534) (lf 100065759117336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947084) (lf 950352988990685192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1071950177184858124) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 113261375242286) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178579145) (lf 950362886474530852) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773452463) (lf 8781713106670514438158) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6509813785) (lf 13087473688) (lf 6509813785) (lf 6509813785)) (node (lf 139101174472885) (lf 983136) (lf 139101174472885) (lf 139101174472885)) (node (lf 14564368585) (lf 1062965523690389572) (lf 14564368585) (lf 14564368585)) (node (lf 1135041811574325428) (lf 7231970443788607258660) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1006706695) (lf 9408965512754617893054) (lf 8707746006181656166450) (lf 1006706695)) (node (lf 59926403964941) (lf 139647641436176) (lf 59926403964941) (lf 59926403964941)) (node (lf 8486430125394151096454) (lf 864791192066850870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 9003074032256896827400) (lf 7852564517) (lf 7852564517))) (node (node (lf 113809185431691) (lf 3260721) (lf 8781713142954398154832) (lf 113809185431691)) (node (lf 1369155863667130412) (lf 9297870665461944008728) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 61028197523471) (lf 116009885581324) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 140750105313292) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 954862087049461892) (lf 3211625) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953510069) (lf 138550545711156) (lf 12953510069) (lf 12953510069)) (node (lf 64327135043605) (lf 950362886608748582) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 6936777493816350752788) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1466531) (lf 13423370312) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 9371765731446508404766) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 140753059438696) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164312) (lf 9002947946860493013028) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 9740205143287027277830) (lf 3260675) (lf 1153025970828460092) (lf 9740205143287027277830)) (node (lf 1062952877763674276) (lf 6715398548333900709904) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311039013061) (lf 927847084408291392) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 1062930883167813644) (lf 7047274535) (lf 7047274535))) (node (node (lf 7600842271574581174406) (lf 3309885) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 8781650092566125297806) (lf 950349690858405902) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091597) (lf 1062977062656868364) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282159239) (lf 3178869) (lf 12282159239) (lf 12282159239)) (node (lf 12685041819) (lf 12885688384) (lf 12685041819) (lf 12685041819)) (node (lf 9003002017000365523092) (lf 950362887414054962) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 8781587009179482718228) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1368103) (lf 17046986878) (lf 1368103) (lf 1368103)) (node (lf 140200551833775) (lf 1144001175227203614) (lf 140200551833775) (lf 140200551833775)) (node (lf 8389369941) (lf 1062924286097981448) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 7231970444888118886438) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1138823) (lf 141304224522429) (lf 8560136020396645777450) (lf 1138823)) (node (lf 1908901) (lf 918844288233209928) (lf 1908901) (lf 1908901)) (node (lf 97926681079912863791333380) (lf 9297969756748374245422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 7231889363602151653384) (lf 843843) (lf 843843))) (node (node (lf 2885787659) (lf 3227925) (lf 1153055657642852412) (lf 2885787659)) (node (lf 61026049810447) (lf 927820694518611984) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197963) (lf 116556286394452) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040712) (lf 1044926379994693644) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114358941237384) (lf 3457359) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322573461) (lf 113261241024556) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750363153) (lf 950373880517230612) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735787) (lf 6936777490517815869454) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 4228112399) (lf 3441023) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810925) (lf 116562057658446) (lf 68723570810925) (lf 68723570810925)) (node (lf 2023575) (lf 1071972722408276028) (lf 2023575) (lf 2023575)) (node (lf 112434528969722038816768052) (lf 6936741473815424745508) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 4630618117) (lf 115457101795695841518534718) (lf 9003074050948594499626) (lf 4630618117)) (node (lf 15771984011) (lf 95667175669776) (lf 15771984011) (lf 15771984011)) (node (lf 8412670172895966150788) (lf 864790092555223092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 7674701293364533772296) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121270329483268) (lf 3227943) (lf 1153035866970128452) (lf 9887797121270329483268)) (node (lf 1071961176664227982) (lf 113259898847256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510062301381) (lf 950373879711924232) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846266603) (lf 936846584397053964) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182836929063844724740) (lf 3375457) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512780695877238806) (lf 11677925422) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1080978823360118984) (lf 950367284521107492) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372026984762366017710) (lf 6567779561946705330196) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 4362280977) (lf 13087637548) (lf 4362280977) (lf 4362280977)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 1044949469739245648) (lf 778333) (lf 778333)) (node (lf 8121147495) (lf 8781496945983028166692) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4765048839) (lf 141304224686273) (lf 1153035865762168882) (lf 4765048839)) (node (lf 4094009357) (lf 7526983229984559317008) (lf 4094009357) (lf 4094009357)) (node (lf 40136939708425) (lf 9371900852629469298742) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 738668406630367244) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938927759) (lf 3227955) (lf 8781713156148537688168) (lf 96217938927759)) (node (lf 1369155863667114000) (lf 774702706844860440) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 100949364644900102929432590) (lf 122608163454988) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630630956) (lf 1098982770468175884) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1677910023) (lf 3178861) (lf 1677910023) (lf 1677910023)) (node (lf 12953510041) (lf 112162400469046) (lf 12953510041) (lf 12953510041)) (node (lf 102762974708232082422267924) (lf 950357389318963242) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510992464) (lf 1153019371074240532) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10773348923200854310916) (lf 13825065027) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691372703) (lf 8855301933377975222302) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 140753327874156) (lf 1728715) (lf 1728715)) (node (lf 8523849851) (lf 9003074047650059616292) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10268778631) (lf 3514795) (lf 8781532987974186729532) (lf 10268778631)) (node (lf 129754989961380) (lf 7084360451406527102992) (lf 129754989961380) (lf 129754989961380)) (node (lf 128106595131529) (lf 1080969471202164800) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 801730896981164044) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140973581) (lf 3195205) (lf 1140973581) (lf 1140973581)) (node (lf 33538661834789) (lf 105563719991326) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523156041) (lf 950362884998135822) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590573) (lf 1099008059235991564) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677893641) (lf 3408249) (lf 1677893641) (lf 1677893641)) (node (lf 12819259563) (lf 139650862661696) (lf 12819259563) (lf 12819259563)) (node (lf 974919) (lf 1044951123972915250) (lf 974919) (lf 974919)) (node (lf 1990771) (lf 1153049057888632852) (lf 1990771) (lf 1990771))) (node (node (lf 10847144907794593103878) (lf 107212987891742) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581121) (lf 7084360466799689891884) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 7674485120582419595272) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 1153025969352065062) (lf 14020088513050675347548) (lf 14020088513050675347548)))))) (node (node (node (node (node (lf 90119) (lf 141304224768245) (lf 1153049059096592422) (lf 90119)) (node (lf 15503581351) (lf 918828892922937388) (lf 15503581351) (lf 15503581351)) (node (lf 12953575613) (lf 810742498980167724) (lf 12953575613) (lf 12953575613)) (node (lf 778271) (lf 1153002877594271752) (lf 778271) (lf 778271))) (node (node (lf 10268778629) (lf 3293449) (lf 9002947960054632546364) (lf 10268778629)) (node (lf 7449468971) (lf 7527136352371890192400) (lf 7449468971) (lf 7449468971)) (node (lf 7969930299079227113608) (lf 8855355999663247949896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 1044925280483049484) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957193) (lf 3211591) (lf 1140957193) (lf 1140957193)) (node (lf 64324987412501) (lf 10603986974) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434569) (lf 1062965520066510862) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855504637150434525356) (lf 6936642382528994508814) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14563877013) (lf 3539321) (lf 14563877013) (lf 14563877013)) (node (lf 16845791403) (lf 131954818023496) (lf 16845791403) (lf 16845791403)) (node (lf 1777863) (lf 140752455090226) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 1153055654958497812) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335435) (lf 9445872513900345131228) (lf 8707718980185845383210) (lf 1335435)) (node (lf 10994466657705893576714) (lf 1144030864524427348) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713432342661) (lf 954858786567913518) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 7674647250169005228040) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3522841) (lf 1153035866567475262) (lf 13624270987)) (node (lf 105015105904783) (lf 1080943082923098128) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928820162629) (lf 1144046255204073568) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 801734195516096524) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422724115) (lf 3391829) (lf 3422724115) (lf 3422724115)) (node (lf 16443154597) (lf 138550008840236) (lf 16443154597) (lf 16443154597)) (node (lf 101553901350691461164236816) (lf 140751649538068) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192058031) (lf 7674692289463813898254) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 999886538786652302) (lf 878307490117713936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11658900736126696718380) (lf 139651802185806) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 8120901717) (lf 140752455172156) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461493) (lf 1153014974101405732) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074084997) (lf 141304358887615) (lf 7231970451485188653106) (lf 11074084997)) (node (lf 3020251149) (lf 112159850332176) (lf 3020251149) (lf 3020251149)) (node (lf 98531217785703672605851654) (lf 8855392017465150701620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 1153029265873731592) (lf 7852597349) (lf 7852597349))) (node (node (lf 43433863667727) (lf 3195179) (lf 1153051260133146692) (lf 43433863667727)) (node (lf 7583834159) (lf 138548666662936) (lf 7583834159) (lf 7583834159)) (node (lf 990906280989769924) (lf 1098994316682887176) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040943787) (lf 855787287454646284) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 3514795) (lf 117108257235077) (lf 117108257235077)) (node (lf 16577388723) (lf 109963242962996) (lf 16577388723) (lf 16577388723)) (node (lf 1728595) (lf 1062972118612672548) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 9002749779680795328532) (lf 1974385) (lf 1974385))) (node (node (lf 303139) (lf 12215148598) (lf 303139) (lf 303139)) (node (lf 69823350956079) (lf 6641611579735509680158) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007699) (lf 1098994321514725456) (lf 1007699) (lf 1007699)) (node (lf 17114783975) (lf 7674728330355460833316) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13355835527) (lf 141304291786944) (lf 9003074055346641010738) (lf 13355835527)) (node (lf 59926403915789) (lf 6420241635954756255760) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 900825485033406528) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1071934784021839884) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 3359031) (lf 1153055660595642472) (lf 96217938911367)) (node (lf 92487031301390908245950482) (lf 864774697781821464) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858267791) (lf 127557509644300) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873069) (lf 1098986069003108364) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671562903) (lf 3211631) (lf 10671562903) (lf 10671562903)) (node (lf 1581209) (lf 12214796342) (lf 1581209) (lf 1581209)) (node (lf 121510330671253) (lf 950373881993625642) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 8707718968091217477652) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15369347237) (lf 1597536) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 8855355976573503766558) (lf 12819292335) (lf 12819292335)) (node (lf 2056347) (lf 140753864745076) (lf 2056347) (lf 2056347)) (node (lf 16980599027) (lf 8707628905994274553894) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 548875) (lf 139105067245757) (lf 9003083055948826001446) (lf 548875)) (node (lf 1368229) (lf 900827140072210486) (lf 1368229) (lf 1368229)) (node (lf 565315) (lf 7822338316140471222316) (lf 565315) (lf 565315)) (node (lf 6510288977) (lf 8707601867903835865096) (lf 6510288977) (lf 6510288977))) (node (node (lf 110511187435657) (lf 3244301) (lf 9003056046445689634876) (lf 110511187435657)) (node (lf 4228243471) (lf 9371810759746200797200) (lf 4228243471) (lf 4228243471)) (node (lf 8560262142083443753096) (lf 1080973869248675912) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 140748494503948) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 139273) (lf 3424585) (lf 139273) (lf 139273)) (node (lf 64324987297813) (lf 139648580960286) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 950349691261059092) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 6936714440123032567822) (lf 1957999) (lf 1957999))) (node (node (lf 10671579283) (lf 3391869) (lf 10671579283) (lf 10671579283)) (node (lf 1126004373065121946) (lf 113263388508236) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 2023635) (lf 1004410481660166204) (lf 2023635) (lf 2023635)) (node (lf 68727597867123) (lf 7231871364596804927524) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 7158066364012550996100) (lf 9335178535360133824700) (lf 8707746001783609655338) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 83572547584016) (lf 11745468587) (lf 11745468587)) (node (lf 125908377247941) (lf 1135002771931463726) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 7231970428395444469768) (lf 1925351) (lf 1925351))) (node (node (lf 42334217674763) (lf 3195173) (lf 9003074061943710777406) (lf 42334217674763)) (node (lf 131404458746023) (lf 94568200896536) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 116007603634184) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 936842186350477324) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013707411) (lf 3359063) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 105564793733166) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178595529) (lf 950352990869733412) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773485263) (lf 7674728318260832927758) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 8191210140077751713934) (lf 10200834072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 138552693194836) (lf 12685058221) (lf 12685058221)) (node (lf 6510288921) (lf 1098994320306765886) (lf 6510288921) (lf 6510288921)) (node (lf 1135041812513849524) (lf 9002812838871671652388) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13221798021) (lf 9445881521099733975230) (lf 1153024870645727282) (lf 13221798021)) (node (lf 59926403964965) (lf 131951059927056) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503843527) (lf 9298239976024551850036) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 9002947931467330224136) (lf 7315693637) (lf 7315693637))) (node (node (lf 81605370723245044590043142) (lf 3178801) (lf 8781695128555888640080) (lf 81605370723245044590043142)) (node (lf 7583670289) (lf 7600770210677578252312) (lf 7583670289) (lf 7583670289)) (node (lf 1062970472298815684) (lf 122606552645644) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1941613) (lf 1062952873400696844) (lf 1941613) (lf 1941613))) (node (node (lf 954846693886673028) (lf 3260771) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16577388711) (lf 12080382004) (lf 16577388711) (lf 16577388711)) (node (lf 1990867) (lf 140752454975524) (lf 1990867) (lf 1990867)) (node (lf 62129856913489) (lf 6936741465019331723284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1351843) (lf 12885450816) (lf 1351843) (lf 1351843)) (node (lf 69823216672799) (lf 9371729702649489375262) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810643) (lf 1071984268823871592) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 8560226089090658467876) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1122313) (lf 3195139) (lf 7231979464182001549372) (lf 1122313)) (node (lf 130304812884139) (lf 774698307187736592) (lf 130304812884139) (lf 130304812884139)) (node (lf 128106595147973) (lf 8855355995265201438784) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 846758097832804364) (lf 7449944167) (lf 7449944167))) (node (node (lf 7600770206283894702214) (lf 3195197) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170899) (lf 9298077831044803428376) (lf 12148170899) (lf 12148170899)) (node (lf 131405532684431) (lf 17181597708) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091621) (lf 1071971067906097164) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282159251) (lf 3457393) (lf 12282159251) (lf 12282159251)) (node (lf 12819341467) (lf 112163071557696) (lf 12819341467) (lf 12819341467)) (node (lf 8117540287063797563540) (lf 1098994318964588586) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347153) (lf 8707745989688981749780) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 99517413499013) (lf 1597560) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 954849990474891294) (lf 17114325167) (lf 17114325167)) (node (lf 6510321741) (lf 846751500762972168) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 8707664934791293583398) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1204357) (lf 141304224719037) (lf 1153019372550635562) (lf 1204357)) (node (lf 1908903) (lf 107215269396544) (lf 1908903) (lf 1908903)) (node (lf 1663171) (lf 1080958476085887020) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 7674593206973476683784) (lf 942181) (lf 942181))) (node (node (lf 1138699) (lf 3162383) (lf 1153051259596275772) (lf 1138699)) (node (lf 25841409253391) (lf 7600977371862391160848) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 1135019264605683788) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642313) (lf 855775192826560524) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697059465) (lf 3457357) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148170901) (lf 105564659515436) (lf 12148170901) (lf 12148170901)) (node (lf 53331750395921) (lf 950362885400789012) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856700463) (lf 8781388847497343172622) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 35738221977645) (lf 13691191372) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826967) (lf 1062952873400885308) (lf 1826967) (lf 1826967)) (node (lf 66528306044981) (lf 8781397866791225835556) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 4630585349) (lf 14093884496544902398014) (lf 8707908131370195288106) (lf 4630585349)) (node (lf 15772000427) (lf 8855121781696298680336) (lf 15772000427) (lf 15772000427)) (node (lf 7822338331541218279556) (lf 9371765743541136310324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 8781496930589865377800) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017446539126980612) (lf 3326245) (lf 8560226106682844512324) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 105563317338136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082885) (lf 950362884595482632) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 1098971775351734284) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 116559910174766) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912724066449) (lf 1004406082002976804) (lf 114912724066449) (lf 114912724066449)) (node (lf 131407143362735) (lf 1153051256509267982) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 4362330129) (lf 10940039198) (lf 4362330129) (lf 4362330129)) (node (lf 139101174472877) (lf 16912449632) (lf 139101174472877) (lf 139101174472877)) (node (lf 14564368537) (lf 1071972722945146948) (lf 14564368537) (lf 14564368537)) (node (lf 2023543) (lf 7674692301558441803812) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 141304359002353) (lf 1153029268692303922) (lf 2617319431)) (node (lf 4094009381) (lf 6420178585559972954128) (lf 4094009381) (lf 4094009381)) (node (lf 1646665) (lf 9371810780636921724982) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1153051256106614792) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 3309873) (lf 1153051260938453072) (lf 87420906365063)) (node (lf 1369155862459154448) (lf 6641602569237720039448) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 100949364644900102929465414) (lf 122606955347980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 882809985133166604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 954862087250813060) (lf 3228009) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499317) (lf 139650057355316) (lf 1499317) (lf 1499317)) (node (lf 102762974726248130400632900) (lf 1062965521677123622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194665) (lf 7674647256766074994708) (lf 7584194665) (lf 7584194665))) (node (node (lf 1351717) (lf 13691543628) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 7527136360068471586846) (lf 12953575599) (lf 12953575599)) (node (lf 1827019) (lf 1071986467847127148) (lf 1827019) (lf 1827019)) (node (lf 1693419988264484952) (lf 1153035864822644772) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 9740205143287027277828) (lf 3285391) (lf 7674728343549600366652) (lf 9740205143287027277828)) (node (lf 129753983303844) (lf 9297942718657935556624) (lf 129753983303844) (lf 129753983303844)) (node (lf 128107132035269) (lf 954868680561950784) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 140747420631052) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600842271574514024582) (lf 3162431) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16308920467) (lf 95668115193886) (lf 16308920467) (lf 16308920467)) (node (lf 8781650092566125265038) (lf 950350790370050062) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091565) (lf 1071984262045827084) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6715326495144419672198) (lf 3277173) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16845873331) (lf 131954281152576) (lf 16845873331) (lf 16845873331)) (node (lf 778329) (lf 950363986925699122) (lf 778329) (lf 778329)) (node (lf 1153054011731837136) (lf 9002947938064399990804) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 30239724199943) (lf 17047249022) (lf 30239724199943) (lf 30239724199943)) (node (lf 140200551833759) (lf 1134993975838441502) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369933) (lf 1098953083653816328) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 8560136018197622521894) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204359) (lf 139104664527069) (lf 8707709972986590625834) (lf 1204359)) (node (lf 15637717129) (lf 927851487487967304) (lf 15637717129) (lf 15637717129)) (node (lf 97926681115941660810297348) (lf 7084369475098456277038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 7674611221371986198536) (lf 942187) (lf 942187))) (node (node (lf 5033271307) (lf 3277077) (lf 7674728344649111994430) (lf 5033271307)) (node (lf 61026049777679) (lf 8855364976076177129488) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634004080183119200394) (lf 1135023662652194900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196226605860044872) (lf 1062940778772611084) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13959831694) (lf 3490127) (lf 13959831694) (lf 13959831694)) (node (lf 12685058213) (lf 116559775957036) (lf 12685058213) (lf 12685058213)) (node (lf 62127843385361) (lf 1044951121959649300) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192090831) (lf 7674647253467540111374) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 86441664369572064459407374) (lf 3473791) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423172670715232300) (lf 13825212494) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 9076798002143725928598) (lf 1098994320172548156) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676543674628493180980) (lf 7010528450110397169700) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 2483200005) (lf 141304358985975) (lf 1153051258388316202) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 98965710602256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 9298023803242437673012) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 8560145008904202862600) (lf 1597603) (lf 1597603))) (node (node (lf 1171471) (lf 3260711) (lf 8707908145663846449220) (lf 1171471)) (node (lf 4362461229) (lf 116558433779736) (lf 4362461229) (lf 4362461229)) (node (lf 130306155323589) (lf 936823495659749384) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 1044932977064558604) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182981059645083369476) (lf 3408225) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437512784544503480342) (lf 138550143057966) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 941365585509941392) (lf 950373881590972452) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8855513644349823500462) (lf 6936714443421567451156) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6509764625) (lf 11678277678) (lf 6509764625) (lf 6509764625)) (node (lf 35738356211759) (lf 139654083887216) (lf 35738356211759) (lf 35738356211759)) (node (lf 761939) (lf 1044951125986181200) (lf 761939) (lf 761939)) (node (lf 8121147447) (lf 9002857874867945439268) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 9597689991) (lf 141304291885296) (lf 8707908135768241799218) (lf 9597689991)) (node (lf 7315365933) (lf 7600770206279531741200) (lf 7315365933) (lf 7315365933)) (node (lf 57729796874311) (lf 1144014369366736950) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 747675606019325964) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124972175) (lf 3277107) (lf 9003074085033454960744) (lf 113810124972175)) (node (lf 1466419) (lf 9371765728147973521432) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 116011227922444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016382146554406048989228) (lf 140750239547404) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3691192343) (lf 3195245) (lf 3691192343) (lf 3691192343)) (node (lf 1499289) (lf 113261912113206) (lf 1499289) (lf 1499289)) (node (lf 134704738771141) (lf 950362886877184042) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 7674692292762348781588) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10773348927598900822020) (lf 13826023502) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140200686117047) (lf 7600959365160463040542) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056403) (lf 1099009165123027054) (lf 2056403) (lf 2056403)) (node (lf 8389615723) (lf 1153051257985663012) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 110511187370119) (lf 3547567) (lf 1153029269363392572) (lf 110511187370119)) (node (lf 1433647) (lf 7527082309176361648144) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 9372026958916594040896) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 846766893925957644) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973577) (lf 3227973) (lf 1140973577) (lf 1140973577)) (node (lf 33538661834773) (lf 109961766567966) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750412365) (lf 950363984509779982) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307497500845) (lf 140753326931980) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573011789929414664) (lf 3424633) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819259547) (lf 112163608428616) (lf 12819259547) (lf 12819259547)) (node (lf 974871) (lf 1062965522482430002) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 9003074038853966594068) (lf 7852679219) (lf 7852679219))) (node (node (lf 10847144912192639614982) (lf 1134996726899245086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592317) (lf 7527082324569524437036) (lf 4362592317) (lf 4362592317)) (node (lf 138553297895628) (lf 1152999579059339272) (lf 138553297895628) (lf 138553297895628)) (node (lf 14020088513050675347516) (lf 8560172046994641551398) (lf 14020088513050675347516) (lf 14020088513050675347516)))))))
set_option maxRecDepth 524288 in
private def p36858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x393c12f86b5081e1dfc718862306da252c71e8871066a22ec0fd46d385f60874724820f1c2e19d445588ef1c4e07b40258df31c02098412e8307024e392c7188e4f10420db471e83350f5a07ec3be88bf22d60baa002c2fb232a09041078e17115623bc71381cf0d8e08fc15582a91bfa38f402c833503f222e445d886d10e223ec4a9886f11b6252c00281f30062013c0258df31c8a380404c840f024e0042002c21d1c92083c70b867511de389c32186650cd619a47258e451c9e1d5c207877f0d36188c17587990da6001421051958482073c00a81f3229737cc33282611c9522ae0e7827f11560904107914b1c2d22ae4778e271156083c89848d58dbe1284257911b1c8922ae13f82fb039e465471e820f043a385c146828b1c9a37f436380a5047e0db40f38e3105fe0c047008e4f233209b40e2cdf31c62392465e8cc11c9622ac3ab8405038922ae20483db07b2048c3bd873d01da18c43428063232e1ec20e2ce51108e0da41fd81790332042c16e81c511aa25a44555199a32a38f417d8cbd19820db471882ff1c02083c10e835f06960d340258e17051a0a2c7268dfd02ae465e2b1856b0b3e122420a806709de1a1c22a5195851246261078e1691df0bec0e788ef1c02012c8c481f30c5246548784bfb97f6387a8cac12f05f6440a8c8c6b7045146264778e01025e012c17d81cf0482462470f820f043a45e470b91311c920ccc8ba867521e2231446388c90c6218d431d877d0f0a1fcc436887110e6393c46788bb129a191c0fe91430016014c6fe8623005e1ae435b81971c9a392c1388e31071e0acc8c89193880a0b528c8c7470e7a211c728518f8d7a1afc2f4518d8d761cf28bcd1791c3d46264778e0104da392c1358e31048204bc02581cf06fa08d471e83ff231218ec0178053041e087470b8e49051219d43ab81fd05aa462e45c8989119d4626097804b05f6073c878910386be0532477c2fb2206387c8c4824104d609b40f38e311c960c34727820f043a1e1470b8e490eae0df471e828907fe0b54468887111de0e8c3fb87aca3130bec8c2837d06e638f4718830d07fe393c8c0835b162d46166f9825d17f5440e8819145848e37ca881d17b0666440c10e8e49044a083c89891850cca19ac8a28e4b1c8a12bc6f95187919e0b5a8c2c2fb2302393c1868e31039e07cc00b8031009e0be46f98e450c6a454425084af1c961c2c40d8e50a303073c334878503e6005c17c5103844a0bec12081e7041e087470b91311c9219d48c08e4b0d6e19143ab8229118a21b44a9895d0d36440c3fb87951c9e460e3c287aca3030bec1388e31061a393c3c287ad22ff204c728517d902e1eb28bdc22522f3083c10e8e172262392433a81fb22ef22ec43888c722eb37cc8b9c09d048e089a8b8c8bb22df262c463516d824e0b8a8b5c87711bd45a60fd9167a2b60b8a8b2c09d04a20e7c113915d11d9458e8ae888aa2c3104c027866b0871457e42388669143104c027866b087521e643c88a0a2bb2624462515b917645664c588da899f007411f44c9899e174426451578932132a8aac5b90919454e4b188939276224a604c88f11ff25e447f496192c22ffe4bc88b0940f194401f81e0940b2ffc50383031c1a07cc10e820f140a39225fdc3731c6128260528691140e07cc3138665047e392c15587570eea304a502cbfb1c2e1a445048e3d04fe281401881ed1be61c348a88e1f055639343a88c130eea1de4360870b1036217471883ff1811454604e914d229f21b44628226a29b222c05d4a09a29e19d4348827f140a453470f8df30e1a02741598e4d0d721d441158c13118e1de443884091176302450481faa29f0c7c1b08e31080a3022504c20f1c2e19d45fd8a091c4e0dac2028e309413453470f827f17fe28145038a0905c245140f9804f1be61c34722809d056619241138e4d11921ae4439894d0c454536153870c97f7385c5038bfb229744c48a4c28b051a37f47269147814a1b1c11f51458c86199472586b70eae08a4535c6df118a26244ae470d9be637f408e80fd14d51c2638486270e19450e0e58059052e07f2454c9991151450633e86b081eb197435840f381e6007407a513f8f0a0c6c3d8513d9c1a38c41848e00a277015c33a81fca27302ac2f451378c821c9438351358d121aec3a25133930624464b88910a263385c1408e1ea25f1824886512d854a44a2895c47b08de167a894c6c70e7d449e66f8ce10b3d1b26364823ea24b0e44891c7f50fe61902890d101035e447e0c8802ea23b112c226820c891f19d40ff4489891e161c244511b882615ac333843c908b211443351198d8a1b0c2f45117927e1a864c889268d3f1a84309869ea22b064405644b3892612ca41fc60b0b3e20fc2f4487d90fa247a889c6090892125429484f2a22308bc15d510f8fd608bc1d9838ea21b112427b510b8fe22142884c7eb105d441e24a84c48e87182c3e487f110aa0aac1c747418e8618bc3a051058d9617a21c5c8fd131624821c4c38b0bce0e22881c6b70db944060b6818f035d43fe158820ca1fb196c35850fb8dd21bec32050f98dd61bf432050f7832606a287ac5b30fa516f6046818a8aef15242bb85bd0ab543ce31c8627009607ca14dc1cb053608a2878c12f05f143be0e381dc9be343bc01d80351be143be74180331c15) (ReplayFast.packedGroup 6 0x72c0fe800b10dd226e44d88df83c604f489880051655236e31a873c91b319d410e8e48913704f40f69131000a2fe48bd8df3027a387c0e58005080a4592435c86b002121de1518065047e18bc106448f81fa0b4a1d0cdf303da00146fe811d01fa29a2171c1950719071645c8989119e0b4a09ec20f1c2e04f4713831505c6071443b826d091d0716117813d1c4e0c540e242e3827a389c18a821d1c92083c70b8675039207b400286c7113637f402c828b03fa22e443688cf11da0b8c1548e3d045e0dcc71883ff05aa0e843a387570fee392c466c6650e09226e18a820f1c2e0014155837d1be638f41448123021629ca247c21d1c92392c3ab820f1c2e00147268775051a306a171cdf3000a37f408e80fd051629ca09ec20f1c2e123c386821d1c9219d409e886d1172080443b826d04d638c417183351c7a23343bd889a91ab25e447848cd9be600142048123080a042c53e489b843a39241078e17091e1c3433a813d10da22e4100887704da392c3ab800516a121de0f68005039e45245fc413d891e1c3409e81c48e1b083c70b81c9000a0c9c1928e4f1c021dfc09382e8838b07b40028b12827b25d41078e1705c60cd471e8333091e087472481c903da00140f381e504d609b40f18e311c9637cc3ab8645027a3804386827f05160a3411a82371bfa39340e28e4f0efe1fec174879f024a154c0aa42e3891e0874724820f1c2e19d40e481ed000a073c172916d05c6185c30f877f1c020024727804b065e07fc33481f3117209b44368e4b1be625743ab88d4891f0874724820f1c2e19d40e488db10e222ec2478e3d05120cd40fd448f841e385c10e8e490cea236c43888bb0402072443b833303f6123c145805307d237f4052812301d921de1078e17043a392433a88db10e222ec10088d910da25744a981ed000a073c43b828b051a0db46fe8e4d1c620294363823f03ce09b40f18e4b1be61d5c322869d08ae04f470088cd1c9e1fec37084a1095e4584722413d91da226c0938039027a0e7c0bc83fd06d121de1078e17043a392433a88db10e222ec10088d910da07b400288771c9e0c9c5fc836d04da38c472587570e1921de1078e1711b621c445d81c9043a392433a81fd00b237f4052800b0402237c43b894f11b221b447681ed000a073c323877f0c461acc11f826b04da38c472587fb074908060e4827f03f607f419a80591c7a0a9c6fe41eda29607b4718825d1be507b612081cf03da00c48c841ed83da08046f95167839e464216dd18b05b5227620786530aaa1082100c2412326380400281cf048e387c36091791c9e0cb441091950e16461411f84a11c4e09fc1b681cd024e38f4100889d01fa37f415582a31c9a385c33b833522d122768c98e01065a001444e4201839a09fc00380991bfa0aac1518e4d1c2e19dc19a91670401227609381cd016a2274445855310da1ecc46c877d05d1464e0e7804b065607ca8bcc241039e45e48c8c31f03e5227609f80b5113a25e444751898b6a15c28bfc4c3097617a28bcc2471c3e001402791851c8a389c2aa81cd0efe45e28bdc31f1c6145e6093813f05d2226c8b5c98911b1229e1ff839e90ff21fc45351518bc6132a8a2c8dd12f22322535c6b50cde1b74311895d13122522418c8d910da23b41d248299052174c4184a09821602ca502c413087925de035859e92cb25a44bb42e18d6e072c04e84af05c1254644688ef93162342170ca6b0455001617080049157188c45d898b129521ee70f820f043a385c8988e490cea07ec8b8822a8c4321ec4b242eb931222e2170c1c9231107b672582611be5001645588ef1c4e0bec107821d1c2e392433a800503da079c0f282eb04d609b47188e4b05fe0c0432287571c02393c17089510016103c31081fd1c8a22e488d886d0942257436f42e18c3e0b840fd88b910da233c4ae82d507321b724a8c21d1c92392c3ab8e31041e385c33a895103f622e4436870c92a308747248e4b0eae1914718820f1c2e19d419983351c7a1c3443688b91292188c35986b51c9a23340fe80591bf9233610e80a5054e0712386c8cf23250bae002821d1c92083c70b8675115623bc7138e1f22f245d417088c710e222ec0fe800b05d6392c322886e85d7083c70b821d1c9219d445581ed1c3e45d44638871117607f4005800700022324439894d118a21b44778e2722f20b840f281e7000a0bec1388e311be60bfc1808e011c9e0bac722911b0ad61c043da42eb9116192431186b30d723934175870d021602da386c4a122fe1c0a175c7611ca107b6002821d1c92083c70b8675115623bc71382fb0e1a00c402781ed009637cc7228e01081e192417f83071c62393c1758e1f22f645cc8a882e11192128425788731c96253441086230d661c2a175c1271c8a19242078675119a1b04410870b06da128471e833503f622e445d886d10e223ec46d842105d6154c3be87b0919b39146f98e4b099212bc502470d800a0874724820f1c2e19d445588ef1c4e0bec0e781f30c86199433586691c963914727840f0efe21bc3868e1e917f21cc45e470d839e07cc3358e450cca392c6f984c9095e2824386486fa3221adc46686d38c4621ec4a84005800a451470f400584820874724820f1c2e19d445588ef1c4e0bec0e780051c9a1b4c0f986430cca19ac3348e4b1c8a)) (q (ReplayFast.packedGroup 6 0x95c5fe8751042e39225e3c34303aa00147068bc71136083410b86891c92393432587511836387c1b9837d1c6238f412b829117f9306e0ea80051c1a071c12182870d7208a446489791162076c0ee82fb007e43c4700489b868607540028e0d003e019417c8dfd062638c444d88ad115e26244c588c511a2306c70f82850142253260dc0051c1a095c1be8e3d051e0ffc16980fd1be52f1e1a181d5197a330431882f70f0e1e14178820d1c9e004c035806900ca167c6fe8a731c3e0dcc1be838505c238f40d7828f033a2f1a539c0051c1a19540e382850486028411388c912f222c40ed830f1c02061c0a6400f8d7219bc007429b800a3834121834303aa226c4568989118a29cc0508dfd21fe0ab47268e3d0d720a6a5fec89b07fe22bc47782d494e700144a68e0c87a7385c1e9913105120df471e43d3800a38340e383d3131222b444d8e3114e629f45fdc95703b92fe61ba85e894fb0c4c0028e0d0caa393c3c28a7c94e70014706824314e529f60028e0d0c86194472588210f59226e0028e0d038e0e5412b88d91c9e0c643c2889b1c9619440ed81dd227a010c72286670ad61ec244dc1d50f0a226c18c80051c1a071c65e8cc10cc229f40ec81dd227a195c32590f11c8a39241a38413009a15ac895843a94fb00147068957807637ca46cc1c70caa0c2c0ed43d39c2e0f4c4ab82fb062e0c4c46c8e3092eb211c430495d8d6a1b7247bc09901fa02ca46cc0051c1a071c12b8e01007e0764458897911e2385c534895d1c3d0f4e47b88c51172001470681c7066623641a081f90cda184c30c86771c7a000400380591c9a37f44ba81dd045622bc70f898b0d8e0aac46883731c620ffc16a83d30e8e20cc39e4975800a25d47064a7386e6387a4abce1703aa0014706895705f21e147278975000a383432a81c714d2387c1be83731c7a38c41ff830b03b622bc4c588d110f60b4a534c8c5117208a41138619000e07f24aec37d114e38f24abc8c5025e255c0028e0d12ba25d612b824317f525760028e0d1c0200fc0e382291c3e0df41b98e3d1c6244f41ff894f03b1255e0028e0d025e380401f88c51172385c0e386150c3207f4003894d1c3e0df41b98e3d1c6244f412b83ff03be253e458897911e20e7a4a6c1c70486089a46fc7470e0523660028e0d038e0ccc1a181fb1c2d226e18c834502620be2439c5b50b3d21c6026856b02a921b641087b48743013488d42e185f607440028e0d1c6244f417e830b1c4e393c1a1878521e100161078004801f08ac007862283db25e44ab413d8d761c12005c197032a00ba002c0051c6210140028e3103da04f470f8e172262087472486750742223443688cf05a60b543a88e4d1be6226c07e88711bfa0acc71e400583da002c18a800505c221cc46c8bfc85c307b409e8e1f1c2e44c410e8e490cea0e84446886d12ba254c1388e4b1be61d5c32282e10d3a1b7c722845709424582439c00b06d6100c71e43a180160c5409e91311c3e07b400286b30d6e1ae47258e4d0cca21cc5fc83a11be638f43868e311ca2206c3b0870491b3102c728470d83961c32439c13d1c3e1ae472686b71c96385c10e8e490cea44c41388e311be6226c4388e3d056637f44a7914290e304f48988e1f03960014386c3ff22c9002e70b821d1c9219d409e91311c3e072c0028e2711b2231c464887110e622ec46e81fd0012002c30f82e88017385c713813d1c3e072c898821d1c9219d446c88c710e222ec0fd83351c7a450c6fe88c510da233c0f6800b11be0acc726875110f60b5a005c8d9119221cc46e813d226207b4002800b0e1a2fe2005ce17027a387c0e59131043a392433a88d9118e21c445d81fb066a38f48a18dfd03fa014c4b388c510da233c00581ed056639343a882d70e3603e426883ed01dd236670b821d1c9219d409e91311c3e07b400288d8874304f470f86b90742393246cc1cb0452089c30f8007001a07f48ad82e887430acc1d0488d839622e446281fd000e08aa43dc10b1be521be4c5888c801721ec4378e270016009400a813d2262385c70f81cb039e087418a8e4903e619d431481fb06660be243dc86f1c4e002c04b8015027a44c470f81cb03da073c45d8871118e08ac35b8e4b0cca0c540f9486f812e04f48988e1f039607b443788bb10e2231c113486f812e21ec005889b002a04f48988e171c3e072c0f68005039e07ec0fe9143066a00246fe8e3d0566393435c822b119221cc46e82e90e1a1dfc0f986691c9d002e70b88d9027a44c40058e2710de232443988dd118e21c445d88c510da254c44d8e171c3e072c0028cbf197607ec0fe9143066a0ce419b800900ba37f471e821d05663924726875105d2185c3bf869d0d3616c42c087d3125e26644bd486f827a387c0e59174801704f4437800b04f110f646488bf2285002e43d886f03c6079c44d80970052009400a813d2262385c70f81cb03da073c65e8cc1129e07ec0fe91430666002c6fe82f9014e028c3f9838f0c6a1df43c285e9044e0acc72788c91c9a21cc35c894d0c46191c3298e491c8a45fc8b0843d0d5e17ec381494f827a387c0e5917690f7236470b486f812e009409e91311c3e072c0f682711c961adc11588c710e222ec437833310f521be1388e4b03c604f48988e171c3e07b40e782f90efa1e14727864d11b2) (q (ReplayFast.packedGroup 6 0x57c19f44298a961e9421452338f4a1e848ad52318dc6474a8a7c60d229d48be20c86cf099148b64958994921b2434235522ba3c61f52914c0d101ae00ba912c5ad2449489e3df87d2a44b451c40052238fd21f9c32052218baa179c417490f9302243a90fc6ef0dc6190290ec53b2411486e0b3808f03154866396910ca42f1f5c4bd8997933218144cb883691bb25e446e521582ce183406e8121034e01e4040818f223d45d63ae84d70d9e45d28cac60d089214c48ca52138f7e1f5a48fc5b7123d4436306910ca4231254265510d81d644322acc5490ab1483e24984b4a4171fac905491f8f52247a906c6590c8115c62a585fb0ae1482e1f79200853b182c14e519f8892467a904c08f0245481e24392058b36062a495c947125524664cc8918a27b074c89e52018c164802901c535099145ee2a5917a90f7152c43d520190ae1cac428496f92e225ba8ffc5fd0dea209a2b6c5fd104d10a6214856ca313152c2fd87a923111d0e3e48743232d22361f8860b111946fe306888ca1ef183487b491f8a9617ec8df48e98bfa20b241ec60511d623a44a38981123e267426d85c9107947f637a85fd105d47ee16f8225072147ae2a591bea28f1f4c4c7d1eb131d1d0e3f883eb032647dc1c78743228d47e68f187d2a3ef18340b98193035d47d62fd882ea3e712542f451f18bca13328f7c143005d47b63958868a3d726444be51cf8c1621648e751e98ba617541c651e78a921e4c2ad48c78c1a231a14ec3eb053947962db9190a3c71a844be51e1810201e401751df8f321f4a8eec7bb1179476e3ee8cba91cf266447351d98e62474a8ebce4512f54756220892f933224bc2c051d38f861f1c32045718b6e15c28e8c99f123b25c448e51cf8fca213a8e6c7a90bf620aa8e5c2df02be0cea8e4c7950fa5471e1ed91c5875a10328e1c167235d470630683f121ed46fe0a48570a37b16c48ddc6970fad46e62d5851b0c2146de06f9112a36b153c2f451b38a6613da8d0c3ad234146be30691aea36316542ce91af87b243da8d6c5e7105546ae1858fb0a3530cec8d3c98111d146964a088a5930222928d1c991131e200a8d0c7eb1055467e39484f0a33b182c1f2884f0bce06a28cdc7ef0fda19028ccc54f0fda1e2a8cbc60b0fe20fc442a519581be13ca8c8c54b0bf215c28c2c54b0ae145ee211856ca2f314b424a84c6a2ef19643825175892213328b6c54b0ad925164a3894485431aec3af82a0a2d31cc439a8640a2b71c74391864087bb18341ee81730351453e0c880d1034d44f6360823e9c9724f4722c999132d385e3f58e018bfa1bd44164dfd8c0a1f041e188369983064c30690f7071a05b40b982f8997718143e083cf106d2fee3e083c3117929a6224848c924f26444c7490d924e264448648c787d205cc87b48bd8c0a1f744588837131e26444cd48b9928a251c4c248b18fba2002446c16721ed21ee2fc84230add21b603988b913122202346c68d0d16167a170c6c70e790a763f887c9109d08060028e0d040209646f9420190f6080471e8403040238f413f800f1c4e001470681c705c237f414e8e1705620a8c7268e1f0d7208a4463898b11a20b4a14ec33505a6234c4bc829d11190b861008e3d04fe003c71380051c1a071c1708e17066a0164169918b03f10b860078e27000a38340e38e51117a25e4458886d05f60c0c18282e11c02393c40b89571c8a077632b804303b9255e333856b0f6922f613f88d305a521b6458895685431964383429d8c26071c45e81fa8403003c71380051c1a071c1008e1705420abc1568e1f1c9a37f4121829d119225e4458895705f60c0c18282fd1c02393c7188cbb0c86195c3288e451c9615ac436488d838e22c445e81dd000207e2100c2011c3e00147068243227a38c41b8836f0402387c13f800f1c4e001470681c7111a29a418183051312380472788ad19822fea89ec2011c3e003c71380051c1a0bf4125888d8402387c0028e0d12ae44f44568dfd13120acc4468e4c8403003c71380051c1a0aa47268677040222e44c488ad22b6095c8a7515b801e389c0028e0d12ae0bf48a7c36d1c61255e0028e0d038e255c0ec48ef91de22ba88dc8210cc21c2a660c0051c1a32f4660911aa2971a2439e48d591aa22c288dc6570ca23914725804d22fe446a267c6890d8e133c106488d8d7222328a4c6bb04f50a7635c829d014208aa89ec059052e071c89e81fd0c2618640ed8bfd197d44f60e388b9117626244c588ad118e076c30a8cbe81db03b4898c0630b3d23ce4b488f29c9319f439e4cbf81420a5c115488d853219dc4464c1b881e12bc2104bfda2ba22b25e3c1d506321e1417c49039276240a53ec2eb115929ce225848c94d720841dd495d95f22acc0da8b4e929b19fc32048c58e92257244dc74914d50f4e226802e8537103c2aa841e801f001470681c707a60d0c5e3827f17fa387c121889b14e60a6c7188217062629f47248c1b0efa32ec4568989118a25244a6800f014239341588dfc9977001470681c717f5306e0028e0d048609fc0ea81c721e2306c7008e4d007e0ac40ee8dfd115a02848a74a73800a383431886890d063934724864b1835226e65e8cc10026007c035806900ca226c6fe87870f0a0bc42cf8a731c9d2ff61e98bc704fe001470682a505420dcc7268e3d1c62) (ReplayFast.packedGroup 6 0x234299bc4490a5e123299ac72b10a54cce3958850932f265c49e41578bfa1bd4262415182ae005c0a85331a58a1372997c7930fa549be2d2926ea65b02940174877814a21da995c0eb09f14ca62748542a64f1b1c152823e919b1b0446653258f0a1ec2991c4170bd14c860378488a63f1cac713445b88b61f5298ec72909e14c6e33e865b0c814c668cd884ca62f1eec3e953158d4e1ab432053138cc24c4635d8640a61f1fc41c6530d85621cfa985c7dd0f761ff43e7874910694c26604841ca60f08ec1c7530585be07d419e5303920a22da980d18522da209c0a392ff8cc610e297ec19101ca069a95ece45257a20e405f83bd03594bee22a859ea45748ac2ab52f98f9e4bde4858984a5eb196c87e92f38c621eb2978c49909994bbe06b8118a5db1e0c3d652eb8dea1bbc21c52e98a564842973c7f110a94b962cc848ca5c7112427852e180fa05a40c552df8b9212d28bac931121e45d296ec2ab225148c63779230a5b716242ce818aa5b31bd429c877aa5af179426552d588824482936c5ed0b46143c20d926ca5a7036c01740e7835e038e07180e7005d4b460328938a59f037c09052cda55a20ba883c52b220d4b2e17a878aa4cb1f0493252c98a7605d2963c66b14094b1648e8942a58713fc89052c18a6e047295fc4490a814af672289190fba1c4c41a857d09b94aee35d8706a57310643c6916ca56f0fdc0d452b58dea14d426285e3105d4ace48e899f10754ac68fc855aa55f16740d452ad8bc61332955c2090f961a3a954c7c907ee215204ac05f01294a763ee87bb25394a9e1f892a2a54b007c0a652a38fe2213a950d2230bd14a7e38a8838a53b1c4c41a529b8092132294cc427090d43ee87d9297892e131294ac5c910694a4e11c838ea523022c2158486a4eb1eec3ee8581121626744c9898524e94a3e3ee928d8f7620d2945c3870bd14a2665d91d721e924262a4848d091210fc20c89090d42155a943c02502994a168e9884ca5071eec41b5281a23213b424f527f889213ca93ec499098d49ee22084d88d371a6c4998954a4f3012421b52778cc21c120bac091024505be0ba816ea4eb20d43e787fd0e1e1a443678774a22f445c2ab5273902217a2938c9310fad49be20d85590962245c49452538bda1e64929526d8ab21a84935c93f0c2124362f9841b121a156243ec4d70eba21f44b9526982da00ba933c7bb24cb1f7441b52638326069a930c6670871478e8f18556a4bf1254278525d888213723dac71709b91ebe3da86290f5d496e87788ef05b94966220849309b1495e32590eea4ab17b43c992538c22445c2ad525182da04d2927c6890419489605f84d8a38f1f244275175a2ea1f3a8d9c79321e9467e027866b03e545d62be846aa2e71a5c3ec51658fca213289bd2331099448624984d6a1ff013421c4cbf892a13ca60dc715079a20ea503c4b90bd1266645a8991912602f24c0c9810ef1262e02280490add05be0b7802e9227246448949898c0645d24c0c6bb226d25fe2f8922492f3072c8b249718c1a4482386c2830e1925a6297919e92bf18248d9495b90b2471a43bc1d310ed231632288c49297072465f49498c9e306a267c1d3099d251e0e591729277071c50341f9839207e249cc1d121fd0b9e0e682e685cb073417242e9839a0ba20fec1c903f907ee0e481fa8457072c11542278396089a116c1cb045908a60e58228883b103c20e441f881e107a210c40f084115762a4855c83b7071c0ed41e1838e078226cc60309b1156e2a4855a8aaf15242ab46118c02184241bc605106d067e303819e9073181441c48358c0a20d226fc60309bd137630184dc89af180c26b44db8c06136a0efc1c703bd07660e381d89217251c485488592f22212499c98b126523f64c588fc915f262c45749379316257a48bc971122d16064c08580926326044bf48e59302239248ac9911229238e4c888e291f32664498487591f221d249ac8f912b5241647c8904888f24ec22349239276248a44cc93b1131221e49d8886913f25a444f46239312188a435c98910d5225e4c488968c47252431149339296188a2e6c9390b9924c649b85cc8b0324cc2c0490b926a1602484c9310b01111e4848446920f241c22348759216111a008c8750021493633a81ff839207fa8dcc601237145f632d917ca4970c643c28131068a0be28bdc5b50bf245ea90dc167035120ee302883aa1eb1efc87a44298bf610a290cc5b9243548062979218a3031f94900489d8082227289fc669227d44b618d9180a23b074488e510b8d1244b2364c1d30d91389e305910a83e7073c0f94435882610d221dc41308751e2e2a7878a826b154409a420d83a208322bac54b0ae915be2a5856e8ae7152c2b9449f882e127a21bc413086d10e6209843889e718242794455882a115211fc1d3047d13d630484f489e3182427844f78c1213da27cc60909f121563058854909b182c42648518c162142706c0051c19003e0078e2685f3075417c50f183aa43c20d6c60d0359069e30681a6835318340d4484f8c16213a429c60b10a547de1f491f6a3331f0c8cc51018c1a4402924c165031506be30681aea48f112c2cf5245889214c42465243892612c2920d14f005d48fe06e923d83260fb40d5c60d035548ee8eb87d2a47314dc24352378be21f743dd9224a46b)))) (q (q (ReplayFast.packedGroup 6 0x17b41b0845b06b605ec2ab86a112fa43d45a1417b8f260d8423087af269205ec99d8f870afe18020bdc793273e16bc2f6861106c211843d7845b027205ec0be86012702396c3248463042a086c8088fe30cea077c93ac69d126a22da300c793273e06fc2d785ed0c221524300845b06c2216c20c84fb16ae28fc7c1927508b22d1a9cfc36108b64e7a9d6c361273f0d9c559446188b60d9c1b0846115654e161068222a4d70eb49c244b3883617b4259891524d5118622d836108c22d3a9c1c3d903260e329b3c19303554c7e2c5859b09152b7e29b848888c30d8422d8b5308b60d841ad8b4302be116c1b0846116ae06d40df8ade98bb114406d84f295bf1efc22d836115f228fc41ec7eb075a064c1ec81ab071a103405f80dd01be0b7c42e8b2b169620f45a8446188c224e642c91c488c30f940da8af888b70d9c1ad845b1272118462e936715be4c7c1b3893908c2317422d8adf26ce1e6409d81bf036a3d341ad938316d22bec5b58a4124aa064c0d5939f10b6037c5b2850916bd4e0e2f6855b0d4225f487a531f8f3217b409d855b0d4225f47a690f526b21edc8e78b6a95bf4d9c22d8c5d0bda24e43cc836708c20d841ad93830f5e4eb456f8ab5158e42d43e98985128a18442068395246e4e9c5648759273e2b0c98f8aac95bf1edc9518adea75b4e0c22d8c5d0bda24e43cc854906ce11841ad8ab50f7e1f4c4bd897d130a391435089450aae18449d68115145d4eb620c8367158e0d6c55a8601275a2b0c42d8f8315922ae48ed8459155a242c0ac91aea75b13ec28d817515714e0e9b3845b18ba17b449c879906ce11841ad83ad156a1efc3e9897b130a22a44738e45128a18444ad8ac9081a217456185150a12148428d8abb157a28bc55c8495232a2ab40b09382a71b06e4517536788b6317449c879906ce11841ec83db26ce04ec0da8f4d161d4d9e1ed893918ba1e641b3846106b62b7c55a83db15921f4c4bd8e4511ce22a41eb83d9077a20ec41b85cb155a2ac40b0819f053e0cfa94cc6350f613e0e04893669e9b1eec9ac4c5d86ce116c62e8abf036a0f645824c5d86b624e47a68c5d08b60d9c5b08abf036a06fc0af8b0514963e0c4ad8bb09f071fac1d68193081a0e340d5885d05be02fc06e80df17562cdc5ce883d8e2a0f34284883d06753dae42e8e0098bb1edc8e78c5c9e9b116c5d7893906ce11841ad85f10f2a2d844f189e1157e06d40df90f5160a292c4c281931ed206a40d580df01a225142c5859b02e22e7401786110a0a020c27d84ff17064a645c84939975a116c9a48367271a24e47a68bc09ed3063c0b681a89e9b0eb43f58367158a0d6c5b389ed06c206fc528895b036a2c2c0c983d9198206ac31886351786037406f8b3d17461d141e687191ed124e61b38ac506b64e3422d934906c21fdc3cd87af036a06fc5858a51032646bc1ec817103563dac06e8b3d05120a447a68f830d1224e29aec7c106754a26180833a88b72ed45d4836708c20d6c3cc93ab0276116c9d68b63160e1efc4ad8bb925121a844be935ca513156c2e19288a75f4c0c20e53ad86b64eb45b14e058a76048a22dc35b16c64eac09d879906ce11849a483610f7e057c9d689e713ca064c8d891af07b24ea43f583ad035605c48e78cc1071a0e3c5dc8785014a18147b5802f08b60f345c28b3901160374702810f14994eb63df93ab02764cec5db5251831e49429d5c36715814ea60b691aea74f1f4c4c78804a74b08bc13c53a38bfa1c0441653a18d3a01cc4438958a73f1fc48d8884ea73b063c2f4539b89d215029ccc4ff272f124c26d53958dee20b298fc3cb263e2ac29c9c22f07114e463f5838ca71f065417c538d975a04ec562538b8f120be2934c17124d14e261ec83ab08194e1e06e81aaa70b0f64206538386b60d9c55a83cf19760cfc41d85cb03ea1c3c38a819f156202fc1eb82bca703439c0be82211cb54dfe3df87bb16d54df61f080dd03594dee2c4858b23394bde97b87d6a6f317542e983e5255e4dde1f2884ea3ab180c8ea53758dee20a29b9c0eb03554dc631a8706a6df127c2f4536d9e0a09647f1536ba1b641741828fd6a6d32ffc44753678d5e14ec2444c458f2a1e4c62253658dee09f24c3c9870486096412b8ea8a5f31f9c3d84987930e39ec12e8f9c930f091c1228e7e925b090c12c8eb690ff18c43d847d5809611fe33481f288c316b423f445b8a92116c492892d0d4224bc43f897d02fe11843ea48a3817e067a2bbc04d14091576070812088bb20ec8eb87d688b715242bb855d08ba05fc451887f125e261c22d445d88ba119c97c53638f824d8641d8af19c96184223fc5a70b662bc2239c47f08e6167a340c6810cfe167a9afc5ed0ab54d763e990f50b4e2bc20e5c1cb0486077246ac8d503b54d060ed83a791aa0e9a8d5d34126ba46ac827535d86020c147e053419fc64d0484e5321a64205fa9adc7c1132f265c30853598bda4ac29abc41b0ab148b691688b0a6ab1e549a9c7dd247620da62ec7bb0f7e31729a8c7d3269f22e43084adf8f761efc56f534d8f761efc62f534b871a1b241c4534986ce0d840a85347873a1b6c84a534581420a1411353439a9e369c17e8d86a6830bf4836533f87ae4cf6117838e846f08dc320533b8b4e1e4c2fa92b0a673162c0d451a98f8246a44ce516fa2de) (q (ReplayFast.packedGroup 6 0x5022a07c64b24ea5032986c6bb0d121d8c274930ca81b00ec877540b88f24582a04c6b9050e0b5c8b7d16f0455501e344841303a64c9c9118015015202ac9e885e8a8030164a005405855608faa01c2d712a202daa00c67523170a2c16b918b03f94ffe30986190dbd22264828888a7fb0274140822aa70f0f849c353fb8e3220e29fcc4410a0a13621a8c59d109a213c34482af06a208329fbc78505f143f631890fc991b323464385051925320e28a8c82a7eb14042838c849907142428d8c82991b13fc2878c8ca7e71aec38153f1822e15129f7c725089e13c29f6c5f9092a14ac378842f098903960729114a54317f495053eb88fa1974024843a9ee709047af8f7304e23d0c739803b24ad4fa62d585050c214f9e09680a3005d4f962d593e38be2184244dc64511354f8603293c2a2eb16c434b9174a7bf4b1426b53dd933e268448e894509ae15e430840818b6e02040a3818aa7b716ac28d8996a7b3012432e847d08714f5e360866504da1c1a4eac9eb0d2e27529eacbb527822c2a8ebc7bb23ad4f4e4b78942a7a317ec2fe8a04a79f115c35853cd8cc6199c41444b38a1e12ca7dcc463190d3e7633483270f61098e1318fb904b23b32131c25d04ae3a1a12ac26304aa3aa41278e7e84ab09547ce42639d9e3eec126901e84a34f3412882631f494f36759824b1d114f2e2d6851526a10086010802323a539c601f8043007639c29e4cfb704b23b2a7cec2671f393e1e1828f86a78b3a3c1308fdea69f4d3c3eb53c1836a2b129dec02502a94eb612382431cf93e6e75382591f354b4634492d0a7034da4877537d890a0884243447388e64eb299bc5fb0dde1e944134c418d5e4cda239cc41037e11ca99cc5ef0c214a462f785150c2149c62f7850f0c21473e07480e5005d11ce1b08473147d111e2088673088e256434e4a7f8ef613a43b94a0d809615d2239c36116a611cc1ad83610f7e2d0a41ec5d5267215ca41bc691263d11ce9de836115f220dc09c836706c20d6c1f28f6908e6162c2cd859d02e2473c53f883d233a4f1400d8083141a2f44111820d278618949769185009a45b25e8c04b009e15ba41ec58b0b36167453f8171106e0f9409c83610ba617542fc937910aa06ac42d80dd01be20f45e889c318652f4631986370e7d20f604193c1107a4c7c29e4a7f906e0f9462085af02720d84348821d14fe174c2ea85eb26f221540d5840b10b619f406e80df22521cfc31386390c6e1aec3588c3304ea4a4427d8611130e25049388c0694ff20dc1f291cf1ed204e41b38361233a4f1453f865b086645b253fc139003628341f291cf06c22f44026916d14fe1eb497680df0c6218d49bb885510b61cfa5e8c3e5239e46142b78bd10f5a10ac42d86310d61467631680190c7a05343d6918488e720dc1f2813906c24e04110847313864f12239c3e5035a037c0d485e708e610c421581230a7a216c3b3885088e70f940d680df035217549be854b024611cc2c487c322da196c49c87ac88e70f940d485e70c16467442a847310b619f435893c78c4e1cfa9c0c35b106e0f949be81a90bce06b406b93c301be17942ea813906c2270c9e28083278220f4111804b03ca15bc2c485b5233a473c42d853d270213329e2c9c518654f0e10687c70d1221529e0c13906b6020c02784310856088c091820d0a7a1c8c42d8850906f0d841ad8b4306c22d4c0af8c410b5e0d843df883716ad20f60418122906f20dc4d0894506c227144e193bd15f2310409c83d9235e064c41e8c330b16166c0d58b5501be17c45a5861109f614149488b46906f0d844e289c3277a2be4620883d141a2d5459587dd079a20da919c4231f051ee629587b8986f48cc61b8776a77f20b461b882aa77b31041b38361036a2aca9ddc5b5266d17162e284d6a77306b42f2859b09f14ede3c293b58cc21eb29d8d16d276246129d9d18522da04bc9d8c04d02994e7e2e985d5071d4e0633287050e1218d487985f9097e1eb42ba53498a761abc24652df840e1a3a967c7dd23af1f4c8eb8834a453488c97651d98d1a08328d9c54310f6150289bc4f709ea166c2f281ae90f716d443d511f8d7e127a621c23f0d8e1b043bb4a0d87c22832620c361169d30ce7b48c32986f1f949189136986b19641114c33a45229ea5e8d37926ee473c2b791850fda10cc3d64a7f8232020c53dcf69035a06ac0b8911e941b3da49be80dd02e206ac08c8191010600ba505cedf048e40a23efd1d310a51ef606980d9005d116e041807b005d04e622d8361169e0d8422d813916a51ee639484950ef213c435286ab0b324c62368d19b0c03213c8ec885088c314bc39487788273118422d836102722d522bfd19f044505ee3fe80b125bd04e60bd85ed02724e7c22d836106b615fc4a0893123662d0a2bfd39f037e06d42d7845b06c218448dc84fb0a2a14242bf8b4b168e444c57c80df147d15fe5e88a7f188615fc620417b88b60d845a6413988b60d845a6939f0b5e0d8423087af08b60d6c2f6817b127e25043508927126218043c991b30fa6155c2ad87d91416283461a87b90f7a1eec09c8c3710b61b4420d84631866436c29c81bf14f51b46324869d12a6255431188fd0fbe107436887fc8c03118422d836116a905ee230845b06c22d5422d836102f62d422bfc091259d05ee3c9939f0b5e) (ReplayFast.packedGroup 6 0x546e11a838ea6ab1eec9aa55198a6613d2230c72908c14a1681282571f4d25a639680e109e91aa642d840c893708bc15b446192d211842f1849b0d524a12a8bc3db1c4d4c8620c8555264154562d685ef0f32445a91dc78d2475259e20c8f828e37259c38d551383de09f2a88c6e70c81543e3c99116aa1b0f6c951550ba46220b295fc48b257e1222a84c7dd132d541e3318576a22f143c20d91170c21541633487acaa070e241a182b6aa03182c3f89139071d311e3c98795188d05ee49389150bee1b6c0bd52998c4e4a6254ac50f152953fe3cc855aa9fb262c0c554fb87321e5463d898f0fa120061cc87951001466e38b939698f71e5436a87fe98af1a94355919a987f1efc3dd8c56987730fc3ca8793187530fe61f879918f553e66e687511bad53de20a854d0b3d53d6a7784ff170153ce4dc94f18376279a924c5b702864922a77c4fd0a1e2e7aa76c9e5037626da8f1c5a723c5515ea299456a9d73c141828ec4a9d30bbc09a54e78b1216742de54e58b0616440c554e384c2091c817413582ca04d269dc0d9089a34ea902c587240953861f7880523da4b9aa6fc7e50e56215c42654dd8b72024c0c551df8b4e477a54ec5190a2a140454e419b93c2278c01740778f7624640cd860480eb01d400080768fa31f442bd87d8a9b71c4ca6cc83b23a24e5a8f1d1e30fb128062d387930aae1f6441bc419106d27fe4ff8a01005d535e0b4807f031547e62d885f308361e648fc54d587da43da45ec7bb079222f293fc0e10a6249fa0cdc19b09b1534e3e487c305f15346070873909ed18163028e45125e4d5e2e3928295a317cc9ab4a35837a07045264a31946206dc0dd8a3494632b440e18a3092c3099c4b052cf8f764b3a7a6c5ad1e9946ee2d591baa503174494052b58bfa4ad2929c5ad24a524362d2890ca2e716ac8b94c1f87a2307a9fec24727f932366418c8ca7eb14249fa4c1b8f82306aa51c16d034d4cfe1d5933e90eb16cc9094411882221d2483c411120d527e2f694a2893b199ca4f435180d20d42072c49d01c94ade0b992b692d3182c4b441dd838e07724a4c03d1291133e15284cea99f1e1c31a86310e7e1e2442a47d5865e1f52214c5b5085153363f594cb87624732a64c2f12331531e3e387c32336456c42848738a9621caa62c79323f347e42ab54c38a0a110426b54c18bd24a060539280a28f1eec8a388b09227244c25854bf832618343f585fd0bd152ee20984150b6a52eaa5ec99b124e1ff2a5dc091090d52b629b94aca973104c31d862b0b6e15bc8b681490f594336866874d219d52de39e84f8a96b179c41654b386ce52ca9e5c5ef279552ce4f381b5136909960eb825504ca0942a58c3810bd152be3e6859e94471fac41641578a56055a50fca2309fe143c50f4a239446141450e41578826105c0ab4917922e250aa56c413082a023c2dc8486a95714cc20b8415263952a61eb840ca94f035424e84f2a94b4fcc38186bd1099528e2d18610a9431c3c3488772a93f15ac21d480587de4a8a361c67d0d8619023ffc7ff0b86201292ac5ad24a9501605286c72809392e3088e4b10710cf62d987bf02be484c4bd88e7067952765458c6d2937144c6334727837228ca390c7270e421902a2dc4bf22c151660da8ae4a71b004c00a80f6a31706d49c64ccf86ca333ca2d513b83aa074c1c84db180b2462a6c5c1c9227534ee102806c9a6f165c2c2818a999f34ec6678db11a6e51641fe860b0c1a101420182471b160d5c6b083fb04360a9c08c4db1880a337269dcdb10c1a2bd4698c1bb1641333e667831f080609641238d3b06da34c2667c31f199e100c1218ce106da335aa4cc77f05d1525e69b8cdd04ae333a69bc25904ba34daa4ac03b28f9524e093877f0caa52460f088ad22d60ba26b9ccf1048e35ca259c5b10965523e2568b1aa91b221c038548b910e22d2a44c1b315e9521e193882aa823091ca084c0b895e302aa35c65528d552160dc8b74a9070ad4344873aa90300e447b547f80760264a3ed45503c1516ea2d947b96ea51e60da8ab6a8ef0c541395475912623daa39cbfd03c151c635b822aa8df06d4561546d958e2c340da8bb6a8d700ec0f054698d6a1b7a60fc3c9079e307aa33cab1036a2bda6d8c3611b6151965ff9420a8bf115c29e5451845e09ca6d8d451075e078c139837d28be100c6d85463a216088aa30c5ab18c9517ea2d8b75036a51761b28ab6a8b7183457e5459a8a61834a2bcb07038628e2a29c1b703762932a28c3af28a20d5ca2954518bb617641c64db183c60ebca288db0a8ab4da405954538bb61764305860d07f608bc1c854518c16218c9b28866a89f224c059541f8546507aa26c057286907fe02b81fea89711a434e54498c16219aa16c2a52859511e02f80f6a88b1ae411552758c961d44337927503b5510e3a8866f0d3951062b58576a87f0ff4433543d86920feaa1dc059053e50d2a1cc357041950de45f81fca86b19dc0fe5433875e09d28b7c6b922dd50c63768640a85f19d40fe542d8c12182c36386890e8950ae3b48740a8531a74a13c9351185509618a8390a2df45bc169542382165042a10c03b03b1507e304860d014a507603280f6a8372bd4a0ccaaf036a2c82a0bc0a5054608faa0ac243282700d487749618ca250344b086dea81f19bca075411813a))) (q (ReplayFast.packedGroup 6 0x28065ac91db16f924a6ae7842f16de574ca2e892928f210bc2f885ad16e6543c5bb808f0b7214543089255127e250409b86a1126228040c54929a8ba10bcaec892916de2dcca878b590f26023c99dc7bf240d24a6aec945d085e2dbc217816b0be216b45b9950f011e16e40c581372676479c49495ccaa1f17c42d68b732a1e2db2aecd5d328f310bc55b545dab9e517421785ad0be251e45b78b450f2a57644348b770a2a184449e893f1282391449389312616489c5be829d16b157663ca85b713a227342f885ad06be2d643df92272b4e25ec28784ff1c8a2db45b891db011e57645be55dba49200baa2ed5d3085e5172aecd24929f5575e331866122d957563ca9226ab9b57342be87b707d64b9c387872925862dc2ae9c1b52b9d57462d987bf25ed50ce0f1822f2865573e2178b74997f14b465f55cd8f762df2ae5c7c907d6572aa3cc42f28f1572e8ad92e6a98b06d457152078b7217c42d6933b298a569c09b841909f6481a22cc5490f2a17c42d6860708b15726046812288b31efc0b092272b4e53144bd8459125d571e3df95a6ab8b0e7436b9094ab8725149f447b588821ed2ae0c431098d55fe1ce957eab7f14dc21184c6a263019c89855bd823e048c069805f005d10bead78365085d56ee29c8122a9d30654a7455b981a60462adbc52d294d56d629c84c8ab63454c36f51ed8f920fd48f655a5817e031c0908533173d568e24a852d0995567e32581e0ab2f08bc59b51e38832478a30bc2e90c2e0782997c7bb0b4e4cbaabfc6d70ffd539e5c184fd173948be20d95971895328e215898b17a20142625c4fd25a9238e8b4957e885f5694acf95af18961e540dd842f1946238c4ce89310fa21a44a2985b10b4e2ea45c98b8515bf108c0478ade885f06ec2178bb891c70f249aa442fab4a06ec5db842f28a5171e2c685e8885f171c4718539085e568c1cc879503762ea45b185a70bea1efca62922f274d238e0dd8c4b172510bea298c4b037606cc5c985c70a72568c3ca83fd0332279c5b18ac113ca10bc59088e3244e1f442d895b091c70e641fe897d11c6249c3ff825b057e0c4459c813729cd10be29c85f90df2132c08f84c90246125c24c849500be10bc07b91d329c1171ead185c70f2a0ff443487af03762d8c5d983c1216a0fbcad9c2c71671171ea298c4b03762e4c1fe88692b4656bc2db83990f2a06ec3038b6317661efc1e081610b8e56cc3e891bd2b631a44ad855b392fa249c3ff82c716721d641f790a68b8f17e427d852d0a6e2e7c5c285b10d2e1104ace92f71326171c2df8800ab632e14211808f0911568e0dd95a2ab5f06cc0dd8ac0ab5b0884091498988822622ad5c6410dca1b3624b823b0d994f7e220850527bd56a62f895a78b5a4d42625cc4b2b4b06ec5a74c7b8bee200c2e484b09897567c2fb8795073222f462581bb1771312e0dd959f033206cca2b8ac12b462d8c3df8c7b1766312c90e8b84a9f714ec394912f0892035406d8487085600ba625c16107821efc3ca85f70c0e16c4913897b12fa22a44738927067e20040fa85cb0b8e067c49780bf0516110459c8c4b07de0af263dc3990f2a17dc36a8c7b29f61a5c9d3898d170a0b1c3a8875b0af224640478b39224215745cf55a383660d7c56055a1845e09daacfc1bb176d539ea7394e0ab3b1a5c2d889310fb215f48de559b825e0e4aaccc76125cd565e4949592ab2b106cac94c7b873231eaac9c5a70be6155aac8c1692a91327eac285e89897312c394872b1849312e64c8739185531060498c40988b327c6228c4aa48f1f2c923558f8f920fac973558d8cc610d2ac5d0531eda0c0c7e24c9f85f631143cc8c9e8f4f1e9c3d18640a457169c9155589917e223aac3c203044556163f895012b070e3cac0c6cb093d328e1e49266989f1a5c43a4c198f2a1e4c60c4c479946311c62743d3882a0f4a208c411118555b6911956ca573198c32c8484921f21bc44147d99262243c3ec92b908d555fe3e483f510a955f63578774aaf7090c7e055798cb21ac262fc3c90782317a436cd8b00ae21b2a85c7e510ae542ca6f51ed909e47b442a55778f4a1bf4417557590ae0a72ab9c7a50dde20baab8c7e510ae4e52ab7c501018e466aab6c82d10561e8487c556b81221232494c91d125154663949518aad318f43d65567824613a408c55658de619a413b52f38c4a4bcaab1c2770ede048aab0c62b0c761eb2651cc470f32328aaafc59f2a4a1f34a9bc6252a6d53de319863b0f9a53daaaec62b0c661ac2a5bc6810d61241e31984150c6e105ca5b405b80b6241aaadc12302325566070853caaaf169c958555598be0f2c6164d299a9e34a41818d86a58f013c96355538ec621322aec5310ab955460259520aa9f18b431c8706aa9b1e043d686250f99552e0b7859eaa93113443953718c524dc2aa3c1cf03a609caaa2ce452505550e0f1827caa8319ac8c9553f825e0c5c17c553d825e0e32a9dc0430cae107c48188b503ba0e740ef55398d821c0aa9bc62f0e0554d63fd90e0aa67189c31a87acaa6354949da54bd8fba52f21efc3df238d54be3e48852a97b52f4933552d8b0a17a2a95c203056954a63c29504aa4f19843318574aa4b18a431a8702a7bb124c27f871927ba20eaa91c4ff2671548633281f2aa3f13ec09152d381aa4b4aa8ec0e1023d) (q (ReplayFast.packedGroup 6 0x2ddc28d8b7316b22d142f687992b8d017661c871b053e109402e85fd09aa0f0430385b7249210440a3890913a227343ec852d092a3174455802e8fb316c43038b5916ee2dc40b087bf0d2e11043ec92f7128216fc8dc49098a362dda455c0d50235104692485b70bfa48142de91910ade05643c684131156273448495b7082124262d88b5916ee2dc43df869708824d442df92f6915716dc2b7841309f6146c41b8a19294e104241bc51b12151c6eadd805c853f30e490b805d106e14dc26a808f053e0f0438d47e38a12318a38dc5b90c0e2d145ac8b7316ea1e640b087bf0b4e17b49588909026e1a448f1429f89aa01741e08425106e52b44e68e4080ef113c2cf405d87822dd41e08b6f115601dc02e83c12a2a2dca03bc3c116de30e426a85b7084a17ec02e83c10a1e17bc4558c53187e16b43088941126224f472288e711522df45ac89cf13960f3c65d8161244e20ec19f85cb0b921f8c3f0959d0f2e19dc0cf807712660a7c38d4c538b5a17bc02e850f0c2213541e08425187225043f289310b6e17ec22b85ad16b21efc91391bb0f1a2ddc42b930091570f0490b8b4480bb0f0402e8b74888b1c4c959912080bb111441b83c116de0f0461c921725d617bc61f85ad16ee1454308893d1282239c722893116fa2d645a289cf139605841e78c1b1976489c302833f10761f8c3f0879700ba50d433b88aa98a31e349134c3986be1352618c5ef27b920de1e08b6c888b0f045ba83c109aa11140478b6c888b11141e08b6e888b485c26a83c11c0a0d7c2228c39242e0f045bb8515106e04dc9298b72906f16b42f785150c22250449884d50782537441b87bf168a477c5b94837928224c449f86a11862314c3cc9593106e1f4261ccc3918a231a463287bf0f324f2a222c3c109aa38141af8b6d09aa492421285fb194616dc2f785ad07822ddc4e88b59139a14543df8611127a250448c89310fae1a449228b712ade2cbc69d8444a4a7494c5a24e05878238145b6533ba58a184299bd19922b54a4e0059293005d4bae90e84d4a4b31c4c5b8521786ca1352700c7e510ae3802905c7010772550a8f3c01900560532888c7e510ae4cdc49750fb8f1a4c5a7a6c0911e9939062fe8537012245ec21187a109121a9c87d9314986f46142ba85b522c1281620c9242925f531c427490b8a0a31ca2a4c663140913561e0947a882316dc970856f086200ba1e0c411084a1524ad781bb07822ecc5dc87bb079246f44bd88e71c8a20ec8f3870f0e261c545cf8b3901c208bc26a82b916c607d40b0833e87832ecc1af8b6302c21efc1e091bd12f6239c19d82df23ce56cc475c3ef11470ecc9c947b9811a556a24ec04d0939152621284110c0e56bc04681bb0a922ee43dd83c90f720d7c5a78b6302c223ac5d491df23f225ec5c988a91c8a14e494181210b96228a475c08d0b62115c2db88eb08822e7c29995c891d717ec3dd87eb0c0a25ec3eb87d30d221e348b69185009a4bac41783b311d60cfc0fa9541044523ae3dd88eb234e242c4ce93568f730d94ad745498fd606ec04685b10c0e066442b957524160d94a7994ed169e2d8c59c81610f7e569461b8ba90a92477c8fc897b172624bc3dc8e40986f215c8888539186e47fa888c5b70bf6215c2d8845717264c043c68c37244e13ec299897b173e246492c4e4188822e7a62fc56f24c2461226ac3e7222101de2d8844100ed110e3dd9216882356bc99d81bb08860d941af934d18be10943038bb9169e2d8c0b08e41175215242d391df12f622a44738e45125e0cfc941883b00ba19ec2e5819f09aa1044a1d4e41811e17ec9248ca31c8227944f3808f1a7651e2a68c97b0b8655122aec14129d1110e0dd95af2676023c212860706be2d8c0b083c106ca2d3c2218b391c0a1572720cb39243a15761638bb2888b17ec2a5860b0fd6002c01785e9014e0462221c7bf13ca279c047817901f209fc1f7855d173e34eca688ba90a92169c3cc91df12f6239c497833f088611140fe88c1110e01d47208e43102e101471654d1811e17ec9248ca328f356e40174d3b811e34eaa2ec67b25ed328e2dc8147194534ee0b48d3aa67706ec5c2520786ae4b428fac7a12595479e5d982cd164145ce22494d0a26707540e9838891c71e844714f4d8a6e048a56fc7a923e928068ff83231c0124a642b87e523fd1ede070872d12bd11662359133237910962178b7b2bb228043c985f5085e573c2128b7708b22db48dc8941126245ca22cc793011e0d7c99d8b58884b5764ae78a01085e10945b68365168a11641af8b58884b24a429c95d92b9e10bc4e889cd1402169c3c985f50aa6023c2dc8adf16b205ac1ac818b0f5e04dc90391e71e9a1edc3508b7d12fa1f4434884890fe24b2c21295ca95bf1e4c99d4a01885e57645b9892915be280421795cf16ee16b42f8945d128224c41af8b590f7e46ec5b64adf8a6e2b7aa2ec611237213ec56f8b6c940324a429c8adf06be17e4a5c854b085e573c4e68b590b5a17c43df8b6d06ca2d143ca92272b4e25ec2828e4516e2280430484950e521fc42f4951924be065c0ca80670b3602040174adf90f6051c0a48adea4ab1be413e4adfa2f62b7c92a865b2ad14fb6304849527da4fbc89185e918ba002a92ac5b70bf221ec211808f0286121c1e984992b7d478e90291e3090d) (ReplayFast.packedGroup 6 0x2084a99870aac3b28fc3ca8a52ac3718d4385432d865a1eb2b0cc32d08fd42e672684672171584e32b841f26074c0c0ee4ad1ac262b42506c04f14194e5642e83b727294aa695b85e72551585e934859eabef57dca4f53f98b5a1414b0b93f91232247449e899f0c22170c94156178b5a1eec2e485c1132d4d4e3c987bb26a553e6a7c8dcf8e9a1d5c6e75295a7d21c6449e89191c8a4a54a6156158bfa1c04afa5613924a24646255611832617a2b07c385251558361f681acac1717ec2f45609878e30c2b03c6cf04e91b16362849ea59b17f438092ccac0b13a43a055198c925462b01c1930fe20fc41c755f38cee1ae414c95f292970bac8ae91430c32252aaabce5921ca119c864502b8f7620ea70fd02b08ce387a8eec7bb269d11761e387190f7611726f8c0371be132ae32c870299430fe407588550bc6179c27c859b035d30f63dd8c3c990317d43c991dc98f31fdc2174c4d930e09cc58b4c4781c60a9c7b44c3d8f32555a61dc1d503a60e4a5fbc167034d2fc605380f097df2fc45fb879b17dd2fc63ca879917e1302660480ba84cf099c328947c985330ec6408c790f3630f260ecc47195631343cd8ca09833306460e8c28a2334464270849eaa6b06440d3551baa6a439a97dc02f0016546a03cc079011e060c97d56018ca2099ca0655ff82ce498aafec9191c8a44842be8834abf71eec45c55f9808a055294fc7dd253d443e0c983ed221d57deab7893ca9a316b43dd8697117253443e755f58fd60ecc416549b85da0e4aa48c6f10c8152161eb823e887b10f44a5504d8c2a187ca484faf908e0acc3a04f638cba10ea7adc4a708ca10727aac47708693d1e12087068c2f23245ff88dd0c2d3cfe04e8f3d8d6e08b249dd26307f5093e127893a861b526c545425584aa514ca428a4284ab515c57e4253861a094c12a830b05fa3d6a186cf3d061a3efc1838fa8861b0bfc1868fae9e7b3cf479f83011e8d09561298f55060a3d8a129c30f06120c0c826425184aa094413482531cf52406021803f1ee102be3a6946880230c3c2aa81c70ca6103cafb81e1015e57d400840af815e240409f55f78aaa22ccafac89f027d077e32a830f007e077aa45c037291601caaf9c1fd000e08aa98cc72923a64c6203fc5b907a600bc03f8486a6e70f849b955f187ca24e2a6dc0df0a6604820c7c18f034d49f60b480d7034d328e04785b90bf2108c43d85371946121c0a1927d07a52b9e28094da9597101c1b4490192021082518d2bf0a891c9e5188acb0e4e2b9a827d04f2be23d2417f8fb0abe30c2417e8f5ca09f3f047b28303209d57be71c846720fd0c7618e90f0abdb196c3d6401f803e009407855eb8ea21d5c87444458a021112af4c7132add579e2f685ef1721522ea4581dcabcb1a443eb55e38d224d3e2d6934eabc31e543df95a8abbf1e54ad4406180c2083230dc3f103264a8c713859d280a06ba173c2eb22d607fc30d82e69113192423380751112107245cc5ad0d2e46e445c87ceabbb15442a58154a4e7209493955d98ea61d4486954fd8b6e051ca7e412182ce453c0d38121031e4782ae9c055006603ec03954798c92362c20e88fd11753eeea3c8fba993f0fc40c987f10c16327aae7c1930fe2465ca02838e82e34f0c9f08171035d47ae2db91eaab9b4ccc6c255c781ba47daab7c9191c8a55baadfc03901653d0602c828b03f939c67388f411cd601047414f41807200f47a0547984b6095c12c8ece9f773eec12f94789f773a2412e8fbaab730f5c1f38368a74b0ecc9d255b7825a0532ad2c54b0a9e1ecaacec3fd00b956562398368aadf137426d857d252955a62cd81a6aab71cb470251d19076474426f555382ce06b2aa2c7f110994536257914caa8300cc32284af2a33119c20e550f84da5482a6bc06300ce167c0c38368a94703e490b8c670a3e31f2365c6cb047d50b60dd8b16a80f04e41b4519b8a02466a940c5e525013dae1d68f6aa6470f8c991535f8b464d7a8dac1952369155e2d18556a5971f149654ad18b4a2b429acc5b929ad46760c794a2805700ac8ce514d807a453289dd42d280d33062d39358939744cc660471f8ef212fc3b94425892a1fac89d86f50a561c7c4e5882f0cce1092a7fc7710ed61322a74c6f90a6a132aa63c44b090952b61f792e6a94f19a43d9547984c239fa9f7c04b03e54f763ea9551105d4e4e33087b2a6af105c20984cca6a31f74401534d820e39927b5c7eb1ed54cce2a8854f05f131a639c8e04906f113c27947e38fc620dc63447e38a361f8a991c85b26651c7e3fa871f0b8f182424a852b0b8e497a61cc5ad187145ce2989172a63b19940f18706815b12640564c1d8f323072980c54d26454bae229859ea42f485c542852118d14ace34b875ca563133426484950a85494e3b79552a42f147428d8a8ca40717c445851f38dea480a8f1c6f50a6a13128dac2f30269441e39488689c0b038469dc52d18c7125427a4c538e0220ba61fc799244d30e62f694fe9203227c48045578bda155a50cc60923e5273e218856e9397182424a852b27de441c37886e50821242e84487fb21ad242647e895491571ce43ecc4950a524b8a38dc3ef0c01181e3cc9594884b18249f784118c82448c8da43c1892a14ac98e429f8a664c7202ec4d5011a0f045ba805d18721c6c90b829f0782))))) (q (q (q (ReplayFast.packedGroup 6 0x59c632d87b0a9631854116517188ae4bfa14cc6b9053251348b8822a87070e0ca58566f80660424039494d8f8a2532987cb75146b28d456081c3145d4a3e0c9930e95e317c42d68af1251d59b6233841e874f0e9c0f04a718a6a14dc538471b8fe21c6a008c03f0021099e01d8266ab9f0fc4ae75479806e51e2444c0371111055e2fe8156a75f010c9d7566185665982b35c5372c5558a61f29628a9532174a5456138086584a7adc64f1eb559a612c940c84cb17bc13244218cae1082a38c24928e1233613688ccac470c1cb114fb98d763ee26f8c06f1be157b63c095eca3eb1fcc8fa4907920e1372940c5dd2501560605595808d9702ac36554aba9561372b33c2c505822c5aac2c35f02a153eea5594faa64316a499044258ba256120abc1570849540e1f395028c0b1eec30255018b664722937c1972a0117ce2f9926e987f169c61f51e38bfa478a9a4c091269147d63e291f4aae717ecab9432b8656012c0a6442180861082b32c167010230ca965c7f325954ebe32b93af03b9598e32890eea8e30a140509470acc3211cb02565f94a606fc5db55af97662b0c0df8a4eaac32d3c55981bf147d435e18183071fc5273e2fc89cea01318342f4859103513e1e360911a9e933e1c7a44a9f89fe2a7a79ac1d3002a00a40528a7a9e373bcc13090d6811316e4044818a9ccf399c80482931e35399e146828b1e69397e1308e5f051a0a2c7334e5f9d420a4c72f54f7a1de184c7a0547ba9ee56bca3d54f795fa2ab40e08b06a9e30f6406f9366a53f0f1c94f4ca18e7232824d3c7e510ae2142217c05d085e269a50bc4130f1a1e543c989c52c7a278a26ed4f109ba52ccb298a16a9e353c426e533b80ba095226ec4dd13cd4c063c992ce89bb26e426e91c326010cbe8b6832f0add4c06463930106c2501a980d1af0b16231c1ec8413005a287c4ef83a926020ea4209857322da0c5c8f45301a6020ca42b75301978e47a24efc413003600b40a695610ae513764dc89d113be1374306964d02ce16dc46394f6943f17ecb2349df943e13744f789df003618dc31d802d005218cc31580232676218c3d589f713e6066c3c9930104fe1c643a290ecacb31c641e3883aa677274420b854d297e287c26e89f713b227bc3dd89df2c124c062c594d51381287e26e860d13a2231ca7b81672c9913760c98413082a00a401183f10fe24c042f59659238206ac2c5859d017e4a9c8cb94e110d21c3c3b480f10eca1d8424295b513de16b426e8a1f267559761f88193255e5382b2cc4170a9a52fc4ec83f126ce277c4f785ad2a4624f448c84ff017e4e5c3878a1dacb2465a26ec9df143e4e5c26e84411439596e95396598b3a47022bec713107515ee27f85ef0af615f430892c52241595e047848aacab1d8c3b080fd1de520d638987c11069594e0dd89d0a60b4c141c455fd8bf6104c00d802d0ade57f48b656518f76569a516ca290f2628b2b27d01b04ae3e824d5c1c3135559360e089b4ac971efc8dd55d182be5742afec7a9029952e60b394f6a22f03745fb49a58376070c4d24f9f8bf252e24fec1bb13f909962d1911684a309941284e81abfa3e7c1238e80ac93070c52556478fd64c063068193260158f62db963cac83177c2ec859eac57021409155fd84b2090c75555f78d82505aa5ac5d5296954462fd916ca6970eb41d58708a6631bcca884111822211a403a429b8c8e119c14d52838d6e4ff28f7c79b26bd3dae9a5823f0c6a0be2500c5fd14311b0e9f48441266104865948121164e1b0c58b8a012c8a30f61e68ae7a47e2c42500d23f0fd6231c0c991af07b20eb49b38b150b220e3c05f80df01a21f043658b1d15ce52fc58d46c38d860f0c1e38b152b8e2c42361c1211642231c58a923f1622306c38a899f123a070455795ff017e037c58e850909ba136c2bc85c90b824d6a2e3c7132bf9131628487132bed0486b208b2716422c8c7b58121155e46bcb1541219ed626ec4de8121163e02042db914f032616f493e91ee824326ec4de8539242a1b0c5898b2516521bd42fe85530b8e2c5c42e81210ef613148ff877701be196c33e87b10c6a1d122e3c7990bda26ec4de8539242a2c443dd85ad078e30f43e9813712f648647228b1910764a0c94a870f0fb62c740c985c68d871b0c42e8b1706ca58b2361c9bb137a2804262c5390dea17f42f187e7098a1dec3bb865d0d853dae0b38aaf1ed658aab20d641164930c61e68c30ac835904b22c8c71629590e0d385e5232959063df8b2116522c6c91f8b11079a30c458e80df2bfe4d9c55783d92c55526e4cf891d18955236019948c8e8747dc0c9958f0fe21d0ca02949b077558fe2f284c4ac7b05242b94cc18f321efc660563ba3862c5ab1cc7c12c11554e1fc80dd2aa558de0b394d4ac6b03ac91e563397a211fa9cec551273944168828392ac63125c26645a58bea169218ec785063945560499154ac5f106c58d5519806e54622d2c5a50ab558b60e08aaeac57070458b54a9875a52a2b14c1ad035616742f39376a77f14bc9714c39827630e28a1c5fb0fca4efa7dcc6590ebe1c12484c4a91f710a5e14b805922861d3e064889911811a6632484630e9e10744848698ac4f16dc8b654298cea119c01b864f28f2362c36c94288537010414d56258bf22832b11c1272931588602492feac3f) (ReplayFast.packedGroup 6 0x8b601c8247013a0bec1cf897911e223b447a828717fe4574449822d2b7e185408381e1198a08446a442ed8bc20e5411282fb0bbe0e44176897904fe0a1c142820d00ca3422172c2e50bc20e542ef91fa920b23cc46ec405073d151e2a388b4918b153c2a69312911319dc0fd4671821a364230fc69f02750b96123809d0c3e0b94338831f064e345c6aa8d9f0502588c8a282268ce334ac69a8d0f05020c8c1138d4b1192185e46e962285cb091c04e82fb03ae00ec30b812705c9187e30f8247013a0bec1728039024e185c3388d3511920c8c46e879fac46352a338d34519ea481c09d8d488c2f413430b822c85cb091c04e82fb1a2e343c191803b1a4a19540f088ad22ba0b9409d8d228c3f187c18f8d168c3f091c04e80390ce2049c01c8247013a0bec174861f045a1a7e2a388ca8ce70c7c65b42e5a2ba45ac1168227268a187c14082e505d20ccc0938cf325a23442338c8e10a8f224c50445278a9e152c32d88170f5507fe8b180b6829f0a1c8b7413b850e5112004c0091a5e086c0a780091a5e17742a7854b0b9e32d418f813b02f2149c6b481ff04e233546b581070eae151c6b292c71142132c29a85371f3a2aa45408a4b0f3235ba2a3c4af1111149e004821d1a5d04ee0048d2f043a04ea0a9c905112a02f209dc0091a5e053c18f8cb51ad2335408381ff048209c46b586450eae04ec6b284672a8212bc481896312b24ffc34e413b801234bc2ee854b0aa2173c96388a1009e132c0a985350a6e344c51b8a810276292a0ffcd69001234bc0a7831f196a16342c1919f1aca122c2338527067255446b781ff1a25149e6b28cd50bba173c6b584cd04c2302a0ffccb5001234bc0a7831f233e3594233854b0aaa0a6c60688fb0272083c1758c651aa20afc6c5415d8a9604e20a7c5e1029e002469785df2849053e2f085df0a9e15441c7839106820be200cc457114100260048d13029e0062094c6751e8100260048d6f03ae04a4139833904ed00fe0248548801304a4120803f02ba35a4325830f03c200246b281ff1aa205746b48019009222dc49a812903ae152c293843b08ae11e40fc875b1acd149e331827683ff085400c41f98c9619d434e40098252090401f815d1ad2192c18781e11166227c45682eb0032075c2a785510aaa08546a8813f0012049c9268d5d06660be4189827282bb088400c414f8a9615440c28045029d006665a803503fe22b445b82eb126a07e46b380191ada137c6a882171ad2192c2349442803332d40fc8d67022600d40ff88af11a222dc49a88b51246221c0948241195a151c00c8d690eb611a40ae827585ba070403a4019996a07e46b38113006a07fc45a88870a9619f413a931103a200646a8805700e6115c2328f631ac909d609481d704ed07e665a803503fe22bc46888b5110e22b4175869f08ae19cc6b486710ece1e7c67c805501fe01c42938179025209040eb828b03f20b4c19983fd118a09d46b88369077221a2462cd690cfa55e23cfccb50d3e19cc6b486710ece115c01a81ff116a224c094824109d2150c29e80f9094202f466a4671996a1a7c3398d690ce235b234fccb5006a07fc45a88872cfe33e466a810700e6015c6a8869f042e35a234fc1290482075c66a8277261a35b43a8940e8ce704a40eb879f04ed19c601a81ff115a0bac26f8527842e354226fc28d2899057608980350c961d6c234967f0d3a1a7c292807300ea149c33786730ce216cc249815d0b02246c26f479f8a96115c2338d65097e56320ffc129048243bc0ec86550c960bec6b781ff1ad11b7633e93108cf715542578c0e8cf3152c2a883212bf116a6233947886730c8cad241ff8a9e152cb3841298a960ce40948d6f064635c440b87ae825304a412c8cd4825304a42a582fb060a0c3c6ae8d132b0a4cca094c5a9067219540ed88ad116a0bac44386791a2600fc33d8d690442085c65a8d5100ae07fc36e8333025207e41448d628dbb16442c1818b2b2907fe6b482171aa2088465a8d71081632b4189835706ca35740be81fe8cf719540ed88af11a222dc49a8621116625946b883390b522c9c40d8d6b03ae152c3488757118a1b743708d6d0c32187c250869d0f3e115c20d8d65086e10d493c801319aa189465a8223095a041c6b382d70ed209fca1c8c048cf3076c45b89350c4222d44438d7106722c9c40d8d6b08162c5c2a58137064230046018cd5007619e43ab86dd0dc21864936869c8cf335a41108217196a35440838057038201c22d4c3390a9616a43cd8795182916a632a854b03b622b48b585a90cf20c4c6ae46798a9616a419096231a2516a6603879318010ce66af82570a960b9e09c8405162d07fe02b85470a962b7456d807115b2169cb338339066e51740fe412985d632b42a3854b06660d7c1ab834103fe2b5c6008c071aba19ec33c85a905ce04a497b53118a9e153432c9310ad031aec39f567f80aa03fc03955a590425692a96c7fb164d148e2c1952c871710741c58522acfb230444c80caacf709147674fa5acf6096413082471f4959ee73d8e8904863aca73dc24904b639eab3cc25904c23512ad2c6612b4959de31286270e79321e2568db4990b14742908c869527321428c8515152532165488521190959d62cc884b09e113ae304858d09d617a2b39c5b126a9452639e82e12291)) (q (ReplayFast.packedGroup 6 0x223c4488bff11e650846958689049e190413e8661073e0cc41ff837d1a7108961ca86c703a60bec2a7854d19ea33dc0ec8689049e22cc320827d11e619841cf833107fe0df467f41c984ba0e5400c892303c2002436381d305f6177c2e781c903b222d444988f704ce1b74112827d105e341ca968d0a84cf152c09c81e100120064491825d03a61b1c0e482fb03b222cc47988b5112623dc682864b072a152c14d827d05da1fdc1338d0d099f1d844ba426784ba229c13342ed85f610141d3429b84ba0b9a0e4c25d19ea23dc44788bf039204a46a141c9872a177c2e786dd044a09f44178d452a5a352a029c0191246014c120829b05da33d469a83131a66049c04c81c9111652020e4c05903920bac435861d1e810bb612082fb03b222d444988f7075e33f214dc0530032248c0f08009075e090436381d305f6153c2a68d351aaa09f434486dd0c8223146c98a370cc6367c45a8d8d12060a6c10a8cb680a7006449181e10012014c176824f1aa90bb617d83130646093c6ad8d5305da34aa127c357099d014e00c892303c2002436381d305f6014c1278d350e1a33f2127c2fb0bba153c2a6854b0b9e0c8c127870d1a96350c33e86dd0c8259e46a2865d099a19ec69e470d84b219ce0ec94751169093e191831305f619ca029c2fb0cea014c1898323049e19ce67a8cfb1a160bb612c9492849f0bb433a8f41117622bc8ac96690f3e34ca029cd3519fa09640ec8a7d1e8100660f080090d8e074c3868315064e0c7c107824f1aea367c68b8d931aaa19d400c8cfd1e8222ec8ac9622803300e40e986c70e1a364c2a6854b0aa20294a0281ef005e588c029805f11c219cc4818887020e0a6c03980191b19093e4bc81e1001209744188a811412074c363870d1a3e19d41548cf3049e03f41458db104da299c3a3875b27ae349c68e852d108e50aa540c25d05520c9c2a58a091502078c5888b1f051615546868d0308124b1c450966704364b0451d4a819a160a2c0f18b109413078ca02483184ba083c0f08009064e0c5417d8d5b1a22354c504940504da355cb1187fb1061282612e80391ab6354c67b962311ee224c4704979863e0c542f085df071923b6ac481288e1b153c2a6867d0cbe19022a3c28b0389093e6798d1f049e3482133cd19290233fa127c0fd0eae5002116c25904ba34d2112c54f0a9a4c6a0f8c3af162d078613381f1045a091c11281e1049e0c4c18a827316461da46a6424f83e20c4c0f881e111da099c11682470e8e027411282fb0a960c545408d351a9a56fc386888b1a724574b30934519e907860f8822d048e027411282fb0a96075c01d89791412078418c8a811a4a1954a3e41e18076075c0ea8247013a089417d854b0632151c36e8a812b7e223c5ff824f03c219546ec4a8185a204e462645478632091c01d809d05f6151c51bd59f03c219546e84a09862607c24bcc1f1062625e40eb8267045a091c112827316461d8c3b48dda92f300ec123809d05f619440f088ad22ba3cf2133c1f10626099a491c03b0072343a176c64b0c8e352a133c1f103aa08b4123809d0bba153c2a685cf04ce347408682ed0d761b7468f875b1246128426386630c8219b43448d1105020b5ca0188d3000250da491c1f103aa08b413382ed0dba347412382250a9616342c189230952346c2a4958d00921232491cd1d03aa1b7468f875b28ee304c3b08d2685db34742e78247044a177413c891b1a410b9632286de84cf173c2ee82e50996089413c82471636099c6c884ad1b31099e12385cf044a0b9413c85dd09962c6c0f882fb05da0c54133461f8952321a133c039048e0274133810d095a56fc6a2888f17fe0762133c54b1b7e370c69f8267095e041c6d993eb19790bb617d82470b9e089417282790bba132c58d81f10bbe0c5418c882f164e0bb46e187fb1b8d0bb601c8247013a043425695bf1a8a223c5ff959e85cb07c40ea822d048e027417d86dd05ca36fc18a80391a7e151cacf42e583e208b404e8039021a091c059888f17fe0bec17282ed0eb62c8c3b0959f062a3532176c1d50dba0bec18a81d91a850b96112947683e308b41728247013a08942a7854d1a2a0bb430f8d7b021a56fc44988d712461aec4bc827303e2073c32086dd0d1235f46a9875b05020b5a4bcc9bb1b0a1b743b08d7d0eb62c8a491cd7b0bba173c6bf82791237132ca47461f85ca0bec68a822d05da35d43868d770072091c04e810b2b7e223c445915d0c3e35fca388cfb1b0a23d627487691f5d187e47f8bff1a2a089417d87630c3e23d429b84a1097e35e444e8d830cc2246c6be864903c20c9c699491b8ec6450247ac22511ea35f436e81cf04e6553a47acbff05f623d4acf8d3291eb1aec98e461f9476078c13942ed8072091c04e854705d908b61728247013a08b46c0861f1a291a7e01c869e845b0c54123809d045a343c6a4861f8072187a116c22d05f6091c04e9421115a457409d8d590502089a116c8f5045a0b94123809d05f600e448d831506320c4c6ce8d351b3e04ec32a94729237091c04e8d811aea04ec4648bff05db0bec18f83231a660bb46c1422d880a08b247ac2e5048e027417d8d151a4604ec18a83191192343c6928bff28d50bb632a81e0845b091c04e82ed0d0608b46918d1f050e04ec3a8915d119e0b52476c3151a1d) (q (ReplayFast.packedGroup 6 0x22cc479801911ba362200cc2fb047a248c1d2815d03b222cc479801905aa0a444538d9c85ab00642c785df10aa0e9417d823d124605740ec88af11a2014c12782d500a60d8443342d58e8e1dbc16a82d707fe19c2127c05305f608f449183a502ba076445b8621116a224c00c81e10012074c2ee85cf04fa093c17382ed0a9a133430e8c130d560e9a30ec4ad095e36cc3b88b228a9b152c32e83a7094210d421bc6af16450e9e328854f0a96258437086b50fee1eac3cf42ed8b9e17742a5874d0eb237141768b1b017a133408393eb19890b9e13e89230a9636646eb88f71a0e10dc59187531b860e9c9f582e719861284293c10701790e9e2a58b1f0bba153c2a685510b9e13346da861d1636195c32d87ab08361fdc58c83a709060b44163805114761ef458844378bba152c2e787710d561abc6e184cb086a187c58d424f874a08f413e85cf05f6248c0ae81d9116a224c00c81e10012074c2ee854d0a9615441278d211bae3734a4092751a0e2c7c052843700be00bc02484cd2c5e36d2127c3a5047a09f417d892302ba076445788d1116e188445a889300320784004854b1b9e149c1278139162d149e07e948105ae0a4c691424f85f61014127443784460d5c43b424f9b9e19442a58d9d1b2633f435a826724ea25846c68457094210d493c8627282e088a029c05305f608f449183a502ba076445988f311ba368a029c23d12460e940ae801903c200241278d2700a609bc36082fb03b222d448181271bca0ec438487050942198c44e8db8824f208493b405384de378469382fb03b222d448188b3113e152c02983731ba61de46c29275024e115c21b958d1f0e36e46f28555027d10de2a7854b09421bc425f86f50f5636e444e8de480a71a94029424f874a00640ae82fb047a248c0ec88b70c4222bc4688ddb049e373c32882fb0a96374c6f092750d6a099c22b89611b72128421a843724f21894009822319920d5c106810704fe0b5a1dcc28d11110bb62a584a1095e36dc173c65d1ea9093e2a58de11bb619443a686b504ce1b7c6dc84a1095a19747aa8dc882bb08f46a682e7075e0b9c11e80191a920bb46a18751074a248c0f0800903a6153c2a6858d0b1e09f41dc8cf502ba0d5c127868f1a564cc4117828d1675093e69a854f0a960a8c032820d0c4a093c69c837d0ff5093e1ff824e85cf08f41d2854b0a4e0b9c69a4527874a08f400c81e10012177c2c783a906da2c5c42a8d3916520f0c1ab8b14877303f439242ed847a0e9417680191a9235143a688311246152c4358b2317560ee45de8d4d0a4e352c3c98bba90d7352435a874d1a9a149c3b88d4b1a7e193408684ad2b6202f2418cd450bba173c13e8d4d16461dc448d8d3e85db08f400c83a503c20bb400447fb866219ce40987aa85db343c6a486c100a60bb433986831a560a3432c81d30a9e153498a86a51a9a177c2a7854b0b1e1fec3d58139066221841be88548ff7343c2a58701102610d46a58d3d0aaa565a176c6590a960bb458f86a51a9a1c1459188130ea6352c69f8555097e34f2339c0530cb21b041378672874b08f40f0800904820964b3c822d0d820e9432c80530ce71a94382881b1a990e9612c823d03c20024b3c86c11a1e08b412089230032074c17d85e10a9e15342a5858d0b1e16441b98d3306ca04e41918d4b074a198c320868f2bee0db40d7947a874b049c69e8555074a2384b1143a590f204fa11ec31f0ce619ec0f181e9043a00640f0800903a615342a58551047a0294017805f02722c5ca7c84050cf617742a585cf074a32dc96388a1020e29c4265479f9b3a375c3fd8dde847b07a40f5821d0032078400481d30a9e15342a8858d0b1e164410d820f0d1e01b4320823d005d1c9614988f70e1b254416b467b84ba09846cc4673843a00640f080090b1a163c0e4820f0d1d18766908dd90aaa36d2267c64f04cd0e966cc8cb71b3a363413081070066193c25782671322258a176c6590e0e1dac6a6429b9126042c05e42678e9a1ad425786de80a7074c2a7854d00a5093e1488b2e844b2c5459483cf15e907260e9854f0a9a1b04332864080a71b0490640198032248c0298d0f04b2072467982fb0ce5072600c80531a1e096449181e100120beca0283af0392345a029c0191246078400481d305f6014ca028241075e09f436e9207044a355469a829b08063624127837d0662368c40982668537074ca0283af04fa1b74052854d0aa20574111845b0216290a112c1e1001200640299405240e090415589230a96089414d83ff051204e4597429b803207840049405075e09f412082fb05361fdc1d288f117fe508469c837d0662204c6a6429b85da0ff414d42ed849e189400c81e1001250141d7824105f6153c2a5839f11e22ffca108d3906fa1eac198429b849e006449181e10012501412083af04fa074c36e9207044a0bec14d81d904ce253a14dcd4d099e34e2133c66d03b222dc49a8267094254dc3a387610ec61c946e98dc929de07e2133c8b5112622b417580bb017a001c16281fc849f078400481d3280a00641d7827d0dba0aac363854f0a9a16342c186412662231437f866322520cc4274837d257236ac6d68da90eb62422112c2fb1a5607260ec89051165014e02981c904ba0e5400c892303c2002436381d305f6153c2a6822511ee) (ReplayFast.packedGroup 6 0x1a5c28391bd088225ecae889190b89352e21090bc9a871b6459349698a6625a269ece6902063bca618c7c1186134e6091876f04f934ce2f185e5071932d64f08ba8925f216cb2d47258e4a24ba5b0c1c1157d07be0f793649453174c2f184c6944f28a4513802e93c332d45c889e106ce2dccb1b89e293c327841b38bab166e0b1c5b949e193c22d844638b0496c30d9c0dd8b7293c32cdc1b38b7316c227845d88baf911a278e0dd8b0493c3070c3e083bf13c2278c5258539175a16b40dd8b050326059c8a795ff24fa02fc06f8b9d2cb21c649fc845d133a2e0c34889310b72023c244848d084e10fc2c6802f23a215742488b4d297e57545d74d2f8a724852693c6e52921299e1d98a669a4b45748a64d238a6a55f268cc537241132d668c88c719693486284956e9a33501c55f83611a31347e2cd81ac9a3b16440d64d1983822dca685c3ab0c35341eae189a090071f743e08161079e32ec4cd899d124e469c3fe928910052fc61bd83792b0217a2275c0670b1a17a42758bf088434c0c21049918a66264262fc0df2bfd2b5e1f6872d226d280e394895f81be14cc27a895f13031794ab447cd8baa0e42371c7bf269d0ede1db825704b23b4a1dbcfbf04ba3a32125d64f076e092c68343b79a163eda0bbc7810f9901e60c4807881570d9c0bb80ab076e1bdc13c4177875a05da1ead3ad1f350ed677e83071d810dfe02b8675274105de1da80ab07aa217468c898706fe04e467b953f06c211cc501867123561e942b195fd02ee20349148c5f0ee604ac34481a388b6088a0bbc85d1a3202ac4c3837f07aa0ed409c8cf72a7e11cc9a191ab0ac657f43d283610ce2280c2fd854b25b220b43718981243e127c56b85e90026005c04182230d1a05dc0d1840c98bf203491487730d0e1a14b20437f90ba3464055898707aa0ed496c8d1d027253345018cf70bf61b8c377840d2b2a413c96482f906fe009400b802d0fd6317c4c0849f0a45347642e8cf29a33217468e80ab07aa346489694b51a2d347668c866906c207cc023801b039e0ed442e86e3024604e4107876319ee30d43208d1b8b0e16243474d199a320d848cf4d1990ba20a468a83252aa1345e3f583909a2b305409c4cbd882e32f2689c24704ba4072688cd11204a097475c4d11848e091476a43b5876a56b2687cd0f1ffa0a0c7f54d0f85020a248144d0d99ba0ada685c2452c9d341e121901a99f74a14122957a89e3105420b84f109b933ce09c85fb14450ed63b6853909f602ac1ea8cc310ba20a43c68b2119e62aba055c85d0156342c1da926b10520c9c67d8d069a1702ac1ea885d144617eca0340ab875a02aa684c2ef05c5341e7dd941a9a0b52a411f4d0389e233fea02872d0d9613ca67eccf70c8133ce2d78b1516364ce44a0893121ea2c92055c85d081a33ec37a86e3290a0294055811f0a7604e41b085fb19e6203400a80a90ce2148c62f4a23875a288a67dc6f710ba57d42fd813899f31ddc33e877a99ef17ec3f387a1105532f620a8cbd09b933d667a825704ba3a3a67aced504b23f02679c671004a00542fd93b1182a16d497f4a0383aa280c8f3904e99bb1cb426e8720930314cc4c04cd799ae3b4c123902299af09741228eb699ab33546b0825d19ad3356123824519b9330e6618cd5048e59ea66accc3203e09747594cc384be09841248ea887ab0f546614cc58a96582a661c85d238932d655f8b05036a2ea2656ccad161d20464108811196932f629984f2996b1e2c90f4cad836a2b22643c0e314f531962db8c3498a714c49044c4d8b5a184261ac5fb233e58cca884c158bf615d2609ceb704c240f2607c247049239d2606d63322d9302e27486d0980f090c12c8eb8980b1aec3af8e48980700549de4c019d1e091c7d34add808a053256dc11301fe4d3256cd3c504b6096477f4ad78ce256dc9b74aa98e6a1f1ca5647ed8fda1e0442a4a8183260e3a46dc63111b529c61c4938b071d299e3f58a378bfa314a504c5ad244d0bc6178878a823717942ea852d01be131c024811a9323037c08f49058f7616b4ad385c323ad1c9e1e1935a837b059c0c541b18e4e24140de81bf03622f6a0dec727037a24124bcc5990b12595a4bad59d160d253e11f86cb032e17a2491c12d0762055248dd26f047d24260e18a3a920b1c9c52181c103662982478c3f1251d2386155805f09d2045c45d47498e9251a2462c64f007a107245dc0a501e1229e5618ab10e2e2af214ccb6f1726070455d424d813a093414c489d8c1618243a048918bfa132a436c03310d922262fc8a1890f317f426346d189ba1cfc368873a90ef1994138919290d70a8c08c4831a76205423f7cbd104f91f7e3f687ef22d21f7a3fdc79527a91e7e0e881d3056d1c963f687ef22b61f7a370c013254919ce0c281188ce30054943461f82ce49f4920461da6762bf22a6c1b114990e9e0da8b0c874b575c3b9865d0cb645b2191d2b706d10bb62cc885285cf2d3c0dd8af885ab31e4583424fa3c2062a11ed2d11ff507863328c3481cf070c529405387da039a00cc1e10012014c1b6801882bb0d94a3d405380320bec11e8923074a05740ec88ad22d6078400483af07520dcc58b8323080634646bb96231b5d0066029823d03c20024127801906fa153c2a583310cc219ca00cc2fb047a248c1d2815d03b2)))) (q (q (ReplayFast.packedGroup 6 0x128e357877904464b4414e913488c312ac25184ad0e8e115c4f289e709a211842928bb912421f7460b886f131a02cc04d88f889b33b5471c8033050a2e4c8c980f9176613642988c2b240e1c1a615cb9f17662ce461582c70e2e0a745ba909b047a54348128685225113665d98ed51726464c844811d095a12a43ad85010ea6425c83f9091173e426c33180e127e6301459c895b058e2dd2142ced517262e1426c828518862c846888cf504c2011c8b090972a1e41fc360866508361c2ca668ba89887464c5c989132112045c79680f92412479c59c87630526426a489c4ad0952425cb10907e850b13645c28ed51726464c07c8bb30a22422408b853d1e5a0a14904870796421b646888cf527ae425a142cbb316720b1c142829316ea40948fd909a89b32e1476a8e390e0e13645908cf504c2458484b907f2bde1194848876d211113663838ed51c7200cc5c28b93232603e490391e716721b3c37b8bb70bee310c27d85330eda1d8c5cf90912136124c22084670526244c26c4c438246464a383cb851daa2e4c8c98bb30a22422429e8c431642325c36c90971ad61c1c811c6c11a2135ae9e68659194d310e5d98e39006603e49038b39058e2dd4811909b2a2e1c545dc4777814a501462187770ef208ec32c870a99571c0c6558d6aa41b12b43ac8b94a41308bc9038273007a502c83f5207848209fc1179025013a089c8b1d1630165408e274902323f713a4796828b051e3fec83a868907b60b828f3d09704fa12bc4c751e1895a12bc844847920fd471625691c4a3af426c4708f2ca3a3026407d80b2a38b0424523498fa2c241fa4a5cf2d12963fea400c98f100146ae22b853e8aff02447c186af0afd468e27492dca32729340858ed4a2f30bac8c3516fa8023fea8b4c6cf26a1456e1468ffaa23349645be5113818a2dc2653d5ef2121326e64d8b2f05a228f264dc2c9058e290a645d1190e261c5459a4c2da7ea322c2888c90985730ac3a0909b185a1c548894c2d99361c5c6164c2b9932329c3a0909b0e3230aa8acc05d16f1030e0868ed4818303040618b34a29b2c0457f841b160945165848b0b0d2e2bfa88ccbbf16821c5c5d3423d85020a14143823c9a872c1c8268bb4994b2de43c98dc8992f1c246089096982f17dc9a84c11982232946a18c969823446460b86d51821450e31486350e0945060a695b72a7944de24b94851a65446636b86db192944567028bd6a2271c4c6125111918e51ea880c2611ced43ee314961a95e716dc8cf96332c4d2bbe1e6926495db2bbc57986db15d92bbe36b86d915dd3b0674483051d8141360cc933aa04740941428f2ca03b46bc9d4858b24964ec2727ce0d1c9e0c140074f3da2463cf27fec22f275229c27dfc85f27113ebe38c8503018a53627cdc8c706d10f861f0937301d64ee27c2c7bf02be3e12471c7a511c53e1e0f182229f0b0efc19d423da13608f47964f6387661bdc884490789ba037c65e890680a7064c0294f5b8102576a189d21902860f4a0fbc31324a1058e0fb81629a431c4c690416382c60cfa2bec3c30af93d561de91be9e7b08dc1c74ea9892a36aa212c5dd08490cb62f2832c8d9b1fd4366487f8c4a21fa56bc0eb15ad1d2632287489cf7098473d4e498c9259b26ffc5a726a52f5620a8bd480cf0aac0334d698fe235a26efc03524ad231625788c485e31fcc1784dd7863654a26e7c0371eb5373632596689b9304e45b949cf8b6e273a6e3c5d725011c8e391871d0e521374320474387d21d0a6e2d1332525370e2da94fa885f1fdc21744258ba24462196c5dd08490a5e334832c8143028414b4dbf8cc2587a623c1d3188d1c8689187212b5536e607e8dfe9b6f24c487d4db588464df26d7c3f90c011f2e38c949b2cb101de30487cb00ed30ee5e8827680ff126443d84230a6a050c03f4a1f83261fc41f88c3b143e44426cfc4931b5d093e0b3914f049d2f56315863b1b3d2f3e42b91428fbf059c2de46018fbe18025e4cbc917aa2f3a6d9c4dd0a6613c26d7c4fd24f5273e0a389ce9b5b0e249c7838e92d71d7443e896b0b92468a00fc01f220136ae1f680eb1a3e13ca6b1d1991ac5019e03384ef1175038e0a1814701c515ee38c857b2c1104d60a18134988316241a947bd89ba1ef22aec5b9188107be2ae819302ce453c93e81ef005d36a637b93a497930f1c5e44c21878e0f0c6104d9f99ba105c99584dc983f13ac2cf4bd5878a0efc5ea4bc987fa0f0c60f8bc8831f046488a808308b649a40c74d9d8bfa45e26c8d23f28f536261d781e328a136160758c629b07064c1f6933c9aaf03ac6ab455ba45a156a6c0cf790ea63e126bfc3b326e932a63cd8ca89afb1bfca18490d888213f44864d7ba54e35c43e391289ad7198c244408b8116088a643c3f919423da426e8c8699430fe465080eb1ad535e640d88689aef1f241fb8d549adb35b48cb4d5590a6355442a4d75a2ca1bac8e94d7187e2389a6b7d2a71adb0fc46b5c59d035935a61f88d6783260e4a34cc66f0d3135961fb947a9abb18c46ae4d638e7213748b44d61811e04726afc5d5034d357631a873e9a77037c69d4cbf81be32fa2ffc5ff2981356e38b94c281d34bf4074802e9ab3215cb2d406d81ae01b26abc1672c1935563f288689aa70fc49b34d5184460c7ca43460381d6444a2e2c6030f7e) (q (ReplayFast.packedGroup 6 0x29a4246844b04ea099c81181de84eb107c22b81070066054c1428241083a12ac44788d7110a09d2150ce3903b23b5416e9089083e054c1508c431a210a8616e908902a611ec150909b0ea638e40ec8ed5086e107a23dce3903b23b5416e9089083e041c01981530cca073c120826d083a325c812888b20fe02748ae8413258e04ec84d875f0cfa4fcc67b90f8883f458483f84a908ca2dfa16ece391daa041c01981d902a60b7422b841f212211ec29d93d7204a344404e80b3111e22146b580750c92191c0be907f213a0e847b2447b9c72076476a8033020e0b7420f909108ae054c332847b147645bc688909b0d8211bc385907f258e467c192918888f7041c0198153048209b420e8c09204a222c796809d22ba368447c441f88ae13ec76a81530cca073c36782850d221db423b93d720fe4094688809d0166223c445889311fe457446b8c2b02761acc30a909b083e19f4a4f894312de1d7452789eb0a621cfc39d827f1b5e0b640dd8b0885bb38e476a81070066054c0ec866522c241fc16e90912bde19246b5888f083a45bc84d846f8ea2128a20ec24104da02cc04e902485bb3b540a9876d27ae14f48128d11013a02cc445915d0276426c27482131295099e33281cf19fa1c2a0efcb1b09fe2c720ecce3902a6368c6d38fc104ce03e40ec845703be422476a8cf5152a12ac83f88b50826198c6e6940d2842424432a82fb08f611bc84e83a1209e07543c2924b0f62167c3408565068e190417c8195231d077e22b80f91f8200d40a98ed519ea2a5483f84772122192c6e68d6b116a223c47041d984ce03e471c8fc103b2422476a8cf5023a077c84884691b9a12ac45a41df99ea3b5407c8fc1050a077c5bf84ab16321454a7a88d7170e037c16e936515fe2e2c63c8b8883bf054c32c80f9006a0a1428785050a3611944eb89d9017a2c6c5c78b9520fe223c44986e70dee037c35290ff17fe235c98c8b9916022e5c7b281df05ba2e6c2f888bc83b3099c07c8e391f8200d40a98ed519ea07648488dcd116a224c44380b3000e01c403995ef02fa198c87f8f6483b3054c67a8ed51c723f0401a8da31b4e19643b6853d083a50340ee81d90caa41fc84e958d21fe157c8278659249652da20ec8ad116a0bac44991d11e5a13a484d84df09b1099e71c8fc102a60a1476a8cf5020e28ec523841d08ae2a5483f8267211212ac28a88b5149e3734357909084cf115c23b8266883b0a1452385ef02a61b3c522850f0b5642243088545127e1db437b8915124e4244529846718f5099e8488c851bbd054e76a909704c2054c84484ad241a2c6c3bd827d043e3b5484b826102a642242568b1b04fa48343bd865f04ce03e471c8033017a223c47f8dcf03ca1abc21c907e82a7099c76a909704c2054c71c81171e5a1074a05907f007a12bc47b888f11fe25242a9808d02720a6220ec26702a638e408b8f2d1daa425c1308fc104fa00ec58d88f7095e223c83f8bff27b23734848415389f6099c07c8ed5212e0a14019841d0a4a115c0a9907f08ee42443ab864506fe464a292ced5212e14944c7441d9daa00cc07c909704c23f0413e86512c0222d4449888723a202cc7968007013a01c481281c1280a496c3a6909a84cf3b5484b82672112030c2568a4684cf471471c8ed5212e29fc13e940b20fe1074133854494ff471471c8ed5212e098451d8b1b01fa12bc8f08f2d20fe151429f93d914fd471676a909704c200cc08391c5148e28ec84484af23ce09e483f845708ee42443ab864506fe293c6048ffb0a5e1dcc7968065054a22ea8c9c20f1ff50006140864b0cea07e44a9895505d622bc0fe800121dd45be3b192ba990b192c01a88b5116e221c49a967f28863cb46d0909a88c3118454fc51719092a6e54f8a9aa26b02cc28b80ba895700cc4498887095602ca604c03312c74744487967e91c3221c05988c5800e01ca20ec45723c2193c462826102a6240c604841d01fa258c844809d1e5a23848124da59b9a22d445b8893126a23dca218f2d2136045c6d0c7632735302601e810d09524c2405e441d807a302420e48e1890623848488749213535ae0f68885288601ccb3f909b00ae3cb49868ffa992f115c71c810702a6425c01e84192112122425480bd111e222c47f915d083a1854615902518871abc9eb4c2ba7fa084c7fd4153807a0984257815311892a5676a8107007a3f0467a81dd291622d4003944e9523026409480592cf92486812809d0275244e0ee8fc091f304ec84d47779daa00f47e08cf503ba22d444988f71e5a1ddc9f890888eef043448980bc84cf1d1c84b864f04c200f429f87771e5a03f447b88950c42099c84d8767212208448b74777843e29fa383ced50066041c7e08cf50cae4e0405e4525a11200cc08382610c9e12bc05e888f1116225447f88970c425464133909121361d9c29e84d109d23cb402a809901960a2c26cc2171ff512ae003966e8947041ca0890250d8200cc233864928860dfc4aa89591ff622bc4438dcd2ba63f04796826d282d118623085151529118654d851b15210a168c9828501220a1476a8b93232603e426c853b21120474254907f08c22c846888cf50eee4b1c8cf87eb2399118684484ad212e38e40198da11b4a090490386f716722edc23084a304da4094143823d0502426c14e91351ff5) (ReplayFast.packedGroup 6 0x2bda4a4cb3d17861c645d1492198f22bd2489c4672175243e2fa87930b4e451a47fc515150d1f16091825483fb07140fe441f883e1f1247cc6bb22950e962c483a491c32a6c55348cb832651ea45ec0371c9107b634481d10e7207b245dc08f28f522566468c8f192a13f464c48858c160e0a30cca350c322ada3e2d0811c62119c83b4777a4461e2c87c4749990630b239fce951d9a37bc2d48ec88e1b086c0914707848e3b2a269c65909a51ade36081d323a65512310c6c10c411acea6a947a8d03138cac046519a6a096466d46218fd6253a30cc1bf261d18567378ec90aaa3b4a269d1d309a5184e91891648acb1bf46ba45278d120a9417044ad895a2a32292c29d25a10b6e14682db09bd136621180f489a7315c42644ad83862dda255c4570a89128e33e84e92251120e2ea963e847b015c11e447b8ba64542238c5d3255911be2ea92d681db0a4407644398a3e2a4a21bc0651175107e20f907908d238ba20fc46308ca38ca20ecb7b06a3070456342e58bf21eba057cc9b015d0b7652181bf156d0a8653e81288227073c089429b8a521ac2148c60d2c2d0a1693481ae84eb0d4c3e28cdc817b2bdc0608a3c80ab026402a40b9809e1332001c0b9000602f211ec03300e508ae1fa952e8033006466d4219837e2dd2109c60909c60e0a0fcc8bf0185032e8ae95f281870a34a1a40bb88ae10e205ac1d3224502be5278b3b058a2dda02ac03301f602d201ac035043633d47e080552122084c84480c3094202ba02acfc119ea030c01a82191ff6084c84484a100aa409476a803b021a02f4447888b17fe457487780718c2a4ff202ac0710426422402a80350186128476a803b021a02f44478bff117e02ec796821929ee3fea05dc1d31b46369c02f82ab180a1fc40ee907f08260124005917e80e300d4038821b19e901c610990892136030c2508071204a3b54086809d017604ea038c213213601c4065877900aa42243a9826d164502ee0fc88ca80e3084c84480c309423f0405d8fc10426422484d8753018612840388ffb051a3b5401d810d0e1a02f205ad43b2b1202d2109c213043600d2109c055018633d476a84bf20fe00f42508913053622d202ac035043601520fcc8930171054e07e9400822719a466e40cb843e00d205dd091015f3b54086803b1332373202ad09700aa42247e0825b0186128476a810d007602f44478bff2c01015684b8fc104b6030c2508ed504fa00ec02a8ffb00e242443ab8dcd12c222d435a86b71126426c81280bb012e4c9a02ac03b04b6194401a80c30942598c45688b5116e4574449862125060152038c2190069015647b80af23ae409201ac0c3094238e401a815300e2090402a908902263b5468886c10196424423481d91e5a5014a0b909b1ff60a3443641d980660264ae9890f0169032e10e803480ab090433281cf0186128425f907f1daa344401b81070d82076484d8763280a3cb402a8099016a223c44588ff112e546484882130cfa3fec14580cb09a21b44154873e83b3030c76a84bf20fe11bc0fc407182a600d471c80c3094201c484481131daa00cc05e888f110a076484884692cde015c8c941d9818600d40a98e3900e23b5401984a12112044c05e888f117e222c8ae81d9204a30ac30c82131ff6015c14081fc83db0abc36841d982a6030c01a8e3900e23b5401984a12112044c05e888f117e222c8ae81d9112e09b4a028f2d023a084c02a80991ff60a2c5378c090a0a032a0ecced51c72426c26f8ffb1242426c71c9089022609b4afb8f2d023a318c2698a6c80e3030c25084bf20fe3b5401b8107017a223c4458893117e23fc442915d11ae546484882131ff6015c26f909b00e2409461582810c3207f20a9c0351c72030c25090971daa00cc1308107017a223c4458895112607b445f88ff110a457431088d703b240940a990890eb24ffc10e90910c8a512a0fcc21d2121076613086b7185642443ab82e482a7128413081532136041c6d18da700e242443ab951905ae41fc25b84bd041e3fec14481d880e3225c08380330ece19f48d18f2d00aa02641098ffb051601c416981b30191054e26f87491ff6084c84840359c72030c2508da31b4e3f0401a81531daa33d4383810720fe02f420984c3097e12ec331888f1116224c8448bff117e457446b8dcd2826508484886130c2a195484e827503f2426c35d8fb90ebe19f44068285204a02749fe822b1ff609fc11e81d1180a25341a8912b2af10a166d1940522763cb47a08ffa83f3041c3a9941103f2409213ac2fb097e422425d84c308263b540838cf52a8e09cc38081f9213619f46be878512ae413a0fccda31b4e1d4c16b829103b30e0c83a41539c723f0401a80c30942425c12d9663116a224c2938ed48187076410d81d902a60a146d18da71f8209d48448ed519ea00ec061907f08264f64331803f2c42012484885b508ae11c4325875b1b9a503c45a88b72136224c49a86bb11ee44d40fc869d1e5a025c7fd866d03a24b4432087c52a95030e7e0803b018612a405e888f17fe244a13acfc103b2054c76a8cf5007609d422b84832122192c6d2427583b2054c76a8cf52c4241fc4898777115e1d1c3b188d12136042c16b821522b5099e01a94551bbd076671c8153050a076476a82dd2112107c150909109121d6c20992c70b6a))) (q (ReplayFast.packedGroup 6 0x143c9f248ff95a25284486407f8a6a17e4211807f098d0c4e07395128103059c04085b7229e0c4c9a4485182ce0f7c26e808f229e4bbc7ad43e58a4223fa1e9c50b18e501b601783d300d90f7e06f9642803f0f94991885b26ee2144394801f29a60f7a5ead133032605b49348889846a29c21efcd691a1623c20d1c54b111100ae1f28f692be21fc4a55932310b64de41ef93772c524deca0387c301a24f849d8802b2a0a57b40d14bcb81ba0fb415d4adf8bfa32fc2c68a1895973dac5384abf81ce550a548c5d5235929f61f88a1d14fa580a2e3c5010b8d07b639581ec8c27215c30941d9893244da07dc0fb03b10006121800094d703f4548407f882e01fa44ac0e714d51d263a48894887303e421c461981f21862251c2ab0945133e13084ce950b039c6df44258bae10924c7c0e7159510de1518436923f247c63247f581ce2b7a3a1c0e722f90cc607383308777039c1dd463f8c7e2f520f7c0e703dd01fe4e7807e8b271fd488244eb8b2613aa219cbd51a5d0ec63fa930681cf0ec407343a98b4616bc55f431f8a1e2a1216ac5332a39093e28d86e283ef1efc56a40e781ce2edc1b281f701ce0d420fbccfd01cf039c1278bb9049e0ea416a824f0752039c4318d75063e0ea41278b75176a27944f38395086607dcb1b88c71752308464044338752364412783a916ea10cc6ba431f863e4c3a1f0c53908dd0ebe39683e0864314ec55195bc85bb06ec57a424f86ca0b74073824f0e860c845e583af1652064c88b82bf16811d0e12780e715d20c861d48321049f039c12783fd0e86263c43183af063e24224c7c98f0e870d941d7824f038248fc3a18aae931f28d4127c0e7075e0ea458b8863049e0c7e8df831f06da3002127c3a91a3e039c1d48863049e2de42d687bb0fba17c41ca9111247e2d6459783cd088630b44c78996980f2bf48268b789803301c6004bd3959206fc52a4aebaa464fa45cd966b17192a8e29d962a931f266c27d8691124e45a43bd42d585aa2ed220ec5d523e1093e12783a917662dd41668d74849f10741d4824f161a06ec5bd441d849e2ef420e9637049e263c53bc2c7167d263e1d4824f16f510761d4824f08390d5653b80eb1545093e127835906a912b64638b0a86ab0d54888432181ce2df2127c4ad15d6093c0e08ac3075e2c8c0dd8b092c6e325a127c3fd049e26641908b67209a2bea190c7dd0be20e543e08dfd27b6266c493898f0376515c5808f4d15fd093e1278321075e0b3458a43218fba17c41ca87c11bfa0f0c9ed899b0386249c19093510b5a1d64393424f83820b341274aeb81ce2bac5df4bcb83862952575c4ad01ce0ebc1668b2895d307045644ae19e9a2ae2190cb8906422942519c1bb161d20d6a378b08895b0ea425680e716fa2de45bb8835209a2f4a41ac5ad0fba17c41ca83af162e1b5c9a8898d132a413412a8e45128a4a3494e8c1b25221c3c5ec9115179512b61d480e718f612b441a8b58895b17c45dd8c7f15d21eec2d687dd095a46fc62f8321077a1f8c4cb483598f6039c2f8839516fa1f741d78b170dae4d444c689951c8a251441a8c1b24ca0ef457585ad0c224a4429091bf15c228ca575caeb18ea355c6114c7b96b2039c5bb85af02f217c41ca8b7d0fba0ebc58b86d726a226344ca8e45128a20d460d861125222dc4597829909f63aa20a5c1c11585039e073814b075e2c92572c1c115892b8e2d1946085db12541764ae195c6146c2848ae1236e2b92115cc7b045613726d2caad037e28e20f8c3a7158d039e0f880e71aeb0ebc5904d358b6a02449a486af223a3e1a56ac51b0d2e4d3a190c321243107c61d480e703e2413456a41f183e2039c0e0888d049f0ebc55741f18752039c0f8417f82fe469430841f78b6e05240fb824e9a3f18645214ad5875e2bd20a5c14b1782039e0a58d1f01ce34d44468d6a81cf052c68f80e7057e2cfa073c0e71a3e052c1d48d352cba01740e08ad481cf347c0a580e71a6935ae0dd8b0c9a6b052c5db4d1f829633f61d48b7a8297347c67e814b0752597415f8b3c9a3f052c1d48b7899fb052c1d48c6196f2316e5da81bb1615316662c850518b5135628e851718c1052e1b2814a85ab0b545ba414b82960ea416e965d09aa07043a1c2bf156113561d4965d08670afc59c42dd875251ea0a5c2dd19fa09041d4839513a2273426a8afd07e21d0c5ac965b10d2052c36786db16de14e4619929b0245052e3df83f1139a27442d685f1274e1e3465294c9143a470461987230b16052c219857285bb33f41d482dc99fb0ea45ba42ed8e520bb4b3a954499ef527c2848ba28f3f06fc59043e381be347c65f43a58e560f8c3cf885b0e564c8c1f193350c02174c1d24c9b848e40fa176c72905da0f02115c7390455325e16682bf167532366dc8df8990b3c0c12390429907391494f8b3c98f70fd43004c5581fa3cea621d11916ed30b6933926518a930ae1fd839298131b5c36d8be6972b520c15d4aa78e2e1712080c10f0202042c6f44a95814a0a8ca0e4a939ce60c0c75e4a7f8606416253ed40526cd1b3655483ef0f3e52b43e18d7d0d9a35f432081e72b4129be446836894db1efc91a4a698e262af24ccc3c907862bea4c7c6d5182d0d2e1a5836892c30f3c9aa48018fba1eec40091c88ab717d42ad4103820604346f4494b8792) (q (ReplayFast.packedGroup 6 0x11cc0b842dd963605c4590835b162a16b43cf80ab164e4b2458c890d128224c4aea847282e32c845928b17124224244908b270fd60b74a168af51a160fc40c98b23230255d442b8b1102e2186c6874921962e26ec5948921111a58b24ddcb170f3e26f44dd81c103762abc57a963715a22c4451d8b1e9a171e7c28485150a362c7458d91b716310b7658b81c1162e0b745948aaf0376223457a42dd85ba2c5a484cd750f3d0b7616e8d0b1b06242469c4d83906604843cf4d7582420b7269cc5f12a1134be883886294770f1c6ff49098b5a2c923cfca3b0f3e2abc59081b915ea2424b1d4d0b8f762c9230fc61f034a30ca0efcb1d1376142c28281df1476328c58c4c8d991a323a684c8651f4d0bb629582ec869b17ecabb4347869a0d1c1c4423783a608da654cca9071d33f60dd8b4499530d0468b4c9dabb243943ad90d8992f023412a4c8fa19a1d4c3ac90dc991b1d443ad90d498ff17bcb284c49965e2df41e88afc988b06ac02d4c0d848a39b42aa8eac97eb118415d4be78f261e6c5a94bd5814a1b2c36485e892670e744994bd3a33e303253acb0d15f229d45874a9f8bf2589a3dec5af27c5118607087bc887314c4a5d40c58a364aca060c43908c102f605e80c1018a2c0a53cc5fb2ad915362a68a7888871eec2d6934f0b86110a21cca9f08712f362d99354887310e4647851319292f1e1e68fae81ff323407f81071cd12b8625394bc950731146248ca9193929663c994bc804b009452bd123001600bc1c682f71e7916963cd85a48a9b296452b83cd0a9929e65418a65079629e253ac33f161529c653883cd079e2f32538d55517e929661e7854c93bf177c9118687052126ce2f795a682ff17c42d7817e935f17b4ad349978a2e2f9a4b0c5af0b662ed2499c795246d22a62f285d5098d228e28a8b0085c313cc27a844f05c122260428119024614c49c6483587b2016a230c46114991ff659c871517651e5e2d393008f23396c72385551c0d1d2e25f827c8e232d545a98dff16ad1a4e8e992a2804b065c01288888b971e1ca9f454d94ea0f4452c445bacbe2b1a1ebcac5037e29421d5c7bb2a0105860b083cf2352476a19fc5ad26a90b8e0229140833f00a400e8015004a31fa0c6c5090a42292202dc05b2316153456040ed906a2eca02dcda5160d007e09c83ab00b6064c1ec801f0bf61fac685401f80b60d9c1b0835b003e03b45628bb513de0eac1ec9133032606fc8d793a926ce10345288bd514e2029442f81e5033d03b602d8367003e0f64239835b075603b49bf8bb916c62b045db85b302be1e54aea9355259e25ec1e6870f11ce2ce41179305093503b62d683ab00b60f64899819306ce11cc1b0835b003e4dfc0768b69156a27245b587950be2577ca8087dd259e13ec4be870f124e1ff4367874b037e2d949d49367081a29043ba8a71014a08740cf40ed80b60f641d580ed045e4e7c684838881db0d6c1b0847306ce016c00f81391f7e03b41d583d92266064c2a591af23624ea49b3840d0b16166c53880a513be0a440f2818d033e33f42d69355037e0f3451e419f88b634e20c6c5ad178a17c4aea898517a625144c88aeb174d03b62d683d903260eac5648ac726aa0f347fe8ab0803f0d9c1b080ed0fe2007a076c139075623c43f88d831a1217e4b01823507b244cc306854b06c247048d893671396325c2c5859b0c76549407681e504f9016e1b393d5031a04e42fd87eb272a256c1b3836106b60eac9bf805b17722d8c5d98ac10b66067c1eb84091672468491d8c1a833f2c1c0b083cf0fd617ec0cf897b11ce391419d8c1b05be228c59c419f958243d48de878d170a16d4171405b827217ec3f5939512b60d9c1b0835b07564dfc02d8b09033e2c0428a85ef27964d3c3c69145234216d420482e2833f256c02d8b0f027217ec3f5939516120d6c57d85ad2c2a299c204878d178e4c5c57b897b1c8a306a02dc1390bf61fac9ca895b06ce11cc1ad81b526fe16b45648ac3156a26cc4d783cf02c2462c19f8abb0a2a17bc9e59291269e4d8456a89970f2e1e4449e86930e261c442e588a90c0a24cc02d819e867f3d345338ab90f1a53420c6c36708e60d6c1d5818d27aa0cfc5568afb160e2c3458785af2baa1e542f887dd26aa4b3c4be83bd079a1c3c4938af709361ff4117820f2c0d0cfe35485ad036a0cfa354cbb916c62b045db85b312c10cfe5648ab512c22b1a0c6c3db0d520634585818d160e11cc1ad813915f62c2458687bf0f2a17c4aef88b9279613ec2848aff16022c0c2da84491b6906360c68bb506ce4f020c6c3ab07b61fc41b3847306c20d6c09c818d045e2f1c9cf83891b5a0b8c3c385b525ce1c3c39c8ae116c62ecc5608b850b8a2e7a0c6c7f107b60d9c239835b07562b849d585b302b62d8c59c8bb70f7e0f2caea897b1152239c19d833f05be0e340c6828b033d2b860da918b15862ad456387bf0f2a17c49e588b915c22aea685c38d1a130d9c1b0901d027133f6b2f840d186607940418d38803f00ac00f4c978fe2272ca7894ce8d530eac3544c818ff607c25e3c3ab045e4cfc1c48195178d0b8e9d982e3276131fe89992fa98f7143c9a74c7581ce078c92a4be78a422f9a639c793261531960c28122985b039c6844c23a7a61d72610c86721b12b460c98167229e49f40468f5a921b) (ReplayFast.packedGroup 6 0x2dea3f1c7e318ce31c42838c7c90db28d468f4801821a50423dbd21729462a2a2adc55b1ad61ffc4ca892b26be278a2adcdc915c62df42ad8b7a8f5721a4713479781ce2a0a37bc5e91432182c39d463f9a9e096467846339e0a3ba42aa8e7689bb00241238cee874f17e49da857483434d9c80481a121ed0cae7b4836b24a105f6319801f024205f41d6836715d905f61d684dd02fa05e4195801f024218cc2038f69074e30420bec13902fa18cc00f80e709ba467c0908c150ae618fc608858b235e0e9e0da8c09074d18fe60a85730b6e2bb20bec4dd003e1f54b0c8367008e18cc09083ad15da102c00f8121220205f431ec2611bf10f6e00d81d507b654cc349463ba05e409c7f38e23206e18ac759463788ce21b2319c4dd2696102c00f84072162039c8cf90c7043608741078eff1cae4384806862b8216119c144886c89e3326c77f44dda69610e600f812108162b62217d6791999105e20b825b1d81105e12d8efc882b007c60081208827105420984170a06142c64a441791c2105654e84150a12143454c4415953a2a5c2908c908827326454d851719250f562c48599091612fc24643c984c23a421dfd4e31d59090e37b812083ab090c0ea89cc86c717c42d6880083ab0efc4e189e503a607544f883c906c627d21e4c3990be253b446389c717f61e544f643bf877e07044f243bf877e074c0ea89b1136e064cb1b8d17137e0ecc15f8120877f06ec4f243639ad253b219ac1931a2d0a7e86b8f4884f7074c0e79547130e0482121c27b081609ec1d689c3003e048431e81d3039e18b40ea8243053e0f5419a83050f5a24b219ac1d3039e07440ea8e8107aa0cd47c482471cf10a7e203827a8487007c090835b142a18f431687ad1426074c0e78795208a090c7f1427ba266007c09081d3039e102467d41bf94ce04820dbc7c1178d066e31293c682f70704559402d8036074c9964029911a2d5a011ccfd15f1006e26e86090036008c014895b13ce0d6c49089b9125e268c0df89b50b6e52e2014c0290036008c2fd9647137100a64f7805d134606dc4e8402382f6066c0168029004627ba0cdc19b005a105426e8417053e1edc48389ef18f226e20cdc02d082a137420b829f0f6e241c07c802913de286c21789f8805b18ac0bd827b005a18dc381802913d627cc4ec86d510d2066a13dc01b087213720cdc9ef0c6618ac35889d521c105ee4d189e7038600a44e8402d8052279c00d8f9f115500a64f389f306b627bc2d6801f0c6e18ac4e480290e16276401689eb2522250449895d506c22712016c5f113de16b400f812109ba0efc27d85330c22268c49f81bf02f6285c4da40298036137420984170c6e18ac2fc8362803704e44e8801b138200a44f58139079221a4315819b0c6e1c0c49c801b138218ec3d584dd082e25fc87582d10eae1b5487389a924fe5572014c9e709ba10543db863f1349006e1e4813913ce006c13d89ab1212008e3cb8cbc803726ac13d819b13ce137400d8c7913f6070c4d480df1979006e4d589e704f616b44dd84dd082e26b42788db3277e13ec308893d1c8a26f400d80230f265922011c9e7137616b427884fb0c222504498922700460994ac78a108047563c507401b93ce0f2400d802d0052008c5138a2d04ca28824dec3c724cd26b64d584dd0e5204e41e48d2f0e1e09ec4f389bb0c7618ac3d5841312fe27dc8658af1078e2b824d5c2c713d524260e189ac8f2f137400d802d0052008c06f805d13fd09ee13d82c7145509ee4f389ab09ba32f406f89fc833727bc26e827b0a5613c4387841507820f2400d802d0052008c4f9819b0f2e27da13dc13913a204e426e8415121209ea4ddc3c90bda17c4512497f8792006c0168029004627cc4f78793033524e61e489f2877f007c26e8417082a340c1df43c9879226e4490c9e72966594a486cc551e090f26490892f003e04841d687eb121a0f22497d4f109b924864f384dd13a2070c0e089a318be26d2486c01f0c6e00a431f823f07b22a02484ccbf29e522aeb2689d08f3f16ac93843cb88c638fa1e4c9a3059e27aa1dfc01f0242006c31582ed22ce3e921b1d357098e14ac382435d9f760482176ccc304f309e4090427b93a2268c16889ea84a309ec128812085bb118408c42258f2a25fa0efc941126224fc493893d1c8a31ca0b8c3d9159504860b88aaf03be2c5ca4481df162e04843cf88c7162a0efc57341df83be2bd4b22822516521e7c0ef8af5187a0482112c79f03be2bd40b88121077a24e45938b2106b62c541b08b1300562c8c5928d0b2bc1077ea0c8171824205c40ef8b171eaa0d7411241df82e22ca409083c307922c544638af482e3077c57a81711a622c5a0b8c1df15ea04841ad8b1502e20f2c5884171964a0d6c58a87bf0fe205c4593932306c62c8c5898795164217c4ad493cb15aa142458d8b1911562c720efcf55024105c609083bd02e246fc57a4171964204841de8939285904865908b2502422abc1b38170824305c41ad8b150f7e16b40ef8b23036a2bd468581212be22c9c1b095df162504860ef8b231a161e7c5948d390241077e592817116420d6c58a879f01562c9c2d681df1652499c4ce89312baa24220efc17110b60b74590835b162a1efc3cf80ab164e242417d87952bbe24bc17683db283642d40ef87ae9213)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3da400a8170981b37245ba8b7116da310c9ef949e981347dc5b14bfb97aa2e7c2838b8497ab146c2848b8097a714245ce471397721c4c5cf4bcf9356069a49cc70d10cd18be6468757191d06463178497127102b60c880ac8e1b14e43864ae995d22ee25e6c1c115712f1e42a87610e4917d65bc8b7b0bea2df25dfc8631a212d96306939d1677073c017804f098d0dfe324846706fd284e7628e77060e3c12508c9f7160127ee5808b9313ef06ec5b7497f8bf214cc24a95c112fd27a61978139177e0cbc5d9801f13d22d444fb8b090c1a470c5dd8933177a0f640c987eb075a33141c78a110d9527de1978199142527a61b0832f96ee2ecc19781c106ca2b0a197cbb303822b0c5d981bb1612231c4fb8bb303762c245dd8b51177e293c4f48b652c6e2cec4fd899d126230fc4e88baa848309041974a7d848229f209ec24102792dae12090fa869b09045ea4121869a04823f7c7ef0241279e4f38120846f08dc0904b6984822f4a5b3d4e90241277e4ef8120804b0094090431386260482594cc7502411d2e3a58120833f067c090401f803e048255fcabf02412c9e69a81208d9b1b3409047778eee0482310c2410c41076612081d8964b09048a1457f848215fa591c24127dd2bce1208af2923f090448f4b21848245ba58fcf8702412c767b18120963736a40904b199b12048258bcc3b024107be0f78120938b27140904b159afe04822b2c56502412c4e120913c96234e8c0904af5848233fa578c2411a09253e120894e95db090461a491b8482246a575c24122ed049e120812695cf45240904ae3a74a04824ddc9bb02412b8612095f695a30904b0c489584822252542c24115092b2e120911a955f09048cf4a9da59a048254dd61502412a66afa8120952f443c0904a838482573a30dc2410c35126e24d81208d9709043654a81a4aa048253dc24127b911fe120847e94f3090493b4a67a4160482475c8eb02412966a19812094af55c40904a3baaca048251bd563024128b6120952094570904aa84a2784824dc2512cf730241288612094048fab09043ea4a1ba6ca048250cc24122591b2612086c887570eac09046ed8dda0482375c6eb0241285e12090f284e309c409041e583ca04820f9c24103e50ece1d9812084df09bc090426d84da0482135c26b024108ce1198120846308c409041e383c60482373c6e702411be637c81208e130904384470b84821c2a11fc241047d09f613e812084ef09dc09046ff8dfe048237ec6fd0241079e0f381208de71bcc090427384e60482382c2410e090eee12083ba845f08bc0904235846a048250aca3702411c06380812094270d9c0764a11a70e56ba1fac3f5238d283e1e1935c93ff17a48c7849e93fb27f45bb91c3161127f64fe8bbf111a2c224fec833287d27ee3e0965918be2e824fcd535005d27de0e18bb28ae70c941938572865f0cbc5e949f5851250a24f9c25f1de927be12e82451bd916a66fc8ee91d4a16a477d49eb93d6097412f8ee51dfa155473a461599ae27bc30a82471e9e155480c49ef84ba303231dc2470c75032e17580ca93d718541308f6120f6155484a425ba106096c7db4171803e48fc463819302e1105e12c84168c3f1b1c112415b925e07c41b0815a8037006c30f49e7803629e211bc01b046d277e00d8a56804b006c01249d98036277a4eac01b239d1a4e00d869280db006c03649d180362b42190c01b06410e9600d83a48d9b006c366477780361dda269c01b09a51ade00d86b68c27006c30940b5803602d2148c01b05210a1600d828491c7006c47149c980363d6a4e3c01b1b5d1c8600d872081c7006c07141ef803607ba4e2c01b1af9063e00d818e8acb006c2b240e9803603a24e1c01b266d270600d8d269023006c40840538036014a392c01b0e49180600d8600937f006cb32494d803625324ddc01b266126e600d94da936f006c90f49b580362f3a4d6c01b25a51e9e00d87a69357006c93449a98036311a38dc01b0e35269600d8dc48823006c20849a3803639024cac01b2b95262e00d950a92e3006c62b416f803605ba49cc01b2541238600d93e68017006c00548b1803630ca354c01b14f5190600d93148b67006c8e943e38036448a1eec01b12e10f4600d91248757006c87c422580361902017c01b005d056e0ad8939176e0ccc1b38ac1169e1aa45e68b07079a48fc59c415b86ce2b045a78939176e007c090879507560e745b1897d124e1ffcabf86cf176614e40ad8b0708de0f720adc7950b66007c090839d075625f4493957f176622c42df897b02722f343dd815b07a22ce4aad8b9f23aa48cc5c241f183e224bc1b083d90036007c090893906b608940ea83e3186626545d291af247e4d9c09c858b167e02fc2fc843113160f349fc88e11715265649c801f02420d9c1ad89332b2908963dd8b69044a2d0a4bfc01b0a7217e42a593ec83e307c41b3895b86c225720f8c93906ce007c090893303e108963ee822492732f145dc8367159206d41b0801b06b617c42d681d5161e2dac5ab95d507b253c44c28c33174e2514575492f97362e645c9801f02421eec3ee8473044b0e7411244ad895a2d9a2fac5f514b124b620383929257211cb3b4921803e33d40904909829a05440269510920f206c43248e18b36162c91c435d84fa0d72455c39d072e) (ReplayFast.packedGroup 6 0x2c0a290c6f9003e2842280c5b329590cbe19783ef0f5500ae00f813d09f600ac7028bfb174203745fd84fb1176048a015c13d09f61404070811d042a00aa0bac13d09f6039c0ea8701103615943cb85150a361404070912f16fd04f63f18175027a1cb430084fb13d2148428d951d003e29143018865947207c452146038c06291a41cc8390a4214745f1483994b6146c53147e382ea007c09e84fb17262dd424a81f11b562c1a0bac13d0e5a13ec0ba8bb30a3254745264175827a1cb4300851513d104f6300817506aa1e5c38786cf072a007c3f18b9317722dd45db8b9f182e1f740f88503131a2c1c5268e4501ba04f441c47e3803e1f8c27f8b6f00462e645cd8363172d1f8e5c785170fc607c4524923f16051f8e00f8b708f2f090c4f4435586aa140628a8509171d0d565c98501173d05d630086f913d2007c27d81750566047c1f687e282eb180435d86f904fe09bc5ca817517f61aec37c873b003e1f8c53087010df2219401180e725e645ec1aa87971e0a043452643558a4214241aa8aa106c62a923f1ca6103e2271c290850914bd05d637c826f0c021aec5ca801f09f603740ba87e28c031cac3a4860094c32984638850d1515298629085091511271e56f850d14c11d2600f8d788c031cac39c86bb09f6180437f8af90e92024420946018e561ce435d80e703aa007c2d989c70c020acc59694a50fc62b3c5b08bc9176606e45668d1915192f2627d8bc915be143408f8a60979313ec290850915120474047945896c32f6c5ec850917b92b3e00f87390e56039c0ea89c70fc6180415984fb03e22d845678adf0a1a29845d0c09102392b3e27d85210a12297c08e808f03822b3a5b0c4fb17662fac28581c114c6358456147e38fc607c45b08bb317c614145f54b6196c22b7c2838be096c3146c2848bde965b13ec380811f08252be637f86fd19561d2256fcbe903e231c2530ca6103e22a2a569c1f1179129de0f8915893b32eec82689fc9347268c0f88acd0db229da4d1c9d915a607044d14ad397e61b645f24295852a50a2566d46f176529dea628c6c93b32f5c36c8bdc93472b3436c8ad2921f405c1829044904f1dac483479186920ae230dc143005d16668088f99060a3fca0f8c1bb03e10af61fe904c83e3514cace8bb480570ae41b682bc8047039c5a780e70046186c0c9890f003e0f648e181ab2ac2037459581f100560b0c5a841f18046186c48780e7238655840c983d90356037459580df1696231c5a188270f222d5c61881f116a5008e07381990046039c2cc4939955e1332487c82701ce2d1247fc4930be61b3c47f4827904e039c5a9482787fa039c01180e7104e2d540ea839512722d5c0e1890f03822acc51f89d11699209e41381c101ce2acc1d99637057e2caa49cc0e70f79209e0dd861a8f7b0fc48df817a8f23039c1d68b448c37039c57c459986ce25721d4c61b2c050cd65b88b35058e2e820efc593129d039638689e901ca1c3c69d923f191506be1928154827b0f0c60440fb8cca04f2072d23f0e1a27a405680e516820b1c5be40e583d61c344f48171015a03940e781df035e2dd4597833501f61d045b88509075243642d5853716d903ee29680df01f6318a1d4c5f10fba142430892bd12790cd62cd816702e632fc55b8b5916e216bc1e687c10a1234e20d7c1eb0fba1c344f48171015a073c0c981af0b36059c0b98cbf075217c41638ab1166a2cb42d785090e4d06be4f487910be206bc492893d2372166493e81a7229e02fc06f8741066a1ef45ea8b8321b2045c4e447bd8a6e328c5e990d88b3327a40d7893d038217c48dc8ab90a6e0f7c3a08599157906be3ee8e4510724a7c1de81af017e037c6908b3483bf17e40ef8ba913d22dd459c929f133a24c49978bb48f232dd41d4d5b313d1077e2fc85eb0ba227a43c883a9104e2adc6e487bd03be2de23dec5eb0ba246e43de8b6d0a1246545b8482787522d8441381c123724f8c55c8509232a2af2413c93d03be320a3c8c5f90bd617543ee89e902ce486c0d383bd017e037c41c874113362684350894523720cd45c18b9d0a6e166628490d8866b13145c0921906ca04dc8f78b4a83d748fc072870d015a27a453b8b7a81f71d04b3b88db197e568c227813d1389039619a80e50e1a0b344f440e5815a2dd438689e9127202b40b884a116fa03940f585c30b921f6c0c98a9b15be2abc5b885090b3228ac5168017008e209c60a8dc9181a13143c884570a6e03ec77948278326208468b838f07d24fda2ccc9e916fa17f426488270a6e1e345b695fb16f107ae07280ad0e1a073c19a8aaf1b3a07aa19ac171153507ae4d18b7881cb24e42fe817101ca039c3ed882b06360cd2072c0ad16f224e42fe870d039e07a40f589a30a5a037c6318495197e31742c3859901ca27624d1c5ad16fa27a46218b71251a14244cf89a1123a2514a4f86111b9217044d194c316d927664ec8b64927348fc49c4c339b46304612e8cee9677064c1f69390927305c454d81710e1a1b2c3f58193297e2b7c3a089e919163782056c17124d624e4056923f02e21c344668741003e27a464590e90dae0b0c59f49398e1a02b491f801f02e21d044f48c8b19090b861b081f2815b48fc386852d01be125465f8c5d05c246740568b3b0b36357a0b8c93908160d8420481cf1162)) (q (ReplayFast.packedGroup 6 0x7c06986f91af21bfc3768229063e00ac14d82ac863f361c6a783051bcd0a6e33e829b0e750ab600f82170046034c37c8d790e0200ac25f8a9f04de0adcb1b837106de095409e8a7717de3792114c0e703aa1c6a015c22900a2034c37f87010df21284015827101ce075400f8d790e36140c7eb87af12ae154c6a5422981a61bb437f87010df200ac13f826f04e2039c0ea801f06ea0dac1bb82291af2147c4e2854f1b963f5c779903522fe251c85e88c917fe0772114c27f01ce075411485b329c108a64838fd71de640d48698dcd17fa251a102c95105a50146069801f0df235e4028413d8982281a028c0d30dda1bfc38086f904e2007c09e84c10972081411480510c62153c3c483750ded08ae1598c0a80a3034c09e84c1097e039c38086ff003e09c413786f90dda08141149183097207544e2836b0d1219f439b82b500a208ac1a294d48457039c19582f880a3039c02882f906d20dd41bb81310a4608aa028c575068a014411587d92b0d08ae0c5811704a9014607381d5045606242dc80510a8646d4230422b8b761204ac34229898212fc07381d5004606343d686310f021ebc2b7858b0b6e0da411582030e760d4c29681b187e606c2102c0d3027a12e426084bf0dfe1c0437c826f04e2039c011801f040a063469483390f5a1e0c2f480e70f5e21ec2b790fd0b6e0da410187912b0e0adc0d287d8840b034c09e84b9098209bc073801f040a153c3c4834106d60adc1b482151a6e2fe2102c0d304de039c0ea89c506d6081c15b413d81a61bfc380802b04e2039c0118fd71ef20c3c18190db23064172069c229027a1bcc07381d501a633743c287630ec21d7c3a3802b04fe09c47eb82ad1de5034e137822901ce1a7c1b5813d0936081410a801f063e0aec0ea812f04fe1edc3b783d304aa034c5fa804d0f711ede114836b093608543db434186860d0415b469f84520dac00f82290d3e1e1c3c28789027a090c18f827100462154431850d0fc7095453b840315f91a7e114813d0de609bc07381d513760dac1038d0c8ce7029c88f4229863e007c12a813d0ce61a7c3b7876d0ec61d1c13f826f04e2008c07c853b045200c497f8e7084531f8c16b88d3119e2ffc8ae8229060643bc3258f7c845308a47d347e39d8a405ca08906a8f231e4415d47d9822e06c2339c31f003e095434f83d3027a1bcc00f876f063e09fc29d90ff28f619cc06980d9022e1ee600f947b01f2090c3a380e703aa008c16b818111a6272453b8bff0f5e2fbc0ee90ca87a704f400f831f04fe0f4c379801f04aa14ec87f876f0eda1d8c3a3826f04e203e429d8fa70452457446782d903e22bfc7e68fdb08ce384a114c94704521ae4745469f8d3e007c18f83d30f6f0c7c00f87c48d3f09c4015813d04fe09bc3db8e851f423d0c04e869f128d1ede015802304fe09bc54987b90606404c4a388c917fe1edc3b5905c8f7300ac13f826f072a3d444a388c917fe28943b58f788f6f008c1ca8dcd14fe289227bc9bb0fe61e2a1e9c18528f50ab601d810b05ae234c5ff90ef1b9a0f4a09ec2ad076613dc18f802b04e2008c073801f2a6204f4a3d81850f89140e011890726d50ab618f801f04aa007c15683b30a060c7c1378d7901ce19640ea871b01ce085c15b8a77077a29d458342ad8a060ecc27b831f04e2039c011801f0f6e21a4a9887d9031a061c0c29507044628c43dc811912f214c405f82ad10a60cbc53b8b07160a2c3c26285648fb3039c0ea80232a6206340c2814702861f2616e82548f6f0c7c3cbc01f28f5180681694412071140e1d9826f0c024c341598da1022e140a396c7c906a518061d993f30cc213dc18f801f0c021a0c39c853d0a82039c1b4809302311a0e138801f120e180e011818d04aa19cca3d460184de0a7e1f3952a831b0a7c7d8818d20d91486aac85448a3f19f434182b68a1b42d47e2830f1ed9140e15b81e127e513de1d9953706ee0dac18f826f003e13dc1a182b5056e1aec8f6873b01c2095227bc3b32a4a0c7c073801f21e20be4098947b29ba1ee412a44f5ac6e0f9691f886c827b04f47ea8fab060e3d0a09ec13d20b60c0c7bb43d38caa434218fd23d01ba007cb1b886c84eb3f5c7bc830320b906e61588274831b0c3c7ae413d860a0c3c7ab402b863e06345c983d3031a06e40f8802b027a13ec00f86f91766147c28683e5138e1f645f043e59b0a2e7a1e9c18d005629320c6c1b903860c7c0158a4707a600ac0c6802b0df2293a1e9c13d09f60f4c07584f5130213da1e9c31f037207c4015813d07a620e43ec899714b90f4e18f81b903e200ac37c81c314b90c7e0dc81f1005604f427d831f07a6145c1f2910d14710f961e984ff0a2e00ac52443d38056293418f81b903e214642818bb3173e4804583431f80560c3418f851317090c7e0158a4d061b145c2878a44837300ac00f81b907a60c3428b831e87a706e400f813d00562dd400f83d30a2e13fc544920104a906e600f813d00560f4c37c8c6d150e13542858c6b240206e45eb43d387ca0f4c3db43e587ca2a2c28c8bb287cb145c28a8a8c87a714841e987d907ca31ba1e9ca6107a62a32290cbb318da1f64530402b803e00ac5ba81f1005604f4137817597962c1a015c13d003e05d4290802b065d1486137813d003e2f2c27d852109fe54742b2cb7103e2) (q (ReplayFast.packedGroup 6 0x39c021807904e201ac3488223030a090c37992ed003e0da4137814c80d701c410b8043004601ac0658305044e43443b790e6844f01c410b806b0046032c1828ef904de40e40218747021a5044871876121cd032e0358071042e010c13790631d7e405432a803b013a43bc456915d027641843b0906480a7090c029406b867201c403c8043048600ac13780e703aa007c05780cb00d601a410589bb0f02167c0e5c5630f5d034e0ea834925da2f1a065c02b00e2010c12180e70396034c1a480ca8397010c379824301ce4bb2069c26f1ace007c01580710086090c07380cb06be51ea065d2f3041902be306860b0bb2176ca1e839280e3010c13780af09f601c43af876b0196010c12180e72bda0ce400f80790de600ac13792ed0f5e15a42b180d306d20536a3d819307d20e4a069c1812b92095430692630326307a065c0230442034a038c0af00f2010c37c802300e23fb474e8305200a0e840748ffe80e302bc03c80430de61be43a3826f0046032c08680e9029a0a0416b88d3119e2ffc8ae8070829b4054182860081d3043425481dd116a224c00140cb80f2010c37c826f00463afc75883051df20e8477181cb115a032c77b87611df502be02180e9015e3bac3b78efa81d3010c3b6876b2006010c3b5875f0eda01e437c826f04e2008c9b590d9206a0e8406590bd115a072a057c04304de1d1c05790d320761d8c04e810b28124392057c7470ede1d848199423219d021e6188b7080f301e405783390086090c073801f25e64ed43d7878124a2183407388c706d2059c2db92e10316167c0b381d524c6537404380e908a901e605783390086090c015827101ce007c0a6876d25e64ed43d782270f0251ec2db82550a6601e41af92e12709053600f814d28f5089e011860b10c634a20a6c01f2b920952071c75f0ed6134a057c0430de61b9c121826f04e2039c0ea801f015e16cc6b487f128f6095492995c8815f008c431818c8087038c021814d005609bc1388023003e0ab46b4890713d202bc0c68661044e09d43a9832f05623f82197c6bb0e7a1d049f9844f197d0ac66c0830320d5089e138814d0046007c483822703190ab6011882110360632071c01f1af2038a14dd45521dd06c67d382ad1ea5038e021814d005609bc1388023003e06c414d836b01c63e9c156c30f20890a6e0218271029a06c4015826f003e3d4c1b580e38046143414180e2849b039c1b58f69118e0be20d8d24b06ea0dac0d44043803e51ec00f8c97036205340c585b90b6e1d24011801f04aa048c53b8043160e2c0457f8b0503db545458541b181ce007c2c8859702d605940d8837505f20ecc1bb81ed2a4906c63a4814d04e2008c00f824d031905360a681b1003e44420d8c35f029b007c6bc81b1030e06140c0802b04de09c407381d5003e053441083390cc20c740a7829b0c1a35a40c991bf02ea0dc411187af296e5534428856909d621ca14dc1b1030a053400f824d84aa048c113c82101ce010ca98414f8232498c12a414d8362061c0c28181005609c400f83b3016e05341b5837506ee172ca9f91bf2546549446d814f03db04f43e2414f93d218246458de2829b09c400f802b04de008c0a68d690c06095407c814e82eb01948ec414f82ea053c80b906d1d8a38ac04e8655007602cc9b4941482eb3e9c7478e13013a00cc059888b22ba04ec1138fe105024b447cc414f860a4114782809d007602cc447888b17fe4574a58940c816f008c07380b72b990536011814d015e053c62f85df0bc230aa0a7c023063e05340578123023214b4273955e81a7034c0a78305202e3b14715824d1fe5053e8228f052022093472d414d93d21d046458fe101a741ac18290ec80e301c4a0640b79a9a0c146f240538f024ed2028c9e118ed010e25f8701094200ac137827101ce007c02887af00a6432c8228fe31e0a077404e8043275e22b445a845722ba224c09d80b721da03e4994890c80a7008c0738c1d18520b1c60c8c270f3630ba028c4bf094209c42a982290a96154c25c84c1097e1bb437f870101ce075400f805100a617a4208837106ee4bb454f916d06d216242c5820906a5014e380801f097e1bfc250802b04de09c41ba836f0326014c069842120624324851828701c7100c59740d3803e34247478fe11f8a02740858403029d014e073960511b61eb4301405181ce07542d992a30fe20dbc09e402b80a200ac0c2804501ce007c0a6812b0d6500ae069802b0982014407381d5003e0a6c0c080e329fa050c02987c881c7038c1388175040e088a0bac0e303da007c06986f90e020cbc366890704de0ab4028829b2c6e00ac25c84c1026e1bb437f80e703aa27141f1841106ea05d2156cde30ea237520bac0e70f5e1b3c01183950f16095453b83d517de156c0ba429b81ce007c1b480e304e2561a114cd4f084236ea0f6c0e30056014406986ed0dfe1c0437c827101ce075400f958704460abc34482b1138a153c0d88187030221a40d681ed0da21824272859f0f0e1e0434141b181ce007c1b440e381a61be4380801f0dfe1bb40288d79045200ac137829b01c60ab41b58217056d038e07381d50f5e4bd429b821705720adc0d880e304a906c607381b106d10ab606986f90dfe1bb4015801f1af208a414d826f01ce0ab41b4821707ce0ada156c02304e2) (ReplayFast.packedGroup 6 0xe4c11f80b905561dcc0be84a10992068c8d980ad0183056c9ea40b982323112044c367043a02e4057803115a2011c0738aaf0faa1e34a728d3725b60eec4078823123e17a494c8089123e1fdc023801501ce2abc0608a0102761dccada80ef17ee0952077c015002603bc07882b3243504ee02392b1023202fc09d89e903d629dc5878b05160e2bfc26285ed2bf62fb209dc88d100a4e32060c49f0276053c09180c11e35053e2a284e3023104ee3bd84250ee502e640b8367077502be41080b9027602ba081cadb020502e605c813b9042039c1728a84817320841dd840b01ce208401883bb15a2011c14b8b2516d656ec3c1866923060ce400a80b9125a2c4c1b6821d0ef20aac62240b98776039c09e858516d204e2018cad1008e005400980e7155e17542f285e7006220841bc82970f022dac59284c724a61dbc3b185390a560eec0738aaf080e083c1ad8139056e0904078858b020206b42a68a0a815f039c57987ae806302e4057874706f22b44023803101ce2abc107821d080e04ec0a68df51dca3a7c77a810f06fd053612483c9077e3aac75889f51bd904ee130863a8173232c0c980af15a2175402380e70cd22bcc3d787b106f2205c3c0821d06be1dec3b980b90a6604649c694df056604ea05cc19304a902be56885d50bca02e40738669039e05f40c980af15e64a643d7881706be09541bc817d03260dbc349813b941629dc069cb0f13322bf2044d31f011102be56885d50bca02e40be837501ce2abc1078369015e09042c5836f188102be56885d50bca02e40be80e703261ebc1bc8817134613c203cc67d0c3d014e27086c48087288408f402b8002039c0ea81510ce21b841b9812f0ad22c5c01740018086090c000802b01ce4eda015c07900861bcc373824301ce075400f80af10c6039c0ea80430dce1bcc03c801f015e034c0298001005609bc138813b029a0d7c07390f10c6201ac0c28181041a01940a7414d804606c4286828306be2b4c597413b8f2e034e00f80e700f2231c8df8368815f16cc05740cb8b6e589c87f9184815f566439240719fd20a34820405380020dac02180e703aa01c44dd8001003e0bd41b4826f00861d7c3b5801f0056000402980e703aa01c44dd876d0e8e02bc17a837524362b4c62440afa14e42cc76f8801205101e61b5800080e31a94021405380861dac3af86f30dce039c0ea80ca800301c4015826f003e00040578052800301c4000807900861d1c137827101ce07542a780090cf232cc66689bb020e1a24a088d4880a701c403c80430486039c0ea801f00a6034c09d886281a701c40158079042a09c402186e70df21bcc000805301a61d1c137814c81a7039c0ea80230ebe1d843b1868913861d14747936b1fc63f6c0868647042a13447ed87471c2600cc23480d31f9a541c9dd90fe81a712a41c5405380e2000403c813700861be412182710d9e008c1ca878d07420c4410a88e5042e264c02987610ec612247478fdb1c263f343ff8fd708d212a464440538086090c37980e7276a014c038800100f21d1c015826f04e2007c069814d829a3e9a0a9cfcb08ce38420a6ce8f1c263f8404e8107281104ee8cc89bb027608241b4413b8302061c346407180e20004021874704de09c409d8f931d0e3e8c140810b128e45748c3413b808600043a3826f04e21db43af876b1d1e3e9c7eb88011fc1032e2d99544812b05cc1f4835280e301c419980010086090c3a3826f04e2007c0658f991d1e3e9c33a8281021645e40fd40718d2201e413880e7003e01ae1b4818504450006138806b0d2200041118079012a06040a68071008600ac07381d5003e0d7c09d801300ca082c4dd919912761aa412a413b812a0d7c03c8187030205340388043048600ac1388023003e04ec431831f016e476209dc88d04a90256038804301ce075400f8369069e082427b4001842a01e40c28045029a01ac021874704de008c07381c7060a099c09d867502a63b0c75386b9000210f422b80951cc1054e33a864b003e37340a988ad116e0bac49a83690d3a0ccc22b83b9012a3c8209dcff11fca04ec749426780861d847f9804300e21d84011827529d5071e0358079030a053403880430de61be43a3826f01ce071c3b082671e0a09d6035867500e209bc01180e7003e373445682eb06d20ccc487828103f5099e03882710b32008a0e3c1c71fd23a8c807813b813a04ec6e641c7830a0114325801f038e0774a068ee71d6e43fc22b8000838f19d445688b705d624d4094869d08ae0da404a833307723ce20a6c0430486039c00f814d038e1dbc3b088632b1e089eae48368838f01c4a758022829b01e4138802304de01c401d80f900d6192ca0688b51126010c059809d003e090c4878a37030a51ec6b4886280e3010c0a6876100e2039c02980790de6090c015801f276a034e43187ed0c16039c3d7856325e60ce4069898f041a06044bb414d8086053403880790df20e84035864b04de071c864876320623ba485e8215013a04341338e46838f40c4774809d281a04ee5fe813a829b01c4073804300d6192c0e3824304de103c0ee88b7126a0534337944308ce4ed43be86d30d720854712414d83ba22d4481807101ce010c03582430f5e154cb0988bd029a118c3b182151ca1053610a8e5881971d84ac7886280e3)))) (q (q (ReplayFast.packedGroup 6 0x290c526813b038228ba09dc13b149a039c1ca8a43075a470c1ad8a53147229043ee8cbb1336249c901961d14a104ee52680230276294c0d7c36314a104ee52681bb1472059ca6a83b3057e28f2028c0230bc2177c2ee854f0aa216342c785910b9e160c67184d30276339c1b9836b05f20d0c0049127052a334200cc1af00a2039c170820f03920062170c1e300a31394027866b05c211543fb854b258e12842ee854f0b1a173c2c18aaf0f66087410d8503091a2d9c25f8051068a1e6c6ec8ced198e37440838757149d01465258bab05a201420d7c4e5009e152c2a881ae839311543fb858d0b1e12a425188cd03921a3c3b08c3288ab15442a5845501ce13940278aaf02aa4b1c2ee85cf0002132c23c85910b06062c22a84e501ce2abc240445588aa152c2a78f9c88ab0874272804f0cd60b842a592c709e22abc1b2845489e313942a592c70bbe285410d84e50a964b1c2ee85cf16ce1394027866b05c2152c963858d0b06123429b84bf10d2374c6ed8cc919de1d5c0838aaa803319ec27880188903152c24092c68a0716342c185372ad513de33d8cdb09e3097c67544e78eda4f5a00cc0e70031139610d85830b1a087424544d3999633b41838cd88947128c00486a7039112a600484a3848e091466d4481803e1152230c5dd0b9e131a22ac5e10bbe17742c885cf10da51ec29b914f034e035c5b244218a9604e421081e9084910f6082863705860d22212d11106d11086a728365082b012caee40e981d219421a7c24704ba4062180c2451d590b8e75882451d9909c613882451d9a1d4476842719d6a1d44758417d879e2ad2074c2571999022e00f817d0e1209c45b586c10e161994331808b10b61d843b786610cb2102c1db826308e60bec074838706fa272c1b3842881d30b8c185830520923aec074904685c7007c1718fa904ba39f2171c3011f7a3edc7da8e7f007a12a44978698811709c4171817d003e0db41bc86c10e161964332870903a60d3c79a81ab078a2c4c51082a301d648fc3bc808b0a7d0d3e13882e302fa007c360870b003e008c330866506ce51b43fd936c85c709c4360801f02fa1c2c3328cf483c30d9ca36417d84e20d3c0be841506c2007c13886c1069e3d1c9eb8a2702fa007ca4b88091032198c33086c108120d9c09c854b182a253c17189cb03c221ac02d4415a7ae2482206c2571d050d3e13886c1069e0eb400a86ef05c221744904271884209c4055885d082a0d9c41a840c88031c1c80d430d861a2dfc28e8a4684e31054179801f16d6105433282e1080209c419387ac880319941708017062a0d6c17c427184e21002170c2e1003d105600f80e7080e10545168425011204e41ad8017141a18d435e85d505f20e4a20ac40b082910a664093d50f2a2eda212c2f501ce007c43b8665155e34543854421803e05f438482f31a22199440c881305c210061798a0d02710fce5348ac887cf094c4ae43e388160bca060c0c100b50f6e7b489d50d510f563658f350d9206821e9c83d0ae90f26365839112710f1687b8f3513550ee6365838287631b04332870a87232c4c00a950e871b1db41ae434580522d1213ac02904ea2d12173c4ff248509d61b3835b2b2907ee0528b1282f720ac13a882882e3560488f825080530b9c5a7817b0326231c5a1834516ae1f040148b5103f62d3c1d88023222e317c5958b4b2c122d2415f8170868b1ef45a741fb83f6596c5ab41fb969e05ec0148b5103f6008c70b8b490326231c5a18b530f7e2d3c1d8911718be2cacb048b4a83f72d3c0fd87af068a05ea0fdcb5500460e341a28b4d17ce4274200888d03f50d161d881d513a1046e3e0857c8053231caca8b4f00520e4451f96371656059c4638b4303aa306c4cf89a1123a251408d8b4b2c7214245a49263293e02fc5a6834519462d1a08dc16707be2d3c08d8b46876328fc1c8c1c3169d0e3655981c1169d0e2e211917b23c610a43d084970449046e97e81d503861e7c51f8b4901be14b424a81a7233a317408d802e81d3096407441918c4e06421bfc7eb195102f607c80bc86ef07ac624436f866629c21a7caf1003d0d2601b837e868b141c3da41d983b2007a1a0c28b14d50ce61b3805c80f3074c03c432f8ece128a188cfa504ed049e093800085eb2b2c00042f3930e09ca177c3e722660f8c1c683b105ea0892172c6fd0eed0ac664589e8855b1f94471429797222e745c194e725a909d63f389b684e3174c3e6426fa2262cba133c2ef05e60da2105c2ed1456261a0b8c1711501082611292eb005d080602f802c83f71c445a641eb83d6252c5a041eb878a0f1c587410395b6040c10041b18bea37220a7c25f1dd903be38084c8815f002c1c8400582062b6c0024031811200c41dd40739b16230c49a88c1110e19d402b864908ce1a7416780728063205c0578ad1008e00c4107821d101e208c0778373029e18f472b414f81ce2abc077836d029e3bfc08390b1201a0a248708637218d053e0a781b10b26253c1308efb1dd209fc13081c7a8523a920d8c26119ce338c66889f519bd053e1308ce119a633944fa8ce8827732bc65885e881df02e41308c9a81733ae41248efe811302bc20580891046288a056c905195902261ad8a190faa00c40738139080e102c10e8089015e2b440238015155e19a4976953307b6) (q (ReplayFast.packedGroup 6 0x10642de81512a21050e127885712ea06ec58485ad0f7e0bec3f881d5011e16e41418b050bf6328c0a18393160217bc94893cb0dc624fc3c68691122a5444417924508321b3c1738b02850706ec3df879927963d34580424f849e0ce4586424f8f7e0bec0ea83990f2a31e41278b09160e577c2d685f114124e9c4be89850d4225141418aff0a1e14145808b0312fe0f044f185870b36169409b85bc850707541418b011946278c4b385568507023c2d69523094e564c58189e32492370a127c74710d1089e34b85b108b1051e433888d044e0f5c0a1c869102e15c40a3814313b202340f880e703aa0b1c16e8af6844f219c0118227049e07c44ec8b0b160e2c143cc85ed06be2bec3df95a715aa1d6c1f48afe849f2de430e8227911a219a093c1470c35025632784af0dbe454c001407180e20a1c140900e80db02543b5806c812b102c6bc806d80da0874194406d881601b404a82b510cd0256036840b04aa02543b8806d076a22341168023044204540878e4e812b0d3c036c2270816039c04a886700da0da410b8126849b0fdc1a241279aca0932036c40b012a219c6bc821d050601b4358867d0cfe0fd46aa406d88160254434824f06be085c0c08185103a0ed4348812707ae04dc07381d500da06e2093c13710ce07c44ec888d024d01b68a794fd028601b2093c127160e2bec585917b07262c042f786e2849f102c04a8869076a15c4433869106be0e5412782f50bda276490c83d707d307c41638afb16162bdc37191730a1215921cacbab1752372416389e32aa62cda04ac3b5043a102c141876b012a215c1dd86a5072a09da04ac771044e102c1418863103a0254a3d828308160ed4113877110c6207404a8c65076615c460380e703aa008c34881f1057e2c2c5878b07160a2bdc3dd87990bda1abc3528721229a48aa1ebca7715f9025630680e703aa57241b482170d4a08940c983e9012a163c2c94227876a0874205828301ce075431a9199104e218c433880b0ee21e2c4a6822707ad0fd61b68310844f039c11343d781ce0da4188836d237e09521dac21d08161d0c40b83bb10d2218c00087650fda0db413b43af9ac608ea1d2c5b310a905b60b6816710610e5611b837323310e4e4518b06869f102c4364323a91a2302141c28306be0a0c31486ab042e102c433832322be0936a3d824d068b05cc396432986e60c42191cd7728f50a0e32e865b01ce1a4420583690d561ab44338869103a589c141824f90ce0bd42f689d9111a07dc0f88afb15fe093c58541f796b22de40fb8b6c85eb22346a1428397522ebc6e441cd827609520e3cb3f058e2ef205ccad905ea02e477f81cd04be3c0c76a8a2106da039c0188e691dbe2abc141828f1dd207cc32f8efb0436083c0e38df885eb098412e8247212e40fc011803121d60bd4025837307f90bd6130825d212e039c55790c703e6197c870821b041e395c21e900c839b2b6405c8eff0e9a1ad412f8ed501ce008c0188aaf1e0a3ba4326840f050607cc32f83731df63b1433781cd0efe1a6c311821b0f3223ec45e8df88507008c02583731425053645583448073087410782f500720a0c72a90df201643140a690ae85eb3dec7b78f671c0618ac7a5428380720c1c82a905f1fde4144714814d851201ca020c0e7155e00c401181c9029a303c12483b51dca0dac0208edb0506086c6fa820f1d3e01cc10e8ef4829b00c40e480e7155e008c7598c131cda0c1c753836b04360874107814c8393008c123826105f640f4557902f0ca6086c711803d043a083c81b8fe708ce19d403981c905861a7215ac255032622340738322855b18bc4f44209815244e20a8c2f506520d3c104815106be0ad2118c2a705563552104c2f5102a204c19481d50c1600ac2a587a50ac61e8415687ef06d206040a182ed046608c42d98208869f204c01587d506b90bd6194802b05ea0d3c3f281d5105a198438d434f8faa207c1ae42f58fca0fd415ac31d11d508f608c825484072ed40e5c1c314a106e60118b5916f22dd46608dc8827729dc093c023160e2c145858cc115f500ae01583b30faa205c4108ad90765022608c8101027607c411e402b8652072c0ea87af0ad21434093808906d2080c33883bb2b720004117849b162e00ac15a816f147606e2044c3290a1a049c00f80890f5e0e9420595330f1a2b64367866105ea4edc97684a10182101c1ca93a9247a064c1d780dd08b62b741c9843704461a443ff899312621f441eb8bb4824f0ca4a99812708220d3c00f44118a1a0ca41b4820310d254cc09387af0ad24bcc0e581d50dc20eecadc829d045e126c188829f162e1cec276866911c21824208450d86521ebc0a183290f5e051cb1b818503aa0b741b3825483bf0db41b9837903bd11c6588870108e1140e32a8657218113c616782cd148513960e781d304a11356ac185e884b7096c12f82571fa110e6713884f0d7616ca0d7c1c3035d0d3e018843886030d3c18044d39d9e1b6c39f423b83a608ec28044a38b6621320d7ca53035e2952240c4d5293911563dd89ae87fb41a41838f8085c3405c7a9830720890a561da8e74827704ec547423d82762992116c13b14a90726233895512b223f44439519016208f2074c22d01d106be1fe886d06ca06bc014413b949a04ec1d6801f0046294c4998a508277) (ReplayFast.packedGroup 6 0x3dc430b905683af00e41fe802282fb00f404e8f3f095e07fa0adc09d000200e487590cb1a4a3cfa0a3c039004642d482983071ed903b63788724819f033c71e909f08ce4292067c0cf1c7611a485040cf88ca0f2a066c0cd000e033a02dc05b007205f410d835c815b397c73340ab8f421e94112405b807205f41ae805b0812076401c817d09ca007c09c836106b62abc1e291af0096162c1e98b69143247a202dc01f06c22abc09c803906b6083c10e847306ce07b420481d902fa016c9ea80f90232048c510815b0f1a11fc50c91e91a661334120858925ce02b442e8533015651b49c6839d04fe134c8458e3520f618dc7fc40ad89f6076400f8a2127aa10240be80ed0a42051c0eb8cad28ce1c5405641d786de2d8a0adc01f06c22abc09c847306ce00e40eb815b0bf630543f58a7a82b74f5402d801f085251b49a3815a83db10240be801f007204e41b3836108e616d45b48aed23d2375c0eb805b2592217a0f0c25d1be9077e423874083b300e40be82ec8157007c42e80ab0db607820cad08b0ea2424a0bec139050e022c2fc8367003e00e417a86c103da05f43828a792bae0edc2c591af0852256a0bec01f007207b4a4b808b03be0bd40ec86c1050e17e42a5836704f61b3c42c86fb1012204c3108cc513d20e049c1819527aa0a0c1b0805b003e242456e85890b1616842b08123023221ac3c58d9d09f602fc5108353044a346c348937f0fae25ec4c1896f0eba1c4c65684431a4205f458141ed8116077c01c82f503b20a1c2a58367003e07b446694bf00b50bd6143808b003e00e4179866506c228b4b1288132a661c12143c367007209ec04584a103be216c42e876f05ea0a1c06042f5811617e425081d9098e10c406083d907890b8e68982e284e309c4123875104ba4082143c3d907110a0e19883e68157216c05541ed83be022c01c81d903da23344098283097e0d845158d148507022c43c8361155d07b63b78123008e0d8451641df83be0c5400f81df011607b451681f1ac4a04e20f6c7d50f0a0c6c40994a7155e0e9a0efc03903be0d744098319276d077e0ef808b027217e42a581ed003e00e40f883e305060e1425d949725150a0e1c285f90a9615d48b6812f062e161456e805b070e093e09e812283e3022c2fc801f05e60e141ec81ab03520f544d4858b086245b20f6c03905e60e1c01c81df011607b400f949701d245fc54f813883db0e141f141df80720d720bec1b502f9075e00f803910b2216c0f084292b8a03b201cc40b00710736021877482db4b2c4ca4147828e1d5c3a690aa828f0a1c854413b808e28b201cc13b007251ea0a1c04b062104ee01c80e71f35021e0208b59165e021c5be404183822ba45588abd18622ad201cc13b0072050c431835f008209520a1c03902ce4704431413b82762234603413b90c600e601c83b280e729dc12a406d8b5e16b456240518b1605b2020c02303e22bec0a18b0a8073075c01c881b102e01b402080e7085e2abc20a821b04c20142020c40b050651ec0e6806d103a202c40d840b00e60a0c01c81470082077c09b891f06be04ea0efd47b030a0464111886b283e077a0e6c8170072075c0e68261049d0736141840b28f6206c03980e7155e023440e88171016102c01c8283028e010460a81cd03da2c1c1bc81191a6e4b6c05f8a21069a03849738bf10aca2c3cada84c513d107b6039840b14ed073658281f116e5010673d947b123e0104073804b1246566c0aa4147850601cc01c840b0046039c1b68e7b28f62abc48f808d14ee051c5828123160e14e40e681ed13f50a0e03980390816206c405881d01ce07543068193247e231c2f481df1cf60bd41f880e50082012c50b82831356127c06f893a85eb039c01c881d10161834039923f03be39ec463881703aa46fc4588a0d280d092658281f11b9107367c181cc8393017457f40738072102c181840b05ea072201bc03700e50726073806d103600e4557830f04920efc758821b041e37b4748810f03910c3e1308038860739ec17ac36d0529093e0118e8d1cf639ac18383731cf9075e0eb8039049e0dcc73d424f9036075c40b8417004500e640d8817004600e412782f506e6105a17ac03910360c42127c03910360c442058039103601b47ec8e891a8a351c405881d102e008c1b981df06da093c13f829501f248fca3d8179030a383c4358f9500ae0c8c6c5429584aa46fc436424f849e0a5483383031efd0a5618783051eb1093e7ee8f45060e3eb20e6ca7715fd00e614a80f9049e039c557840b1036086c10781cd00720ad61af9110839b3a7c7728df503930d2401b82c300e500e620588171036039c55782950436075401181c906da0dcc01c8137009622c4a3d891f03990a562058255102e207440d840b052a202c0738b230c52189402581930c1a0754141886d2bba231c4d58bf7111a58dc0c384eb295d0a56011886d237e0dac1b681c905290a1e3a890ac850719c448f8c02849f205c40d806d049e039c025881b00da3bd4205881703aa07241b683c50fc642a2127cef521be008c7bd830720be0dcc0e44227a49e0fdc0b983dc815702ac0ad41518b6a0e2c21186a3298d050e3df824f10ae25d42d681bb1612050c57f851b23762b544bd85bf0bde17b45808b050b6e0b1c57b8c69160611048ea822702b2))) (q (ReplayFast.packedGroup 6 0x42c76740b788ae127202ac001013a01547fc409d841e006a02ac35d000202dc0aa80011d9e03240738001013a3ca405b909301f20a4c33b8db100aa128406640c9813a087c08c40b78002006c0648ff9016e0bb488582112acd0326000835d013a046410f800105da00048458001013a3ca409488c111320a2c02c80b701f23b3c04c8341019213440ce907305521d044239096813b000405b80f901ea045c71a82ed013a056c8d188f5144213a4885866d20e63fe42018057051207f20adc00106ba056c0aac21d032903d60008181013a016c84180b702aa1d4c3ad9093211619f407a80010302420c05b809d00b605543ad908b08fa048a0c0c0012106056c3ad908b0ea6424c33e809d00b602dc6cc886710d2457c420907308062de402e818101be4b74176418196c20e4c2418a0082b7027405b805b02ab2ecc5bb8147837607044fe8ac282870a34a0182d7000e07e446940b780020d7400080e7000202dc3a380f9043a083c8458ff9069241ec964916081cf086c71a40cd8002422c33a83491b1641ec4619161155e24d422b83270d3a191c84a40b780021c341ae407580ea220c4378002813b000484b4073800229f201cc359005100ce0ce80cc8057000401593c8806307ec08f402b84ae0974742402380b621a200dc00106b900260b3834a800302dc01580e7045203e40188073000204dc0a3800902ce062c90c85b7114246fc1d9836b0f5e056a004c031003e0c3a000c073118e01cc018801f02aa006c0c983b30c1a0004114803901ce002401180331bb60da40c08187222e57fc0ba809d05024032011c0730062007c0c983b30c1a08a405b803901ce33241b48181030e445caff8175013a0a0470c400980e600c400f802302aa006c0c983b30c1a08a401580e703aa00e400483690302061c88b89d1237e57fc0ba809d03721ebc1b583711fd60b1c146890f13d2410c7d3870d0bfd00ce0398031003e064c1d9860d000208a407c80e703aa00e401983690302061c88b89d12bfe050c2a88175013a0a04752409d804608b459c4033813a00cc8b18f3e803700c400f80730452039c01c83690fbe16dc0dc84031eda08a4039803101ce075401c8023076657fc195836b0f5e006c0f2818c82ab00c400f807301ce29ba0a1c02b01ce050c0aa407380620ecc018801f18c2008c0398afd1a8608a405b8039161a0d8c587829d15f61efca8f95de80e700c400f80728113312c035d2c50f3d00c614a803101ce28ac0a34031852a0224035837500620eec11480b7005600e426e8d730246046493984e30ce501ae04483bb052a20840354031828e08a404483bb01ce00e43f580b700560a5426e8d73006228ac0358375049d01ae015803900d6008a044c295005600e46008089006207c2116cb41167a2cbc1b18b3e8453051c116823d01120a54018822903e307c4045423d845a007c114422d821602dc01c810f1bf108a601c822d2cb621920bbcd6f25a235c20a3c02b007230040a340b7843600ac05b8147800209da05bc21b005600e4600408981ce28b414a406b85c2091c509402b80560ecc073802b003e02240358f9a811301ac015879680d70d7c1b6802b003e08bc1b9826b0072008c11e806b2b16051c0b3837680d7039c1b6802b003e02dc3d792f3047a05dc142806b04420de41b981350a96154c11a826b0002075401c8871024e46fc04494d71bba33c411484af1b750a16073836d0056007c05b92f3047a08bc11a837903aa0854106801300ca0a14044406b81ce00ac00f826b00d6088c0c18146847b00ac00f80b701ce00e41b692a32bda16743d785b70a9608bc135823d028f039c015801f016e0db43d785b721ee16f412a40d3abd643943a690e0818300ec14d402b818200ac44a80d2818302dc015c13901a6039c0608a2b007218fc069808b0bf2152c060840706f612841bc86c1007245fc4a783ad0056589c8b685890b16213c17a40c1880e034c1bd808b06f200e41b38139056a213c0a3808b094216143069191104203020a3c6c1080e022c2fc9527028e152c250837922fe0eb42b7858b05eb06a406042b58bf2152c2c4859522fe15ba0a3c0e703aa00e434940d381a600c417a40d3816e0a5400f40b786f600e405b826b056a034c43b856d0775034e18782b501ce02dc135837b06e60db40ea8039237e0c642b691ff0cca10e40a3835f13d2034c53b84f0863302dc1dd826a856b02dc135837b06f20dcc07381d507760ad45158a2d07224f5c4128015008e108410e830f1a6e4b6c90285e917e2204496f805315e90c3e0738424860f0f94a3d42b5816e09ac14ac0390171085e5b78b790c0e372205bc2b506e600e4011818d01ce02dc10b8369030a0a52181c6c70d250a561b9803900460c7c1bd837906da0eec14a82f524e6048c08c813d0d010bd601c8ad8842f0dcc1b680e7003e08bc1b482f50442085c1b9836d0072008c2cc91bf052a04640918a77065e2bdc144828d21650bd600f80e706d200e401180b7031a0c7c0c2806b030e06040ba8119052908f630580e706d200e40c2806b2cb605d411e428782b2283a141ca4d0a622e12120c62d0c721c0c27241ff8b124b920fbc66103db1b0438241d996ea07dc5bb41d790ae20a20bed0c70eae430a0adc0010072008c1708a1302b6075c79f817d1192) (q (ReplayFast.packedGroup 6 0x147e3b5876d0889143623383be895f0de425782d689ef007c59744f5803e21a401a44f1808e006a276c01f16f513ae00f8b6c89cb0fe4957885489c7007c3f887eb09bf218c0aa4307803e0c1a26ec01f0c3111fe803846720010bfe83282ff1ef911767158e0705fe08f2222c37b047a1194128441f803e21b215ec01b057a060215fc01f16dd0af6091821f03990a1e0dd8bb4829b007c0a64283831a46346314067803e019a0fac01f09e907be0fa923f03dd07d600f8b751766107cad941ef803e11143dd8b7505062e7c59c9659133a24c43e9878d234e231c5b183c7050e1a444f282bd057e00a422e8ba91bfe2edc0f781bf15822e4c53687cb03ea2e140488b1e88bb007c59c8b7516522c9c5c987cb17090afe3dd87d30f1a4d548ef8bb7175217ec58e4283888a0a1c41980df24c6162c2cd8283132227a2141c69101f21a5c5c282832ad50af600f8b75057a0afc58384f51671107eae3801f16ea2ecc00f963706d20b3458c4287803e1eec5ba87d712f6239c722845d16c60f0c932902b176e107c14387fc883f007c5ba87bb0fae25ec722845d16c60f0c815870f247e257c20f8b38888b2ed43dd89e50af225842d385b115822ea45c289bf02ce020465183df077a2ecc5c98445173d0a1e06e847307da0b7c14381ac88bb007c5ba95c723ee2ce406f841f88ba2e7a1d3c01f209907de1d38155030e006c40981f6874f0c9c1d343c9803e095218dcc1106350e9e3ea8aaf074e107c2fc8b6915e60f242c5801f0d65107e3ea8aaf074e11fc02384a10f5e17f41e4827f083e00d410e820f0495107e3ea8aaf074e1ebc2fe83c90cd2204c26687b1003e1e1443383ef082d0e9e20a818110262c941d39392860735c41f8830301cd0d8600f8b788117007c5bb405ba8f6007e045801f00b60552045c361011508a62a082288003000420f4271800209c2120c001048112a600084a885c7000417144d580021392074c00101d1100600084008603000418044d380021352238c00108e112ee0008cd4871b00041c642ef80020bba0b8c00102e1082e000820a815f0004057417b800205ea253c00114f5127e00088e8893b000430a449b8002329a12dc00104b5120e00089ea88fb000450d447380022cea1d4c0010751117e0008bbe88b7000454e44598002295a229c001150109ee000827a82430004090444380021fba1bfc00106fd0d1e0008346887b00044f34439800247f221bc00113bd0096000802484fb000413e442f80021d2a0cfc001033d10a60008a90806b000401a442580021942210c0012441105e0008d32882b00046884279800209e2209c001123510460008ae6881f0004478440b800226d2139c00104e5102600089a484a7000412944078002413a1fec00115050fd60008c9e87e7000488441578002055a1f4c00112150f9e0008e0087cb000489943e38002262a196c00106590f76000957287b30004a8143d78002525a131c00104c50f5600092b487a700044e543d180020f421e5c0011d290f060008f8a877f000476643bb800236521dbc0011b250ed60008ff68767000484343ad800220aa1cec00120e10e560008ec6871f00046c7438b80023b221c4c0011e490e06000906e86f7000483f4379800238ba1bac00120310dce0008ff486e3000483b436f800236321b6c001105d0dae000882886cf0004416435d80023c9a1adc00120f90d66000908486a7000471b434f800242621a6c00121190d2e0008ed08693000484d434580023f0219cc0011cfd0cde0008fb4865f00047d9432b80024122194c0011e0d0c8e0008f5e863f000465b431b8002368a18cc00119710c3e000838e85eb000471642f380024202176c001211d0b860008eca85af00046f742b580023eda157c0011c610a6e0008e14852b000478e428580023caa13bc0011e1d09ae0008e6284d3000470d425780023b52128c0012111093e0009090847b000471c41fd8002427209cc0011e59022e09c801f03fa000411e801f155e022c5158a2d074e17e42ba89cf0fe6375c13a9383049e016c01a424f803e0e74a36423d8002007c557823d011604ec51584a1027230544098035043a083c688839104fe092e12e85a8847b016c679422d84ba098400442298826053a0fec05b0171053e0fe8001029e0984765414f84d2053a0fec00904ba3bb20fcc6d7001107c600084f683af00041308ecc83730fcc0e087128367000412541958002064c1f6838e831b125441b418780020bca034c4530b3e01a43474155800233d2088c9ab2381039e0009602819316cc8cb40a18002075a033c36510d9015602d88608013000484b805b0002425c06481552126061c201907300120acc15782a91e523fe480f825122be1da43b29083211604a433a88c10142221c0d9811101cd002602a80c9149a01540648a3d0002061c02a80c9038228bc1af81552126425c2019073108e0fec43383650012498c9688ff90ed2420c30787652116365c6cd8281203e019c1be904b14aa2944520937f20560cdc4ce858108be4554522418781920154521405981320164145874f0251032600080c883030004176415b80021a248d1825082ab00040668e35021e006c3878055043a083c84581951ff20a3426f834905b60bac83d88cf05ae2abc07ac3651469033610d801a8193) (ReplayFast.packedGroup 6 0x85e3ba8a210301007e00f82168903007c24041b1803e06c2043c01f010d131600f89fa897b007c4fb4231803e08c2256c01f148509be00f826e84cf007c1334335803e0cd2239c01f0f550dde00f837688bf007c6214447803e3292205c01f1aa90fee00f915e8533007c14c43e9803e512202ec01f00b90f9e00f8cce87c3007c42243df803e31c2199c01f16e90c9600f8b58862b007c4334255803e2bf210cc01f07f505768518465214d038e1f490da80cf17e48ab81268087007c03380e30dea137c557804303260572071c01f00ce010c2f3846f003614d4557866b009e10ec3fa8863017102d600f886280cf09ec033871d0dca010c69183e1003e0952033c0670de219ac00d4067808602d420a804300ce02d62f385db0bc217544a7872b0a01019e0c0818701c61d8455784bf00861754192821b041e0c5419391991382346c1ee91851141010e00f82190dea010c03380b50fe2218a033c4e30665010e10c804300ce02d600f8aaf03b2333c8bf40678666010e0aa801f04321bd433184bf039e019c021871f0d4a25c405a845e8087007c0e783df0086117a1eecd1b14e5086600f801b155e076466783dd097a12dc2f4821901710f7e42487248433007c3f8821887bb0af41d44255828e09521d4c01b00cf019c557433387ae006c074917e84331fac43141d98a96006445041c9857e086401c41639a0e4fea0acc01f156e0ccc4368941126243d43c68159028e07643f581f508720afc4c8808682b3007c55b87bf0b5a250449887d721ea191c49e8e4511ce057c22b8159065a07d427b83cd1836058c302883b0e32111a0acc01f156e1efc2d6894112621f5c34890f50f1a229449f891502be21b40e4808b140614ec0ac80a1125213c46e486cf057e4c8417341c9803e2adc3df85ad128224c43eb869121ea24fc4368091039213c41ef858b2489072600f886d0fca1e343508915156e16b428483a91b9230e41ee8b450aaa072414c807314cd07260e482e687bb0244350855908324c7c8e043a98bf616d48bd836d2a220afc3678a0486c3007c4e640cb87ba032a0aec01f02b90cb600f8b7c85bf023c01c428787360022101c4890071072e00f8869082a02e4466815483931b3c36c8abe8103024c01c406d80da2e8c1b08bb5038606ec0e08a511616317c562406d86c20a1c036407f8a0a1b0a036c2df00da2c2c268807f129101b6585806d01020cb45dd408183920f9c5da82df06c22cf40e58537172e15ec0408bc28397080c1b041c987ce2ed426882df06c22cf41968bbb03922f0c2bd8b970a6e072a196c3a907cd072600f82df0e8e21a4073cd7b01cd01b65da8b0b09a20b7c0368bbb0a1201fc0a8c01f0e823082040c3f103261f94284860d09a20d84250832d198a2eb4a4f893d12324e5c05f95ff15c901b6585806d00ff2ed40e4836080db0d8458583e7176a0b7c59e8bc30af62e5c03f806d2cb21f04256407f93da17c42f68bc102a22eb2036c9a1128a39141b08bb505be2cf45e1857b172e01b42858a5115ca2ed41b089ed00fe059c5d685a3010101b64f6949f0c222eb403f806c87cf2ed416f8361167a00e40a385050b562f0c1e383e7298617242e08e4a87cf246448e893d133e4fa42e193fa86d3007c1b443a9803e2de45da853b03950d8e24a833da5c600e216fc01f067a2de20b0c2df02c10d461cb8028867b07d462d433b89361dbc0004219883637220acc8570fca532c0ea840a828f00e40ac836307e2051c10c833b10ae287c1f389a707522c5438787290f1a2e7c5d4922f17250cee1f891bf02b20d8c0a388c716c600e45d987bf237a25ec4738219081e0b7c5608f8516720b3454b4219828e13145db4147828e0564262888d06a1051e6ac83d5111a056491f965b028e07041638ab082b3007c2628219148613b46ac801f16f2223455b840f05be0fc401c808b0d2e1394239873901be13dc8fb81ad16b205643df8c4f067a25ec4738289067511ce00f803909ca1c3c0458b79111a2adc27885c508e5139600f808b16f2223455b81930fe235dc6b684e516b2037c27b8aa709e108661f891bf043113c600f8b7084330864275c01f156d086600f8218898b0f5400f87f72cba1fdc26283f107ca596c50e88b10ed21d842788122898b007c07388691ade037c6bd43fd87fa354a239c8c716b10f560c983f12436107a1e1c181030e1994381415ba61a056a1b1cbb5039307044468ac4807300e452284eb03862e1201ccb89003e07242758b8500720d8c5c6403989d62e140e18a45170a06ec1e18aff0072274c4e895ff18be2e0c05f84c517010f0e5e68b8480732e1c5c281bb170a2bfc01c83638382223455c4039970a00e40e18a4480732e145c4803906c6317c5e64039970a2e242d68b8106c6066401c8b8d0f762e2c1ea8b7f0af6548c598893d2b8e11cc47394d516b60b7c0ac83c306750f563f584390f1a0f544638b5a87ab1eec5c285ad244e25ec72281f52cb22cc21b1c01f209a2bfa01ccb8515fe2f345c2888d07aa2d6c5c6836300710f564468b8d170a274c3fb83c31bfe06bc4e88b82810324f42908bbb176a24944f681c103762b14585921907be020409b836517462eb49af95230bda1e345f38b970ab22f0420c83d48a432ed44f69291172e07040dd8ac51616328c1ef8cf71759))))) (q (q (q (ReplayFast.packedGroup 6 0xa40e48039005213ec20a93d7021a1abc3bc410d882a288408641c98a3a144c5c941c780ba20642fd85fd258e00dc2ea85d1038e086c01c8665082a4f5c27d811d051a28840fd86b70d4a25a406e82a705de53bc0ae8b9316022e6c1e78c58838f17f402e8819082a4f5c2fd92c71f05017600d881902a9015e1aa8a2101be0cf42624037806e08b440c80570436055202bc03704ba022a01bc03700ae17ec2fe801b258e07bc0e4814b029e01742f5825b1b920afc19981c7293e00e449f8531122a483c278425b8db20afa0f7cee504be0e2a0e4c5fb006e015c0a7853b00ba17f40e44057806e17ec2fe88191de610540aa84e7258e4f5c77d8ee90a7600e4233821b1bf100de2fd85fd005200dc77980b9082a0554160881f09ce4b1c9eb8f051df63ba43b186471e06086c1078df91d4a119c02b942f284e510a01bc0290bf617f440c801b029e107c96380370a8a16e4049821d257d00de2fd85fd1032006c963877103de3b9477a82c10436083c6fa80371d3d07be00d825f0436022a02ec05d059600a2050cee11be63bac24483d480bb096c13d805d10ae028440f80b880bb17ac2fd825b00da09a40f78611127a246402e840505c10176036805d0bf617f42f5853b0a6600e41db8265038e2ec414b8b9d0e3248fc59b426597362e3c3dd9295247e2cca0e3d26d04ca04dc3c681c6876f2c1458084b3160507be12d806d03de017458340a190ae028477987630c2507be036874703de13945dc425b859a052a0e3c5fb0bfa071c40c801b258e120a0e3c155258e18ca0d9cbb709da06ec58681c1158e58dc0d981c709d906ce27681c3005206ec58681c1158e27c44dc8ba5077614e4386843308a606cc2828039011e0d941db41b3836600c412d43bb89da06ec58689f103822b1c0e1802913722e945cc83bb028e2f142bd9637167d0eee27681c1158e070c90e8028876f053404543af9d0e39740948e78875305541d880b8871f0e5c045437981f20f221bac5b900710dce1f2843686df1014128415d82ba390a1a9d2db00b50aee1f782ba863f052c02e839285e352fc1e442e39ca6119485f40cf819e080a14dc043145109a62d685a71751021e043829884c3119c171424788fe3862083c055006902c62458038811702c400482f1048e022c01c82690172041c13087710a1a0e2a045c08b0246022c29d8107829602c4004801b03020464510821d020d09c625e8b00848f02c400481810116091c134853b08ee052c0838a210231091e058801b22c222842fc8043155e022c0fb91eb00b607fe0a380e4816302c40c3826904e2516c138803901620a6c17181ff08ce091a138c0b104d2022c29d81870cca14dc590829b05c609c40a5431980e60c5214dc0b1043a061a134c1230115091e16b824704d107fe1c5824706e9075e40c80348163022c36080b103ae07fc000811d0cc62b840fd80d91e8e07b43f583190536088c1f38aae86330764212429b84f645fc111804f001507fe0eb80b1011609ec01a829b098212fc29b81f7007207fc33288cd10120c7c18c8621027a0e141d7831486330eec1c7846706310c7e18f836f08ce0eda0ffc08b03ae0a6c05884f5098207fa14dc08b03ae00d4058870927ae20640ffc30d10d6088a0ebc0b1011607fc146853b03ae00e40aa916106750a3608e8a210ef107fe058808b0ede000408e804315c207fa08ac6590eda14dc7a340b18232022c09181fb0cb2288411d876d062a00d2045c029021e045416b82f105960b3c0588009057e022c0ebc4bf0eda1dbc0eb42178a6a00e20ebc535093600e2083c74d0eae0d32061c2170ede00243b4801b020e030c014810f0052050e08582d681871d1c07c85390a76458401c837306b6030c16b8379095e00f40a140c380ae0a348bc80c2820f085c3b7801b00121da40eb810700720bc4233829b0a7209848b0838a85e3098416b429b821e00a2083c00903ae19143a384570a7600a41d481070cea1a744a9895505d624dc14d82c11b150a6e1bc82d7099e0d4a083c29b020e0f2a10bc123082507fe08e82170cc61d84360870b102607fc8b0822283ff047410b86c104f607fc1ee822505e215fa209c11500510ee61dc84128aab006c33081568a9f26b4014454d8ede015208cc11902010d162028344854721ac1518101820200a229fc1670891148659c8af7037613da28fc14706290ed64098022822b045408782ae8677147c19d435b86a60d6c233834c86e70a6c1b984670769000624480010071142e29d8038895b017412a4449a33a27e221cc4f10a120cca1eac46700710c360c383d701d218820d7c1e306d1055e00d9539030d03d622480388197010c37c402987aa12b452681af095a29340dd8a39146a12b4014814b2c6e0b1c51e4029895a03d42568a35095a293401481bb03ea28e2014c3d5095a01b40148a3d0872292452a87bb0fd629340dd8a390326055c2ae8a4700720c348fc89b314961e342fd80ca88730f542568a550f7629342d687eb0af65964523899d1b6e10e21eac3d507910a1e36b8286867b13ec288833c8a030d9413a44e5828e0fc40a5850113ca1392280c14b0a02052c1b084e48a03070444689b109cb2a8c45844e3874e01b20a5c08b1766138c58489e9111a052a271c1bb1765043669e810d2caa3cca26fc115029d) (ReplayFast.packedGroup 6 0xec41364177853a05da0f6c01903d90cf632585028643006423840ef803203ba18fc01916390c6e00c88ea81f7006407d4319803211f2186c01908b50bc600c8b1a85df09f444842dd80322baa16dc0190e09053600c814c837f00640df42d580322a5a15ec01915350ab613e849e854f0064384429780321162090c01902410a3600c86ea84fb006438042438032090a134c0190df9097e22b854284b7115c21a425988ae10ea01cc48d0071092e2428038848f121c01c423f885600e211dc529007108e62978038846f11dc01c422988f200e2105c4230071081e213803883ff14dc01c41f78a6200e2042c085007107ce236803883d31abc01c4091812200e20f0c6a7007107362168038838f11d401c41af8b6a00e20d2c44d0071065e2258038831f0754112418589fa23fa0bdc39b0115051e0e68e5082771d1c011411d8e8201541a4408d811a00a2010c04f258e19ac9e8821d004245842da81d9039e00fc00c81af23ea04741a3837f0bb6065c005816f2a9104760e7801904da08dc11a822f1532112c53992ab02de1da444e9246800b0014075c11d0051028e3ba82ac804300fc02781d9258e458433593d10042028c9ac9249015306040168118814730dc3d081cf00321bac40683ab0c82112c69b935924924b6c08c802f041e028ca60868e814f182c3e3859e80434b1c1d0804f0cd64f448b08019014e1fac1b683ad0dd6090c1f4959100420c52053d2c7009e19ac9e883a1039e00fc09380190232029405180a70302090c3f583ad01270fa4662403f815200fc0499160807f02a4024803f0126498201fc0a901d600fc0c2857082033f3c18590d0815302a410d80eb803209f2054d6210122107a00cc0a9019a02a410d8018806f100412e82451d5d006600c81010632055200cc019030e00dc186823907ae03a43f586f50202064c1f68ad709a5006600c876f02a9006601b830d003204ec2a09635020103963b581548153039400d81870d8202a40758f470cb200dc132830c81d7039400d80eb027712e4074801905e103ae072801b0df6061c00c8029006e0c340818a21047602a416789e881cb039407580a9003200dc3f281f706da1ba41e481cf0cca16cc1fe40eb81d602a49eb84bb095200dc3328f47231e064c080c019079103ae07580e581ca02a418a40eb806e060408080a50fd60db43ea80a9003208a40c780eb06a608c2080c0190201039620a80a9006e03949eb817a81cb02a401b81f7028d02a6072803703e2006c0c0813b0d961fac1b68669031e005405481f307ce17a20c7c01b006e06043f5836d003208fc31a841f123e3e7209dc0e5006e04ec0bdc7eb06cd04ee072808b03c204ec02181ef23e653fc01c846700ad04ee01b80e507e6039400d8019083e022c01b84d507c6247c193806d003200a401b835107e601741968dc906661e3422a40e5803200a401b80e502aa1dac3b78187061a040c570822281cb1bbc37a808b003200a401b81cf043a039413a8aaf072e04ec27d876f1642184c20a80ff07222b843f5827f04960eb40368333065a1e3463f413b955e006409d40e5843a1bd400c80e50ede04ec963891f083d04ee045802909120b2c12e8481014103960e78037027626dc10e83e7006e039410387eb1aa1051e3f583ac827718c43d1817a822b387c23184691c39023e819902d08ca3882025c04b04ba1032025c38b04b20cda018c1e10115006600c818103e200dc018860d0fd60db402581f7011e064c2f486cb2b02314c183408f8032012c018851f0171012e3f580310c1a00640c081f1011e00dc15e870d0a665604b08403180b60d94046827500da0e3c2564019811e012c01880190a6e14b40ff805b011a04649c6813a803300c4025808f0cca00dc08a853b00323d1c9eb87e90d7e12ec2f481931112016c09dc36514590456018804b011e045409d80e50ede052c1618520822b023c332827b0c1a03943b78f4727ae14f435f80df031d039601b831b0c421052018c04b011e09ec01b8123023e00c40238091011a12ec20a84a900b6202406f80d11162051c0d280e513fd012e91f808f0276012c08a841500b6204c48f805b06ca082c557849d0491012e2c185910aa2016c046827b0316012c16e413b806e16142cb85d907ce04ec25381c6822b023c33280370fd6086c08c8a2104760a9c1518123011609ec07c8115002e013c0f4804b06a2087412d868127ae583c3a383210ede09d401c82472aae0b6c22e425b811e09ec3f58115009e022c13f84a10dea0c541254115945a30b416e408f806e03a41eb801b030e18840fa8155030e006c074803707ae188402d808f243a0b5437a876f00721314a77802a811f061c00d805b01d20f5c01b86210296096c047815500da0c54554825e811f061c00d86c1011e0454132c2a30445097e00d80392af21a5c131425b8296048c015951d011e2fea116c4bf0a91073686984672179072672b8467218d071e0c5805a821b102c18a405d857e145c1994057845a27cc1df40378bfa00dc086805d038e17440c084fb039a047c02b814a80bb04342fd85fd00ba4b1c01b821f039200e404581ef08ca078612f81e083df08b40f741c980ba071c2fd85fd258e00dc2e88f83029601b41aa9195063d071e086803709f6137c014410d8bfa017401b8819038e)) (q (ReplayFast.packedGroup 6 0x960f181f9036609d403687950316001425f866b009e068c1c8821704b2086c054856b021e042c6fb40058316078c0fc82750cd6013c0d181d9039e04d403a802504b204242fc91e500ce01f410e877b016a182c0c780050f8644c2012c1e303f206cc13a806d0f2a01d409a802503d2052c01190db0eb243aa012c1e30102062c03a80ab026a09d4335804f034607e40e78039034a044c3bd80cb016a211c1af802480eb04d40c584a103c609d40fc86f900ea04260a581b300da008c3ca81fd21b60e6428d833280eb06cc0bc808100da008c3ca81091cb601d4782413583c607e43d7818b026a1be40dfc56b0316082c0a581e304ea07e40368dd725e6008c26c869705fe00d209ac1e303f2255c3d78dd70316086c335804f03464b840e7846f037e04d20c7c0ab0996125c0c7418b83c619ac02780bb010207e40d98275034608240b3818b041e08741d0806d0f2a08941cc91c1237e0ccc19683bd067d089627a80c303f908260f1866b009e02ec04081f9036609d41bc806d02de0e6427a8397005107e6049802083cf08e40a541e1803a0f1209ac135005d06fe0c080a50009023e0478202822b00f447b408f822a023a0cbc14b004632720b7c3a704a905a617a84670701059635a8094829b198c16d413185e61d441ac412dab02447c0c0400f801e0bf470641099e0a396c08490da81c7079c00d40ab81264bcc00d821d0156052c13a809301c606ca089c1b30296038e03680230f2a038c873875521d503be0d9814d03f102ae31886250126075467c86a507ba1c8c05a409382ca02ac352809301de09f417783b902ca02ac43f855f086212642eb85dd0c6217f414b81d500360f7408986850d0e0a442cf813102de086420b40ab837e024c13e81d5025a03bc177849701560eec027801a825b05940f4816505e2059413e8093025a0f742fe829725d21d12096c0930bfa09f4096929882cb052c05b8347025504b6105929682570b4416484f681e708bc13c40bd845e061a05bc27d019a00a4049c41f057a06fc3c6812b03fe0e440a5806d0d2e1f440958391062a024c20781d5037e02f400c8669025607fc10d84fb0f1a0e3c1c8812d062a02dc08c8165017e26144a2897b12320fa407985fd100e08240f2827d01ee44c42db81a3099a1244124927b293e2e7a05bc5fd04fa4b6c2d980b72c61059611985b3046104b60a5806d0d2e16c42fe827d0fa225ec4c18919122210ac220846b0832133424883ad24f504ae10d827d017a17f409584cd092e12542eb832125e203cc0df866909ba04b410b8375014e063c18a878102d2046411880f0825b04ac26e827d0bfa133424a8491037e1e3427d806d0b62097c14b8119017e0d7c9bf87d312f6246493d8b9f038613c2095c01903ca06fc334827d0256059412c855f0032079410d827d025905960e38229025b1374054d2e103160594054412b896e03cc0df86690bfa15ac05b8871042e071c0f9812b025a065c41f831483470dd42db8258832f4be415641918666372422a832c814f065c0f080b081270af404980a706ea13740ff40a784fa029c00d413183aa04c40b793f6814f024c0df85fd04fa029c266820b227d029e07981bf0cd2024c10b87850bfa075425b8497093208940cb8315227e029c5e8856f02de0c72079c5fd04fa17740ec84cc8127024c1c280bd84fa0602049c7eb04fa0ab40c884b70846068c662809307220604305860d05e20df405e80f306ee3402211c1bf0cce4c921e9c37d07a506460c881bf04fa108c89f801a884717f413e80190ade110c0979103063906460df878509f617f40ea85830b0a0af440384230f6216dc21281330a4606445008491044a109c26e8390884f01b43c6814b062a1a5c3e8897b123210ac554842688572e7c55e81c109e1109e0a5844109ae229c38b84f703822ce2212c1bf0f0a108c3d8855f0b6e01b415e88070b061e3427d85fd27ee109450084dd07220d1c0a583150d2e563c3e8870f12f6260c48c896f13120cd2212c1bf0f0a108c3d8855f0bfa09f48f84423837e19a420fc27d0035104e1af84dc881b125490886ff098e012412c440b85aa06ca1dcc5d10bc60db20b4c169077110062718b06868f09f41a343fd887e02c21f9c66503da09b21f6c4bf0175034e069877302950cf619e81da87cf0e6c19943e58052024404180ba87c70dfc0a543dd8c5e1dd40a540cb842e1dd40658202853711ec14d86f88497092c01f803887af40ac03643ab892a0eaa1eac38f0a9e03aa1e7c39704050f261cb814a878b034422443bb8cce09621dcc1a50b3d0ede1ba82df03150ec6046818a875b02fc08c42f98f0e0be21d5c0f509e503e607c91aa875303e4255425f81f2097a091c0f90a8103c607c80f081e703e40794029824600a208fc11f005107fe0ff802883ef07dc0144085810a00a21cbc50b00510246048802885bf0b7c01443918a7200a21c7c52d00510dfe2998028822f045c0144083810600a2070c0e10051037606e802880f701ec01440d781ae00a206cc0d90051036e06d802881bf037c01440d181a200a206ac0d50051089e00c83a88193074c06441d183a2089a172c60b0771072e00c81ca81fb0064172405981fa0162173c5ef05cd0d9e0e983c4832318e40c8435393de022a1a8c01908790d1e00c8ae2853b) (q (ReplayFast.packedGroup 6 0x13bc4e284c311f2301406d82230d0a103402d81890a96060c2cf40778092012c034816d099201e43768077062a023c3a0873d031a037c1bb805b011a0572047c04b00920c5403b814b02da03541bb80c880ef023c26480790dfe1184024804b00d205b418a80db0432016c03b80af81f202bc92f844f279d01de0b58741082223e460280770312088a06dc04b009205b406a87410822037c0c640d58096012418a806902da02bc06f8c62815f052c158810b21b1023e264807901aa06cc025804900d205b41f983150206087c0144079899201240258069029a0c5420a404b80d205b40828043099201e4047821b009501e60828043099205b4a7f80e5082a087c0a8404984f6012414d81050086132437886e502e203b43b083a4809302bc13d8079023e00a40688049022101e6514827b099201e40c386c100d2053437f85b302e2036c427417187e202ba03cc14b099205b41f981a301aa008c03c414d8d820fcc16e814d0095023e07581fb011d05460fd80ea820b1be405440af82e2016a03cc0a90dfe1bb406a81b304f601a40b68187000a28a425181030cfa01e410f81e5138a125408280af07a9040e002814b031e078c13a839909ee0ccc28d9035028e0a04108900281b7035401140af85ee02ba06ac01904fa02a2034c0db0fe2036c03480a901aa1be437f86ed04fa09ec01184a281b701a406d800501aa0d8c05486f9029609f40d9816d09420ac418a811d1e0643647f084390732040a06dc0d506c601a405486f902961bfc376827d04f605b4514802309460ac40a8833508721424ad940d580d202a437c86ff04f605b40cd83ab092a03d406d80df01aa016c1ba82df02ea00e40028187040e130c33e86dd180a22141b9419b80d205b403c809104060014a318186821b19f4b4040798336357433e80792d02043426441bd81be06d6271825480d306d402184c902da01a420a94ff01220f3a034c1fb00d106d60b6814b03470b3416184f6811f022c122808e831f093c3ad825082db05b408f8347031e02a437c822f0046061c07c800511520acc514830e831f05dc03683470366063c0d0c08d060d063e0bd816e8317023402d417781ba48f20bac37505be091a0b8c08d005105b611080288263196407281ed030d048e10e801a815302a4264410d800a0c42085c5070a360f7c1638c2481f702e407d8154809700ac025846304c504063a887530201041622880db09e5040e0019465111d03e664e8779029503268598753214d02ae08180ea80d3024407540518cc619741ee401789ee1c5c27840138152005c03e80c904720ed403e81c70452004c064823901f208fc055801703e604242a5860903aa0f6c034856700a20f842cf40f9897e541c055801300fa08a40e38069837a137200bc01306f212fc0349507045a01f406482290c12004c0f981c7000a02ec07c80170b3d03e667781051991005e00b84dd06ca0d7c13a82f9080d01a603e823f0a96032411c8609097e198c00982370452071c002818704f603fc0ab868109d21fac66283510446002c3458068819301f41148013019212fc091876f046e001407f8187014a03c40328222819308bc09840bb82ce1372055c379002500b61b081c313c9004e03e8229000a07dc11b822303fe004c1d08397015604640328187005a044c54a40ab8cce00540b88187003604642aa82a322162a5436083b5283e203440f80c903260ac46f085e8802701f41148005046e088c1cb814b03ee07fc05582fb06ae01b405d833101f2004c00a81cd062605c40c3811902ae4c341518387152a0df43fb93c303420ac418a81d721ca3f842028695268103e600280ab01760cc403e8229046e0d94111811900ca061c133802c817702ac03e8229046e0014111804d017601940c3801b005a051411640bb80fa08a408c40ab80fa08a4002823704460e5c0fb81ff04ea061c00d81192b020a8c331941f152a01940ab88c70fd6064c1068cc50c6215dc1e9825280fb0014217807d026201b408580bb000a02ac0098049071a099407c837f0036046411186630ede03dc0bb825b118e4dfc0868135810e0a641998b9f16721f2c5dc410d82ce16dc1d840f9800a04c4055807d071a012413280bb01f218241bc801b02321374111866329ca059c12d88c70b6e05d203ec005021a01f400d410d800a10bc002801b28be1824024813101760014331825b02ae04642a587eb0bf61a0427482132c1e17a408687a91026101c13a410d8bf610a48c28589021904c6002818682270d9c1be925082130d9426e4027804e005400e810909b9042e00a80aa821314fc1bc40cb836a095205dc04d015701f4054c005003501f633183ec80eb13dc38a832c80cf029402f80f0809f002c1e8402582621d6c3a9834c800b00940f1800503f219ac0279183016a083c1b4824d00b5013e01180b5039e05b41b440258436078c00284dd004a07e40d98275005212fc0ff8391071e06040a58035073208bc19984f109ee17c438b83ad00fd00960f1800509ba07e40d98275009e19ac20c80bb07ca13ec1cb81f7029600d41cc84eb06660afc27885af27c61b5448b82e6800b001427d818b03c607e40d98275083201b43ca80250296008c03381fd07320ccc2d693e3127e250435091750aae082c6e44067804a078c0fc81bf0f5d) (ReplayFast.packedGroup 6 0x277430685ef0a1e16ac3cf872726c234e449f89410b921f6c3f08193036624544988cc500322e74036841b2426226c258404b8016011408f83e307922e9c8fb8b5f24c61f040b38134808b00ac02281c100b607d40254045808a02fc0358075879201be16f802880cf1844024c5ad00d901160468118805700ac13a80e5008a00a408f806703660ccc192806d0f7e05bcaef80df0091019e10d80da808b002c199802b04ea039419282bf07921e7c4a0893100da02f4504402b80160afc0228333021e00ac1f183c900ea019c278806b003602fc08c8211015a068427b402b80160ccc15f8029023e00ac024850f01be032a022c1e3008a01bc08f81bd0109032e16f805a810b01140378187001613c408f80bf00520afc199806b05be021402d8113040101ae0358d9e80df002c15f80db036617dc00d86cf09f60f8c1e4801309e20ccc73884930b564ce449e893f123224546cf8c4b096a0264059889311ae0a4c16c404580160afc06d81b3003603941928137008a13ec1f183c900ea13c419980e30b564ce46e4893d029224642758d9f02be02fc08c806f02fd011606d801b0d9e061c014811f008a08040a0812f028a13ac08880df01960cca088c22f014a511c1b3840f077a06c2087c00b044e1052082c00b22e1039646381b4817b1e343ca8799036637242fd80e48093002c02440ab803205ec0d9404b956215ec5644049857e13fc278403786920dec0b282568057002c00c803700560a740a7401d855602aa005c04b009202f4087800b003a00145148194817b002c02480bc80170124005801d0209002e095800a8093002c0138048821f0074002826d09910416082814a821b1d1c0cb410b8e8e077a083c7470751040e3a3855481ff1d1c0ab40fb8e8e0f0a061c0c3029503e619d814a81e31d1c0e540ed8e8e13d2074c74702b5039e3a3824081cb0c7c0a540e3830a052a06dc319029503563a382a68193090c0a540c78e8e24aa05cc7470a4d02de3a391a2815f1d1c44e40a98e8e0fea049c7472a6d023e3a3953081171d1c9eb407f8e8e442a03cc771029501d63b7814a80cf1da40a540638ece052a02fc7650295015e3b0814a80ab1ca40a540318e8e0c52011c39914b209d200ec01d00461bfc071402daa36093a011c055004613d4011802d001613741bc8031003a004c37c841d0302043c5fb80670285008e016800b09ba0de402a81b3006200740098023042e1be420e801b0302486c5fb81e3014a0ef413a8051073201b4b39832c804706cc27d814b06ca09d403680230732596c3ca805e805b002c26e8379005a01540d984fb0a56015c4e7836509ea09d4036802307321e54181819080af00c402a800b06f213740168057047614ac0a595ff09d206cc27d83db077a0de450e8063038656ca031c33300ea0cb419285f10b564d8a02fc33300ea241419640578826002a02ac01d04fa2afc0494051a382354c03180f080970de4005404788ce37e2021c79500d9007600e80318016009e0fa8378803b009c023801d00160b3c0a5401d8096007410b8043006207bc05c84670ee2015a025c01d00160fcc0fd876f01fd011e00e808b030212fc1a9830103961db41308216803b009c02381cf0039012616082cb09ed009e00c8187003603a426086c105ca15340aa401d839614ac00e800b06f2183401380b9082a130425c838306cd009e00c876f030202d40338d52803b1544005801d005e07c425481fb004d00762f0801d00be2f3c1bc400b8092002c00c80b704fa004c18683270035002e005827b009601241c880510e6a1cc402a80230396046411586ff01e50146025800b00920e440284055811a020c643805a809701241c88107001606cc024839100aa09fc1c78079009603ec07986cf163206cc13a8399060e07d4199832d06be09542f888030649012e250804a80f3052c22f83990a0206e2025cf03080a09741028002801706cc024839102960e3c0ff800b0562047419a8077080a17c419684f700fe1f741478162801701241c884f500f201241c783910366061c0e9860b0096023c1cd801b0fe208d400581190446056c50e8a948017012403d8083001600bc2a8813c811f01240ff838f0722052c0d984f1066613dc00b85f100fe02fc0638d5304a901e60d9804b00920e440a5838f03fe01b401186970346093c0f183a704ea0e64073825480d3126c42381690739012e0548049072207fc0d9808f0cfa012c00d8659279d012e05481b3011e1c3c025869100920e440a5838f03fe13ec0f1827500f20604367875d12e625149f28333173e0e64220806910f901e605481b3011e087c03c82ab023102a60258a67016d023e03c804b01e61fdc34880490722052c1c781ff09f61b3c047854d006a02bc13a839901520cca057c04b163201e2054d3e508be308a047c07900961b3203cc04b0d2201241c8814b071e07fc27d81230d9e09f432c86ed021a06cc13d807727ca250c4b7875d056216cc011954480ef56cc199404b80920e440a5804b034501a62e0896a80971a44024838f072207fc27d804b043e022c00c814b03661b5c1f3817b27ca250c4b7875d0e1e117c028c3ef08e5012e098801a809301dc024804b00d205b418a807900a202ba03cc04b00920c5403b827b00d205b407d874111b6227405480050506)))) (q (q (ReplayFast.packedGroup 6 0x416c0978f768007012c32580cd0d9e0d747328f331e5e3734060812b116622d404b8007001a027c7988965112600bc008830b00063c242f9812f0f3a1dfc78f403d8d82039c01f80cd011601740468e851f8e08547c8803d026e3c5201ec05d011602340738fd700f23f4c10a8f910d8200fc7e380cd1d0a00f469f82b51a820aac042840501660a247e180a9818e0e0c40c806a811b1b04073803f00f203340458117011a3f2c78b8e8b022a223c45f8129042a3e5a046c0e7022e1b0401f808b019a023405483371f1e3c4c202828b038a04a2054c08d0152039c041811703a602d41de8403033a1aa412a40b58152022c05a8405068a0cbc19c83c10552041c2688340816b02a40738117019a022c34880b51cf2151c1d740b58152022c0668115111e224c45f88d70252123c6958f991a5a3e3413f8107108e138405a8819070502a604580cd01ce045c78c82771cba3c34202803d01660a240548f1081670b4c46988d1117e21bca17800701650236073808300f6023408b80b9054a074402d40e780f20334045869101ce04340098153023204d69868222821b039c03c808b0d8201743488e0d01d63f4c233811d021a3f1a073c07901161b0402e869101ce03ac7e982030263047408640e780f203340458691002607dc073813100fa04d46fd8e0b1bd6382409bc03d11da23da09ac6911be204d478c8e5d1e1a04dc31b8f12826f09fc14481071e2104d6b3f888111060bac43788f7075d04c603c8fcb1c223c5c745803d12c5039e045822301ce2a547f08a1d006104b6025806c81330264060412b9026040a08ec08b03a6088c05c86890a4a4b444218813068603f201fc03f021b198c0354077918a030200fc077003d042e086801e8203040400f41078216007a00bc017003d002e0058107003d0096012801e81df03bc00f411b8016096a010c00b004100fe005803e822704ac00f411180162d72081c01f0016040a043c00b010d03fe00f800b01fd043e0058b3281f7002c07d801e81f3002c26240f1803e002c1aa40ed81e2007a074c0ed003d039e074801e81cb05f400f40e3803e002c1c940dbac96007a06ac01f0016039a068c11b003d033600580d5003d031e063801e818b031400f40cb9ab6007a064c5c7003d030eaf4801e817b002c4eb40b98172007a05bc0b7003d02ee60d801e815f02bc00f40a98152007a056d291003d014e00580528157002c1fa40a39172007a049c01f0016024a047c01f0016023a04ed19b003d02569e5801e8117007c005808a810b002c6e3407fa372007a03ec07f003d01e63a8801e80eb0b4400f40738eae007a037c6d5003d01ae00588df003d01a60058aba80c71d6400f405f8a22007a02ec75b003d015e28a801e80ab146400f40518eba007a025c697003d012628d801e808b04ec00f404180160afa01bc2c7003d00c6018801e8057002c00f80d5050d00a60058b92803f002c01b8041065a0afc014801f09e2014419281b709ee138c0fa8254804f1f74205401f805213740058045004e079c02082bf06661e7c4a08931127e1a8449e8e450b5600dc196802b09ee01b4028832515de06cc00c80130092007c28040498b6e3144a88402b9aae00aa022c00b008201740144027801600dc020832d057e00a401384f7008a13c413787192ade24f419980492a45011600580410666012c2d582bf0bde009c27b8045006e0cb403687bb00aa06cc064835f064a0f349b0870f2bc6028a02ac00b065a0ccc15f879f127a391427b8aef06be0c92025c00b00820afc199802709ee00dc19680f500aa4ce449e8e45009601440d98aef0649015602080490665014620980288097002c022837500820afc19985ef006e0cb4125806d0d224772007c00f055d010602082c500510106013804b1671009e0138028806f00dc020802a8097070c014404589ba00a2020c029143a015403983f10fe2067c028403780520de4014819301760fe40d4402b86f200a6015818b005100ae01480412cb6287402b80cc805300ac1e48028805700dc01580ab00be012c022837b00f200a202fc02b080a00ac055805f0936093c11e807d08d20dba02fc02b0156030c02280f90139011603e8028806f00ac05580410832011401b804b00d203e41ad80090d6a02541df846705ad012e202802a806f00ac202804b083200ac055844501f2018c01b80088097010402f806d0d22002c1d3958f143a2bec5808b070f7e17bc63d4045880600aa020c0410802002c0208b931772011405f802b01be03745cf8b3909260f1c38c83d7133e247426d8d9f09f60244014404580822ee4020804b247a2ce4005802b172601b43dd806b0f9601145cf406b8792047a025c4010083002c02084c50016010414c95ff001601040258b8f1736275c01580bf00d6034406e80d716660f1c38c83d7133e268448e89450532059c0378127076e141492e406f8016579c9f4807480d7002c02082708097002c020804501be1312022c3e3023d0106020804507c6012c0c580ea809701040158a330056010402280e103d60f8c02d852100de1e7c49e8e4507ae1c3c4a0893100da00ac2d687bb137a06cc06495e507b901160208045005606ec581404182ee231c00580450096037c5d3802b166a0f1c068812d16be01ac1e4802905be0102035c7c113b6) (q (ReplayFast.packedGroup 6 0xccc02b85ef064a01b40028c4d0366056400dcbf7036900560da8007065a004e650811301bd00360da8325001a03d400183330bde01fc4a0893101b601b2006c003002210fc199805709e2003424992248023000c19980570bde246449e8066801b000c278843f0b360ccc02b8007065a0d840d681a707f2175400b9121011224640d2893d0892527c0568dc90b5e53f4275400b8fe208bc1f7830e80130dd4040800a800f001c00496370369002600484ea800f06d4001833300ae17bc27b800713422514033400b8072004c0584009801205e402d400980060ccc02b85af267224f4722800709ee009cb1a80c909e1001e05d88c70649000e020800301f202f4004806902ce001c00680d7001616dc09383b0801703e400680df01e20024034800b022200a465a949f128224c4036800f987e1402006c0f9001257fc034400b918e03e2004c1c10051001e00a816703c100163fb8001800a00040914005800e000400d80ed0009001e00081b3000e002c020806f0012086c0068dc900da011401690eb03921e540d7857304e90026003800d00020022006c0010366002c020806f000e154c223800e80170004003800b001a06cc015806d0f26004400e807300560bb40118037021d00768628fdd21be012c9d74011836601b43c9806f001f0114875400d801600040038009836601b4022802d009601cc07280092a763f7a005c1b300560004003806d03c609d41cc8795001201cc17640018002033400781b300da1e540f182748003002c000801d005d002e00580cd001e007401980110366001c03687950f2609d4012833d1166227c01d8317008a03347be8901027e0034a4a8efa807700740d9800f006601b43ca8007019a009419e88ad22d61e3c0058011008a419477d80c1001a0ba2012c033003a01147ed40118caa194c7e4400b8366004403a8033000200740078007088e00ec005802505e6040413a403b8066007400781b300da01143c9824f218654ec7ed403380f20002017c70f019a004c085401180aa000a000c01d001e033436781b3000e061c07f86430cc6010c13a8011005e0004019803b007a014201dc047007600fa023c05f007f02441014033808200cc2fb8eeb05e601447e78dbd216e3704a4a87f912de129404d85cc805f01d401740118366003c0c3804304ea042427d804304ea0334367800100a225cc4a2803d008217dc008403d92da24c401b835706ca01b401e806910ea044201ec973128a17dc626822f167100ee02480288067015c199402f888e0096b1e84dc801f003c00ec659043a03fa007c01d000601d400781b3082601b413a800300aa01d419287bf2bbe0cca007c357001e01b200ec093019a06cc00380d5003a009400080fb030e189c35d820f03ca01c427b82b9056e036406e825507b20fbc027832502c20cb2012c007008a439a00ec007003a1014176401d819a06cc00080fb030e1aec0f18275073201e41a7401180ce0cca003c007043a040a007c3250f7e02541994007800e0c9c0814007836609d4003839901d1001e04780ef02060014107821b2a6603ec97981b3008201bc07984f7008a034c8068007016e003a003c0070406017403182e2801f0a2c79b4007828e080a001c07500810006066805d00f200f43258001013208bc00880031de63c0c0098ee903ba22b445782eb11a204a40038ea51dbe01f405c868907d607dc030804680070044000803d019a022c0958003001e004c00e400f80ba0334045803d0002004409580030c96026477888d9115a22bc17588d10252001c0074003819a192c04c80791e020c2c001401d819a022c0958011045e08d401e864b000202643608053015e007401281dd115a22bc17588d10252001c66880a91d2d00967738e990542236200ec0cd011604ac008803d0c96000404c80b9108e007476b8ee7000e23bc46c401d8c9602640ee88b3115e23cc46880071dba0c2c46e4011819a00f43258001013201e402e834b05c2095c009838b03ba22b4175889702520f2c03e80b909a2211c1ca828f0065003e74d8ed9108e02e2003c3ff051e0b4a001c0cd0c96076c45682eb025251fc05f80791d42085408c400180060334000803d010601ec08b80130c96022c0e98235005e0494007826b02720e246e680c1025622b4003828522d60044194812f011a0a52007c64b019a003c095801d11aa033446e401d86120bf41858f0b025e3c8a007ce691b9a101445988f3073e0e8c18587f702063cea001c00102320334009808b0d22029409a8223054604b403281f7003e03dc50e88c7041a029c1ba8086800300f43258079019a1b0402e8691000603ac01f8dcd007622d4443800100ee080c0988e4c800300f403c80cd01d600fc6e688b311e6022c360805d0d2200940008147217204ac00e811d00d6031c06783ff073e003c1858912804b00f403c80cd01d600fc6e688b3113e192c060800d00761b0402e86910cc6041408d806b009a154c08e80251eea0c2409f403f8d8201743488eef02620282001c03d019a022c360805d03a600fc03d80910106000c100809705c23b8404281dc812f049401e864b019a022c02e8dcd018222b4003916b010a09441b8812b07660044191812f065602361829498810b22cc47980cd011610141cf83a306120bf418587f70206) (ReplayFast.packedGroup 4 0xa00cc5ef0005005e0e08004802b00dc0024013800a01d408f84e301be03840074011a4260d7c57d400f800a00dc57b400d845e0a7a004c4050009001e03a8005836a000c1998005000e0cb41fb92a902e606b4008870f017e4e6400984f0800b0004001800d0666015c2f78325003201b42d687bf189a25044988015000a1e343e780a30d220022002c003002a0c94199800500da015c2f78c4d128224c4003832d0fca0db42fd800f1b9100560018325066606d403680570bde0564626400580da000c3678019000a13c4249800d0666015c2f781b503320c94003832d189a24f449f894311ce246448a896f096a00541de83f909ee005c04e80cb00a201643488a6d001213aa00ac0030666015c2f78c4d000a13c449e891906c2001c196828d04d216cc3f281b510aa213c3878819272e02fc68e80aa800b000c19980570bde06d4003832d1942005400e870f00da31344a1896f000a1b3c0628113012207dc075400580060c9403683330b5a00140d980570bde31344a0893118a2006c00a81b5084206aa00dc0030666015c2f7806d189a2504498893d11ce001c196800503661f9419287bf003a1ccc397801506c20ef442588470046372461f82750f4e10a41b5801b01fa472c275402382420d4200ec003001a005427c81b50bca))) (q (ReplayFast.packedGroup 2 0x313449e891900062c3c007800101da1fac117800b07de0c6c1398133000a03640f28408800b000401080230e1e08741fe801a800703b400c8c4d127a391400180c3000a2bdc05f800d15f500264468031001200d2009c1f70025008e076822f057500160688004800700142bd8002803b1e7c001401ba586) (q (ReplayFast.packedGroup 1 0x16000800309c62ab400a82d51561000e2718009160e000c00e85ab128224c4036804b0021000e0048b0701c6001c1ba82df000e004c581801900da) (ReplayFast.packedGroup 0 0x280030002005c02d82d5003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36858 : (runProg 6 (evenMask 217) (s36858,get4 s36858 0) p36858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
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
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h64 h70 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3181 u64 64),(R Z7551 u64 64),(R u1 Z3 1)⟩,⟨Z962,Z4248,Z962,Z962⟩,⟨(R u16 Z1628 16),Z5437,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6758,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z178,Z3351,Z7782,Z178⟩,⟨(R u24 Z1149 24),Z4834,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1881,(R Z5786 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2604 113),(R Z6938 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3637,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1314,(R (R Z5065 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2052,Z6140,Z2052,Z2052⟩,⟨Z2780,(R Z7034 u70 70),Z2780,Z2780⟩⟩,⟨⟨(R u92 Z594 92),Z3861,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u93 Z1506 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u43 Z2225 43),Z6522,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),(R Z7289 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3202,Z7602,(R u65 Z26 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),Z4620,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1756,(R Z5527 u112 112),Z1756,Z1756⟩,⟨(R u49 Z2500 49),Z6813,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3418,Z7798,(R u1 Z206 1)⟩,⟨Z1185,(R Z4886 u124 124),Z1185,Z1185⟩,⟨Z1943,(R Z5857 u124 124),Z1943,Z1943⟩,⟨(R Z2654 u20 20),(R Z6956 u70 70),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3690,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 Z1345 92),(R (R (R Z5097 u14 14) u78 78) u112 112),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2069,Z6218,Z2069,Z2069⟩,⟨Z2817,Z7125,Z2817,Z2817⟩⟩,⟨⟨Z761,Z3885,Z761,Z761⟩,⟨(R Z1541 u29 29),(R (R Z5174 u14 14) u78 78),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨Z2242,(R Z6597 u64 64),Z2242,Z2242⟩,⟨Z2978,Z7417,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3239,Z7630,(R u1 Z44 1)⟩,⟨Z1095,(R (R Z4756 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u43 Z1789 43),Z5617,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),Z6861,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z308,Z3505,Z7825,Z308⟩,⟨(R u24 Z1204 24),(R (R (R Z4916 u14 14) u78 78) u112 112),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1983,Z6008,Z1983,Z1983⟩,⟨(R u113 Z2714 113),(R Z6988 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z488,Z3760,Z488,Z488⟩,⟨(R u92 Z1387 92),(R (R Z5114 u14 14) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2099 u112 112),Z6328,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2837,Z7195,Z2837,Z2837⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4136 u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1578,(R (R (R Z5190 u14 14) u78 78) u124 124),Z1578,Z1578⟩,⟨(R u45 Z2299 45),Z6655,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3018 43),(R Z7460 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3312 u124 124),Z7724,(R u65 Z117 65)⟩,⟨(R u24 Z1111 24),(R Z4779 u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1847,Z5753,Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z6890 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z336,Z3560,(R Z7845 u64 64),Z336⟩,⟨Z1258,Z5012,Z1258,Z1258⟩,⟨Z2025,(R Z6072 u70 70),Z2025,Z2025⟩,⟨Z2760,(R Z7016 u70 70),Z2760,Z2760⟩⟩,⟨⟨(R u43 Z531 43),Z3813,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 (R u84 Z1450 84) 92),(R (R Z5132 u14 14) u78 78),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨Z2196,Z6416,Z2196,Z2196⟩,⟨Z2868,Z7261,Z2868,Z2868⟩⟩,⟨⟨Z908,(R (R Z4166 u14 14) u78 78),Z908,Z908⟩,⟨Z1606,(R Z5280 u112 112),Z1606,Z1606⟩,⟨(R u109 Z2324 109),(R Z6706 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3117 45),(R Z7487 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3186,Z7561,(R u1 Z9 1)⟩,⟨(R u84 Z971 84),Z4339,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u92 Z1658 92),Z5465,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6779,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z182,Z3359,(R Z7786 u64 64),Z182⟩,⟨(R u24 Z1153 24),Z4861,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1886,Z5794,Z1886,Z1886⟩,⟨(R u113 Z2614 113),(R Z6942 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z366,Z3649,Z366,Z366⟩,⟨Z1324,(R (R Z5069 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2057,Z6158,Z2057,Z2057⟩,⟨Z2784,Z7047,Z2784,Z2784⟩⟩,⟨⟨(R u92 Z611 92),Z3866,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u93 Z1513 93),(R (R (R Z5162 u14 14) u78 78) u124 124),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u107 Z2229 107),Z6570,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),Z7398,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3206,(R Z7611 u64 64),(R u65 Z30 65)⟩,⟨(R Z1064 u29 29),Z4692,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1771,Z5575,Z1771,Z1771⟩,⟨(R u113 Z2508 113),Z6835,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3460,Z7808,(R u65 Z237 65)⟩,⟨Z1189,(R Z4898 u124 124),Z1189,Z1189⟩,⟨Z1956,(R (R Z5866 u112 112) u124 124),Z1956,Z1956⟩,⟨Z2666,(R Z6962 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z420 1),Z3712,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u92 Z1349 92),(R (R Z5101 u14 14) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2076,(R Z6232 u64 64),Z2076,Z2076⟩,⟨Z2821,Z7141,Z2821,Z2821⟩⟩,⟨⟨(R Z773 u80 80),Z4020,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1546 93),(R (R (R Z5178 u14 14) u78 78) u112 112),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u43 Z2246 43),Z6602,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2991,Z7435,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3252,Z7699,(R u65 Z65 65)⟩,⟨(R u24 Z1099 24),(R (R Z4761 u14 14) u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u107 Z1815 107),(R (R Z5644 u112 112) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z6869,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z321,Z3521,(R Z7831 u64 64),Z321⟩,⟨(R u24 Z1211 24),(R (R Z4920 u14 14) u78 78),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z1992 u70 70),(R Z6026 u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2725 113),(R Z7002 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z501,Z3765,Z501,Z501⟩,⟨(R u92 Z1391 92),(R (R Z5119 u14 14) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6338,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R Z7201 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4144 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1582,Z5223,Z1582,Z1582⟩,⟨(R u45 Z2309 45),(R Z6670 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3044 107),Z7469,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3316 u112 112) u124 124),(R Z7729 u64 64),(R u65 Z128 65)⟩,⟨Z1115,Z4800,Z1115,Z1115⟩,⟨Z1856,Z5757,Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R (R Z6900 u64 64) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z344,Z3575,(R Z7850 u64 64),Z344⟩,⟨(R Z1279 u29 29),Z5017,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2032,(R Z6084 u70 70),Z2032,Z2032⟩,⟨Z2768,(R (R Z7021 u64 64) u70 70),Z2768,Z2768⟩⟩,⟨⟨(R u107 Z547 107),Z3823,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R Z5136 u14 14) u78 78),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2200,Z6430,Z2200,Z2200⟩,⟨Z2874,Z7269,Z2874,Z2874⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4174 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1610 93),(R Z5293 u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 Z2328 109),(R Z6713 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3139 109),Z7499,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3193,(R Z7566 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1018 84),Z4492,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5483 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2456 u64 64),Z6790,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u84 Z186 84),Z3376,(R Z7790 u64 64),(R u84 Z186 84)⟩,⟨(R u24 Z1157 24),Z4868,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1890,(R Z5818 u112 112),Z1890,Z1890⟩,⟨Z2628,(R Z6946 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z371 16),Z3656,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1333 u28 28),(R (R Z5088 u14 14) u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2061,Z6178,Z2061,Z2061⟩,⟨Z2789,Z7074,Z2789,Z2789⟩⟩,⟨⟨(R u109 Z659 109),Z3875,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1517 93),(R (R Z5166 u14 14) u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u107 Z2234 107),Z6578,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2950,Z7405,Z2950,Z2950⟩⟩⟩,⟨⟨⟨Z35,Z3210,(R Z7617 u64 64),Z35⟩,⟨Z1071,Z4734,Z1071,Z1071⟩,⟨Z1775,Z5588,Z1775,Z1775⟩,⟨(R u113 Z2512 113),Z6850,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3491,(R Z7814 u64 64),Z263⟩,⟨Z1193,(R (R Z4907 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1964,(R Z5956 u70 70),Z1964,Z1964⟩,⟨(R Z2675 u124 124),(R Z6966 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3718,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,(R (R Z5106 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2082,Z6300,Z2082,Z2082⟩,⟨Z2828,Z7161,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4050 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1552 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u43 Z2250 43),(R Z6628 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2996 u124 124),(R Z7443 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3261,Z7708,(R Z87 u70 70)⟩,⟨Z1103,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1103,Z1103⟩,⟨(R u107 Z1828 107),Z5663,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R Z6873 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3546,Z7835,Z328⟩,⟨(R u24 Z1221 24),(R Z4932 u112 112),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z1996,(R Z6046 u70 70),Z1996,Z1996⟩,⟨Z2742,(R Z7006 u70 70),Z2742,Z2742⟩⟩,⟨⟨(R Z508 u78 78),Z3774,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1403,(R (R Z5123 u14 14) u78 78),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6350,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2847 24),Z7221,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4152 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1592,Z5239,Z1592,Z1592⟩,⟨(R u109 Z2315 109),Z6682,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7475,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3320,Z7771,(R Z162 u20 20)⟩,⟨Z1139,Z4809,Z1139,Z1139⟩,⟨Z1867,(R Z5769 u112 112),Z1867,Z1867⟩,⟨(R u49 Z2577 49),(R Z6910 u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z349,Z3601,Z349,Z349⟩,⟨(R u93 Z1287 93),(R Z5042 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,(R (R Z6100 u64 64) u70 70),Z2043,Z2043⟩,⟨Z2772,(R Z7025 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z556 107),Z3830,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1496 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2204,(R Z6446 u64 64),Z2204,Z2204⟩,⟨Z2883,(R Z7277 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z927,(R (R Z4182 u14 14) u78 78),Z927,Z927⟩,⟨(R u93 Z1614 93),Z5301,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2332 45),(R Z6724 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7519,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3198,Z7598,(R u65 Z22 65)⟩,⟨(R u84 Z1025 84),Z4574,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1731,Z5515,Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R Z6805 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3388,Z7794,(R u1 Z195 1)⟩,⟨Z1161,(R Z4878 u112 112),Z1161,Z1161⟩,⟨(R u109 Z1925 109),(R Z5843 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2649,(R Z6952 u70 70),Z2649,Z2649⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3680,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u92 Z1337 92),(R (R Z5093 u14 14) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2065,Z6202,Z2065,Z2065⟩,⟨Z2807,(R Z7081 u64 64),Z2807,Z2807⟩⟩,⟨⟨Z724,Z3881,Z724,Z724⟩,⟨Z1532,(R (R Z5170 u14 14) u78 78),Z1532,Z1532⟩,⟨(R u107 Z2238 107),Z6586,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2962,(R Z7410 u64 64),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3235 u64 64),Z7625,(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R (R Z4751 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1780,Z5608,Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R Z6855 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3498,Z7820,(R Z271 u14 14)⟩,⟨(R Z1197 u88 88),(R (R Z4912 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1972,Z5996,Z1972,Z1972⟩,⟨(R u49 Z2694 49),(R (R Z6970 u64 64) u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z474,Z3738,Z474,Z474⟩,⟨Z1375,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1375,Z1375⟩,⟨Z2091,Z6318,Z2091,Z2091⟩,⟨Z2833,Z7170,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4124 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1563,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1563,Z1563⟩,⟨(R u107 Z2277 107),(R Z6650 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3002 43),Z7456,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3294,Z7718,(R u1 Z100 1)⟩,⟨(R u24 Z1107 24),Z4772,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1838,Z5672,Z1838,Z1838⟩,⟨(R u113 Z2549 113),(R Z6882 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z332,Z3553,(R Z7841 u64 64),Z332⟩,⟨(R u24 Z1225 24),Z4954,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2018,(R Z6058 u70 70),Z2018,Z2018⟩,⟨Z2750,(R Z7010 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z512,Z3799,Z512,Z512⟩,⟨(R u92 Z1442 92),(R (R Z5128 u14 14) u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2177,Z6390,Z2177,Z2177⟩,⟨(R u24 Z2856 24),Z7244,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4160 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1601 93),Z5270,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2320 109),Z6694,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7479,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z172,Z3326,Z7777,Z172⟩,⟨(R (R Z1145 u70 70) u88 88),Z4825,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1876,(R Z5776 u124 124),Z1876,Z1876⟩,⟨(R u49 Z2590 49),(R Z6932 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z353,Z3613,Z353,Z353⟩,⟨Z1304,(R (R Z5060 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2048,Z6118,Z2048,Z2048⟩,⟨Z2776,(R Z7029 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z565,Z3854,Z565,Z565⟩,⟨(R u93 Z1500 93),(R (R (R Z5154 u14 14) u78 78) u124 124),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u43 Z2212 43),Z6506,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2891 u88 88),(R Z7282 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z957 u20 20),Z4216,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1618,Z5418,Z1618,Z1618⟩,⟨(R u109 Z2360 109),(R (R Z6730 u64 64) u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3165,Z7535,Z3165,Z3165⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3182 u64 64),(R Z7556 u64 64),(R u1 Z4 1)⟩,⟨(R u84 Z967 84),Z4318,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z5438 u112 112),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6760,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3352,Z7783,(R u84 Z179 84)⟩,⟨(R u24 Z1150 24),Z4848,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1882,Z5789,Z1882,Z1882⟩,⟨(R u113 Z2605 113),(R Z6939 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3639,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1315,(R (R Z5066 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2053,Z6142,Z2053,Z2053⟩,⟨Z2781,(R (R Z7035 u64 64) u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u92 Z599 92),Z3862,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u93 Z1507 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u107 Z2226 107),Z6526,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z7290,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3203,Z7603,(R u65 Z27 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4624,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1768,(R Z5548 u124 124),Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z6814,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3432,(R Z7802 u64 64),(R u65 Z231 65)⟩,⟨Z1186,Z4887,Z1186,Z1186⟩,⟨Z1947,Z5858,Z1947,Z1947⟩,⟨Z2660,(R Z6957 u70 70),Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3694,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u92 Z1346 92),(R (R Z5098 u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2072,Z6222,Z2072,Z2072⟩,⟨Z2818,Z7126,Z2818,Z2818⟩⟩,⟨⟨Z762,(R (R Z3980 u14 14) u78 78),Z762,Z762⟩,⟨(R (R Z1543 u14 14) u29 29),(R (R (R Z5175 u14 14) u78 78) u124 124),(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u43 Z2243 43),(R Z6598 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2979,Z7418,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3242,(R Z7631 u64 64),(R u1 Z45 1)⟩,⟨(R u24 Z1096 24),(R (R Z4758 u14 14) u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u43 Z1801 43),Z5625,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2522,(R Z6862 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z309,Z3506,(R Z7826 u64 64),Z309⟩,⟨(R u24 Z1205 24),(R (R Z4917 u14 14) u78 78),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1986,Z6014,Z1986,Z1986⟩,⟨(R u113 Z2718 113),(R Z6989 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z489,Z3761,Z489,Z489⟩,⟨(R u92 Z1388 92),(R (R Z5115 u14 14) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2100 u112 112),Z6330,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2838,Z7196,Z2838,Z2838⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4138 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1579,(R (R (R Z5191 u14 14) u78 78) u124 124),Z1579,Z1579⟩,⟨(R u45 Z2300 45),Z6658,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),Z7462,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3313 u112 112) u124 124),Z7725,(R u65 Z125 65)⟩,⟨Z1112,Z4780,Z1112,Z1112⟩,⟨Z1849,Z5754,Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z6892 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z340,Z3564,Z7846,Z340⟩,⟨(R Z1275 u29 29),Z5013,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2026,(R Z6074 u70 70),Z2026,Z2026⟩,⟨Z2762,(R Z7017 u70 70),Z2762,Z2762⟩⟩,⟨⟨(R u43 Z532 43),Z3816,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1451 92),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2197,Z6418,Z2197,Z2197⟩,⟨Z2869,Z7263,Z2869,Z2869⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4168 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1607,Z5281,Z1607,Z1607⟩,⟨(R u109 Z2325 109),(R Z6708 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3119 45),(R Z7488 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3188,Z7562,(R u1 Z11 1)⟩,⟨(R u84 Z972 84),Z4421,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u92 Z1664 92),Z5473,(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6786,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3372,Z7787,(R u84 Z183 84)⟩,⟨(R u24 Z1154 24),(R Z4863 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1887,(R Z5797 u112 112),Z1887,Z1887⟩,⟨(R u113 Z2616 113),(R Z6943 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z3651,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1325,(R (R (R Z5070 u14 14) u78 78) u124 124),Z1325,Z1325⟩,⟨Z2058,Z6162,Z2058,Z2058⟩,⟨Z2785,Z7051,Z2785,Z2785⟩⟩,⟨⟨(R Z613 u80 80),Z3868,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1514 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u107 Z2230 107),Z6572,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,Z7402,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3207,Z7612,(R u65 Z31 65)⟩,⟨Z1065,(R Z4712 u124 124),Z1065,Z1065⟩,⟨Z1772,(R Z5577 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z6838 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3472,Z7809,(R u65 Z239 65)⟩,⟨Z1190,Z4899,Z1190,Z1190⟩,⟨Z1958,(R Z5869 u124 124),Z1958,Z1958⟩,⟨(R u84 Z2667 84),(R Z6963 u70 70),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3713,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R (R Z5102 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2078,Z6294,Z2078,Z2078⟩,⟨Z2822,Z7143,Z2822,Z2822⟩⟩,⟨⟨(R Z774 u80 80),(R Z4040 u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1547 93),(R (R Z5179 u14 14) u78 78),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u43 Z2247 43),Z6606,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2993 u124 124),Z7438,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3255,Z7701,(R u65 Z69 65)⟩,⟨Z1100,(R (R Z4762 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u107 Z1818 107),(R Z5645 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),Z6870,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z323,Z3524,(R Z7832 u64 64),Z323⟩,⟨(R u24 Z1215 24),Z4927,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z1993 u70 70),(R Z6034 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2726 113),(R Z7003 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z505,Z3767,Z505,Z505⟩,⟨(R u92 Z1392 92),(R (R Z5120 u14 14) u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6342,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2843,Z7211,Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4149 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1589,Z5225,Z1589,Z1589⟩,⟨(R u45 Z2311 45),(R Z6672 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3045 107),Z7471,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3317,(R Z7731 u64 64),(R u65 Z130 65)⟩,⟨Z1126,Z4805,Z1126,Z1126⟩,⟨Z1858,Z5761,Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z6902 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z346,Z3578,(R Z7851 u64 64),Z346⟩,⟨(R Z1280 u29 29),(R Z5018 u124 124),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2035,(R Z6086 u70 70),Z2035,Z2035⟩,⟨Z2769,(R Z7022 u70 70),Z2769,Z2769⟩⟩,⟨⟨(R u107 Z548 107),Z3827,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1493 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2201,Z6434,Z2201,Z2201⟩,⟨Z2877,Z7270,Z2877,Z2877⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4176 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1611 93),Z5294,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2329,(R Z6716 u70 70),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7500 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3195,Z7582,(R u65 Z19 65)⟩,⟨(R u84 Z1019 84),(R Z4502 u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5484,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6792 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3378,Z7791,(R u84 Z187 84)⟩,⟨(R u24 Z1158 24),(R Z4871 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1892 45),Z5819,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2633,(R Z6948 u70 70),Z2633,Z2633⟩⟩,⟨⟨(R u24 Z372 24),Z3671,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u92 Z1334 92),(R (R Z5089 u14 14) u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2062,Z6182,Z2062,Z2062⟩,⟨Z2795,Z7075,Z2795,Z2795⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3876,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1518 93),(R (R (R Z5167 u14 14) u78 78) u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u107 Z2235 107),Z6582,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2958,Z7406,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3211,Z7618,(R u1 Z36 1)⟩,⟨Z1072,Z4741,Z1072,Z1072⟩,⟨Z1777,Z5590,Z1777,Z1777⟩,⟨(R u113 Z2513 113),Z6851,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3493,(R Z7816 u64 64),(R Z268 u14 14)⟩,⟨Z1194,(R (R Z4908 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1965,Z5970,Z1965,Z1965⟩,⟨Z2681,(R Z6967 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z449 65),Z3719,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,(R (R Z5107 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2085,Z6306,Z2085,Z2085⟩,⟨Z2830,(R Z7162 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4051 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1554 93),(R (R (R Z5183 u14 14) u78 78) u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u43 Z2252 43),Z6630,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2997,Z7453,Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z88,Z3262,(R Z7711 u64 64),Z88⟩,⟨Z1104,(R (R Z4766 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u107 Z1830 107),Z5666,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),Z6874,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z329,Z3547,(R Z7836 u64 64),Z329⟩,⟨(R u24 (R Z1222 u20 20) 24),Z4933,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2006,(R Z6048 u70 70),Z2006,Z2006⟩,⟨Z2744,(R Z7007 u70 70),Z2744,Z2744⟩⟩,⟨⟨Z509,Z3793,Z509,Z509⟩,⟨Z1412,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1412,Z1412⟩,⟨Z2155,Z6358,Z2155,Z2155⟩,⟨(R u24 Z2850 24),(R Z7226 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4154 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1594 u29 29),Z5248,(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u109 Z2316 109),(R Z6686 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7476,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3322,Z7772,(R Z164 u20 20)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4813,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1869,Z5770,Z1869,Z1869⟩,⟨(R u49 Z2578 49),(R Z6911 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z350,Z3602,Z350,Z350⟩,⟨(R u93 Z1292 93),Z5052,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,Z6102,Z2044,Z2044⟩,⟨Z2773,(R (R Z7026 u64 64) u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z557 107),Z3831,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1497 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2205,(R Z6448 u64 64),Z2205,Z2205⟩,⟨(R Z2888 u88 88),Z7278,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z934,(R (R Z4184 u14 14) u78 78),Z934,Z934⟩,⟨Z1615,(R Z5303 u112 112),Z1615,Z1615⟩,⟨(R u45 Z2334 45),(R Z6725 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7521 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3199,Z7599,(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z4584,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1742,Z5517,Z1742,Z1742⟩,⟨(R u49 Z2496 49),Z6809,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3412,(R Z7795 u64 64),(R u1 Z199 1)⟩,⟨Z1163,Z4879,Z1163,Z1163⟩,⟨(R u109 Z1930 109),(R Z5846 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2650 u20 20),(R Z6953 u70 70),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3683,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1342,(R (R Z5094 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2066,Z6206,Z2066,Z2066⟩,⟨Z2810,Z7091,Z2810,Z2810⟩⟩,⟨⟨(R u16 Z729 16),Z3882,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1534,(R (R Z5171 u14 14) u78 78),Z1534,Z1534⟩,⟨(R u107 Z2239 107),Z6587,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2965,Z7412,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3236 u64 64),(R Z7626 u64 64),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R (R Z4753 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1781,Z5611,Z1781,Z1781⟩,⟨(R u113 Z2518 113),Z6856,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3500,Z7821,(R Z272 u14 14)⟩,⟨(R Z1198 u88 88),(R (R Z4913 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,Z6005,Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R Z6983 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z475,Z3756,Z475,Z475⟩,⟨(R Z1383 u28 28),(R (R Z5111 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2094,Z6320,Z2094,Z2094⟩,⟨Z2834,(R Z7172 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4130 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1571 u78 78),(R (R (R Z5187 u14 14) u78 78) u124 124),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6652 u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u43 Z3005 43),Z7457,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3299,Z7721,(R u1 Z101 1)⟩,⟨(R u24 Z1108 24),Z4775,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1840,Z5680,Z1840,Z1840⟩,⟨(R u113 Z2550 113),(R Z6883 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z333,Z3555,(R Z7842 u64 64),Z333⟩,⟨(R u24 (R Z1226 u20 20) 24),Z4960,(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2020,(R Z6066 u70 70),Z2020,Z2020⟩,⟨Z2754,(R Z7012 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R u43 Z519 43),Z3800,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 (R u84 Z1444 84) 92),(R (R Z5129 u14 14) u78 78),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨Z2178,Z6394,Z2178,Z2178⟩,⟨(R u24 Z2859 24),Z7246,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4161 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1602 93),(R Z5272 u112 112),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2321 109),(R Z6698 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,(R Z7482 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3328,Z7778,(R u84 Z173 84)⟩,⟨(R Z1146 u70 70),Z4826,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1877,Z5777,Z1877,Z1877⟩,⟨(R u49 Z2591 49),(R Z6933 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z354,Z3632,Z354,Z354⟩,⟨Z1307,(R (R Z5061 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2049,Z6126,Z2049,Z2049⟩,⟨Z2777,(R (R Z7030 u64 64) u70 70),Z2777,Z2777⟩⟩,⟨⟨(R u16 Z566 16),Z3858,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1501 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u43 Z2213 43),Z6510,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2892 u88 88),Z7283,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z958 u20 20),Z4224,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1623,Z5423,Z1623,Z1623⟩,⟨(R u109 Z2361 109),Z6733,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3176,(R Z7538 u64 64),Z3176,Z3176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3184 u64 64),Z7559,(R u1 Z5 1)⟩,⟨(R u84 Z968 84),Z4337,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u24 (R u16 Z1639 16) 24),Z5439,(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6762,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z180,Z3353,Z7784,Z180⟩,⟨(R u24 Z1151 24),Z4859,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1884,(R Z5791 u112 112),Z1884,Z1884⟩,⟨(R u113 Z2612 113),(R Z6940 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3641,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1316,(R (R Z5067 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2054,Z6150,Z2054,Z2054⟩,⟨Z2782,(R (R Z7036 u64 64) u70 70),Z2782,Z2782⟩⟩,⟨⟨(R u92 Z605 92),Z3863,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u93 Z1509 93),(R (R (R Z5160 u14 14) u78 78) u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u107 Z2227 107),(R Z6530 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),(R Z7291 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3204,(R Z7604 u64 64),(R u65 Z28 65)⟩,⟨Z1042,Z4688,Z1042,Z1042⟩,⟨Z1769,(R Z5567 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2506 113),(R Z6817 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3434,Z7803,(R u65 Z232 65)⟩,⟨Z1187,Z4888,Z1187,Z1187⟩,⟨Z1950,(R Z5864 u112 112),Z1950,Z1950⟩,⟨(R u84 Z2661 84),(R (R Z6958 u64 64) u70 70),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z406,Z3707,Z406,Z406⟩,⟨(R u92 Z1347 92),(R (R (R Z5099 u14 14) u78 78) u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2074,Z6226,Z2074,Z2074⟩,⟨Z2819,Z7138,Z2819,Z2819⟩⟩,⟨⟨Z764,Z3984,Z764,Z764⟩,⟨(R (R Z1544 u14 14) u29 29),(R (R Z5176 u14 14) u78 78),(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨(R u43 Z2244 43),(R Z6599 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2989,Z7419,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3244,(R Z7632 u64 64),(R u65 Z63 65)⟩,⟨(R u24 Z1097 24),(R (R Z4759 u14 14) u78 78),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u43 Z1802 43),(R Z5638 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2523 49),Z6863,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z310,Z3517,Z7828,Z310⟩,⟨(R u24 Z1209 24),(R (R (R Z4918 u14 14) u78 78) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1990,Z6018,Z1990,Z1990⟩,⟨(R u113 Z2719 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z495,Z3762,Z495,Z495⟩,⟨(R u92 Z1389 92),(R (R Z5117 u14 14) u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R Z2101 u112 112),Z6334,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2839,Z7198,Z2839,Z2839⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z4140 u14 14) u78 78),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1580,(R (R Z5192 u14 14) u78 78),Z1580,Z1580⟩,⟨(R u45 Z2306 45),Z6662,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3041 107),(R Z7467 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3314 u112 112),(R Z7726 u64 64),(R u65 Z126 65)⟩,⟨Z1113,Z4783,Z1113,Z1113⟩,⟨Z1850,Z5755,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z6895 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z341,Z3566,(R Z7847 u64 64),Z341⟩,⟨(R Z1276 u29 29),Z5014,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2028,(R Z6076 u70 70),Z2028,Z2028⟩,⟨Z2763,(R Z7018 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z542 107),Z3817,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R Z5134 u14 14) u78 78),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨Z2198,Z6422,Z2198,Z2198⟩,⟨Z2871,(R Z7264 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1608,(R Z5287 u112 112),Z1608,Z1608⟩,⟨(R u109 Z2326 109),(R Z6710 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3134 109),Z7490,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3189,(R Z7563 u64 64),(R u1 Z12 1)⟩,⟨Z988,Z4423,Z988,Z988⟩,⟨(R (R Z1675 u80 80) u88 88),Z5475,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6787,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3373,Z7788,(R u84 Z184 84)⟩,⟨(R u24 Z1155 24),Z4864,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1888,Z5798,Z1888,Z1888⟩,⟨(R u113 Z2617 113),(R Z6944 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3653,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1326,(R (R Z5071 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2059,(R Z6166 u64 64),Z2059,Z2059⟩,⟨Z2786,Z7068,Z2786,Z2786⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨(R u93 Z1515 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u107 Z2232 107),Z6574,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,Z7403,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3208,Z7613,(R u65 Z32 65)⟩,⟨(R Z1067 u29 29),Z4732,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1773,(R Z5580 u112 112),Z1773,Z1773⟩,⟨(R u113 Z2510 113),Z6848,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3488,Z7812,(R Z244 u70 70)⟩,⟨Z1191,(R (R Z4904 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1959,Z5903,Z1959,Z1959⟩,⟨(R u84 Z2670 84),(R Z6964 u70 70),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z437 65),Z3715,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1351,(R (R Z5103 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2079,Z6296,Z2079,Z2079⟩,⟨Z2823,(R Z7144 u64 64),Z2823,Z2823⟩⟩,⟨⟨(R Z775 u80 80),Z4044,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1549 93),(R (R (R Z5180 u14 14) u78 78) u124 124),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u43 Z2248 43),Z6610,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2994 u124 124),Z7440,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3258,Z7703,(R u65 Z70 65)⟩,⟨Z1101,(R (R (R Z4763 u14 14) u78 78) u112 112),Z1101,Z1101⟩,⟨(R u107 Z1819 107),(R Z5647 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),Z6871,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z324,Z3525,Z7833,Z324⟩,⟨(R u24 Z1216 24),Z4929,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z1994 u70 70),(R Z6042 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2731,(R Z7004 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R Z506 u78 78),Z3769,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1393 92),(R (R Z5121 u14 14) u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6346 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u24 Z2844 24),Z7213,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4150 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1590,(R Z5230 u112 112),Z1590,Z1590⟩,⟨(R u45 Z2312 45),Z6674,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3047 u124 124),(R Z7473 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3318,(R Z7732 u64 64),Z139⟩,⟨Z1128,Z4806,Z1128,Z1128⟩,⟨Z1864,(R Z5763 u112 112),Z1864,Z1864⟩,⟨Z2575,(R Z6904 u70 70),Z2575,Z2575⟩⟩,⟨⟨Z347,Z3598,(R Z7852 u64 64),Z347⟩,⟨(R u93 Z1281 93),Z5032,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2038,(R Z6094 u70 70),Z2038,Z2038⟩,⟨Z2770,(R Z7023 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z551 107),Z3828,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1494 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2202,Z6438,Z2202,Z2202⟩,⟨Z2878,(R Z7271 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u84 Z925 84),(R (R (R Z4178 u14 14) u78 78) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1612 93),(R Z5295 u124 124),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u45 Z2330 45),(R Z6718 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),Z7517,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3196,Z7583,(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),Z4506,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5496 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),Z6797,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z189,Z3380,Z7792,Z189⟩,⟨Z1159,Z4872,Z1159,Z1159⟩,⟨(R u109 Z1918 109),(R Z5828 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2639,(R Z6950 u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z3672,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u92 Z1335 92),(R (R Z5090 u14 14) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2063,Z6190,Z2063,Z2063⟩,⟨Z2796,Z7076,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3878,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1519,(R (R Z5168 u14 14) u78 78),Z1519,Z1519⟩,⟨(R u107 Z2236 107),Z6584,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2959,Z7407,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3232 u64 64),(R Z7622 u64 64),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R Z4746 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1778,Z5594,Z1778,Z1778⟩,⟨(R u113 Z2515 113),Z6852,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3495,(R Z7817 u64 64),(R Z269 u14 14)⟩,⟨(R Z1195 u88 88),(R (R Z4909 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1967,Z5978,Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R Z6968 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3722,Z455,Z455⟩,⟨Z1371,(R (R Z5108 u14 14) u78 78),Z1371,Z1371⟩,⟨Z2087,Z6314,Z2087,Z2087⟩,⟨Z2831,Z7167,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4052 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1558,(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),Z1558,Z1558⟩,⟨(R u107 Z2270 107),Z6638,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2998 u124 124),Z7454,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3263,Z7714,(R u1 Z89 1)⟩,⟨Z1105,(R (R Z4767 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1833,(R Z5669 u124 124),Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z6879,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z330,Z3548,Z7837,Z330⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4935,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2015,(R Z6050 u70 70),Z2015,Z2015⟩,⟨Z2748,(R (R Z7008 u64 64) u70 70),Z2748,Z2748⟩⟩,⟨⟨(R Z510 u78 78),Z3794,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1440 92),(R (R Z5125 u14 14) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2175,Z6366,Z2175,Z2175⟩,⟨Z2852,Z7239,Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4156 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1599 93),Z5257,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2317 109),(R Z6688 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3076 u28 28),Z7477,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3323,(R Z7775 u64 64),(R Z166 u20 20)⟩,⟨(R Z1143 u88 88),Z4814,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1874,(R Z5771 u124 124),Z1874,Z1874⟩,⟨(R u49 Z2579 49),(R Z6913 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z351,Z3603,Z351,Z351⟩,⟨(R u93 Z1293 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2046,Z6110,Z2046,Z2046⟩,⟨Z2774,(R Z7027 u70 70),Z2774,Z2774⟩⟩,⟨⟨(R u107 Z558 107),Z3842,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1498 93),(R (R (R Z5152 u14 14) u78 78) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2206,Z6498,Z2206,Z2206⟩,⟨(R Z2889 u88 88),Z7280,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z936,(R (R Z4186 u14 14) u78 78),Z936,Z936⟩,⟨Z1616,(R Z5306 u112 112),Z1616,Z1616⟩,⟨(R u45 Z2335 45),(R Z6727 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7532,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3200,Z7600,(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),Z4592,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1754,Z5519,Z1754,Z1754⟩,⟨(R u49 Z2497 49),Z6811,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3415,(R Z7796 u64 64),(R u1 Z200 1)⟩,⟨Z1164,(R Z4884 u112 112),Z1164,Z1164⟩,⟨(R u109 Z1931 109),(R (R Z5854 u112 112) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2651 u20 20),(R Z6954 u70 70),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3684,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1343,(R (R Z5095 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2067,Z6210,Z2067,Z2067⟩,⟨Z2815,Z7119,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z732 16),Z3883,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1537,(R (R Z5172 u14 14) u78 78),Z1537,Z1537⟩,⟨(R u107 Z2240 107),Z6590,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2970,Z7414,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3237,Z7628,(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),(R (R Z4754 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1782,(R Z5614 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2519 113),Z6857,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3501,(R Z7822 u64 64),(R Z273 u14 14)⟩,⟨(R Z1199 u88 88),(R (R Z4914 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1980,Z6006,Z1980,Z1980⟩,⟨(R u113 Z2712 113),(R Z6986 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3758,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1384 u28 28),(R (R (R Z5112 u14 14) u78 78) u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2096 u112 112),Z6322,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2835,Z7191,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4132 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1572,(R (R Z5188 u14 14) u78 78),Z1572,Z1572⟩,⟨(R u45 Z2297 45),Z6653,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u43 Z3007 43),Z7458,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3305,(R Z7722 u64 64),(R u1 Z104 1)⟩,⟨(R u24 Z1109 24),Z4776,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1841,Z5697,Z1841,Z1841⟩,⟨(R u113 Z2551 113),(R Z6886 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z334,Z3557,Z7843,Z334⟩,⟨(R u24 (R Z1227 u20 20) 24),(R Z4963 u124 124),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2021,(R Z6068 u70 70),Z2021,Z2021⟩,⟨Z2756,(R Z7014 u70 70),Z2756,Z2756⟩⟩,⟨⟨(R u43 Z521 43),Z3810,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1445 92),(R (R Z5130 u14 14) u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2179,Z6406,Z2179,Z2179⟩,⟨(R Z2861 u64 64),(R Z7247 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4163 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1604,Z5273,Z1604,Z1604⟩,⟨(R u109 Z2322 109),(R Z6700 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3108 45),Z7484,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3337,Z7779,(R u84 Z175 84)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4828,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1879,(R Z5779 u112 112),Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z6935 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3633,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1312,(R (R Z5063 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2050,Z6134,Z2050,Z2050⟩,⟨Z2778,(R Z7032 u70 70),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z576 16),Z3859,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1503 93),(R (R Z5156 u14 14) u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 Z2222 43),Z6514,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2893,(R Z7286 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z959 u20 20),(R Z4244 u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1625,Z5433,Z1625,Z1625⟩,⟨(R u109 Z2363 109),Z6742,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3179 u64 64),(R Z7545 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3185,(R Z7560 u64 64),(R u1 Z8 1)⟩,⟨(R u84 Z969 84),Z4338,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u92 Z1652 92),(R Z5440 u124 124),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6763 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3357,Z7785,(R u84 Z181 84)⟩,⟨(R u24 Z1152 24),Z4860,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1885,Z5792,Z1885,Z1885⟩,⟨(R u113 Z2613 113),(R Z6941 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3644,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1317,(R (R (R Z5068 u14 14) u78 78) u112 112),Z1317,Z1317⟩,⟨Z2055,Z6154,Z2055,Z2055⟩,⟨Z2783,Z7044,Z2783,Z2783⟩⟩,⟨⟨(R u92 Z607 92),Z3864,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u93 Z1510 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u107 Z2228 107),(R Z6532 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),(R Z7292 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3205,Z7608,(R u65 Z29 65)⟩,⟨(R Z1063 u29 29),Z4690,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1770,(R Z5574 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z6833,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3439,(R Z7807 u64 64),(R u65 Z233 65)⟩,⟨Z1188,(R Z4894 u112 112),Z1188,Z1188⟩,⟨Z1955,(R Z5865 u112 112),Z1955,Z1955⟩,⟨(R u84 Z2664 84),(R Z6960 u70 70),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3708,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1348 92),(R (R Z5100 u14 14) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2075,(R Z6230 u64 64),Z2075,Z2075⟩,⟨Z2820,Z7139,Z2820,Z2820⟩⟩,⟨⟨(R Z772 u80 80),Z4012,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1545 u14 14),(R (R Z5177 u14 14) u78 78),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u43 Z2245 43),(R Z6600 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2990,(R Z7422 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3246,Z7698,(R u65 Z64 65)⟩,⟨(R u24 Z1098 24),(R (R Z4760 u14 14) u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1807,Z5639,Z1807,Z1807⟩,⟨(R u49 Z2524 49),(R Z6868 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z320,Z3519,(R Z7829 u64 64),Z320⟩,⟨(R u24 Z1210 24),(R (R Z4919 u14 14) u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z1991 u70 70),Z6022,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2720 113),(R Z7001 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,Z3763,Z500,Z500⟩,⟨(R u92 Z1390 92),(R (R Z5118 u14 14) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2102,Z6336,Z2102,Z2102⟩,⟨Z2840,Z7200,Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4142 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1581,Z5222,Z1581,Z1581⟩,⟨(R u45 Z2307 45),Z6666,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3042 107),Z7468,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3315 u112 112) u124 124),Z7728,(R u65 Z127 65)⟩,⟨Z1114,Z4799,Z1114,Z1114⟩,⟨Z1853,(R Z5756 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z6898 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z3572,(R Z7848 u64 64),Z343⟩,⟨Z1278,(R Z5016 u112 112),Z1278,Z1278⟩,⟨Z2029,(R Z6082 u70 70),Z2029,Z2029⟩,⟨Z2764,(R Z7020 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z545 107),Z3820,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 (R u84 Z1456 84) 92),(R (R (R Z5135 u14 14) u78 78) u124 124),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨Z2199,Z6426,Z2199,Z2199⟩,⟨Z2872,Z7268,Z2872,Z2872⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1609 93),Z5288,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 Z2327 109),(R Z6712 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3137 109),Z7497,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3191,Z7564,(R u1 Z14 1)⟩,⟨(R u92 (R u84 Z1017 84) 92),Z4480,(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5482,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u16 Z2453 16),Z6789,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z185,Z3375,Z7789,Z185⟩,⟨(R u24 Z1156 24),Z4867,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1889,(R Z5807 u112 112),Z1889,Z1889⟩,⟨Z2626,(R (R Z6945 u64 64) u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z3654,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1327,(R (R Z5072 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2060,Z6174,Z2060,Z2060⟩,⟨Z2787,Z7073,Z2787,Z2787⟩⟩,⟨⟨(R u109 Z657 109),Z3874,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1516 93),(R (R Z5165 u14 14) u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u107 Z2233 107),Z6576,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2947,Z7404,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3209,Z7614,(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),(R (R Z4733 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1774,(R Z5584 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2511 113),Z6849,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z257,Z3489,Z7813,Z257⟩,⟨Z1192,(R (R Z4906 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1962,(R Z5954 u70 70),Z1962,Z1962⟩,⟨(R u84 Z2673 84),(R Z6965 u70 70),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3716,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z5105 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2081,Z6298,Z2081,Z2081⟩,⟨Z2827,Z7152,Z2827,Z2827⟩⟩,⟨⟨Z776,(R (R Z4049 u14 14) u78 78),Z776,Z776⟩,⟨(R u93 Z1550 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u43 Z2249 43),Z6622,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2995 u124 124),Z7442,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3260,(R Z7704 u64 64),(R u65 Z71 65)⟩,⟨Z1102,(R (R Z4764 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u107 Z1827 107),Z5648,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),Z6872,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z325,Z3545,Z7834,Z325⟩,⟨(R u24 Z1217 24),Z4930,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R Z1995 u70 70),(R Z6044 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2734,(R Z7005 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z507 u78 78),Z3771,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1395 92),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6348 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2846,Z7218,Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4151 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1591,Z5234,Z1591,Z1591⟩,⟨(R u109 Z2314 109),Z6678,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3073 u64 64),Z7474,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3319,Z7769,Z141⟩,⟨Z1130,(R Z4808 u112 112),Z1130,Z1130⟩,⟨Z1866,Z5764,Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R Z6908 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z348,Z3599,Z348,Z348⟩,⟨(R u93 Z1286 93),Z5034,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R (R Z6098 u64 64) u70 70),Z2041,Z2041⟩,⟨Z2771,(R Z7024 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R u107 Z554 107),Z3829,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1495 93),(R (R Z5149 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2203,Z6442,Z2203,Z2203⟩,⟨Z2880,Z7274,Z2880,Z2880⟩⟩,⟨⟨Z926,(R (R (R Z4180 u14 14) u78 78) u124 124),Z926,Z926⟩,⟨(R u93 Z1613 93),(R Z5300 u124 124),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u45 Z2331 45),(R Z6722 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),Z7518,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3197,(R Z7587 u64 64),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R Z4572 u112 112),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5499 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),Z6800,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z194,Z3382,(R Z7793 u64 64),Z194⟩,⟨Z1160,Z4876,Z1160,Z1160⟩,⟨(R u109 Z1924 109),(R Z5830 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2645,(R Z6951 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z386,Z3675,Z386,Z386⟩,⟨(R u92 Z1336 92),(R (R Z5092 u14 14) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2064,Z6198,Z2064,Z2064⟩,⟨Z2797,Z7079,Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3880,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1530,(R (R (R Z5169 u14 14) u78 78) u124 124),Z1530,Z1530⟩,⟨(R u107 Z2237 107),Z6585,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2961,Z7408,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3234 u64 64),Z7623,(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z4747,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1779,Z5597,Z1779,Z1779⟩,⟨(R u113 Z2516 113),Z6853,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z270,Z3496,Z7818,Z270⟩,⟨(R Z1196 u88 88),(R (R Z4911 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1970,Z5994,Z1970,Z1970⟩,⟨(R u49 Z2688 49),(R Z6969 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z459,Z3733,Z459,Z459⟩,⟨Z1374,(R (R Z5109 u14 14) u78 78),Z1374,Z1374⟩,⟨Z2088,Z6316,Z2088,Z2088⟩,⟨Z2832,(R Z7169 u64 64),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4122 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1560,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1560,Z1560⟩,⟨(R u107 Z2272 107),Z6642,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2999,Z7455,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3292,(R Z7717 u64 64),(R u1 Z91 1)⟩,⟨(R u24 Z1106 24),Z4770,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1837,Z5671,Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z6880 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z331,Z3550,(R Z7839 u64 64),Z331⟩,⟨(R u24 (R Z1224 u20 20) 24),Z4953,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2017,(R Z6052 u70 70),Z2017,Z2017⟩,⟨Z2749,(R Z7009 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R Z511 u78 78),Z3795,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (R Z5126 u14 14) u78 78),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨Z2176,Z6386,Z2176,Z2176⟩,⟨(R u24 Z2853 24),Z7242,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z883,(R (R Z4158 u14 14) u78 78),Z883,Z883⟩,⟨(R u93 Z1600 93),Z5269,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 Z2319 109),Z6690,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7478 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3324,Z7776,(R Z167 u20 20)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4824,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1875,(R Z5774 u112 112),Z1875,Z1875⟩,⟨(R u49 Z2588 49),(R (R Z6916 u64 64) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z352,Z3606,Z352,Z352⟩,⟨(R u93 Z1299 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2047,Z6114,Z2047,Z2047⟩,⟨Z2775,(R Z7028 u70 70),Z2775,Z2775⟩⟩,⟨⟨Z559,Z3847,Z559,Z559⟩,⟨(R u93 Z1499 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u43 Z2211 43),Z6502,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2890 u88 88),Z7281,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z953,(R (R Z4188 u14 14) u78 78),Z953,Z953⟩,⟨Z1617,(R Z5310 u124 124),Z1617,Z1617⟩,⟨(R u45 Z2337 45),(R Z6729 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,Z7534,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3201,Z7601,(R u65 Z25 65)⟩,⟨(R u84 Z1031 84),Z4596,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1755,Z5522,Z1755,Z1755⟩,⟨(R u49 Z2499 49),Z6812,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3417,Z7797,(R u1 Z201 1)⟩,⟨Z1167,Z4885,Z1167,Z1167⟩,⟨Z1939,(R Z5855 u112 112),Z1939,Z1939⟩,⟨(R Z2653 u20 20),(R Z6955 u70 70),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3686,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u92 Z1344 92),(R (R Z5096 u14 14) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2068,Z6214,Z2068,Z2068⟩,⟨Z2816,Z7122,Z2816,Z2816⟩⟩,⟨⟨Z750,Z3884,Z750,Z750⟩,⟨(R (R Z1540 u14 14) u29 29),(R (R (R Z5173 u14 14) u78 78) u112 112),(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨(R u107 Z2241 107),Z6594,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2971,Z7415,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3238,(R Z7629 u64 64),(R u1 Z43 1)⟩,⟨Z1091,(R (R Z4755 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1784,Z5615,Z1784,Z1784⟩,⟨(R u113 Z2520 113),Z6858,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z300,Z3503,Z7823,Z300⟩,⟨(R u24 Z1203 24),(R (R Z4915 u14 14) u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1981,Z6007,Z1981,Z1981⟩,⟨(R u113 Z2713 113),(R Z6987 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3759,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1385 u28 28),(R (R Z5113 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2097 u112 112),Z6326,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2836,Z7193,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4134 u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1577,(R (R Z5189 u14 14) u78 78),Z1577,Z1577⟩,⟨(R u45 Z2298 45),Z6654,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3009 43),Z7459,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3311 u112 112) u124 124),Z7723,(R u65 Z115 65)⟩,⟨(R u24 Z1110 24),Z4777,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1843,(R Z5701 u112 112),Z1843,Z1843⟩,⟨(R u113 Z2552 113),(R Z6887 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z335,Z3559,Z7844,Z335⟩,⟨Z1254,Z5001,Z1254,Z1254⟩,⟨Z2022,(R Z6070 u70 70),Z2022,Z2022⟩,⟨Z2757,(R (R Z7015 u64 64) u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u43 Z522 43),Z3811,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (R Z5131 u14 14) u78 78),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨Z2195,Z6414,Z2195,Z2195⟩,⟨Z2867,Z7259,Z2867,Z2867⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4164 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1605,Z5278,Z1605,Z1605⟩,⟨(R u109 Z2323 109),Z6702,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3113 45),(R Z7485 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z176,Z3339,(R Z7781 u64 64),Z176⟩,⟨Z1148,Z4830,Z1148,Z1148⟩,⟨Z1880,Z5785,Z1880,Z1880⟩,⟨(R u113 Z2603 113),(R Z6937 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3635,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1313,(R (R Z5064 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2051,Z6138,Z2051,Z2051⟩,⟨Z2779,(R (R Z7033 u64 64) u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z589 u28 28),Z3860,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u93 Z1504 93),(R (R Z5157 u14 14) u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u43 Z2224 43),Z6518,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),Z7288,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z960 u20 20),Z4246,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u24 Z1627 24),Z5435,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6747 u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3180 u64 64),Z7547,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36858 ok36858)
