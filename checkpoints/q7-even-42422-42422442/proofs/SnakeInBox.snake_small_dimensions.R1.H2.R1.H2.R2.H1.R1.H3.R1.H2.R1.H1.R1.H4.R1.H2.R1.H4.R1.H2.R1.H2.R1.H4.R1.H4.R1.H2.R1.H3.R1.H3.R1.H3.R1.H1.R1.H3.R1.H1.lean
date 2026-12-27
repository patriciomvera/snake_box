import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372022478413690945710) (lf 8560036929110215540756) (lf 57349)) (node (lf 4228112399) (lf 3309923) (lf 4228112399) (lf 4228112399)) (node (lf 12282290327) (lf 6862972508620426952734) (lf 12282290327) (lf 12282290327)) (node (lf 62127843434569) (lf 1004393986301149204) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 40134926082057) (lf 17114783927) (lf 9002866882067200196644) (lf 40134926082057)) (node (lf 22542605918217) (lf 1597480) (lf 22542605918217) (lf 22542605918217)) (node (lf 95509714816837451367415836) (lf 810742498980167724) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 2023623) (lf 134154579509296) (lf 2023623) (lf 2023623))) (node (node (lf 43433863667727) (lf 3195149) (lf 8707746001783609655338) (lf 43433863667727)) (node (lf 1062944631225090188) (lf 8855211853688846254096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 4362592317) (lf 1080962874937835572) (lf 4362592317) (lf 4362592317)) (node (lf 1990891) (lf 765686706665242632) (lf 1990891) (lf 1990891))) (node (node (lf 46731190542357) (lf 3506485) (lf 9003056057440805912656) (lf 46731190542357)) (node (lf 32439284441139) (lf 327708) (lf 32439284441139) (lf 32439284441139)) (node (lf 128107668906121) (lf 13825409102) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 801717702841729036) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1597575) (lf 7584194609) (lf 7231970434992514236436) (lf 1597575)) (node (lf 4362313753) (lf 3260783) (lf 4362313753) (lf 4362313753)) (node (lf 34638710399027) (lf 105563719991326) (lf 34638710399027) (lf 34638710399027)) (node (lf 132505178579145) (lf 1004400584444756004) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 900803498022609028) (lf 1144052310303654074) (lf 1044926379994775590) (lf 900803498022609028)) (node (lf 90068884478223274941366282) (lf 13087752250) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 69823350956091) (lf 1080958476891324460) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007699) (lf 1062952873400983612) (lf 1007699) (lf 1007699))) (node (node (lf 6420178585566483398790) (lf 3522841) (lf 1044938474622779440) (lf 6420178585566483398790)) (node (lf 25841409253391) (lf 8855337954478412857360) (lf 25841409253391) (lf 25841409253391)) (node (lf 55531042086981) (lf 139650191573046) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 8560136001704948105224) (lf 7852564517) (lf 7852564517))) (node (node (lf 810731505810817156) (lf 3277117) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 133603213598867) (lf 12080021532) (lf 133603213598867) (lf 133603213598867)) (node (lf 1679437) (lf 131949717815408) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 8781496932788888633356) (lf 68726792478797) (lf 68726792478797)))) (node (node (node (lf 4630814725) (lf 7852679219) (lf 9002758795676143108132) (lf 4630814725)) (node (lf 55528088969221) (lf 3187075) (lf 55528088969221) (lf 55528088969221)) (node (lf 138001394393259) (lf 918829986595848232) (lf 138001394393259) (lf 138001394393259)) (node (lf 64327135043605) (lf 1004406082137194534) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 1155085) (lf 1148555359906676926) (lf 8560172046994641551398) (lf 1155085)) (node (lf 33538393350187) (lf 983107) (lf 33538393350187) (lf 33538393350187)) (node (lf 69823216607263) (lf 112161863598126) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056347) (lf 1062977070374420584) (lf 2056347) (lf 2056347))) (node (node (lf 44533509398543) (lf 3227941) (lf 1071986461069115440) (lf 44533509398543)) (node (lf 131403384971407) (lf 79173159682064) (lf 131403384971407) (lf 131403384971407)) (node (lf 1630279) (lf 109964048269376) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 6051198665889813790732) (lf 7047274567) (lf 7047274567))) (node (node (lf 12282175639) (lf 3490121) (lf 12282175639) (lf 12282175639)) (node (lf 64324987297813) (lf 1080969471201902620) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306960662733) (lf 950373879711924232) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080994218402152652) (lf 9002749776382260445198) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 2617434119) (lf 134706483601589) (lf 1062939679261065252) (lf 2617434119)) (node (lf 56628540153895) (lf 10939990040) (lf 56628540153895) (lf 56628540153895)) (node (lf 33539064504365) (lf 1144019866924613672) (lf 33539064504365) (lf 33539064504365)) (node (lf 680007) (lf 1044951123436044330) (lf 680007) (lf 680007))) (node (node (lf 112711552868493) (lf 3195139) (lf 1098971775351783466) (lf 112711552868493)) (node (lf 59927477723173) (lf 9663905808) (lf 59927477723173) (lf 59927477723173)) (node (lf 105015911309471) (lf 864790092555223092) (lf 105015911309471) (lf 105015911309471)) (node (lf 876645) (lf 6936615357632695353352) (lf 876645) (lf 876645))) (node (node (lf 936828446616682632) (lf 3326251) (lf 8560172059089269456956) (lf 936828446616682632)) (node (lf 62125695688745) (lf 112160387203096) (lf 62125695688745) (lf 62125695688745)) (node (lf 57729796874249) (lf 8855365006862502707272) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 8781388846397831544844) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269787) (lf 3490133) (lf 1269787) (lf 1269787)) (node (lf 134702859460773) (lf 17046683676) (lf 134702859460773) (lf 134702859460773)) (node (lf 100948774286038799349235726) (lf 1004406080392364044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 8707709957593427836942) (lf 140203907735787) (lf 140203907735787))))) (node (node (node (node (lf 155655) (lf 62129856946257) (lf 7674611227969055965204) (lf 155655)) (node (lf 999886538786652302) (lf 3228009) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9076653868811560468630) (lf 9371729702649489375262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 44535388905489) (lf 122605479002132) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 79791760605869320014209030) (lf 8121131113) (lf 9003074047650059616292) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 819750800632234030) (lf 57727112241161) (lf 57727112241161)) (node (lf 103916399665325) (lf 837764096744439852) (lf 103916399665325) (lf 103916399665325)) (node (lf 5973385289) (lf 1044951123972915250) (lf 5973385289) (lf 5973385289))) (node (node (lf 113809185431691) (lf 3326221) (lf 8781695107665167712298) (lf 113809185431691)) (node (lf 1433647) (lf 783705508321542160) (lf 1433647) (lf 1433647)) (node (lf 4362575921) (lf 837769594571014198) (lf 4362575921) (lf 4362575921)) (node (lf 1990819) (lf 8707628889501600137224) (lf 1990819) (lf 1990819))) (node (node (lf 46732801187861) (lf 3424567) (lf 46732801187861) (lf 46732801187861)) (node (lf 63225878470707) (lf 810742494416699420) (lf 63225878470707) (lf 63225878470707)) (node (lf 8560262138234951729288) (lf 131955623329876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7181262891) (lf 936825693676109836) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 1335443) (lf 62129454063665) (lf 8781496937186935144468) (lf 1335443)) (node (lf 303139) (lf 3178869) (lf 303139) (lf 303139)) (node (lf 67624059232299) (lf 109961766567966) (lf 67624059232299) (lf 67624059232299)) (node (lf 1080978823360118984) (lf 1004410480049553444) (lf 1080978823360118984) (lf 1080978823360118984))) (node (node (lf 5033271307) (lf 8389500989) (lf 7010564480006927826982) (lf 5033271307)) (node (lf 129204361732267) (lf 13087801408) (lf 129204361732267) (lf 129204361732267)) (node (lf 35738356146207) (lf 6863008546213539004462) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810643) (lf 1098981670956720188) (lf 1810643) (lf 1810643))) (node (node (lf 7600842271574581174406) (lf 3473693) (lf 1062953972912341040) (lf 7600842271574581174406)) (node (lf 61026049810447) (lf 918813497142902800) (lf 61026049810447) (lf 61026049810447)) (node (lf 97926681115943859833552900) (lf 105565599039546) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 7674701293364533772296) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087049461892) (lf 3309887) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8929061900174174208146) (lf 918834384642424860) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 59928820162573) (lf 1004384089891045384) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 8707745985290935238668) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 13221568645) (lf 16846348531) (lf 7010528450110397169700) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 3416479) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102816351084699) (lf 900818886352863272) (lf 102816351084699) (lf 102816351084699)) (node (lf 102762974708232082422267924) (lf 1071979318001647654) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 42333143932933) (lf 8523849841) (lf 8707908129171172032550) (lf 42333143932933)) (node (lf 24741897609229) (lf 1597564) (lf 24741897609229) (lf 24741897609229)) (node (lf 96114251527134608588390430) (lf 116559910174766) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241820701) (lf 1099008066416705644) (lf 6241820701) (lf 6241820701))) (node (node (lf 3288473613) (lf 3162407) (lf 8781496953679609561138) (lf 3288473613)) (node (lf 131404458745999) (lf 83571205439512) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490512007) (lf 954868682172563520) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 7674512144379207122956) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282224791) (lf 3359055) (lf 12282224791) (lf 12282224791)) (node (lf 12685058227) (lf 1080973869248479260) (lf 12685058227) (lf 12685058227)) (node (lf 121509793800333) (lf 1044957718224109576) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 765690005200125966) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 13355786375) (lf 134706416484532) (lf 7010564478907416199204) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 112163272884252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723570860077) (lf 13690830888) (lf 68723570860077) (lf 68723570860077)) (node (lf 103367511432038938879508502) (lf 1071972721200316458) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 8560090984400371990570) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 711647908646338576) (lf 103915460059301) (lf 103915460059301)) (node (lf 140200551866527) (lf 900818889574252596) (lf 140200551866527) (lf 140200551866527)) (node (lf 942183) (lf 7674512142180183867400) (lf 942183) (lf 942183))) (node (node (lf 114358941221000) (lf 3457327) (lf 8560226102284798001212) (lf 114358941221000)) (node (lf 26941055115281) (lf 10201530392) (lf 26941055115281) (lf 26941055115281)) (node (lf 99135754527527676485861384) (lf 13422788680) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 6936723446222775697420) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671579283) (lf 3424599) (lf 10671579283) (lf 10671579283)) (node (lf 1499191) (lf 8322482204) (lf 1499191) (lf 1499191)) (node (lf 114912858267791) (lf 1004392886386851854) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 9002866869972572291086) (lf 140203907735759) (lf 140203907735759))))) (node (node (node (node (lf 1106053) (lf 62129856913457) (lf 846758097833033748) (lf 1106053)) (node (lf 8191210140077751713934) (lf 3195245) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953493657) (lf 100066161770526) (lf 12953493657) (lf 12953493657)) (node (lf 12396716465226540187664) (lf 1044957719029415956) (lf 12396716465226540187664) (lf 12396716465226540187664))) (node (node (lf 84122371432581) (lf 8389615675) (lf 7010528451209908797478) (lf 84122371432581)) (node (lf 57727649128457) (lf 12080930868) (lf 57727649128457) (lf 57727649128457)) (node (lf 105565801365684) (lf 112161729380396) (lf 105565801365684) (lf 105565801365684)) (node (lf 5973286937) (lf 950367286131720252) (lf 5973286937) (lf 5973286937))) (node (node (lf 96217938927759) (lf 3227925) (lf 855781789896425520) (lf 96217938927759)) (node (lf 61026184060971) (lf 8855247882485865283600) (lf 61026184060971) (lf 61026184060971)) (node (lf 12953567420) (lf 9371810780636921724982) (lf 12953567420) (lf 12953567420)) (node (lf 7315726437) (lf 1044909887320358920) (lf 7315726437) (lf 7315726437))) (node (node (lf 83418980840616371454885892) (lf 3359035) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 92487031319405306755432466) (lf 11677319196) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7181295691) (lf 1080980466855444564) (lf 7181295691) (lf 7181295691)) (node (lf 16846282987) (lf 7674647252368028483596) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 872488965) (lf 132507192074449) (lf 9003074038853966594068) (lf 872488965)) (node (lf 1351843) (lf 3252619) (lf 1351843) (lf 1351843)) (node (lf 105016045559987) (lf 10604183582) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728595) (lf 1062972118612672548) (lf 1728595) (lf 1728595))) (node (node (lf 11476770955) (lf 8523735103) (lf 7674692302657953431590) (lf 11476770955)) (node (lf 129205167055019) (lf 13691805772) (lf 129205167055019) (lf 129205167055019)) (node (lf 34638576148511) (lf 9371765740242601426990) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 1044957721847988286) (lf 1827019) (lf 1827019))) (node (node (lf 1140973581) (lf 3408159) (lf 1062957271447273520) (lf 1140973581)) (node (lf 61027123585039) (lf 116557896908816) (lf 61027123585039) (lf 61027123585039)) (node (lf 117111478853765) (lf 112162668904506) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 8707800026287440527368) (lf 15906676901) (lf 15906676901))) (node (node (lf 1677910023) (lf 3178821) (lf 1677910023) (lf 1677910023)) (node (lf 33538661834773) (lf 100063880069148) (lf 33538661834773) (lf 33538661834773)) (node (lf 100344827939107644646129676) (lf 950352988990685192) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016824881924623227781164) (lf 6051198666989325418510) (lf 110016824881924623227781164) (lf 110016824881924623227781164)))) (node (node (node (lf 11074183301) (lf 2007157) (lf 8781415881189735350308) (lf 11074183301)) (node (lf 125905692565637) (lf 3383707) (lf 125905692565637) (lf 125905692565637)) (node (lf 9224227824150620029082) (lf 98964099989544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134704470204565) (lf 122606955397162) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 81000834017453136398098442) (lf 8523751489) (lf 801734195516145706) (lf 81000834017453136398098442)) (node (lf 59926403964941) (lf 83572547584016) (lf 59926403964941) (lf 59926403964941)) (node (lf 140200686117051) (lf 11677958190) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832795852) (lf 6272523563778688778248) (lf 14832795852) (lf 14832795852))) (node (node (lf 5435957257) (lf 3309863) (lf 9003056040948131495986) (lf 5435957257)) (node (lf 1071961176664260750) (lf 94568200896536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1646665) (lf 12885917760) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 6272631652368769122316) (lf 16040911047) (lf 16040911047))) (node (node (lf 10330573011789929414664) (lf 3539279) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702322573477) (lf 1080976068271767580) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117504253868195217548) (lf 1004384090159480844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856700463) (lf 855761998687109134) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 11208417415) (lf 2023543) (lf 7010609514903689986084) (lf 11208417415)) (node (lf 127005875364007) (lf 10939760668) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738221912093) (lf 16107044904) (lf 35738221912093) (lf 35738221912093)) (node (lf 2023641) (lf 116011093688368) (lf 2023641) (lf 2023641))) (node (node (lf 1171471) (lf 3482023) (lf 7674692304856976687146) (lf 1171471)) (node (lf 130304812884139) (lf 86871082516496) (lf 130304812884139) (lf 130304812884139)) (node (lf 140200551768223) (lf 116560312827956) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925349) (lf 6936714436824497684488) (lf 1925349) (lf 1925349))) (node (node (lf 10403094675) (lf 3326257) (lf 8781695117560772362300) (lf 10403094675)) (node (lf 62125695639569) (lf 864777994168942620) (lf 62125695639569) (lf 62125695639569)) (node (lf 128106595147913) (lf 116561923440716) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 765688905688498188) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12550627467) (lf 3391835) (lf 12550627467) (lf 12550627467)) (node (lf 11437512784544503578662) (lf 864777994169024542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8191291231262545068174) (lf 122605076348942) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 738671705970737172) (lf 140203773452495) (lf 140203773452495))))) (node (node (node (node (lf 1597573) (lf 7584194665) (lf 6936777493816350752788) (lf 1597573)) (node (lf 2080579601) (lf 3342701) (lf 2080579601) (lf 2080579601)) (node (lf 12215287960) (lf 102265185058846) (lf 12215287960) (lf 12215287960)) (node (lf 114912858316945) (lf 950352990869733412) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 684626317392527492) (lf 17114816747) (lf 801731996492890150) (lf 684626317392527492)) (node (lf 32438747488267) (lf 12215148598) (lf 32438747488267) (lf 32438747488267)) (node (lf 1564735) (lf 131952938975276) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 1044951124644003900) (lf 14564270233) (lf 14564270233))) (node (node (lf 113810124955787) (lf 3408153) (lf 1098976173398310960) (lf 113810124955787)) (node (lf 34637904994319) (lf 102264245534736) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663171) (lf 116560447045686) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 7674647250169005228040) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516071190661) (lf 3506491) (lf 99516071190661) (lf 99516071190661)) (node (lf 102816485367955) (lf 1144009971319816220) (lf 102816485367955) (lf 102816485367955)) (node (lf 13758980235) (lf 139654083887216) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 7231970430594467725324) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 2483134469) (lf 132507124990160) (lf 6936723459416915230756) (lf 2483134469)) (node (lf 1351717) (lf 3449251) (lf 1351717) (lf 1351717)) (node (lf 103916399648939) (lf 918828887084204072) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990867) (lf 950352991003951142) (lf 1990867) (lf 1990867))) (node (node (lf 13624270987) (lf 140204578824383) (lf 9002857875967457067046) (lf 13624270987)) (node (lf 8633913990596238000266) (lf 16107462768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 69823216705567) (lf 9371783754641110941742) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 1099000917376532542) (lf 2056403) (lf 2056403))) (node (node (lf 26939175854089) (lf 3522847) (lf 1098992666072973360) (lf 26939175854089)) (node (lf 96218744414351) (lf 9664692240) (lf 96218744414351) (lf 96218744414351)) (node (lf 7822338331541218279556) (lf 12483231802) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 9003074032256896827400) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3691175943) (lf 3293509) (lf 3691175943) (lf 3691175943)) (node (lf 64324987412501) (lf 102262634922012) (lf 64324987412501) (lf 64324987412501)) (node (lf 112713566560397) (lf 846751502306869256) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 6567779558648170446862) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 1105927) (lf 66528305913909) (lf 855774093315014692) (lf 1105927)) (node (lf 1026919682161262724) (lf 3277185) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1548349) (lf 1144016568389681192) (lf 1548349) (lf 1548349)) (node (lf 9002984002601856041108) (lf 950363986388828202) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 112709673787531) (lf 8121098305) (lf 936842186350526506) (lf 112709673787531)) (node (lf 33538393350157) (lf 783705503086903312) (lf 33538393350157) (lf 33538393350157)) (node (lf 106115691307167) (lf 102266661453876) (lf 106115691307167) (lf 106115691307167)) (node (lf 1827023) (lf 8559919828922833928200) (lf 1827023) (lf 1827023))) (node (node (lf 114908697059469) (lf 3195179) (lf 8707718990081450033212) (lf 114908697059469)) (node (lf 26941189365777) (lf 102264782405656) (lf 26941189365777) (lf 26941189365777)) (node (lf 57729796874309) (lf 7600977402648716738632) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 7010501415318493364236) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 119307280490633) (lf 3375445) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148056213) (lf 1080980466318344220) (lf 12148056213) (lf 12148056213)) (node (lf 8707854109071898083468) (lf 1004393985764278284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110621361578709332567834670) (lf 7010609502809062080526) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 40134925950981) (lf 8523800631) (lf 8707709969688055742500) (lf 40134925950981)) (node (lf 1035923583015338118) (lf 10940039198) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 68723570810909) (lf 6641611587432091074604) (lf 68723570810909) (lf 68723570810909)) (node (lf 1728663) (lf 122609505796144) (lf 1728663) (lf 1728663))) (node (node (lf 43432789811215) (lf 3227913) (lf 9002857878166480322602) (lf 43432789811215)) (node (lf 130303739076749) (lf 864770297587630096) (lf 130303739076749) (lf 130303739076749)) (node (lf 9371810785588483047582) (lf 12080578612) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925351) (lf 6936723444023752441864) (lf 1925351) (lf 1925351))) (node (node (lf 7748434236364146507923) (lf 3277107) (lf 9002893917958615629886) (lf 7748434236364146507923)) (node (lf 91882494649641645491191824) (lf 95660598951964) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 128106595131529) (lf 139651667968076) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 7231889365801174908940) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 4093878285) (lf 3514795) (lf 4093878285) (lf 4093878285)) (node (lf 12282388647) (lf 6641602572536254922782) (lf 12282388647) (lf 12282388647)) (node (lf 1712209) (lf 1044957718626762766) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 8560027921910960783380) (lf 9372026984762366017710) (lf 9372026984762366017710)))))) (node (node (node (node (node (lf 90117) (lf 1974385) (lf 9002758786880050085908) (lf 90117)) (node (lf 86441664369572064459407374) (lf 3342691) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16577388711) (lf 7084333437505344225310) (lf 16577388711) (lf 16577388711)) (node (lf 44535523123217) (lf 950352989795991572) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 79790579942186610048679940) (lf 16577781943) (lf 9002947946860493013028) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 11544059948) (lf 57727112241189) (lf 57727112241189)) (node (lf 95509714830349899516968988) (lf 9371756731943835041836) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1630359) (lf 134155384815664) (lf 1630359) (lf 1630359))) (node (node (lf 81604190059559036492267526) (lf 3244301) (lf 8560226092389193351210) (lf 81604190059559036492267526)) (node (lf 1062952877763674252) (lf 7600842263873569800208) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 4362592305) (lf 7084387493895012302902) (lf 4362592305) (lf 4362592305)) (node (lf 1925315) (lf 6936741458422261956616) (lf 1925315) (lf 1925315))) (node (node (lf 46732801155093) (lf 3522869) (lf 9003074085033454960744) (lf 46732801155093)) (node (lf 32439150206995) (lf 131948911853596) (lf 32439150206995) (lf 32439150206995)) (node (lf 8560262142083443769540) (lf 13825441870) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742795) (lf 846753699786522636) (lf 7315742795) (lf 7315742795)))) (node (node (node (lf 1204363) (lf 62129722499121) (lf 7674692292762348781588) (lf 1204363)) (node (lf 4362313745) (lf 3285391) (lf 4362313745) (lf 4362313745)) (node (lf 34638710399019) (lf 864777997927317534) (lf 34638710399019) (lf 34638710399019)) (node (lf 114912724066449) (lf 950362886474530852) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 1138699) (lf 8389615725) (lf 1062940778772693030) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 12885426211) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 35738356211759) (lf 7822230230848925761582) (lf 35738356211759) (lf 35738356211759)) (node (lf 679963) (lf 1062972120223285308) (lf 679963) (lf 679963))) (node (node (lf 7600770206283894702214) (lf 3375389) (lf 1062952873400696880) (lf 7600770206283894702214)) (node (lf 61026049810471) (lf 7600977371862391160848) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734412128261) (lf 1080963974181027894) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 8707709954294892953608) (lf 6778560549) (lf 6778560549))) (node (node (lf 954846693886673028) (lf 3326269) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6863008549520194945170) (lf 98964099989532) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 59928551710733) (lf 116009886015530) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 9002857861673805905932) (lf 68727060930637) (lf 68727060930637)))) (node (node (node (lf 9463472261) (lf 16577896691) (lf 765702099828031524) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 3219847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911276715) (lf 927837185984806952) (lf 105015911276715) (lf 105015911276715)) (node (lf 102762974726248130400632900) (lf 1004407181648838694) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 24740957921293) (lf 1148553160883421374) (lf 8560226090190170095654) (lf 24740957921293)) (node (lf 26941055131661) (lf 1597560) (lf 26941055131661) (lf 26941055131661)) (node (lf 96111964126363120197550110) (lf 113261375242286) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956932425629850) (lf 1071984269629177960) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1140957193) (lf 3260709) (lf 1099008059235991600) (lf 1140957193)) (node (lf 105015105872015) (lf 1143993478646005776) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302198343) (lf 112163071557696) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 6272559594774731063308) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671546515) (lf 3375437) (lf 10671546515) (lf 10671546515)) (node (lf 11363464594523139899412) (lf 1144019866924613660) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 121510062301325) (lf 936823495659749384) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080994218402152620) (lf 6936723447322287325198) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 9597689991) (lf 134705544077493) (lf 1071946878650023972) (lf 9597689991)) (node (lf 30239724199943) (lf 13087473688) (lf 30239724199943) (lf 30239724199943)) (node (lf 33539064504349) (lf 954873077803057192) (lf 33539064504349) (lf 33539064504349)) (node (lf 679959) (lf 1044957720505810986) (lf 679959) (lf 679959))) (node (node (lf 112711552835717) (lf 3227907) (lf 6936777505910978658346) (lf 112711552835717)) (node (lf 59926403915789) (lf 1080943082922541072) (lf 59926403915789) (lf 59926403915789)) (node (lf 140200551866551) (lf 864790092823658548) (lf 140200551866551) (lf 140200551866551)) (node (lf 942181) (lf 7010402333927667777544) (lf 942181) (lf 942181))) (node (node (lf 936828446616682632) (lf 3391789) (lf 8707746011679214305340) (lf 936828446616682632)) (node (lf 35737416622097) (lf 113259898847256) (lf 35737416622097) (lf 35737416622097)) (node (lf 99135754527527676485877828) (lf 116561655005256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 9002749775282748817420) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080612379) (lf 3539285) (lf 2080612379) (lf 2080612379)) (node (lf 134702859460757) (lf 131949449314332) (lf 134702859460757) (lf 134702859460757)) (node (lf 100949364644900102929465358) (lf 1044957718492545036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090799) (lf 8781496933888400261134) (lf 132507192090799) (lf 132507192090799))))) (node (node (node (node (lf 155659) (lf 62129856946225) (lf 8707628896098669903892) (lf 155659)) (node (lf 999903581552459926) (lf 3309929) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953510069) (lf 98966650126366) (lf 12953510069) (lf 12953510069)) (node (lf 62127843418129) (lf 950362885400789012) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 79791760605869320014209028) (lf 13872496543863466164312) (lf 765703199339659302) (lf 79791760605869320014209028)) (node (lf 26940786647049) (lf 11678277678) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557138605) (lf 105564659515436) (lf 106115557138605) (lf 106115557138605)) (node (lf 8120901717) (lf 1044957721042681906) (lf 8120901717) (lf 8120901717))) (node (node (lf 87420906365063) (lf 3162383) (lf 9003056036550084984874) (lf 87420906365063)) (node (lf 26941189349415) (lf 9371729694952907980816) (lf 26941189349415) (lf 26941189349415)) (node (lf 4362575921) (lf 9371783759039157452854) (lf 4362575921) (lf 4362575921)) (node (lf 1597603) (lf 846751500763267080) (lf 1597603) (lf 1597603))) (node (node (lf 83417800140907063963435012) (lf 3473719) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 92484965266054652776169490) (lf 11543085084) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8560262142083443769480) (lf 14228062292) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 1044912086343614476) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1597587) (lf 7583965233) (lf 9002857866071852417044) (lf 1597587)) (node (lf 319523) (lf 3228021) (lf 319523) (lf 319523)) (node (lf 34638576115755) (lf 112160789856286) (lf 34638576115755) (lf 34638576115755)) (node (lf 941365585509941392) (lf 1004417077119418404) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 2885804043) (lf 68727329366077) (lf 8560090982201348735014) (lf 2885804043)) (node (lf 102815948431499) (lf 105561438314560) (lf 102815948431499) (lf 102815948431499)) (node (lf 69823350956079) (lf 7084369475098456277038) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810635) (lf 1098994320172548156) (lf 1810635) (lf 1810635))) (node (node (lf 7600842271574514024582) (lf 3490077) (lf 1071961172301299760) (lf 7600842271574514024582)) (node (lf 34637770711055) (lf 9371864802941729341456) (lf 34637770711055) (lf 34637770711055)) (node (lf 117111747322053) (lf 864793391358541882) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 9002866866674037407752) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087250813060) (lf 3326271) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8929061901273685835922) (lf 927841584031383580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 59928551661581) (lf 950349690455752712) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630956) (lf 8707908114877520871436) (lf 110016824881924623630630956) (lf 110016824881924623630630956)))) (node (node (node (lf 10000375941) (lf 16577880243) (lf 7674611236765148987428) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 3441021) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 138001260109995) (lf 954862082686615592) (lf 138001260109995) (lf 138001260109995)) (node (lf 134704738771093) (lf 1099000915765919782) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 42334217805837) (lf 8523849793) (lf 8781695105466144456742) (lf 42334217805837)) (node (lf 59926403964965) (lf 17046986878) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115691405495) (lf 954858786836348974) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241755165) (lf 1099009165928333422) (lf 6241755165) (lf 6241755165))) (node (node (lf 5435957261) (lf 3211559) (lf 9002857882564526833714) (lf 5435957261)) (node (lf 855780147877691534) (lf 86871619387416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15503843527) (lf 954868682440998976) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 8707529812508821061644) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282159239) (lf 3408207) (lf 12282159239) (lf 12282159239)) (node (lf 12148170917) (lf 109959216431132) (lf 12148170917) (lf 12148170917)) (node (lf 130305886822541) (lf 1062972116733624328) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994217999302828) (lf 6936741461720796839950) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 10134610055) (lf 1103514964915290292) (lf 8560090981101837107236) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 116561319460892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 68723570860061) (lf 1080976068271767592) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777875) (lf 1071979318270083114) (lf 1777875) (lf 1777875))) (node (node (lf 918828891648401546) (lf 3293443) (lf 8707664936990316838954) (lf 918828891648401546)) (node (lf 95119232770189) (lf 6346391609265000529936) (lf 95119232770189) (lf 95119232770189)) (node (lf 105015642808479) (lf 7822338320538517733428) (lf 105015642808479) (lf 105015642808479)) (node (lf 942187) (lf 6125057697579801018376) (lf 942187) (lf 942187))) (node (node (lf 1204243) (lf 3178801) (lf 8707800054874742849596) (lf 1204243)) (node (lf 62125695672361) (lf 10201563160) (lf 62125695672361) (lf 62125695672361)) (node (lf 128106595147973) (lf 139651399532616) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487591464) (lf 8560036924712169029644) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10671579275) (lf 3473751) (lf 10671579275) (lf 10671579275)) (node (lf 34638307680295) (lf 783713199668396062) (lf 34638307680295) (lf 34638307680295)) (node (lf 131405666967695) (lf 1004393985898496014) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735727) (lf 8781713106670514438158) (lf 140203907735727) (lf 140203907735727))))) (node (node (node (node (lf 1138821) (lf 7584211025) (lf 936830091722620948) (lf 1138821)) (node (lf 2080612377) (lf 3244397) (lf 2080612377) (lf 2080612377)) (node (lf 105565331554456) (lf 819742001921966110) (lf 105565331554456) (lf 105565331554456)) (node (lf 12396716465226405969936) (lf 1062972117538930708) (lf 12396716465226405969936) (lf 12396716465226405969936))) (node (node (lf 110510650499205) (lf 8523833403) (lf 7674611237864660615206) (lf 110510650499205)) (node (lf 10920940888539839889416) (lf 13087703092) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 105565801365676) (lf 8855355984270085161004) (lf 105565801365676) (lf 105565801365676)) (node (lf 8120901657) (lf 1004410481660166204) (lf 8120901657) (lf 8120901657))) (node (node (lf 113810124972175) (lf 3277077) (lf 936846584397054000) (lf 113810124972175)) (node (lf 34637904994343) (lf 810727105817378832) (lf 34637904994343) (lf 34637904994343)) (node (lf 565315) (lf 109963377180726) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1062924286098276360) (lf 7852597349) (lf 7852597349))) (node (node (lf 83418980840616371656237060) (lf 3391803) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 92487031319406406267060242) (lf 1080959575597105180) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5302214667) (lf 1080980467123880020) (lf 5302214667) (lf 5302214667)) (node (lf 16040943819) (lf 8560090967907697573900) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 2483101701) (lf 132507057856721) (lf 6272640672762163413028) (lf 2483101701)) (node (lf 1368227) (lf 3375481) (lf 1368227) (lf 1368227)) (node (lf 105016045559979) (lf 10604216350) (lf 105016045559979) (lf 105016045559979)) (node (lf 696403) (lf 1071972720797663268) (lf 696403) (lf 696403))) (node (node (lf 13624254603) (lf 115457101795695841518534718) (lf 8560136018197622521894) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 13826023502) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 69823216705591) (lf 7084387489496965791790) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056415) (lf 1062972120357503038) (lf 2056415) (lf 2056415))) (node (node (lf 26939175854093) (lf 3440927) (lf 1044949469739221040) (lf 26939175854093)) (node (lf 91277957943850287122169870) (lf 954842293893496848) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 125908377247941) (lf 113262180548666) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 8781587002582412951560) (lf 16443547845) (lf 16443547845))) (node (node (lf 3691192343) (lf 3195205) (lf 3691192343) (lf 3691192343)) (node (lf 64325524299827) (lf 954865381221548060) (lf 64325524299827) (lf 64325524299827)) (node (lf 130306155323595) (lf 1004396184519131144) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873101) (lf 9002677718788222386190) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 13221666949) (lf 64329148440629) (lf 9002776810074652622884) (lf 13221666949)) (node (lf 810742502000967812) (lf 3408255) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9224227824150619963546) (lf 12214255656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003002018649834406084) (lf 950357389318963242) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 81000834017453136196747268) (lf 8389599345) (lf 846770192460939306) (lf 81000834017453136196747268)) (node (lf 33538393350181) (lf 8855121781696298680336) (lf 33538393350181) (lf 33538393350181)) (node (lf 106115691372719) (lf 139649654702126) (lf 106115691372719) (lf 106115691372719)) (node (lf 778319) (lf 630578717843881992) (lf 778319) (lf 778319))) (node (node (lf 44533509398537) (lf 3326247) (lf 9003074055346641010738) (lf 44533509398537)) (node (lf 1071961176664227982) (lf 95667712540696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 57729259987013) (lf 139650862661696) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 738667307924226060) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268893333) (lf 3211601) (lf 10268893333) (lf 10268893333)) (node (lf 12685058213) (lf 13825064988) (lf 12685058213) (lf 12685058213)) (node (lf 8707800064226900869260) (lf 950349690724188172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324303) (lf 936826793187737614) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 13356032135) (lf 8523817079) (lf 7231970443788607258660) (lf 13356032135)) (node (lf 127005338427527) (lf 13087244316) (lf 127005338427527) (lf 127005338427527)) (node (lf 68723839311901) (lf 983080) (lf 68723839311901) (lf 68723839311901)) (node (lf 1777815) (lf 122608163455024) (lf 1777815) (lf 1777815))) (node (node (lf 43431850270731) (lf 3514795) (lf 8560136020396645777450) (lf 43431850270731)) (node (lf 130303739125901) (lf 8855148803294062952464) (lf 130303739125901) (lf 130303739125901)) (node (lf 7084410014100092207262) (lf 8855392017465150701620) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1990885) (lf 7674584199774221926408) (lf 1990885) (lf 1990885))) (node (node (lf 12013707411) (lf 3162419) (lf 9003056046445689634876) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 10603446300) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 128107132035269) (lf 131955086458956) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 6567806579146423091212) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 837756402512576650) (lf 3440987) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11437512784544503578646) (lf 927828389891735582) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8781650092566125297806) (lf 950362884998135822) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452463) (lf 6567779561946705330196) (lf 140203773452463) (lf 140203773452463))))) (node (node (node (node (lf 1138823) (lf 62129722695761) (lf 7010564470111323176980) (lf 1138823)) (node (lf 4362330137) (lf 3162479) (lf 4362330137) (lf 4362330137)) (node (lf 12886392984) (lf 837756400431480862) (lf 12886392984) (lf 12886392984)) (node (lf 132505178595529) (lf 1004396186398179364) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 900799099506311300) (lf 17114816699) (lf 846767993437683750) (lf 900799099506311300)) (node (lf 58827831894059) (lf 12214362166) (lf 58827831894059) (lf 58827831894059)) (node (lf 35738356244535) (lf 11543707692) (lf 35738356244535) (lf 35738356244535)) (node (lf 119311240331416) (lf 1044957721713770556) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 96217938911367) (lf 3424537) (lf 855787287454646320) (lf 96217938911367)) (node (lf 61027123601455) (lf 105562780467216) (lf 61027123601455) (lf 61027123601455)) (node (lf 1613893) (lf 131953610063926) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 7010609499510527197192) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235077) (lf 3522875) (lf 117108257235077) (lf 117108257235077)) (node (lf 133603213615283) (lf 837768490630152220) (lf 133603213615283) (lf 133603213615283)) (node (lf 15772278987) (lf 1015928) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 7674692288364302270476) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 4630618117) (lf 132507124957392) (lf 7010510435711887654948) (lf 4630618117)) (node (lf 29140078370853) (lf 3473785) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399648923) (lf 954857684640038952) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728659) (lf 1004396186532397094) (lf 1728659) (lf 1728659))) (node (node (lf 11476885643) (lf 140204310388927) (lf 8560145025396877279270) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 16107724912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 34638307647519) (lf 105564793733166) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728667) (lf 1062972120760156228) (lf 1728667) (lf 1728667))) (node (node (lf 44531361898505) (lf 3293473) (lf 1062977062656868400) (lf 44531361898505)) (node (lf 131403384971431) (lf 139647641436176) (lf 131403384971431) (lf 131403384971431)) (node (lf 8412634141899923931268) (lf 12483264570) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 639588116121894924) (lf 1892455) (lf 1892455))) (node (node (lf 10268893331) (lf 3342661) (lf 10268893331) (lf 10268893331)) (node (lf 33538661720085) (lf 102262903357468) (lf 33538661720085) (lf 33538661720085)) (node (lf 130305886871693) (lf 1004406080123928584) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 6936714440123032567822) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1006706695) (lf 68727329169461) (lf 882795691481890852) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 10939924496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222026805) (lf 927847081589604392) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003002017000365523092) (lf 1004407181917274154) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 112711552835723) (lf 1729451534465302592) (lf 1044928579018031146) (lf 112711552835723)) (node (lf 59927477755949) (lf 864770297587531792) (lf 59927477755949) (lf 59927477755949)) (node (lf 140200686117039) (lf 837768494790950964) (lf 140200686117039) (lf 140200686117039)) (node (lf 2089183) (lf 8707493781512778776584) (lf 2089183) (lf 2089183))) (node (node (lf 114908697059465) (lf 3244331) (lf 8781505966376422457404) (lf 114908697059465)) (node (lf 62125695688749) (lf 105563317338136) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535120437257) (lf 112163608428616) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 7674584201973245181964) (lf 1908841) (lf 1908841))) (node (node (lf 14563877013) (lf 3391829) (lf 14563877013) (lf 14563877013)) (node (lf 16443154597) (lf 16107044892) (lf 16443154597) (lf 16443154597)) (node (lf 1695823) (lf 950352989259120652) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 7231970431693979353102) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 22541666230281) (lf 17114783987) (lf 8781496945983028166692) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 13087522846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 68723570745373) (lf 95669054717996) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827015) (lf 127558314950704) (lf 1827015) (lf 1827015))) (node (node (lf 43433863553039) (lf 3293449) (lf 8560145027595900534826) (lf 43433863553039)) (node (lf 130304812884109) (lf 9664004112) (lf 130304812884109) (lf 130304812884109)) (node (lf 9371806279240076607646) (lf 12080611380) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1990887) (lf 7674593206973476683784) (lf 1990887) (lf 1990887))) (node (node (lf 1220629) (lf 3375413) (lf 9003056047545201262654) (lf 1220629)) (node (lf 91882494649641645491159056) (lf 98959536488476) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 128107668971721) (lf 112158508515404) (lf 128107668971721) (lf 128107668971721)) (node (lf 131957033582792) (lf 8560054939110678544396) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 33537050976269) (lf 3162467) (lf 33537050976269) (lf 33537050976269)) (node (lf 12282388631) (lf 94568603549726) (lf 12282388631) (lf 12282388631)) (node (lf 44535523156041) (lf 1062972117136277518) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855513644349823500462) (lf 8707601874500905631764) (lf 8855513644349823500462) (lf 8855513644349823500462)))))) (node (node (node (node (node (lf 155653) (lf 62129856946281) (lf 765693303735009300) (lf 155653)) (node (lf 105014032031887) (lf 3178857) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015642841255) (lf 95668115193886) (lf 105015642841255) (lf 105015642841255)) (node (lf 62127843434513) (lf 81369430884372) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 79791760605864921497911300) (lf 1144050111280365750) (lf 8707908128071660404772) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 13087637548) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557187765) (lf 100067101294636) (lf 106115557187765) (lf 106115557187765)) (node (lf 2023575) (lf 1004406082942500914) (lf 2023575) (lf 2023575))) (node (node (lf 87420906365067) (lf 3260685) (lf 9002947950159027896362) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 95667175669776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4362592305) (lf 102266795671606) (lf 4362592305) (lf 4362592305)) (node (lf 1925283) (lf 7010528434717234380808) (lf 1925283) (lf 1925283))) (node (node (lf 29139004465157) (lf 3359031) (lf 9003083092232709718120) (lf 29139004465157)) (node (lf 63225878454323) (lf 8321826844) (lf 63225878454323) (lf 63225878454323)) (node (lf 7969930299079227113608) (lf 139651802185806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 855760899175481356) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 1335435) (lf 7584161873) (lf 8560136008302017871892) (lf 1335435)) (node (lf 4362280977) (lf 3342703) (lf 4362280977) (lf 4362280977)) (node (lf 33539064487979) (lf 864777998195752990) (lf 33539064487979) (lf 33539064487979)) (node (lf 132505178579089) (lf 1004406082002976804) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 1006739467) (lf 8389566573) (lf 1098969576328527910) (lf 1006739467)) (node (lf 102816082665643) (lf 12886237248) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356211743) (lf 98967723868206) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608356753915930) (lf 1071972722408276028) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7600842263877932630150) (lf 3391773) (lf 1071960072789655600) (lf 7600842263877932630150)) (node (lf 34637770743823) (lf 112159850332176) (lf 34637770743823) (lf 34637770743823)) (node (lf 97926681079912863791333380) (lf 1080963974449463350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 8781496930589865377800) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087250813074) (lf 3162431) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8929061901273753084066) (lf 1144013269854748700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 59928820162629) (lf 1004379691844468744) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 8707718963693170966540) (lf 68727060930605) (lf 68727060930605)))) (node (node (node (lf 10000343173) (lf 16846332147) (lf 6567806592340562624548) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 3375485) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105015911211163) (lf 11677319208) (lf 105015911211163) (lf 105015911211163)) (node (lf 102762089264516544363790356) (lf 1044957720237375526) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 42333143965709) (lf 9408965512754617893054) (lf 8781587019075087368230) (lf 42333143965709)) (node (lf 59926672416811) (lf 1335420) (lf 59926672416811) (lf 59926672416811)) (node (lf 96114251527134608856891438) (lf 8855364992568851546158) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6241820749) (lf 1099005866588143720) (lf 6241820749) (lf 6241820749))) (node (node (lf 26939175837705) (lf 3309861) (lf 7010609522600271380530) (lf 26939175837705)) (node (lf 131404458746023) (lf 83565568294936) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893181639) (lf 113262583201856) (lf 13893181639) (lf 13893181639)) (node (lf 7986864231) (lf 666609713886167052) (lf 7986864231) (lf 7986864231))) (node (node (lf 12282159251) (lf 3391821) (lf 12282159251) (lf 12282159251)) (node (lf 11363716799950764785684) (lf 918844280247222300) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 130306155323533) (lf 1004417075240370184) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 8707610878401625505806) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 10134560903) (lf 134706416615636) (lf 1098968476816900132) (lf 10134560903)) (node (lf 88858040197222780681601030) (lf 83571205759000) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723570860085) (lf 13422362664) (lf 68723570860085) (lf 68723570860085)) (node (lf 581655) (lf 1062965521945559082) (lf 581655) (lf 581655))) (node (node (lf 774698310208405636) (lf 3252619) (lf 7010564482205951082538) (lf 774698310208405636)) (node (lf 59927477723149) (lf 79173158928400) (lf 59927477723149) (lf 59927477723149)) (node (lf 105015911243935) (lf 109963242962996) (lf 105015911243935) (lf 105015911243935)) (node (lf 827459) (lf 7674485120582419595272) (lf 827459) (lf 827459))) (node (node (lf 114358941237388) (lf 3408175) (lf 8781532987974186729532) (lf 114358941237388)) (node (lf 62125695688721) (lf 116558433779736) (lf 62125695688721) (lf 62125695688721)) (node (lf 99135164195684672269221896) (lf 131954818023496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 6272640659568023879692) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3959660571) (lf 3359063) (lf 3959660571) (lf 3959660571)) (node (lf 134702322458773) (lf 131949717749788) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644900102929432590) (lf 1062972117002059788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 9002857862773317533710) (lf 140203907735783) (lf 140203907735783))))) (node (node (node (node (lf 548875) (lf 7584211049) (lf 9002776801278559600660) (lf 548875)) (node (lf 999903581552459918) (lf 3342697) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12282405017) (lf 6863008537417445982238) (lf 12282405017) (lf 12282405017)) (node (lf 62127843385361) (lf 1004406080929234964) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 84122371432583) (lf 2056315) (lf 6567806593440074252326) (lf 84122371432583)) (node (lf 57727649128485) (lf 13087653934) (lf 57727649128485) (lf 57727649128485)) (node (lf 864795044787683500) (lf 7527172396562072010796) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 5973385241) (lf 1099000916571226162) (lf 5973385241) (lf 5973385241))) (node (node (lf 96216999387271) (lf 3244303) (lf 9003074050948594499626) (lf 96216999387271)) (node (lf 34637904994347) (lf 7084360451406527102992) (lf 34637904994347) (lf 34637904994347)) (node (lf 532529) (lf 105565330604086) (lf 532529) (lf 532529)) (node (lf 8929278100447367282850) (lf 855758700152225800) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83418980732527781374738436) (lf 3506487) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 92487031319406406334308386) (lf 819750793317302300) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8560262142083443753096) (lf 14228095060) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 1062926485121531916) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 7158066364012550996100) (lf 132507192107241) (lf 9002866873271107174420) (lf 7158066364012550996100)) (node (lf 352291) (lf 3277173) (lf 352291) (lf 352291)) (node (lf 94905178124558541550665754) (lf 116558836432926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1080978823360118928) (lf 1044951123033391140) (lf 1080978823360118928) (lf 1080978823360118928))) (node (node (lf 9597722763) (lf 114852565098911132447113276) (lf 7010609516003201613862) (lf 9597722763)) (node (lf 129205167038635) (lf 1144021520621748288) (lf 129205167038635) (lf 129205167038635)) (node (lf 69823350956063) (lf 100067235512366) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 1098981670956818492) (lf 2056413) (lf 2056413))) (node (node (lf 1187857) (lf 3522845) (lf 1098982770468175920) (lf 1187857)) (node (lf 61027123585063) (lf 113259361976336) (lf 61027123585063) (lf 61027123585063)) (node (lf 125907840344261) (lf 9371810782835944980538) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 7674728314962298044424) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 12214255644) (lf 1482805) (lf 1482805)) (node (lf 100344237589254090412032012) (lf 1004392885984198664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 9003056020057410568204) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 11074117765) (lf 16846315699) (lf 8560054952304818077732) (lf 11074117765)) (node (lf 99517413499013) (lf 3506557) (lf 99517413499013) (lf 99517413499013)) (node (lf 7010609527555859234970) (lf 12080021544) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510330671253) (lf 93464058789930) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 80999653353768227677749252) (lf 8523817073) (lf 9003056034351061729318) (lf 80999653353768227677749252)) (node (lf 33538124898317) (lf 17047249022) (lf 33538124898317) (lf 33538124898317)) (node (lf 106115691405487) (lf 131953073193006) (lf 106115691405487) (lf 106115691405487)) (node (lf 8389369885) (lf 5239505895649074839560) (lf 8389369885) (lf 8389369885))) (node (node (lf 44533509398541) (lf 3227943) (lf 8560226096787239862322) (lf 44533509398541)) (node (lf 1071961176664260774) (lf 810731499300388888) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13893165191) (lf 131954281152576) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 9002677717688710758412) (lf 15638257863) (lf 15638257863))) (node (node (lf 1253401) (lf 3440975) (lf 1253401) (lf 1253401)) (node (lf 12148170901) (lf 954875276826345500) (lf 12148170901) (lf 12148170901)) (node (lf 130306960629901) (lf 1099000913752653832) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 8560054940210190172174) (lf 1957999) (lf 1957999)))) (node (node (node (lf 11208351879) (lf 1103514964915290292) (lf 8707664933691781955620) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 1335324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738221977629) (lf 13825065000) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827033) (lf 1098994318964588586) (lf 1827033) (lf 1827033))) (node (node (lf 918828891447050372) (lf 3318163) (lf 7010609518202224869418) (lf 918828891447050372)) (node (lf 130303739125925) (lf 6641539514444890226704) (lf 130303739125925) (lf 130303739125925)) (node (lf 140200551833775) (lf 112162266251316) (lf 140200551833775) (lf 140200551833775)) (node (lf 106994141370981130044981282) (lf 6272631650169745866760) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3422724115) (lf 3211569) (lf 8781587031169715273788) (lf 3422724115)) (node (lf 62125695672337) (lf 139648178307096) (lf 62125695672337) (lf 62125695672337)) (node (lf 128107132035271) (lf 113263388508236) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205353373736) (lf 8707610877302113878028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12550660251) (lf 3490135) (lf 12550660251) (lf 12550660251)) (node (lf 65425170161703) (lf 810734797835272222) (lf 65425170161703) (lf 65425170161703)) (node (lf 131405532717199) (lf 950352989393338382) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191861423) (lf 6125057704176870785044) (lf 132507191861423) (lf 132507191861423))))) (node (node (node (node (lf 1204357) (lf 7584210993) (lf 1062930883168043028) (lf 1204357)) (node (lf 2080612369) (lf 3260781) (lf 2080612369) (lf 2080612369)) (node (lf 12886393012) (lf 9371765731446508404766) (lf 12886393012) (lf 12886393012)) (node (lf 114912858317001) (lf 1099000914557960212) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 110511187370117) (lf 8255266875) (lf 8560054953404329705510) (lf 110511187370117)) (node (lf 1400875) (lf 878307492667850806) (lf 1400875) (lf 1400875)) (node (lf 103916332548268) (lf 113261241024556) (lf 103916332548268) (lf 103916332548268)) (node (lf 14564368585) (lf 950373883201585212) (lf 14564368585) (lf 14564368585))) (node (node (lf 113811198713999) (lf 3293461) (lf 1044932977064558640) (lf 113811198713999)) (node (lf 26941189316623) (lf 810727106085814288) (lf 26941189316623) (lf 26941189316623)) (node (lf 1614019) (lf 112162400469046) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 6936777487219280986120) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516071190675) (lf 3440955) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816619602099) (lf 95665565057052) (lf 102816619602099) (lf 102816619602099)) (node (lf 13893214411) (lf 16107110512) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 8707664920497642422284) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 4630585349) (lf 132507124990184) (lf 747687701318516772) (lf 4630585349)) (node (lf 1400995) (lf 3408249) (lf 1400995) (lf 1400995)) (node (lf 105016045559963) (lf 139648580960286) (lf 105016045559963) (lf 105016045559963)) (node (lf 1745107) (lf 1071979317867429924) (lf 1745107) (lf 1745107))) (node (node (lf 10403045515) (lf 140204578889967) (lf 8707709970787567370278) (lf 10403045515)) (node (lf 8633913991695816810658) (lf 14228414548) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 34638576082975) (lf 102266258800686) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826971) (lf 1071979319612260414) (lf 1826971) (lf 1826971))) (node (node (lf 44531361898509) (lf 3473695) (lf 1062963868517138480) (lf 44531361898509)) (node (lf 91277957943850287122137102) (lf 131951059927056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 117111747289221) (lf 116560715481146) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 9002947931467330224136) (lf 16443547813) (lf 16443547813))) (node (node (lf 3691175955) (lf 3227973) (lf 3691175955) (lf 3691175955)) (node (lf 29140480991253) (lf 12482723868) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724082829) (lf 122604673695752) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873069) (lf 6272631653468280750094) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 13221798021) (lf 68727597867093) (lf 801730896981262372) (lf 13221798021)) (node (lf 1026919682631049378) (lf 3441023) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 9224218816401005428890) (lf 900822184887795752) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8117540287063797563540) (lf 950362886877184042) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 81000834017453136398098436) (lf 8389599297) (lf 855777391849898026) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 684626316519211024) (lf 26941055082509) (lf 26941055082509)) (node (lf 106115691372703) (lf 95665834098734) (lf 106115691372703) (lf 106115691372703)) (node (lf 1040479) (lf 6936606350433440595976) (lf 1040479) (lf 1040479))) (node (node (lf 5436219409) (lf 3457321) (lf 7231979464182001549372) (lf 5436219409)) (node (lf 26941189365801) (lf 98966247473176) (lf 26941189365801) (lf 26941189365801)) (node (lf 40136939708425) (lf 1080969472007602240) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 6567779557548658819084) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268893321) (lf 3244369) (lf 10268893321) (lf 10268893321)) (node (lf 12685058197) (lf 1080977167783411740) (lf 12685058197) (lf 12685058197)) (node (lf 8707854109071898132620) (lf 1004392886252634124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438094895) (lf 1098956382188994574) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 7305658333200028598407) (lf 8121147495) (lf 7674692301558441803812) (lf 7305658333200028598407)) (node (lf 819750800901554310) (lf 810737553727979550) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 33538661785629) (lf 1015848) (lf 33538661785629) (lf 33538661785629)) (node (lf 1728711) (lf 122608297689136) (lf 1728711) (lf 1728711))) (node (node (lf 43431850270727) (lf 3547567) (lf 8707709972986590625834) (lf 43431850270727)) (node (lf 103915460010125) (lf 774698303698042896) (lf 103915460010125) (lf 103915460010125)) (node (lf 9371810785588751548574) (lf 954862085371232308) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1876163) (lf 8560027915313891016712) (lf 1876163) (lf 1876163))) (node (node (lf 12013723795) (lf 3195187) (lf 8781713131959281877052) (lf 12013723795)) (node (lf 91882494649641645491191848) (lf 1080950779503951900) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 114912455598217) (lf 13691191372) (lf 114912455598217) (lf 114912455598217)) (node (lf 131957033582820) (lf 6936741460621285212172) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1946329101) (lf 3490139) (lf 1946329101) (lf 1946329101)) (node (lf 11437512784544503480342) (lf 10603528222) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8781650092566125265038) (lf 1004406080526581774) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 6936714443421567451156) (lf 140203773255855) (lf 140203773255855))))) (node (node (node (node (lf 1204359) (lf 62129722695729) (lf 8707664924895688933396) (lf 1204359)) (node (lf 4362330129) (lf 3211631) (lf 4362330129) (lf 4362330129)) (node (lf 12886376600) (lf 9371783745845017919518) (lf 12886376600) (lf 12886376600)) (node (lf 114912858284177) (lf 116009482977316) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 900803497552822404) (lf 16846315707) (lf 855775192826642470) (lf 900803497552822404)) (node (lf 90067113590792198824411146) (lf 13087719478) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738356244527) (lf 11543740460) (lf 35738356244527) (lf 35738356244527)) (node (lf 778333) (lf 1062952873400885308) (lf 778333) (lf 778333))) (node (node (lf 113810124955783) (lf 3473689) (lf 882808885621522480) (lf 113810124955783)) (node (lf 61026184060943) (lf 7527172381168909221904) (lf 61026184060943) (lf 61026184060943)) (node (lf 46734412161093) (lf 12214796342) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 7231970428395444469768) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136316053) (lf 3178813) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816619585683) (lf 864790088797028380) (lf 102816619585683) (lf 102816619585683)) (node (lf 13893197963) (lf 17046683768) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 8560136003903971360780) (lf 1941613) (lf 1941613)))) (node (node (node (lf 2483200005) (lf 132506990739664) (lf 8560036937906308562980) (lf 2483200005)) (node (lf 29139809902597) (lf 3506553) (lf 29139809902597) (lf 29139809902597)) (node (lf 138001394393267) (lf 11543085096) (lf 138001394393267) (lf 138001394393267)) (node (lf 1744981) (lf 122606686961702) (lf 1744981) (lf 1744981))) (node (node (lf 13624500363) (lf 1148555360443678942) (lf 8707718977986822127654) (lf 13624500363)) (node (lf 1417261) (lf 983075) (lf 1417261) (lf 1417261)) (node (lf 69823216672815) (lf 864786794288775214) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 1099000917779185732) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 3178789) (lf 1071984262045827120) (lf 3288473615)) (node (lf 105015105904783) (lf 1080943083460100112) (lf 105015105904783) (lf 105015105904783)) (node (lf 8412670170696942895236) (lf 139650460008506) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 6936615359831718608908) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671562903) (lf 3408201) (lf 10671562903) (lf 10671562903)) (node (lf 64325524299813) (lf 954868679756480540) (lf 64325524299813) (lf 64325524299813)) (node (lf 130306155323589) (lf 1004407179635572744) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 7010501416418004992014) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 2617319431) (lf 112434676557187077582389300) (lf 936838887815643172) (lf 2617319431)) (node (lf 1368103) (lf 13087408144) (lf 1368103) (lf 1368103)) (node (lf 35738222026781) (lf 12885426216) (lf 35738222026781) (lf 35738222026781)) (node (lf 729171) (lf 950367284923760682) (lf 729171) (lf 729171))) (node (node (lf 95117487743109) (lf 3162371) (lf 1062942977795948586) (lf 95117487743109)) (node (lf 59926672416781) (lf 900799095143366672) (lf 59926672416781) (lf 59926672416781)) (node (lf 140200686117023) (lf 7822284277342989189172) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 6272532570977943535624) (lf 1826975) (lf 1826975))) (node (node (lf 114908697043081) (lf 3260715) (lf 9002866895261339729980) (lf 114908697043081)) (node (lf 35737416622121) (lf 109961363914776) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933166948361) (lf 8855355999663247949896) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500754985) (lf 8560027917512914272268) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14563877001) (lf 3424597) (lf 14563877001) (lf 14563877001)) (node (lf 16443154581) (lf 983068) (lf 16443154581) (lf 16443154581)) (node (lf 61028331806735) (lf 1004396184787566604) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361578709332567638062) (lf 7674692289463813898254) (lf 110621361578709332567638062) (lf 110621361578709332567638062)))) (node (node (node (lf 40133852274697) (lf 16577880247) (lf 9002857874867945439268) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 107212987924510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 95507501207548606221221916) (lf 7527082324569524437036) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 2023647) (lf 129757338239024) (lf 2023647) (lf 2023647))) (node (node (lf 43432789794827) (lf 3326217) (lf 8707718980185845383210) (lf 43432789794827)) (node (lf 846771849111306380) (lf 7527046280379342618640) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1581121) (lf 139650057355316) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 8560036922513145774088) (lf 1892547) (lf 1892547))) (node (node (lf 15944596496389) (lf 3391797) (lf 9003074061943710777406) (lf 15944596496389)) (node (lf 91882494649641645356941328) (lf 105557411561500) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311039013001) (lf 116562057658446) (lf 119311039013001) (lf 119311039013001)) (node (lf 131957033566408) (lf 8707628891700623392780) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 85837127663780156267462668) (lf 3195235) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16577388723) (lf 6641611579735509680158) (lf 16577388723) (lf 16577388723)) (node (lf 62127843434573) (lf 1071979316391034894) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762365821102) (lf 9002749779680795328532) (lf 9372026984762365821102) (lf 9372026984762365821102)))))) (node (node (node (node (node (lf 90119) (lf 7584211053) (lf 6936741465019331723284) (lf 90119)) (node (lf 105014031999119) (lf 3211625) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015642742935) (lf 8855220868584682405918) (lf 105015642742935) (lf 105015642742935)) (node (lf 62127843418185) (lf 116008409235476) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 79791760605869319544422404) (lf 8121147497) (lf 9003056033251550101540) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 107213927448620) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115557187757) (lf 102266124582956) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076798002143725928598) (lf 1004407182454145074) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 96216999387275) (lf 3293453) (lf 8707908131370195288106) (lf 96216999387275)) (node (lf 1062952877763625100) (lf 8855220860888101011472) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 532543) (lf 837769594302578742) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 7674611221371986198536) (lf 1990851) (lf 1990851))) (node (node (lf 46731190509573) (lf 3408183) (lf 9003083094431732973676) (lf 46731190509573)) (node (lf 32439284424723) (lf 139646432772124) (lf 32439284424723) (lf 32439284424723)) (node (lf 8560226109437932765320) (lf 113258020143182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 882782497342357516) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 1597579) (lf 7584161841) (lf 8707709960891962720276) (lf 1597579)) (node (lf 1297071879068254224) (lf 3482023) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 33539064422427) (lf 9371810767442782191646) (lf 33539064422427) (lf 33539064422427)) (node (lf 132505178546321) (lf 1004407181514620964) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 2885787659) (lf 8389566525) (lf 6936777503711955402790) (lf 2885787659)) (node (lf 96218878664843) (lf 12885450816) (lf 96218878664843) (lf 96218878664843)) (node (lf 69823350956087) (lf 810743598760230958) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827037) (lf 1071979319478042684) (lf 1827037) (lf 1827037))) (node (node (lf 7600842271574581174410) (lf 3440925) (lf 1098981670956531760) (lf 7600842271574581174410)) (node (lf 61027123585067) (lf 8855355968876922372112) (lf 61027123585067) (lf 61027123585067)) (node (lf 97926681115941660810297348) (lf 1144014369366966326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 9002857859474782650376) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230218758660702340) (lf 3277119) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 837769590141796380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388872717) (lf 1004380791356112904) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 9002866868873060663308) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 11074084997) (lf 16443662515) (lf 6936741473815424745508) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 3391869) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138001528610987) (lf 837768490630152232) (lf 138001528610987) (lf 138001528610987)) (node (lf 102762974726248130400632852) (lf 1062972118746890278) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 42334217707533) (lf 8523849849) (lf 9002947947960004640806) (lf 42334217707533)) (node (lf 33538124898341) (lf 1015875) (lf 33538124898341) (lf 33538124898341)) (node (lf 96114251527134608856825886) (lf 9371873826633658515502) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8389369941) (lf 1099005867393450088) (lf 8389369941) (lf 8389369941))) (node (node (lf 44531361882121) (lf 3326245) (lf 8707709977384637136946) (lf 44531361882121)) (node (lf 131403384938639) (lf 10200776728) (lf 131403384938639) (lf 131403384938639)) (node (lf 15503794375) (lf 116561118134336) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 6936642381429482881036) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671546503) (lf 3457357) (lf 10671546503) (lf 10671546503)) (node (lf 11363716799950764670996) (lf 13422362652) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 130306960629957) (lf 1044951121154342920) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218401956012) (lf 8781397854696597929998) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 11208302727) (lf 134706416615604) (lf 6936777502612443775012) (lf 11208302727)) (node (lf 88859811120685952419553314) (lf 107212585271320) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 33539064438813) (lf 954875276826345512) (lf 33539064438813) (lf 33539064438813)) (node (lf 974871) (lf 1062972119015325738) (lf 974871) (lf 974871))) (node (node (lf 918813498284261508) (lf 3260675) (lf 7674647268860702900266) (lf 918813498284261508)) (node (lf 90673421238059478307651596) (lf 1143993478645252112) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 140200551866543) (lf 8855337974269622157364) (lf 140200551866543) (lf 140200551866543)) (node (lf 876647) (lf 6936642379230459625480) (lf 876647) (lf 876647))) (node (node (lf 114358941237384) (lf 3440943) (lf 9002893916859104002108) (lf 114358941237384)) (node (lf 35737416605737) (lf 131951596797976) (lf 35737416605737) (lf 35737416605737)) (node (lf 99135754527527676485877768) (lf 13422755912) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820840) (lf 747674507178983436) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3959676955) (lf 3408215) (lf 3959676955) (lf 3959676955)) (node (lf 9002857884217955877012) (lf 1144046255204073500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 100949364644899552838074382) (lf 1099000914021089292) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058031) (lf 8560145012202737745934) (lf 132507192058031) (lf 132507192058031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 62129856913489) (lf 801722100888240148) (lf 77978150488493595035746308)) (node (lf 999903581552427150) (lf 3178861) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953510041) (lf 7084369466302363254814) (lf 12953510041) (lf 12953510041)) (node (lf 101553901283135817486237712) (lf 1004407180440879124) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 110511187370119) (lf 8523849851) (lf 6936741474914936373286) (lf 110511187370119)) (node (lf 57727112224777) (lf 1144009973803499566) (lf 57727112224777) (lf 57727112224777)) (node (lf 864795044787683500) (lf 109962706092076) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 8120901705) (lf 1004407183125233724) (lf 8120901705) (lf 8120901705))) (node (node (lf 113809185431687) (lf 3178773) (lf 846774590507466800) (lf 113809185431687)) (node (lf 26941189349391) (lf 98965710602256) (lf 26941189349391) (lf 26941189349391)) (node (lf 12953575613) (lf 864791192335286326) (lf 12953575613) (lf 12953575613)) (node (lf 1876069) (lf 936823494652854280) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840614172431630340) (lf 3522871) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92487031301390908245950482) (lf 927837185984806940) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5302231115) (lf 139652204838996) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1098955282677366796) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1089541) (lf 132507192107217) (lf 8560226080294565445652) (lf 1089541)) (node (lf 417827) (lf 3309941) (lf 417827) (lf 417827)) (node (lf 94905178124558541550600218) (lf 131951999451166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1080978823360086160) (lf 1044957720103157796) (lf 1080978823360086160) (lf 1080978823360086160))) (node (node (lf 10403029131) (lf 2089087) (lf 7231970444888118886438) (lf 10403029131)) (node (lf 102816082649227) (lf 13423370312) (lf 102816082649227) (lf 102816082649227)) (node (lf 34638576148527) (lf 819750797746552878) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810587) (lf 1099000917242314812) (lf 1810587) (lf 1810587))) (node (node (lf 9346855575561) (lf 3359007) (lf 1044942872669356080) (lf 9346855575561)) (node (lf 61026049777679) (lf 8855364976076177129488) (lf 61026049777679) (lf 61026049777679)) (node (lf 125908377215173) (lf 109963645616186) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 8560226073697495678984) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080579607) (lf 3547567) (lf 2080579607) (lf 2080579607)) (node (lf 33538661834789) (lf 1080963973643681820) (lf 33538661834789) (lf 33538661834789)) (node (lf 100344827939109294114947084) (lf 1004393985495842824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824868412175078228012) (lf 9003074034455920082956) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 13221601413) (lf 9224480056519836713138) (lf 8707628904894762926116) (lf 13221601413)) (node (lf 125906229502117) (lf 3359103) (lf 125906229502117) (lf 125906229502117)) (node (lf 9224227824150620029098) (lf 1080962874132037672) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134705007206549) (lf 116009885630506) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 81000834017446539126980612) (lf 8523817025) (lf 8781713119864653971494) (lf 81000834017446539126980612)) (node (lf 59927477723179) (lf 684626310076760080) (lf 59927477723179) (lf 59927477723179)) (node (lf 106115691405471) (lf 11677925422) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 6124949611188743929864) (lf 14832804045) (lf 14832804045))) (node (node (lf 3288473609) (lf 3260711) (lf 8781695112063214223410) (lf 3288473609)) (node (lf 1071952929991475342) (lf 10200875032) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8486430125394151096454) (lf 12885884992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 6125057699778824273932) (lf 15638257831) (lf 15638257831))) (node (node (lf 1677893641) (lf 3457359) (lf 1677893641) (lf 1677893641)) (node (lf 16443154611) (lf 13690830876) (lf 16443154611) (lf 16443154611)) (node (lf 8707854109071898132676) (lf 1004380791624548364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574799) (lf 846754799298150414) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 13355835527) (lf 134705476960436) (lf 9002812838871671652388) (lf 13355835527)) (node (lf 100617059360903) (lf 1597468) (lf 100617059360903) (lf 100617059360903)) (node (lf 68723839311925) (lf 14227767336) (lf 68723839311925) (lf 68723839311925)) (node (lf 1777863) (lf 122607492284464) (lf 1777863) (lf 1777863))) (node (node (lf 918828891648401540) (lf 3350935) (lf 7231970447087142141994) (lf 918828891648401540)) (node (lf 103915460059277) (lf 7526983229984559317008) (lf 103915460059277) (lf 103915460059277)) (node (lf 140200551833759) (lf 113261777895476) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 738665108900970504) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 3244337) (lf 8707908141265799938108) (lf 10134659219)) (node (lf 35737416572945) (lf 783713199668314140) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912455614601) (lf 8855365009061525962828) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 8781397853597086302220) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12550627475) (lf 3359067) (lf 12550627475) (lf 12550627475)) (node (lf 11437260579116744491030) (lf 837756396002148382) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8781650092566125297862) (lf 1004396184921784334) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485231) (lf 6272631656766815633428) (lf 140203773485231) (lf 140203773485231))))) (node (node (node (node (lf 1335429) (lf 62129856716849) (lf 1098959680723877908) (lf 1335429)) (node (lf 4362330141) (lf 3309933) (lf 4362330141) (lf 4362330141)) (node (lf 105565331554456) (lf 7084387480700872769566) (lf 105565331554456) (lf 105565331554456)) (node (lf 132505178595533) (lf 1004393987374891044) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 110511187435657) (lf 17114816755) (lf 8707628905994274553894) (lf 110511187435657)) (node (lf 32438747504683) (lf 12214255651) (lf 32438747504683) (lf 32438747504683)) (node (lf 105565801316524) (lf 116559775957036) (lf 105565801316524) (lf 105565801316524)) (node (lf 14564368537) (lf 1004417078730031164) (lf 14564368537) (lf 14564368537))) (node (node (lf 96217938911371) (lf 3375385) (lf 1062947375842476080) (lf 96217938911371)) (node (lf 61026184060967) (lf 100065222246416) (lf 61026184060967) (lf 61026184060967)) (node (lf 1630403) (lf 113261912113206) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 7010564463514253410312) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108257235091) (lf 3473723) (lf 117108257235091) (lf 117108257235091)) (node (lf 133602945179827) (lf 95665833492508) (lf 133602945179827) (lf 133602945179827)) (node (lf 15772262603) (lf 16107143280) (lf 15772262603) (lf 15772262603)) (node (lf 16846250155) (lf 9002812825677532119052) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 1409392645) (lf 1085498367919587536) (lf 6567788577942053109796) (lf 1409392645)) (node (lf 1466531) (lf 3424633) (lf 1466531) (lf 1466531)) (node (lf 138001528627387) (lf 1144001175227432990) (lf 138001528627387) (lf 138001528627387)) (node (lf 1728707) (lf 1099000915631702052) (lf 1728707) (lf 1728707))) (node (node (lf 11476787339) (lf 140204578889919) (lf 8781496947082539794470) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 14228676692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 69823216705583) (lf 837765196256067630) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728715) (lf 1098994320306765886) (lf 1728715) (lf 1728715))) (node (node (lf 1140973577) (lf 3490079) (lf 1071971067906097200) (lf 1140973577)) (node (lf 105015105904807) (lf 9664659472) (lf 105015105904807) (lf 105015105904807)) (node (lf 8412670172896167502018) (lf 131953878499386) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 9003056017858387312648) (lf 15369543845) (lf 15369543845))) (node (node (lf 3691241495) (lf 3260741) (lf 3691241495) (lf 3691241495)) (node (lf 64324987412517) (lf 1080966172666970140) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886871749) (lf 1004400582565707784) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 738668407435853838) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 7231862348606289805445) (lf 68727597867061) (lf 846766893926055972) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 3473791) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9224227823600260169882) (lf 12482723880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003002018649834406036) (lf 1004406082405629994) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 95117487743115) (lf 8389533761) (lf 882798990016774186) (lf 95117487743115)) (node (lf 59926672416805) (lf 79167521783824) (lf 59926672416805) (lf 59926672416805)) (node (lf 140200686117047) (lf 100067638165556) (lf 140200686117047) (lf 140200686117047)) (node (lf 778271) (lf 7674476113383164837896) (lf 778271) (lf 778271))) (node (node (lf 79724190736521) (lf 3162411) (lf 7674701321951836094524) (lf 79724190736521)) (node (lf 35737416622125) (lf 100065759117336) (lf 35737416622125) (lf 35737416622125)) (node (lf 57729259986953) (lf 105561438748736) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 6936714439023520940044) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268876937) (lf 3293521) (lf 10268876937) (lf 10268876937)) (node (lf 16443220149) (lf 14227767324) (lf 16443220149) (lf 16443220149)) (node (lf 8707854107422429315212) (lf 747674509527793676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332567834702) (lf 6936777490517815869454) (lf 110621361578709332567834702) (lf 110621361578709332567834702)))) (node (node (node (lf 1122313) (lf 8121147447) (lf 8560136017098110894116) (lf 1122313)) (node (lf 1035927981531652258) (lf 878307491057238046) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 68723570810925) (lf 17046683688) (lf 68723570810925) (lf 68723570810925)) (node (lf 2023635) (lf 116011630624816) (lf 2023635) (lf 2023635))) (node (node (lf 25840603766799) (lf 3178761) (lf 8781496949281563050026) (lf 25840603766799)) (node (lf 130304812884133) (lf 783705503087001616) (lf 130304812884133) (lf 130304812884133)) (node (lf 9371810785588751483038) (lf 131953475846196) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1876131) (lf 747672308155727880) (lf 1876131) (lf 1876131))) (node (node (lf 12013756563) (lf 3227955) (lf 9003074060844199149628) (lf 12013756563)) (node (lf 91882494582086001678942224) (lf 86869740339228) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 128107668906181) (lf 13691224140) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 7010528436916257636364) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 4093878293) (lf 3318163) (lf 4093878293) (lf 4093878293)) (node (lf 12819292339) (lf 1144001175226744862) (lf 12819292339) (lf 12819292339)) (node (lf 8781650092016033906830) (lf 1004407180038225934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017742) (lf 7674584206371291693076) (lf 9372026984762366017742) (lf 9372026984762366017742))))) (node (node (node (node (lf 1335431) (lf 7584194641) (lf 9002812830075578630164) (lf 1335431)) (node (lf 1946361873) (lf 3244399) (lf 1946361873) (lf 1946361873)) (node (lf 1531963) (lf 7822284265248361283614) (lf 1531963) (lf 1531963)) (node (lf 132505178595473) (lf 122606552743972) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 900803498022609030) (lf 16846250171) (lf 936839987327270950) (lf 900803498022609030)) (node (lf 90068884532267570048622626) (lf 12483584058) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 35738356244511) (lf 139649520484396) (lf 35738356244511) (lf 35738356244511)) (node (lf 680011) (lf 1062965523153518652) (lf 680011) (lf 680011))) (node (node (lf 113811198828687) (lf 3490073) (lf 936852081955274800) (lf 113811198828687)) (node (lf 34637770743847) (lf 7600959357463881646096) (lf 34637770743847) (lf 34637770743847)) (node (lf 42336097181701) (lf 12214829110) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564549) (lf 7674692286165279014920) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136283269) (lf 3244349) (lf 117110136283269) (lf 117110136283269)) (node (lf 133603213631667) (lf 918833285130780700) (lf 133603213631667) (lf 133603213631667)) (node (lf 8634004080183119200394) (lf 17046683772) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930667) (lf 8707709956493916209164) (lf 68727060930667) (lf 68727060930667)))) (node (node (node (lf 4630683653) (lf 1990771) (lf 8707610890496253411364) (lf 4630683653)) (node (lf 55528894308389) (lf 3539321) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399583387) (lf 810743593928343592) (lf 103916399583387) (lf 103916399583387)) (node (lf 64327672045589) (lf 1004400584578973734) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 7453250302387237781643) (lf 1148555360443547838) (lf 9002866883166711824422) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 1335416) (lf 26941055131685) (lf 26941055131685)) (node (lf 69823216672799) (lf 9371810776238875213870) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 1044957723055947856) (lf 1663131) (lf 1663131))) (node (node (lf 5435957263) (lf 3195173) (lf 1099005860212703280) (lf 5435957263)) (node (lf 131404458746027) (lf 1080943083728535568) (lf 131404458746027) (lf 131404458746027)) (node (lf 8412670172895966150788) (lf 1144016568390221882) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 7674485122781442850828) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268893319) (lf 3457353) (lf 10268893319) (lf 10268893319)) (node (lf 64325524299797) (lf 12885426204) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912724033677) (lf 936823494854443016) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 8707601871202370748430) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 2617368583) (lf 112434676543674628493180980) (lf 1044925280483147812) (lf 2617368583)) (node (lf 30239724216359) (lf 810737553325326360) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723839311931) (lf 1080969471201902632) (lf 68723839311931) (lf 68723839311931)) (node (lf 778329) (lf 950373881993625642) (lf 778329) (lf 778329))) (node (node (lf 112709673787525) (lf 3187075) (lf 1071950177184907306) (lf 112709673787525)) (node (lf 33538124849165) (lf 918813493921284112) (lf 33538124849165) (lf 33538124849165)) (node (lf 105015911309487) (lf 105565196386356) (lf 105015911309487) (lf 105015911309487)) (node (lf 843877) (lf 639585917098639368) (lf 843877) (lf 843877))) (node (node (lf 79724123619464) (lf 3309867) (lf 7674728343549600366652) (lf 79724123619464)) (node (lf 26941189333009) (lf 7822338305145354944536) (lf 26941189333009) (lf 26941189333009)) (node (lf 57729259970569) (lf 113263120072776) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 8707601870102859120652) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 972861642219094152) (lf 3473749) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103915996881045) (lf 1015836) (lf 103915996881045) (lf 103915996881045)) (node (lf 100949364644900102929465414) (lf 122604942131212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110621361578709332299202606) (lf 8560136005003482988558) (lf 110621361578709332299202606) (lf 110621361578709332299202606)))) (node (node (node (lf 40134926016521) (lf 17114783975) (lf 8707718976887310499876) (lf 40134926016521)) (node (lf 26940786663461) (lf 1335336) (lf 26940786663461) (lf 26940786663461)) (node (lf 95509714830349899919687724) (lf 98967589650476) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1826967) (lf 130856849883184) (lf 1826967) (lf 1826967))) (node (node (lf 43432789794823) (lf 3178765) (lf 8560172049193664806954) (lf 43432789794823)) (node (lf 1062952877763674276) (lf 94567664025616) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 35738356260913) (lf 1080962874669400116) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892515) (lf 9002758780282980319240) (lf 1892515) (lf 1892515))) (node (node (lf 29139004497941) (lf 3424565) (lf 9003083069142965534782) (lf 29139004497941)) (node (lf 1466419) (lf 109955994943516) (lf 1466419) (lf 1466419)) (node (lf 128107132035209) (lf 131955220676686) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 9002776796880513089548) (lf 1925227) (lf 1925227))) (node (node (lf 1302559) (lf 3228003) (lf 1302559) (lf 1302559)) (node (lf 12819292327) (lf 6715398556030482104350) (lf 12819292327) (lf 12819292327)) (node (lf 44535523155985) (lf 1004392886789505044) (lf 44535523155985) (lf 44535523155985)) (node (lf 9372026984762097385646) (lf 6936723450620822208532) (lf 9372026984762097385646) (lf 9372026984762097385646)))))))
set_option maxRecDepth 524288 in
private def p36146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bf476b8f310546015412680511e5a174c77485ab03f62e7a47fc735046223fa1e8c73504620f4447fc3db04a90f4639a823107a223fc181804d15fb0f6c12c48ff9e0e0f4479887850e6a4774476822d07c20bd45998ed71e5a029c2d5871b0f972bf415043d19e0e1cd411882f71e3e1f2c20f84251e320f44786801504b11f2e1ed87ca91db3c1c787877d061e23b40368ee48f970be476b82f71e3e3c1c116873505463c3c11882590022014477488ed133a1f2c27e84ff188e30fc79484df082923b67838f0f04620c243be831104f21d4c79947cb85f23b5c17b8f1f00a23ba40fd802f014e08b41518f0f239226744ab836f11be23fc06642a384620eb48e582a3083e1f2c15e8c4104b2005461c8f3511da3c3417682f71e323c1c2128f1e98730eb41188c4104b20144774804d1dae00bc00a87cb057a2ccc796851323960a8c20f871f07720efc78c8f1f07460ba417b91d11e0e3cc48ef80a70b560a848dd8c3898831f2c15e91cb054608c43988c411e0e324c76b82f51e3e10948f18f1899271f2c15e873118823c1c787872b1e5e3cc440e87351e6a477c128870f0dde0eb45998f2d0a26472c118803b014e16ac3d68a0f1426237c4728957136a0a8429483090efa18f432082791dd200740d447cb875a3c3c118825504a61cc40268f3119261f2a8f1c41f075a108c79483f7074a0e8c42381731e6a0efc77451e18aa214f2477c8ef143147365208948a39708b478383ad0462472c620873105da09528e5c22f1e3208b47838231057a47341294c4191da1f2c6208f3485470eb4787823105460af412a82530e6201347988c9385ba3b5a151c3ad04620a8c398825504b20bdc0288f1f1dd20efc1d88f3523963c62151c3ad16663cb428982311e6223b479a871923be1f2c6208f0719260964017804d00a23b5c77480a70b5630e48dd82a2992723b479a87cb18823c1c8ef8f310e320eb45998f2d1e1e08c4379872b1e5e20746498ed705ea3c7c1d983bf11563c64774919d231a283c8e888df12ae4722649c0a70b562bf41514b338462015439b82588f9723b479a8f31075a3c3c1188f0504aa094c79686ef0e56004402680511e5e3b5c2e98ee9103a16ac64987cb07722ccc41b8f1907f246628efc8ed1e6a3cc41d68f0f04621dfc3c087851e663c1c6208f0504a63cb4009804d056e3b5c2e983410b561f2a620cf31075a3c3c11882e905d63c7c76b83b3077e3c64774805102e60964379872b0e6e46341d48f2f1e5a174c1fc83f7054a16ac77d8c411e5123b679883ad1e1e08c439a825504b2005400c802f009a01540288ed71e5a174c77485ab23ba23b43bf87810f0a3ccc78382e91e3e0ec478c88471e1a0e9c3868443054a0fe43a48f291df63cbc620c287062631028eecf311e1e476e401881d23223cbc591c7490ee923b6798871b0b56144c39a87ad1426285c47288ed136a241c294863d0312034c0538f0705d23c7c1d88b231e31476679691d78ca221ba8eac8e51299280e37688ef140535666ac8f06a3a71e1414f51c9857a472478751d19e0e3c3c3be830d080a3ca28e7c949148225aa8e6c04d1dae004c787823105b20b7478f8f31237b10e48de51cb908e219a8e4d1c7053e3b5c3c282f91e61471e05382c3053947165218958a38705b41c5499d83f6029c166847d053a46ec4ce51c18a2a015439b853aa37f145402a87370a7946f63c782b8922b23b448a51bb9482255a8dcca4312e9176600d82b68ba7176435585d2a30f27dc4835183946226d2786c84707513c1611880550e6e095a771c04d01c93b765098d6f946225026b0c71d007a092a6aec799017a0ae26acc4391e3d2cce5998efa987323fc4d880d3031214a2599c287187127fe47289ff0dd92cbe3ca82b695fb1eb44ab8a41141d1f2e76b8ee502c604cc57e47c78f8e1bc43e54b2794a224ba094c669126628e44f44127824e006c0944b23908e0f444354b219de63c7c1dd8ee8963f2c7c6b78b230c0e17ec5974b1f964e2c8c59085fd163d2c9e5938d5d0bfe3582593c60b0c0a356251dca3b164d2c4e5898b3310b62d026b7c60d0c12180c6b74a3b9476201c8c14b2794764612591cb23164e180458e49bf911226fa575c05d0e8609a251ec20115d528ee40c880d230d26fe40c88a51b41247e48f89bf1e0a0c3c77149bf86320c3476e491f9e1a3b7c1928f0091e702dc3c782ba91e31d4c3c588008ccb28ec51e88f111e626fc48f85670cca07428dbca3b236b289c4df477d9df63c3c1858f068ef71df4377877a9deb0a1c13f8ef4a34b1b648d251b3845608a41169032a36315dc2b58686a35f1e5c15b48498d0e1b0c424870d113222128d6c89f113a1c328d5c1eb005916365978101160d161e2c6866f0b0d1e4e28a86510e6614fa3c8c7930f221b0a3b6ca4913b51dae3b686df0ed546a668d87a31a3d16b62c785aca34f1b642a285950c2a17c28d2c5450be9468e44d88c0a343226c42683a88fff1e5415d47fd8ffe1be43fe519f83ca118c21649d3887e02ec15c444f9366290c4e9444d889e1b04226519d8f0a1eaa8cdc1c303d208428ccc34704f9465e0f6820aa32b0e041f9469d901e20248b7465f8c66197c34e8646a3271b4c6c051919e663cc44058f0ea31f02bc05986c2a31b05cc1d3518b8452091a8c4c04b01cd) (ReplayFast.packedGroup 6 0x290c4b68f3512ae3bec6e0841f0f3e30fc7988f070f1e110c5fc8f290e5e13fc796837508fa190440181fb1dae0bcc61d4c79934a255c4a4823705463bcc11483e9243a0fdc132873b0dbe1b9c3a38f290002001c02f8f331dca31e412382a1127e3c1c5218795068202dc4b682bb083e10e478f84ff06ea131440188af0ff131e611b82a31de60af416a82d3057e3b5c78f8f07016210e41a082b28a7f3bec787823705463bcc29f83a3074e1bcc38088471e6a35641518ef30e42107c4ab8229187e3c1c22184391e523c7c27f83bd048a24fc4a08a43146225b44cf837506e61e7c4018f310f860bcc8fd4c3f92ae252414f829d0dce001c1344bf9883e110c79484ff06ea11f440181fb0f860bcc76b479f883e0a8c779822923a63c1c22184391e523c7c27f88ab08fd14fe4ab8efb1e1e08dc1518ef30452008c00a802b02d605dc0ba81731dd200f43cf8c3f074a1bcc380883f109a212c4238f350e420f041248941128628c45118a13122628b490f8bf9057231e478f82f11e6214fc452885e8a7f0a8c77987211b82371431e86411e5a14f429f91b10b423cbc40e87ac98f30a8c77983c10e4231e479888ab23ba1eba63cc2a31de60f0401e8dc11b8a0bcc76b81fb032218f43208f2d0b6e14fa5fcc2a31de600f411483c10e4209244a18a23145a244c4ab89491e1e3c1c8fe829f05421d1c00380a701563ccc1328ed71dca2fe463c8f1f05fe23a442f846b032131e61518ef3007a08a41e08721049225045188a1305f63cc441088a523392fe66e28c7906923ca4258820b17f1487e1518ef3057a0afc15c8f06987f0a8c7798c3f1ab30b4c15f8d58987f107c1518ef31dd200f4114829f1e0e110c21c8f291e3e2c8427f8243128228c44cf81f708f91e7e1518ef302e63ba401e80150046255c4a48efb1e1e08a437086e704ce09a4003805f1dca30fc20f8c471e0e110c21c8f291e3e2c8416984ff049224fc4a08a43146225b44cf837506e611f423f812d03f63b5c3cf80e505e63cc2623c229057e0a7261fc6e10efe0a8c77981731dd200f40ba817700463c3c11b82291b8a0e9437988471e6a0f04124893f1282290c518896d1206487c7988c3f188e034c78387871e660d2479484b104162fb290fc77f0f0a487c910c2bb1e0d034e1518ef3007a0cf415c82f31e520af41788ed71e3e07ec27f80d306ea168440187c0a43f1e143c08f0706823cca90ec2a31de608a41f483f91df609fc133521b879e0fec0ba83a6a433200c3ba52178d2a1a1a90ac7250ee9484e02986510351484638687b50ee9483e9058f2ca41b01cc13d520b85463bcc1da83b71dd23cd4904c0530f25481e1d6823305463bcc78f8b21075e0ef478c8f3507f2211c8c6520594622822901c1f103de00b2900c82706e947fe116842309fe26728fec22d1292255c1348007054147ee0a48ed69203290c48051f991563cd28fbc4d70ff147d64558f3091bb237400751f3867201b415b86f904f947c618d8374a3df2524520896b06e547b60b181331621479e39887c2a39f13f420b4207840e04828e4c22b0612099c13483eb00be3ca419e8ee499431e5c3614a299462284a4d0c04d0b8f08c42e34921a39e0dea47ac13d1dc923a631e86411e5a239628a88df8b9614fa3e5c5130e3e190429445c787a6096a2dbc5c70b6e1b0a151cf0f04620a8c15e87cb04ae09540268ed705b20f4c78f47cb85463c3c3988f3105ba0b6c76b8f1f07a30f4c78642a38f963c7c1e88f3511be0054017804d1dae015479680511dd2229c1514481948225ca151c6410e3e07ec1518f0f04622394241848109fe107c79488e9239605b478c83cb07ee0e8a474c231107e210478c83cb07ee0e9a472c641133e268447288e9122224140c8800b23bd23b647a892091bf1f2c78f83d11e6a0a8c787823123ce3ba44768f310e3222ac410850b23da0f2c78c822f108205b451488df12e60e442128f071942095c1758ed703f600dc24191cb134623bc8e44ca18e56093c41e8ca0a3db08c412c8d010e5620f28e5c85f032228be48a8a2ea39323b48f38ee907a23cd431e86411e5a14548e44a2987a23cd43e58f1f11da3cc4455871923ce3ba41518a0f1452217c31e86411e5a145439b91c98a7e16848e548eda3ce3ba43e58f1f07a23cd415182310e62095c12c82ed07963c1c4768f19045a1094420816d072247244bb8a3112b5477642f85a123b947ae3768a0f148227ea8f3c23107b22ccc12c872b0e623cbc2c3883d23cd47a61a28f28a3cf3cc4787881d07b20a8c6738c4f0eca33fa61dcc3b0f8e1b3c32d51e586863b928f1c74f0ee9477e0a480cca3bb18f4320853f1e59476e28a853ea3a301cc34351cb87a23cd43e58f1f1e6222ac38c8f0f23b61ec263ec5130a52217c4db8a2314592bf63d58375187228423e5c3d307a23cd41518f0f16663cb438f8afd0e561cc47978f31103a3c3476b85d30b5631f41748f0711da1f2a786c231009a0bd412947cb8f0a08b405385ab0f952bf61e88f3516663cb438f85130462095412c82e905ea0bdc01780511e0e23b476b8f311dd208b405387850b561904150852912ae29044d843d184621cd41e88afd1e3e0f841748254992701b413c4c41920230e6521896c973f09d413b801b0df20aea57ec3d111fe0bac39a82ed0462)) (q (ReplayFast.packedGroup 6 0x4c07751f58e461c747968f3100a616dc3c945d98ea61e542ec827ca3db1ccc4334dbf8f0e36fa8f4cf331dca46f63c3832901560a825fcc05f064208a48de82690dbe1b9c1228bf91b8546f6114894912962904521893d12b209143708dc381560c841504dbf86461d1c8fe4d5980e609e263cc5130b5614a261dc4fd08292ff6361918f0b7203b25fcd1bb12792c8611b83cf108e0e9a516c9f7137123a68e6893c8f5f1c943e2879f8df21dd23c4c0ed089316ec2e686c28877012c0d043a191621f621cdc8051ab1034e2a4802c80c308dc1518ef3045237046e28f0f00c209fc1468efb1e5e0fe43a7827b0036007403880d307460eac1d683cd079e1bcc380884b1dd23cd490f803d0e42092c4a2877913ee15448d889b91e5a0a7628986410a4d034e78782a31de6018413f8efb07f208dc1468f2f0e9e09ec0368ee500e201cc010801d04ee0c241148dc11b8a107c06983a7075a0f341e483cf1dd23c7c79a803d0e420a741698f0704960ac449e89410e1a2904518872512ae267c3cf8f30853b08a415f80ab053a256c51889410495034e379884b07361a1c20c86990ef10186787823700c20fe421d841f07423c1c069827b05463bcc37d87530e9e3ccc79787170891034e20f8dc11b8a004400e807300e201b40698ee51096211c1cd86870f5e3cd21d0cf0f00c210ec1d0830905463bcc19d833708723ccc7948f1f05a61e24401919110223cbc46fc72523c50e861fc82370742034c13a4449846e0a8c7798229057e0c443c3829f12b628c44a08245048e0eb401e918d1dd1034e20f83f9046e0a8c77980110036007403683a71dca0eb41e483cf1e3e3cd4069893d127e25045208a431462255c4b6899f08923c1c187885d8156311a224c2a31de60b4c2218f29063213fc3cf83731e6204b40998ed705e603921d0c41f07f208dc6e08dc50df60e844258847073609f479a801100e601c403686871dca1ebc7838439088611249038f2904220c641008bfc8f5f0a8c779872104520c3c15f80ab053a256c5188941048a0f0477481db034110ee03083f9046e10ec3d786fb04ed1ebe11b83f90756007413a477d846e1be4380827d003a0eaa21dcf0f00c21df41fc843b046e23a442e801d00da0e8c1d58ee507921bcc3808f1f243e034c49e8a4112ae237c78383370f5e3ca490c878891d33c3c030877d07f210ec11b82a31de608a437c86fb0ea61d3c90f83a51e663cbc3d783ad0792204438b8f07048a3c7c3c4893d1e5229041a189571dca237e055863e90bb01841fc823704f51ebe7978f0f00c21df41fc843b05463bcc19d8339066e3ccc79488110f5e3c7c16987888f5f3cbc7878f3310223b9411b82a31de60f241d283a30e02211c0b982b91e6a3ba417882ef078220dc8f68ed68f13034c27f893f18720dd23bec3f9087608dc1518ef30036008c05183a307560f341e486fb1dd23c7c13e803d05a6034c49e8941148228c44ab89030c7e3c1c19c80b11dca3b5c326c1fb019918fe1518ef305a608a41508c470f0e108c8f48f32887708dc184843b0a7f006c011827d0df60eaa21dc309046e10ec13e801d00da0eac7728701061e488221dc3090df21d4c15d8f3306223c1a030cf0f046e3bec0308309062a1df418b83131dca3ccc79480b70f2a110c15d40619df63c3c11b82a31de608a46e08dc500c2290449e80d31e3e0f2431f853f048e00bc0008003008200f401c8f2d1dd23b5c28a8173034206a40ed81d30c9a1e24379884d1096463c343802d0a9201bc29d85b90d8610ec0f983a307ee083a3c4c173046e0a8c7798229231a0ea41f4841f08720994783894b238a0a7229fc3c905463bcc3908f35108e14fa31fc23705463bcc15e82d5057e0b5c76b8f071e6202c48de453f8e1e219a214c1730351034e1518ef30452116416980d31e6a0f3c42384291e621c7412282471642010479687330ca221aa214c237108e486c1e782a31de608a46e08dc50e5a109c121824716421c8c38b918d1e5a3cbc1fe851500a619448d8853c884f1cb41518ef3005e010401e80391e5a3ba476b85150ca2237a069c2290e420ef412240619df63c3c1bf823705463bcc114894912ae31e429f83ad079a0f241e78ee91e3e3cd401e82d3048625045188a1317f2034c7838c3f0852108c21387af114e0a8c7798229007a090c4a18a23145a1c846e18dbf11d20a8437386eb0f12099c134885d10be018443b863f07e61a944c38a4913e123a61518ef30e4208a400380a704d23b5c374874310be3cbc32087251e5a013c47447af85463bcc3908f0f05a63cc445588212339034e1518ef304523c3c78f82d3007a090c4a08a3114261c8406987950f1e47d48ee40d385463bcc1148f0f1e3e0b4c01e8243128228c4481893f148625b43d78ed703f6033477280b705720aec61d830706823ca479984ff0e8e0dd41348811000e3cbc39280d28f5f0a8c77982291e1e0b4c01e82431286288c51689411462284c49f8a4312da1c8405882b905760bcc79888ab23ba0cfc1a08f291dca13fc02f837304d204b437386e90f5e217c2d0864101ce013c79651dd9e623ccc8c88d598f021eaa61dc2a31de63c3c78f82d3007a03040fd8307019a3b9419e88f2819b029409980cc97f30a8c77982291e1e0b4c774803d04862504518899f127e) (ReplayFast.packedGroup 6 0xdcc1bc828d100615aa2bbc3eb04fe0dcc4b78a310aee14fa372c73323ad15ae79788df2321040e787830905463bcc081837306f209fc14688031df63cbc3a78821242a3cc2081c56b07063c3c1208f2906120a8c779896f12d628c452089411216269490c827f051a3bec79782330e9e080426384c311620fa4799827b0676016478380ab020515ae1c18f0f04823ca418480611e320a8c77983b71e6a08042b5896b1482255c4d284c7098622c41f58f331df60cec42e8f068ad73c3c18482a31de60dcc1bc827f051a200c40a8efb1e5e3ccc3a9848d8e4e1dd21c1cf0f04823ca418480611e320a8c779842b08423c1c78f838306760ce47998ee5091a3b5c0b182d5026615ac1468f2f0e9e1b948c888490f2613f42458379107225ac10088b1162229041c089a509911e4e1208f2900c23c642158f0707060cec19c848d02c63c3c1518ef31dae0b5477281330ad60a34797874f0dca3cc438e91910072108478f841f061208a43c9837912de28c44a0824b075a12423c9c2a31de609041c18f2900c23c642158f07067212340b18f0f1dae0b5477281330ad60a34797874f0dca3cc438e80a500720cec11a83090452127c250879304f6105402c83ad0206092c6b7890c8f273cc43a78ed71b823714200840311c23cb42e985ab15de1e4c59548e18e5246c43bc484990722c023c9c8c50d820842372cee51e52018478c842b1e0e08d42108f1f083e37143c782f113a60ae400d827b0802084451e456b9e1e090479480611e3210ac783838306723b942468ed702660a8c779803905aa058c2108f1f045215ac123871d1e620bc457a456b9e1e090479480611e3210ac783838306723b942468ed7026602941518ef300720b5419d8f3308423c7c184893f1282290c518896d12060ddc0678803232220442d0878f05e23cbc39287c4891b090479480611e3210ac783838306720cec11a84211e3e107c78782a31de647f44838f3123221dfc38e82d7091a25045188a130f5a1684177816701d512361208f2900c23c642158f07046a107c8fe84211e3e241c37c86f107060cec2468f0f05463bcc14687931e5d123678782a31de6090479480611e3210ac7838235083e47f479882d70e3a108478f89070efe0e0c19d919105de0c24114856b048a28441d68a4312da0dd427e848c8707090479480611e3210ac783823508423c7c20f8f0f06120a8c77982291df60fac13f83831dca0d04799874704ce25245208a0f127a1b9476b91fd120e3cc43bf871d05ae15aa372c2a31de609fc0308f1904520b5401c9219048e0eb41da83b70e1e1c8c77491d91e690e0e78782a31de63bec13f80611e32090479483eb08423c7c2158f07083e0c2411480f100be0d4c13287951292252c5208a43127a238442492190706241c76b8039014a091c372800e920f08d405882ef0571212611a82a31de60b5490f80b11dad15de37186df045225344bb8267047e0e3221ac94d116228c450f87d884830a8c77984351e0e483c1204435886a0a8c77983371e1e09fc77d4241886a0a8c7798229048228c44ad8f0f04fe3bec1a2834323d109061208977128210d41518ef304523c3c13f828d1df63cbc1a283430e9e3ccc77291bd12c226b450c85771e6247744528f350e4e1e4e41c87748aef018478c82a31de608a42bb8f35076e21041258005007a00e41c88ee91dae109478f850f07aa0bec24b457787fe0a8c7798229084e092c1d692070a1e1052120c977086a018478c82a31de608a43718721047e3cd41208ee902da0e3c1c883e9084a3c7c28783d7082909061518ef30e423cd438e8f310e463cb421a82410dc20c2411480530f2616842e58ed7014e0a844af89f7120e033c787843505463bcc13f813323ca3bea21ac0611e320a8c7798229086a3bec19b834506863c3c7838f331dca0afc3c391bd12b6258451889ad1282286490c83ad076a0edc7748f350ad61c3c39191d88ad7018478c82a31de648641db8f35076a3ba41148247005e01042138f2d1e6246443c984378b421eb221ac30900c23c641518ef30452472478384351e621c743c282cb17f20eb41da83b71dd23cd421b83810a7e28c44ad82a10006001c12388e904c914fe1148941129a091c0008264886f0a8c77982cb0e3a08a46e08dc523a630fc4ad8a41146224f44a68247005e0004020803904d209947968ed70e761d0c1f485150e6619443c985c91e5e14f40d585b9035215dc2b581d3005205c44244435a3923c1c1518ef3241e486c78f8dbf086e10d420f91c91e0e0c240308f1905463bcc1148bf9187e0ed41db8a411dd23cd449e853f084e091a90dd1c91e0e018478c82a31de60ebc1638bf89b7f486c5fc83ad0a1e12425fcd1c91e0e0a8c779921917f224f47728a41069236fc799521ba3923c1c1518ef3241f0afc78751c980c23c641518ef3046a0cfc7878f330e8e47244a48a41141e24f490782d505a60b5c76b8f1f1e6210cc8fe520f9e66018478c82a31de608a490c83ad075e3c7c219850f24363cc48c8871d0f021eb412385a10082483a90dc2f1091d48661518ef30452090c122802f008200f401c871d0e423cb47748ed71e623cd42e58792a3fb1e3c05882f3057147ee1a388f4987330e449f51f58e5a1f2229fc2a31de637046e291f481df08dc29f40eb81d6))) (q (q (ReplayFast.packedGroup 6 0x288636e84e9232d195e0ce865691eb46b426f845108a60e7c47a4a1fa31e00b250cc61f0be92856395825493bb1b744ee4a098cfa1a144eec4cf232d24e64d78938931328e44c4491b9472246a4edca31145526e63f485ee93571b6c26e88bf0d82082a4cfc899112e1c324c7c04b0342008c07649798c72225c4274975865244924b9c6350d9e195a4aec6350cad194e295865292b31c943e149578c6a194a4a6c1730745028636d84f10fd6230a04fc09f002202824a4c7ef0fe61c324a0c72710d924de1ca8450925f1f843f2870c924b1b7426a81c9041524660f58105041124364d7898e92171e3c15b48f794a2293a47ac2b10e1923865248a4690bb0e041e2484993b61e4e52489bc8dd328e44ee46e389c207248cb463f93b6292448c45778e9222f229fc9f9126d140e524892488ff24bc528892288fb06f48cb442783d6082a123c041048d0e86367852b0ca90e36058833b165d0e0e0428949148223da1b9c7570eaa1a1a14fc7950ff1099e44d8265910222fa120c71311121d9a081cb21108e00ac386406184661d5c906400b8466105420186870eae3562002c0611e320a8c77982291b8237147878383000a0af415f82d705aa0b4c7838f311dae3c7c11a878f23fa02c44e9844108920024774803d076a05b40058103049224f45208973072221048fa8f34820737146e08f0f05463bcc00282d71e620afc78382d31e3e0af411a878f13a60b5476b91fd0882112438787c880173c3c1518ef3000a0b5c798828d1e5e0af46e28dc1057e3c1c1698f1f046a1e3c4e982d51dae47f422084490e4a1f22004c04b01d900161c18f0f0612018478c82a31de608a4081826500123bec0028f2f051a486449e8a4112ae25cc12083910016311c1c6424184ca3c3c1518ef3000a3cbc1469219128228c4509893f148625b449e8a41143625cc4ab80091df60e0c1208f290612018478c82290dd61ba414f8f0706763ccc40887d906ea129c8e184271dd1001613282a31de608a41b980050e1e1ca412580411e590016132837307060e84774826700c23c641518ef3045211f41c8800504961c8c3908f2d1e6a0f74372447d80c23c6441f88411e6a10de1ee886684cf3c3c081826506e648641b882671e3e002477d812d06120a8c779822912f2288c50a895d084e1b84125802f000600e431f8ed71e0e02c4072833b05e63ccc3c08f30884f09940048efb020604b41c18f0f06120a8c7798229053e3c1c19c8ee502663b5c02580b101ca039c17985a11e621c743d643a19e1e040c132837324320dc40048efb0e9e0e0c1208f290612018478c82a31de608a401e816d1ac2092c79886df0dc21b8c1c8897914461dd4510882d07423cca1b9c26500123bec1208f291e1e099c78f84ff0e9e08cc081812d07060c240308f1905463bcc114893d12822904518895712e6267c23e847f06e6109c774816d03f6470c1c88ed707d220fc375827b053e004400d80211e0e0394154870c884f099c78f838304ca09047948f0f09fe2504518899f08fe0dcc4a289f71372002477d874f05463bcc45488a71e623cd421383dd0dca21bc3bc8f2d0c7a154428987230a4d0e36783833911e90dce392872723f23cc2133c0611e32099c79a884105463bcc390826500123bec3a7823302060e0c78785030e9e018478c82a31de608a46e08dc507d21004201838d11c225e47968a2300820dca133c26500123bec3a783d70e4e1dd413280091df608cc0818f0f04823ca46e28149027a3b5c772834700da3ccc41c827b11620bec20188c3190509960818f0f04ca3bec119826707d210dc3a7850384f601b447a443780c23c641518ef3075e3c7c081812d07063c3c1208f29061208a4797828d0e2e140c4b7896b146229044a08957048e00bc0018039188e3b5c78382ef072702c4072426784ca3bec0308f1905463bcc1d78f1f076e3cd41da8ee9075a0e0c78783090452099c213872d086e3cbc1468717048e24f44a28a4113ee255c4b989b90dca219c4378f2d0e0220fc31e8513072614a400585a1188e1f241788f068a07141490044378e5a109c1c18f0f04823ca418482a31de61d3c3ba87790dca21bc41685511e5a18f42828f330a261c8c4588527098a26ec4d689aa84cf099477d80611e320a8c77983b71e6a040c78782670e9e1c9c3ba91fb1071099e1518ef31e621c740308f19076e3cd41da8ee907063c3c1148f2f051a20741338a31128225dc5048247005e001402083931e5a1ba428a87330ca247843b442679e1e3cc4797881d05463bcc14682411e520c244b7850506e909960308f1905463bcc1db8f3507063c3c1208f29061208a41f5827f04ca3cbc38b87430a7e099c51889491296284c5208a43127a25d412380050082109c1c98f2d1e621bac905881d086d09960308f1904823ca41f582a31de60ebc78f83b71e6a0ed477483ad020604b478783091b823714393850504ca3cc443788670c9e21140a48ed705f6012c8c780e484cb09fc38e88210a7e0dd4518896e82073c3c1208f290a06040a004cf0f05463bcc13f80611e32090479483eb07060c241149219127a29044a4897304ca00241c5456b890224f21b9c9430495040e1c18f0f04823ca418480611e320a8c779822902063b942bb8efb068e0ce47998f070f0e0a7c4ac8a4312da) (ReplayFast.packedGroup 6 0x27b2929c6710d0a077a928c625107914e6027853891bb2374507524f8d7e1752926c7330a79492e2a18a50a493043c01652478422045e08b811b005922ce03688b2873f0e7c42752458e6e476a921c1010405490634085f6a47f13bc105523d809e14ea91dc6850415489e30d9226a4731b1c0c1885b0c8d48de35e85d6a46b220427788c4a46701dc2c45231938e24a2917c4e9245548b600e81a0a457226c45f5229939e24d28dac0490086174a334c04b01c9159e33491b50acd212601181a08ad315a442486428f232bbc45e45ed8f2217b42cf52278a8a17c2912c5990ba147fe2a185e0a3f3012429c51f38e5a1f0a8e9c0ad01d9295e02780ec8bbf295c2ef49df938e277a8e4c6c50a3a47e432251c7838600b28e1c6bf0bed466605f802c90df1ccc29d486990de1bcc4344f2da31630e41be4ef58e2e462a6e1c1c302f1358647589f28ad715ac1c74c7d910222fa63cc7290a752e7e05880ec921f23744874aeb8f2a0ae252cc0550e6e096a528c58f0bbd292602280490ca9290e03486869483014432c4a39a392474a4cec71f18f919963488664845b08b44ce4a3790f23cb2081c237020528c618691fe9373186c4dc4a198db22862123c723048d289e11a8b9e944b08d48f9439b8e220e6a511c22b1b85286e38d8c788bb308d42ec4a11850a3bd2117c22f238528361448aea93f308b48e349af84523582459c23323310e3e117838e872308bc1c8438b845e0e2a134c22b04d109b6115826c854308b415045258a261492293c5130a4d14a628985288c9318cc324424584520912125c2290495178636985e08c8f18cc32346438c66190a101c6d704051b5636a88b28bcf1b4c2f345e58da617922efc6d30bbd178e36985e2849308a412442438452090a4cdc9af1335260e4d7898293df27e44f749e793f2279a495c9f9125527064fc89c091c728c447149119462244247cca3111f127c652189f09367290c4d9493f948624fa500ca431421271e51389c692ab289c4aa49e9947227a24feca39146d25fe51c897e93d729244f549c5949227124beca4912f9258e524896293db29444f6499194a226424d6c9ad144927de4d68a0c937726b44dd49d793ee275a49dc9f7127523ee4fb88fa93f7288c52c49a79446269a489ca2312251bb652086ec91bb290446e49f59482286a4d2ca4113491bb64fd86ec93e7280437649f193fa1bb2352c9f30d4927be4fa86a493db27bc35249eb93e21a92334c9eb0cd127a64f4866893cf27b433448e793ce19a2007c8e7001d238e471800ea4471d0c135c22b04d50fee1e7884702ea0fec1d346538d2a1b3c3295221837a082a2bbc6db0aed478634c91e0884f1b74213494d846e25323e5c03f0f9546f611691bc992708cc649438d846a0e32479c23511e546be11a91aea3471b6c8d151a1846e46823ffc2350ffd096e118825a84b308c412c45378a2a14da29ec5150a79213e31c884e93a708d44e941798c7605e212ac23104a9095e118825684a708c4129427b846609ea13ec23304f90ace11a82b284f308cc13c4277846609da13ac23304e9196e31a865a8cab18d432a46598c6a19622cfc5190b3d14e628a85388a77145429d45f18db217c22a7c5170a9d0aee11a82ba856b08d415a42b9846a0ae215bc235056d17ce36c85f28bdf1b642f745f58db217d22fbc6d90bed231636d88c4917b1b6c45e48c18db623021d4c23707510eae11b83aa874f08dc1d343a3846e0e8a1d2c2370749463611b918c841f1b7410742098dba0822105c6dd041522fe36d88be91871b6c461497990f625e28fec23523f9357611a8d5ca3371b748cd521f8376077a108c6dd042148762a38686a4371b8c20952198222483e0f684e5041b1b74106520d80860262905c07703a1481e0d983f48aef21fc2bb52018e961de2740ced51ed20a247ce49198dba2462514c5710d0d26d63208e808f271eb451489b48acb150c2d685650f2627128fdc72b0eed47e64248562a3d31a4c42a8dc51ab3356444551e5820a042c0164dc58d261b346e24a1584622852496c9af12593cce3138f32a3c306f404b81dea3bb13c47874977946225da8ecc893096628aa8ebc1bd0dba04440b38209011a02440f491aaa3a71b6c3f488bd11821a0444084f3022a2862132c6dd09de09928e4c6dd0fd2044c45e8681143146c606f802c8c8b18cc32251978a86159a475c00f13ee23aa8cac7250e19464604b862702cd099e36d82669e6b077c0e08414937315144dc4f338d32025c0b48167015a03b4027804b0b0a3cc634181de923b46d448e49e193f227824e4ca5113913cbe02180e4921708d44854f2d897a3bca787c6db1e1d3ca6319868b0312216436486468ca718d432943a18c6a0e8278cc7650d1e01fc2a186030acd3c3e3f588c088fb13a436d847c9e0f1b7423e4efb8dba465a779c25f07e93ba630d91a492d3289c4b446578c6a195a6e2c63303023712772c6ad0d5e114276bc6331b8b215432346e38dba1b8a133c4e304cd37061ea841c9b7f17ac0934d598eda28d2641c091011a00b2623c4b1187f079c5fcc3f3165f10b4595c987132729244c94b01808603a24c2ca5113092bd63f78aee93cb29444f2866895df21ec43f870c94af295c4e7ca27139d293e31285d4948f21dc8ca4a3d86164442515c381233d)) (q (ReplayFast.packedGroup 6 0x72426a820ea75321dc3b2888aa74f1a5c048819b03bd4e967c1905705c6448a9d1c2b5057602c4183537580921ca42bc853aa6df0bac02680eca5f30bb49b0508d98624be45ee4ef7846a08cc11b936f21ca423418990d097932f243b08b7e8ebf2e0c3af8b7e989f313c3af8c489dd73bdc146828705223baa77bd375051e0a0c77b5375a6ea3bba9d0d06505be3e3a9cfc73507b621aa9ced39d21e641dc15f9120a73b4e7416082d320994e7682f82c721b54e6e3ca9288a7334e6483b8f9d05aa44829ccd3991f160b4c7ae539985be0b6482f53978fd218ac41e5395808a02723f7c87f04ee09ec3f7938ea7270a0c1439056a72320b490a538f803e0084577538da71a4e3c83f82db20e14e3e16982d722b14e3682c912905c2446a9c5c73104ad4e2619d8276a70f1cd412a498390b2260a640cc81070232229c2c795120d4e0e16e90fc93073ca40c489e313060f1a9c0d05321120b14832537f9ec6422416e9064a6fb329414b8cd8a6f71e5415a5379842a302a9bbc2c520654dd61449034a6e733e469c83811a3941168229373222e0afc8365373858a0b2c82a5371804606a2822d0eb21a20b5c822536fa6de0c3418f9098a6df444418590a8a6db463c99880e4a6d7255c0d45369a6d23d5415f8f80a6d30b241619054a6cf3dcc86882d520894d9696b81130ff54d8e42c8d58a6c31cc412a535f809606a29aec6cb019607f2459c75311651d2e3a58884a6b72304461887f133d4d6626e91e48d3f1a7c4f44119823a04640165357809e4d5605680e6a6a720f42f58834a6a3014432d534f80a2015432a534d8dee005c38481a110ce25729a5c6f10ff54d2613e887f0ea623129a3c7f523454d1642393438e5a219a029c95700a625729a0c3a5109a212c45f533f90ce1ccc32a405380a6068299ec7eb11862304338887f0d5a19544ae8733133d4cee34181c70be24ce62ce802ca66f1a541d05335856e1e543c78838a6671374288532b89ba4caa998c04b009e19522efc7d50a86163c2ef86d4a3cb4c348f2532f9e02073c80251e5a3ca46aa996c8c719f546ae986820f041a071c8d5532b99f6231c67e532995de230a993c107021a00b2950c04d25414c9625d8fe8a64702b40925321933e2bd645f8af511814c7e30d87e910754c7644d84d1117d47263b489c593ee251a4dec5432392158c4de89c503ea16b298dc6bd0b9d4c660b3815f0b7e189c29c531783da083298ac4bd19494c4e33986830b114c462a6810f0be14c3e16b9048a61b07a40e1820aa4df49bc292530b8c4e05a2984c4d10a214c1e5ef9305918e2f826e1c1e91b854c0e0f3846511224b6a980c4b1036e291c0f392ff931a14fc10152fd8386277297dcb6d118e2daa486cf29121a291a97cc21316d14bde10f8b36a5eb30d4979c8c718654bc642c8f290312118c1c089e0a5df1da404292ed91f6282a504c89b141222fa975c5eb0c594ba602180e68bc7163c2f152e7966a233459d52e5843e2cc2971c6bd1181471e0e391c6a5c3133c96fc4870a214b76088820ca5b70e042588b2f148d4b662678510a5af1364088820ea5ab19c433989aaa5a71abc35684dd24764b4626e88bea59f136410752cd8ce222fa965c7eb10694b2643b91e88acf1b4c2a185669ab31a2c6ac8646948f06dc52352c78a7e2632962c1010bcb179410152c390b640b2523c4b1148d4b0632389e193c20f1295fcf8f0592438295ec9e110b94aee42b885519e14ae669d88c71a794ade68f88c71a413f1e18c831b06263f1a95ad0e11112436a957d2af256e4ad486982df1ee14ade15f82d505a63dd295ac2c705923e0a957d2af20ae3d4c1669042a55f4abc7a882d9208d4ace15f82d705a643d2958c2c70596448a957c2c305823d5a956c2bf05aa3dfa955d1271f1e0b348704ca98e6a096a51fca3f1952130425b8c0c99532ffc25c8ca8947f279425984bf1801279625d84af097a30722abcb6d186a086459d45538c66154c4ec89e30eda27944768a3503a2155c445465f80a6476a324c11502cd154e319865f0c924aac0e8891711da279451f8552a55715542af89e51466222a954c6c50c8d15ee2bd856d0d0d4a9e3a6874b0d0d4a96346868916b94a8e1c08b16a5431cc4950490d921a278a950c2f904b54a7e67b88cd19f94a7636e86db09f54a6694c8b368c8b14743224b1590b22c5294dc87310ee348294ccb69043230c294bcd8b118e363a94ac013056d3a365b582191865277e28e89de9d0b3a347578e25076e3a12746d2951d1a0ef4710529587660ebc71b529385e6242a948c4cd054a114a4f0c9e113012176232885c965706cc1f9c381096621e48ec8b2b07e547168e2896c83571fac46141a5835600540d2528f8c4a058a946c0b70059289605b8a24a5171e5419d82b6a3cf1e3c8f345e5a4521792944c0b1056d4a1e30b85f2a50b1344941c7eb2345154e2a9888aa5031fa42f7527f8d0a0842137c26f005949f64cf88bca4f71cb493cc78b0e1927ce4f98a2d0a4949de1a387faa4eb135c4cf88bea4e7004413d527191a63272937c9bb128d49b6397853aa4d721dc4455269a36e222a933c1eb02320822932c54f0d0d277e36285ad13be190a931c89113d9498637d8866a4bf16642eb525d908a219a92dc0ad01c9496644d88c4a4af15142f752558b1e) (q (ReplayFast.packedGroup 6 0x140625685011bf21d3c20582768a030a446d3840b283912b6036840b04e9108e6fe88f1095a2e64198850117fe108c649874f0ea620ec0ad8c0109fe0e2c18d93c2980336f41488eb097ff2ffc72d93f3061632ea5ffc4ff06260e2a211c6b50d66114c71d84231c85140619884ad1bfa4f0405b93ef28262c1a211c42309531404192c4a90649140636d86dd0716305c2608d2c866312b45cc8e750db21b6ca07850119760cc470a8e50866337f4a098331280e39fa5cccdfd0db61b7427b8c4305564f049f7941316172c1c71e8db50502387a583cb0704fe0a146d64b079b5e0a2c70b44ad845e12b462186dd0db613e41178df11bfa0ffc6f5941304fe37a2478c22f0db21b740938df10a1237f411786dd0db2049c6f88cbb06ba0d7c58d44ad9be237dc27f84ad07160c4c60e93d31bd50e2e36d86dd197e32cc1ca838a895b37dc35a86b31bde114c1868cb2894f1b6c2538d990db6235c6a944a79192232c6a644a1961612843e78cc289431b6436e8b07180e03e4662449f8f021eb21c5c38b1806129c5ff438b895a12fc65543258db61b741928cb9095a3002192c6db0dba127c2508c08845f08bc35a86b31732114c192838b11e239d21c5c22f17320c9435a86b308a60e2c478c26d084b1b6c36e8a3f18124f6c658438b845e37f4747838b1c8609fc71383db08490e2e1178b991cb63a3c6fe82bd11e23ad48de895b12ee0e2c212c8a71d710e2e1d683db1c4e0f741e7828d0516383c743941f02da10941f4838a91e33a3c6fe86d90db6501c4788eb311560f6c75c4325864a0c641878e5a864b39d41928e50973308bc0788dfd2826501c60e850a926f232c669450b8db6334c4638cce84db102c1ca826d1cea39cc2808cb2872b1ad4359893684db32ec28293f2845f37f436d86dd173213e427b8c4307d2107c1ca83ff282650149e8940d045e38f4724850b063a32ea117c22f062a142c65d422f80be0eb47378e7f28060cbc3a383dd04da38244a591b9045d50367128e7304fe3902a04ce471156392a760cec111563b1a9f8c06704f12e66a0c940d1bfa1b6c36e840b082213eca0d82ab27e20f745cc8e731c1242340fb930497332e64949942104fe0a34145941f2811508671288a91c612e6636d86dd284237547128b991c69508636d86dd04fe0a34145941f1c9239046ec8b99863a07e484688c71731507e13b82750e9e019c6e453f19d96500c18e93f0a83b019c13a541b8d6a1acc17e8455079e500c07893e327e31b6c36e908d118e334a765cea7114e3b2a9f1d3e327e1506635a86b30db61b74a09941788160f2c22a84fa845b1094116541385da504aa0ac06728231d3c13c4eafa8223abc4528ea2a827504c75188a507b63abaa09c3db282322a44538ec8a81f22a473e540d9bfa1ad435986db0dba102c27d940707960f6c22a82ed27a24f4ca04940b050e500ea018e72a8173a6c4538ec6a81339044548e46a80f501c17f93d127a65012a03c6d90db64f644789405a80a501c70b828d1c89501e143827f1c5d501670f8e7b050638f2a01c8a71d052fce63a88c718e52fae5f98beaa7f3385c18b8e34a58704046364bf38db21b7407d80f717e5385618f92c311e238f26fece1527fd342e47493de983b3074685831b0661342e9fc8e74983b37f475a83191cfd305636e8c20981b088c578421d843a085c57044a58dba129425684a709423032252c6db0dba1294685849f1829129636d86dd0936129460e540180421c329ffcc5d0dba2fd410b8b80a7fb12fc2598c1699671b6c36e8cb3180612e465f53c186724f02663c05d198d4fee2588d2c86630c24198832d1be24f0471e53f986120c7418b8df72782390a255c4b5096e309a254c6db0dba12ac254849d183909ae02e826aa7ef1b6c46793f591aa367a9f9c50b1d1d4fc6735830f1bf94f2e36c86dd015a4f2a9f7c6d90dba4fb6031812aa7d71e1c15053cb82ae4f2a9f4c06302494f9e40893e58e7a1da29f1c6d90dba0c241888317063a38ec6f7806d015a04aa328c6510cbd4f861ff84f8a7bf017c1978cc698871b6c36e8c4309f14f76033802ca7b712c465c53d98e921b6436d878b105a1fda9ebc57f0c55331e3a382689887310c27b4b0b8db21b6c36e8c09198e03e45854a3f8db61b7451f53d58f6e1c3270ac4111c294f4e36c86db0f2a1d4c40053d18db21b6c3ca874910014f3e05b87fe98871ad4359839508a92fae36c86dd17d603e462153cd8ed227dc4a953cb80c6048a70ace15278f4f1c5c053c997ea2d3c10c8afaa78f084c5a74e158dba2fd2709ce151156384a9e2c75319254f0636c86dd27814f0e18486d90dba0c3418c8e6b1bfa4f0605b806d02554b0e73a8e51064e39fa1f8c18925850fbe1f8866707dd4efe05b8339056d4ef6019918aa7771c749db93b99dba1eb28e4c73d2391471605391c4a3931c5c8e493b6a4ef1e2c3a9882f0bd649da9dbc03923154ed62ba91c0a38b1e1c1888377238a0a829d9c341056d310662080ce8dbf1b7c37387ac91fb26ec47e53b1814e0c2c15052dd89b24b72203c685117a22fc3a98345080e09f29d7c847074d4d56021815726a9356e2fe86011ab54eb629985cea05f15e439480490a793bd615e9013204640bc17b82fb1fee3d2401c828d1de902d60b880b500594d260369348a757) (ReplayFast.packedGroup 6 0x4a441d68e2f1d363ac41ec8c271c220bb417c8c08981f12ac1d0841108160f8c1178dfd181e08e41468c14984f3b045354c15a80a019c13d87531d861444a058815066e365c17e883b0086057404c4c0f9bfa0f8c1d0840b04720a3460a827f0956104436e84a91c96229c6078c1d9866306e1098b6a982b50342548e9a89570e8420583e31bfa0f6c60a8e73281a389425484aa982b37f41d0840b07b60f7460a8c1703ee303a60bcdff04fe0a3470084a91c21303e1d084110dba303a60ac3dd0742104436e8c139c1207dc607d08d17be1b6c9824c099cc628c46f14c07829207e45704c03915629aa600c57f013529ae36d86dd14d6342469f84bf183529ae36d86dd14d6349c2588c3694d712e42598c1294d3384c35386b10a2a175c5358ec91bce3af42d581fb14d129ae28a88ab1bca3aec0fd864114d52e665798c20874312b41d08d4f0db6231c6a94b3f982a2efc579c21316b528fe37e82730059279670f8db5051e39ea478ce25114e38da2c6d3d909ee0d3c2b5c74f04f5142e33d866d0e9e20cc2c2877889ef019c031834e895b1b6c9fb83a111963672255c28d1d3509be153826e87c7122c24483e30a0e1b6c60a8d53097234a2252c6db0dba129425593fd27f6309a255c4a50db61b746078d110972340a212c3c908110f8e24584ab084a142c6ef82fb1cfa12b42128ddf05de394417d8e7d07a6387c1178dfd057a0eb427b8e8306860d141f18df11cfe382447891bc8a1712ac1e984890dba1b6c24584f51bfa15ac2c6850a91e3256c6b789ae8b1b37f413f842509121b7436d848b09ea0ffc6ec84ad05f6391a2b5c4ab084a0f4c2458dd505f638c425684ab07a6122424586dd0db613d42858dfc884b0f4c24486dd0db6122c27a8dfd084a142e1ff84f68a0307d4066442587a6122436e86db091613d41f48dfd057a0eb41ea83c907fe50142808e1f1c1239bc01c87210849140642886a70cda25742458dfd057a0eb4583902f0a0200e4390827f049638fc700893d108205b4240838e8a032144353866d12ba37fc714850d03ea19045de44f787ae38dc741827f1c9512b645283a0895712ac1e98e26895737f415e83ad07aa0f241eb8e0f1d0e3ae401e884102da1c84125893d09020e3c1f48e75051a09fc1458eb11c8636f4254c74f094f019c13d426d8f0a0a82117c22f091612246fe82bd075a0f4c1ea83c907ae09b465d86dd180a085c5c8426d8dba1b6c27b826d07d2108c7138eb91c1e3a1c390803d084b21040b6856b0495108e36e83250846130425b8c1688471b6c36e8c27096a34b2136c6dd0db613dc13689e5147e0c94688426d9c4e3ae47078e870e4200f4420816d049624f4240838f04be390c1558275144e3ad40368e5b065237da117cdfd0d6a1acc117826d084a108c254835f06c20f2c25582ab04ee09d4253874f00da019c600929d08aa0bac176815f106a2cfa255c42507b212a4211822f1bfa347c12f8e411c0207dc5ef44a786360aac9e144238816108a212c26d1bfa0e2c583842504fe501c72484a7095308bc66844a7863a0c446f585011c7510966fe826d0716501c11793f919a10e2e1c5827704ea1d3c03384251c5e12861488dac884b0a34145941e8717102c1ff83950716389c146828b1d6250546de426d84da108e11783a19aa24fdc6cd438b8db61b7419284a909560e2a136c26d081608bc6fe8e7f055638f468f825f19a10aae3a9827684db102c1178dfd0f9a09b468f8cd10556097c7288e3d04ee09d43a780671cf620d46da82ed051e387a155c329064612b471e426d881609b4155880d100e204c73d8e7d1cf21dec39292150c460cc637c87c085571b6c6cc82ab0faa3332155c6d91afd09b636c86dd024e37c4136832f1c7a09dc13a874f00ce39ec6da880d026e1634579426d8db21282117cdfd045e09b421182ab066212b4478866d2806503c3bd872707ba485437c86fb0f820e8443242ab845e37f415584ad084a129ca0c8b0727964fbc05b82fc8a0302dc9f744a7884a37f411782ab095a37ac13f94191bd110966fe822f04da0aac25686d90db6108c3fe86b50d66102c28084a71bd63f1c13f84251bd20f2c22845018db21b6c3fe8e430a163ad2253cdfd045e09b415584ad0db21b6c21187fd18060aac6fe822f095a102c35a86b3084a114422980b727de0f2c58342ab84da108c253426d845e37d47398c0717323a3c155850104d9301e739822f1bea37f420582ab283250345ffc06d04e90aae6fe86b50d663a3c280842508a2114c15583cb27824fbc583450186260c3472093c11cad108e1178dfd0d6a1acc21184ad0a022ffc6f5827f1bd2102c1e594191bee1144189842497ff14046fe822f084612b435a86b317fe5014603840b079650642288c01084a0c4c6d782911c89301e6fe9405049e093436e86d9024e4f2c9f7806302b602dc18187bd0cf61a9c336841107b60f6404e895d23b6160a5ffc6dd08461ad435986db17fe4f2c9f780b705fa505c2884c0386260c6c7244bff9bfa08bc21184ad0a022c1c1d686b50d66102c1e583db07b2504c757845527b20be494e8ecb0a1638ec7218e0114623762285c3170a1514066fe822f084612b471e8bff1b6a0a042808e1e97ff08bc6f893cb27de02dc28082fc91e35014280c3db280512b628084ad1be1))))) (q (q (q (ReplayFast.packedGroup 6 0x2d42252d1fd06a10e5653e839505a60b8473e43959c3e0b6c718438ba7fe13d41ca84ad197e19fc3368b3f0956077c60b838b281a07dc5df438b800a12b46458cbf0f9e19ec59f866d0cfe12ac0ef815d181202349e58043072a129460a93ff09ea310c36c838b04f61d4c51f80b1197229dc65844ab83ae4ffc00284ad191632fc1ca84a516160f3425547cf800a12b464584f527fe0da458d44f5800a12b46458cbf0cf60eb436c86db1ce6387c16382e11ca239f40589293061213d419b833d067e38f46f88e7f0e8e017c5568db5161600cc6308c5b04d21f3c2ee894b18be302449f883304921c5c73d4aad800a12b46458cbf0cf6387c73982c71ca202c41708e7d252613d419f8e7f067a37c436c86dd155a2fc462d80f90bba2be40ae8c08955b00142568c8b197e19ec70f8e73058e394405882e11cfa4a4c27a833f1cfe0cf46f883370db250145568c090b8a05749eb4aad895a1b6453bc5dd1a8913d600284ad191632fc33d8e1f1ce60b1c72880b1072a129462186b50d661144662839914ee13d459f867f0cda320c1e681de89eb00142568c8b197e0e5425286b30d6a114433d8e1f1ce60b1c72880b109e92396027872f11c913d62568005191632fc27a867b0cfe19b41e68f2f03bd0e5600284ad191632fc33d8aad1ce6387c16382e11ca20e5473e4aad800a12b46458cbf0cf62ab471282c105b6386c1ca8e30955b00142568c8b197e19ec16982bf14fa395c1cac0b1252647f426f8394952b18246a044f58dba308458d821916b5129636d86dd09ea12946624a778db61b745568a77097e2a52662ce271d1e0b4c73a4c09981238aa661c7e70fc61c3265fc005095a0f6c65f82570e623abc6a84cbf87b212b4023867f0cda077c59f4cb1996237ba65ccea71cd60b1c71a4cb19bea0b1c16782cd1bd237ec5358dce99570044009812a94d30acc15a801314d13236058929298871ad43598237046a115261bc79b0e19309e70f8e7d05963942506c22b1419305635a867f073205e2609c0670131279633f866d03bd128625089e4981f1be415b44ab8d6a1acc36d86dd08a211541ff84aa981339e41698e96980f05740724c03846a0ae4381802c963f0afc7124b07802e03b253ecea31ce60b5c7124a6b809a4e2a534c6f104ad299e05882b294631cac0268256895b13f4256490184422d2a478c3ff0f8b1d3c13b439190820e4233dc67b1bbe37841698dd48cf719ec70f82d91c4919ee16a82df1ce5193639387788b1b2a0453f8c828a1714742fd85ac89f31cac1f144ab866e13e21f1c04704ad08be37c87c4845b0b0c8e241f98b563232002c3e3074214446fe800507b607e41168b070742102c250874f04f601b400d80110e4e1dd41f1822f066e0bfc17e87bd1066059c073422d800a0f741d0841107c61b746098e72800b0f8c1d08411000a500c518400583f20e841f1822f1bfa12ac00282fd160e041e19b8510800b12ac0fc83a108160f8c1178dfd0d6a1acc33e867f0d4e19b4118824d049e0f2c1ec884f02f225740838dbb050a0a447208e9b05521d3c0028302820f1ad435384ab07c60f64336895d0cfe0f2c0bc867d0d66213c127824d046208e40fc83a10822102c11783091bfa0eb411682a9060600143a78a69147e0d0c0838c090522301c6d240058db219ec336827b004201b438687b50f6e48548ed858902be18a458f800505223afa154c2a9054e28fc285422d89fa08b4176858d050a5024518458d9b9a372c4558a30845b16341428da51b6636dc1168da88b1b38ec6ec8e3f045a3802255c4ab07c63abc480450ba80209ea255c1f90742102c6fe86b30cfa1a9c33682f9160e08cc250874f0e4a09ec3ba80110042142c3da87bd0e1a476c42783cd12b912862508dc9051638ba250c28d094107e61d08411146212ac0fc83e3280507e625583a10822102c35a83e3045e19fc607864d12023abc47893d905f208c412683cb07b20bb40bc858d09ee0264083802d14de07e470681f51bc107e60fc81f71ba124061d08411146119361d08411146212ac1d0864d14ce102c033827b045e0d0c4808c0f07c63abc47883d914d308cc11786b50d6219fc12683cb05f205e405f8a3e94cf0f8c1d084111bfa1b748468a3128160a1c4448e4a94632f7c36e8c1c92030f8c35983a1082208bc6fe867b0cfa1b7411a82a9066e0cfca028759049e0f2c176884f1d5e1c345338a73042629f2326cc0f09560e84208840b045e37f435a867f18120a1c518864d1c4e24047214a318742104420583e3045e1ad433f8e251c822406118824d07960f64033817904f630541538a3e8c9b303c25583a108161acc35a83e3045e4a4432693cb12020d2c1a8806712ef1d4c13d490185d60bcc71b8c031c6119366fe84ab181e302414383a1081613f41f1822f06120af45188235054e29a4a028dd500ce4f0419d827b1bd238d437e813310220de44b7896d12ee240453583cd182e00dc3264a6b9c6e0eb41f38e21008a2104210802d02d60e42534c22f054e08d425583a108161acc35a83e3252219fc353866d049a0f2c1ec82ed12ba05e4535940914d24f72518c3a10822102c1f1822f075a1ad433f82fd046209341e583d902f230547008dd9146238ea60ac06704f602643a98a3f020e0d42604c3a108161acc35a83e3045e) (ReplayFast.packedGroup 6 0x18562ca861524ad50fe44084d711854a062ca8617250150f63b88582a877187c9404a1f8cf206fc50f54398f9a0d3aa1bc979125d50d697f8ef2a867005c01481a0a863463c076542f9b4e22fa199c969066550b639791daa857317411d8cdea85300cc38e8248a84f01440d45425867a055c17e5423935a254a437c65510de257250eca0114390e660ca8398a843057c0b4861d0255507e152834aa7871a640cd93c2a83708dc1198408a833057c0b480f10bf21782a0bc285198d4ece31193b2a82b1ef418354138e521dd2a07c0c103f9502e036827aa813383c0164ef3836e12ec77951978e5e1cb44ab491d83a224748cb540787aa0f5c4ae5403836e080aa00c78f13a54ffe0318164a7fb25fc4ca46638cc6080a9fdc06300594fe634c86230b154fde06e8de6a7e737a49f7c6270b094f8e0f381b7164e26144c8820307ea10bc078825d052a0d3a9eec62502d14f6e15282fc873307bc1cc53d98b7e14e29ebc08d1c2205929e9c6250ba52186299865a909f218442753d18c4a05924f7c9ef13314f2e0368120a78714c45249331269e015a9e0c6811179492e2fd924a9d671b1c75953bba6062eb29d9c0e102d14ec62cb82b10f354e5e0568168a72321a435e86ad24ba14cc39685cea71711b45dd51ed8caa47b44ae53898c4e20f29c1c2a50601086e10d8b46a703147434586c50c85487699c92bb19f5220e441921ca6df0bac72544e39102138c92c45378e5e14da2a2c5450c3a379a99cc3ad257621646c6530b8f32167a941c5ff0b59457e33189ea9b27457c2d58f9a9947215c42a8ca29a03139c9414cf39b2633cc68040d38a2e034a982c72f0e4a160a96dc88109da06aa958c88111794a4e4f589308ee71c943b940898b1e02221c1ca0d00ba0e0a1abcc4506ae30f2948c87f1189498e2bd87789c2b17f40808e14a45317f4080820324523852528c58f139227b43308a509c831fa472052618de21eec15d8300a4931bbc93052458dea1c1c4334d9399e621646c9523f86e609ea91cc6f50dfa1dd2198c6ef0661487e37e8707110a2f22658c6fd0a2e1c0c28c8cb0a42f1bdc37f8774a38b1bbc32f51bd815a459a8dcd3031a31459e0318120a2af025c985515580aa4912898c78f05753f1e41788bc8d4b27a4352479f8de21e7a798c3d91e5f014412c4efd8afe1dea324c61d0c913b5e19e88f29cc70144731466d8cda255a765c17307513b2695392149d8709d413b807106e50db63d3836d018e3e32760c0bd057517b62a485ec9d7f35743614ebd8f1e0ae225fc4bf097212c469044bf9a7a12fc6824ebb90061d846274c798ae631e275ac173079a0e9a759c68b1dad3abe39882589d1f1c9c93087749d0f1bc438088669d07018c04c4c7d89ae31f273fc881118539f633686c29cf71cb4397865a9bcb1b5c6f24e798d161a3c6b14e6fa606315a735c78f0569398e398825a9cb7043c0b34e57822a4692725c0b101d1042608492489c931ba43524e47822a0592722cb330b0d390e39a82589c83187c2f9459b8fd2166a71fc7ed022a17ca4dcc4d70a211e4605b83528b3726e498f86bd0b361dc43c84e3d89a2468a71dc7b50e1938de9cb883484df0d4c13783509c6b019c04d4e2f9b762842715c73510cd33ce42a885719e538a62308e21852e10ba70bca4903bd38563e885e29c27004400981209a9741846de90dc99c7338c42b885519b9338e67188591a952f2628b86370d0d1d7e5e487650ebd384606b80dd0059383e34b8197243d38362fd8bd29c1308745b94e018a9a18a21ccc39902f137fe335867903bd37f69c08dfd05ae0afc8864dfda2860b2c8704dfb9f1e19047a24df99bf20b7416191009bf344c416890d69bef1bc437c877882f306ec0bc4075837e01d26f8c2c3270537be88e91270c8240426f5d15922aa16948ab4de98cde3cc269fc54900e9344604b8d3f1a21379e2c585850e52476a596c0630086026a045c60b0bfa2cb2044c6330d8a27aa000c0890002022a6f2c1e724c5378e0df808f03bd37662728efa9ba3220443d83a69b9f0724275820e9b9b1afc10446458d8a1912112c22515c1372e17193ba9967079c96d4af3842e2bca211c4231965372616193b08fdf22043f74a0989d228226dec2bf2561108e18484229b771d249c84db78ea64e22203c071080d36d6058936e9b67072491f4daf8d1a48e24dcc6db1371091e1148246943700ec50d45d9867617626d6c1bd13b936a62fa85f30a9a4ce26d3c87f10f6267c49788c08bdb18d490b40b98d8602e42f64da583da082269fc6fd0dea1de462187749a5b459c8bb85ab1f45349e28a87070dea1a5c32a8957033a219a658c7f90bed310e3138cb094233bac6218a11207a0a2c77e4d118a2a145c34c85889a1329bc10a8a5c9a0720cc0ae8eeb2739111622286c2998b24b40fe4cbf94ee144265cd3a305fd305e4408c169963145428b8c61812e1a642c24c5f8c3e316e28c85172501310e7758f1120be0a048504c1783821a1a60ac70d167e2b0a604ca63042629ba5f9c4cd0a212cfe4698ac88b3b04242ce85f0963f139c9154af9816e1e549d94aada7c6394473f83291be129f653e8aad1cae0b4c70d4aad85822c7a53ece731c3e0b1c7284a7781624a4c26691fc947f1b6c3e7cbf318ed13d637c87c2895b006c07244ab8426)) (q (ReplayFast.packedGroup 6 0x564a1a858b10721ed4a24447f8c92025c9d98e0f1756030406e80d701a63844211817b033a06fc2078e5b1de61a64a4c92df099a134449486272322162c2c280f100da1dc428d920908fd24a60db94831b0d1fbe3f78350914734546768d772606231c6988d790cbb121c98445ad812e1a6468b858f0b5a16bc28d93ef235116c67798649012e383c5d58e111cb61a64211819d01ba035c06981bf2932103c0bd80c1276617e40b3858b0b0a03c4993806d0a364824297847f88fe334468f8c7517be12eca2e81b703c64bfa23fc5b118a631146268b81036e12ec0f186cd08f2080c23f81fc8b631d6c36b8635161617b495388710eea369c5d68d1719ae34540f186cd08f2163c42b81fd1246249c49489fd138e222c2d8865d114627b26d3cda71af62e44652848708f2215c85c8f27050a449a6d3c1b7097651744c6853f0406231c0f18be1291613446d34ef38c92025c7078bab1c221a64211819d01ba035c06981bf2932103c31a93b31de6526ca2285f902ce161403692091822302c6028c3317ea097c42b90a520820a2c77f5445812e108c34c8ba70c4e46442c2806d241230446058c0518662fd442b825f218d396e30e8e5a9de74b5c9939191174d192634c80971c1e2eac7088423033a037406b80d3037e52640bd93b31de64b5c324932702ce46442fc8c310182366c6c08bdd1aea33e46ca81e30d9a163c23c87a30b5e48c691881fc9de7103c31a80970d32526c6188ef31d8609dc3a784a118e53bce0df80971a7e03c46398d1d1616511466781b709763bcc4c6853f0406078c5ee549b8dba042c7618074a91b3b0c13b874f09412eae04b8e0f27661a648ab815f02d21874208948d264e526c22c84870a1e4794a4f8c31081e104468e809702d218740af80f122ae4ecc0db8baaa93f103c0789435174d5276a438300a937513405b80d329320c1c3c787c10a5e0cc490a8588a9332ccc12c872b0b1150d6a49949110ee525c0f1943511a6361e66884bb1b0d50d66668c71097650d2a4bcbdf292b234c5ed5493836e524666a8d1ea91f02dc15d548d812e1a6429893a7033619647479312971b2e34a4581e31af612ec6c388d3245333dc9808d369b0f365c6c192291aed35ee65a8ca5260633425c6ccad171a12d46824cd591a6346a5d5cbab195e341c25a8b8c97572eac65b8cd5175312c45d44bab89762eac6c38be91af636845d7c1e324512eae69c8ba99122079c797893113264dcc2164ba79866234c6174b8d971a078c6568d171a2a48a468d4b8d97562e345d48baf174e079c914548b97424c045da548998ee2334638548796163b24508435786ae0d741b38c7aa90b13a40f6922b23461a1457c821091fb1c542af800111fa1492a41c8c711a63662a40ceaf0606094aa3fc68b19e151f66738cf8a8f3011ca3ac72b04b14cae0289260a17b234c67d4ce7881e339c995947d18fe335c6d68cd915222a4c0de820b0d821abc2138c4d19f64cb44698cfd19ee50bc3be87bb194a51e4257909d217a0d7c4528b0f217e042ca3a8868a12312bc848547d857a36b4a3dc4950a2151e666b8ca504be313275dc0b70565339e2078ebb19cd51de31d863503513aee03688b31b5a06f436e827b04ea1d3c96b8343023e20ec41a820b0a221aec1b986990c561ef424a4ce7881e22cc0de94770686082c36088c1253d313e75d8c4f0eca339aa3bc06d081e09d270bc6970336385aa3ac6971b5a06f49d3840f005a07a40cb817912ba211c1d25473837a2464104816703d2320a797c1e7036e12c410143e587ca3cbaa38c715141a14944d9894a8a4f1c8c49f89b30a4e092293fd27f060e3b5c17e527f80a23abc12c83030de202dc19e82ba9fa7004c09242df85be3f4a05cc0b924fd51be42a888a8f230ad43c882b88caf1a5c32b546d8f2e0ae299fc6970d9e4cfc4b9546b803609e2721c3db1c8551a614693b6a8cf017c18a8268a74b019c04e42dfa8ce0b7c16982d51f3d0b7ea338f8d05be4e92a33c2e105c60b5c7c14fd3a8ce3f4c7a982e527493f4e16d8fd2a8cf41847af82d920f1519632083c119d5518e1b99264a8c3133426f8416921f1e5c15a418d921e0632a2fc171034121b631a863910d9517643b8ef2a8b7099c44082bb0f2e22f2a2cc6830411515e39287788d471a8c1015455837a083aa29c89b11794ea639392490ef1149e0c185269e1f00c438885ab1d83157c292460d9a8218346a647998f320ada6f1c01b0575007e00f8025024108961108224965b1a3c9d4477d89b63c3a1cec1ef07390e7e43e839e8c8b1a24322444382ae2cb2211c6991bc50c961928422880b1e6476040ef880a0cdc22180ef0efa0aea154c2330551154e3488552a6db18d49b6534d80524d322efc5fb0bbd4cee0e1933a8ad31a242b45275910249d22b2c5fb0ac9514626d8f0f0fd606ac44c88390f722bba920d2411185513e3dc883ca4b3139c92c544d86063abc17e4fd385ba3d5a430c72d10d9096e654886104b53cfe79f81451fa5512e31d8639074d510630c816291eb137ca2088f4a8931dc43b7870c994f21646535447910225cc29986732836267a943c7e9250d511643885ec8b2b175c2e985950c5d0e761ce8178a88716542f949b7922626da138c27106994a1e2ca92868a6b14d432a544184e20d4a92bc9b3140d) (q (ReplayFast.packedGroup 6 0x121c28884d1099a12640ba81291b5a344420784110b620aa404b93b30d32037406b8d590a8a06a421181d30fde04ac31d817123221ff42a4842908aa1acc43485ad1d5e0964395856d186234746c08d7517ba333c6ca81b7175d15b690e94970ada28ec23c8d968b5b521c17f4429855a111c6da859f0da210a22a4d48918e510a636188691d09108e008801d0352108a0bac057090e344420784110b620aa404b93b30d3205d4214842303be06ec1d386f30df61c042d68b3323b60bf49ed8013114510a604b82a90b621044688817502d218740af915700ae121c6d6840f27661a640b9918d0de61bec3ba865f0b1215240d4801300a24f6c095417581ba10a46ac412980ae121c6d6840f08220aa404b93b30d3214446268cd719f233c4a3f8c0b099a134443b86330dae06dc652945d131a279c2a0929f0c4e4fdc8ab40579a2210442d882a900ae03746ac81d3035205c40ba8cf90252302c6738208825310440ba809727660aa402b80dd081e335c67c887728fe04a485e8cf68253335c0db8cf10c66025c34c854519de1b4c31391911bce03c42a08129171905d634c809727660aa420785b11a22015c6ac80dd082206a400e87ef03a605ec06088a102ea1b1496b91e50a1e236c5d58d1d1a724dcc5ee89c7199d236e68a8bcf1a622ea466046c5881e0aa404b93b30d8a35d468a8bcf185634c44868d708d8b015c06e8411055216c46888d59035205ac0bd80972766030445086990a8a103c27e8cc51862347455e8d81158234e49b98d8b17ba25340f3858f0c661b1423188af03fa248c4938b271bca25fc79788db078603fc07e89fb047a003a662c17b018233146168d1917ae34d40f38a470d96118c0fe892b1319331634c8097276603740d4801d0fde05ec2a280d710b21a2c66292a90a2227643b68f0d05de26144e48a351dd6346c935888b069a347c94d87eb19a9356604b86990846077c0dd8e10998b216434592a90eda28d44ec89c9130a1b1404b86990a8a06a400e87ef1a36136c94d8d590eb61d847758cc51d5e4e2268dc12b232233143b0926b1822345c70a8cac998b30bc69b8a471a352eae34c809702ea47840de92d726b206a494d801d02e21fbc104815917561b1442c8d590eb639147754bab9a322f5c69a8cc917530e044e3c46304be429a4a6cd1d1a7236743248bdc914310446378c6918e62e046268c570d8a0624794846303ca33144f14175874625340ba81de897f30c461788cd1869015e04b81690c3a057c07891571a22103c20885b105524ecc34c84bf23c2108c6f481df1bfe494c368867f0376271c02b8b332932094498980130b5a07cca1086f90df61d242cf86c31142136c4614b8d99ae3cbc66c405780ae284413d827506720cc418040578ae624a402b928d0601271e5fa8d8718e512fe04b815f22ae344420784110b620aa49d9869903a612fc08592d7020a1fbc4e3850f23ca488402886bb171a52745d3cc7118e6234c63a4b8d90d20bc415d87ff0de21be43ba8a1118e231cc90e8a3a938f041493f91e500a20bf48988306897f12fc04b841102be49fc28847ef84f647143f7456d9d563c9c8938291050a45cc85c92a704f512fe04b81690c3a057c0789157081e10449d98459138e2e9c25f9493171912fe208840f012e057c078816922ae11644e393b3174e361c154921d0a1e074c4348699021a12fc5d48051293215b4a4892290ec22eac8bd44bf80c209ec3aa8753097d2ea60788d87142215cc5d44d8798a6313469fd30118ad2ea690e886901e224a41808341175252445d5d2290962234c69d4ba9a2fe45f48968f2b22f242fc7d39081100e1e0414285ab1b9512fe46184bf1d6e3ae434349c79862366c68e8ba91a7124a619892149147025ca108dad05751fbe030827b0e9e162237fc0b7289919260db83f28b630aa404b93b30d321bdc37f80170052476c20885ad0352077a2d6c0970d321a0c98993ef0ee90aa62d6919101e20aa41198237157e29fc5368411081e2a4454c85b114f236b40de92d7153e2a2c231838104be3bdc28790a68b6308d411b930103c606dc54f8487089a134424c84cd1596080c54592c7146d16b604b82a9046208cc37f86f714fe1dd450842a99a220aa227dcaa1153a2b0c5648a93260629ea154c0971c1e2eac708840f0846067406e80d701a64ecc34c86491de616c41548bad17be2e845c0930310ae2ed423f8b91292e097c31391910b0a01b490490c688ff121c5f942a99de6078c04b93b31c1e2eac06080dd01ae034c708842302f606742078e5b0c9216c445186cb0552347c66b85ad08f248c2154cef3036e025c9d98bab0182383c708842302f6067420786491cb6228c36581e308fe13ec1548d7b0976144422c81fd12462c9c4c2820328ba4b0a154c09727662eac0608e0f1c22108c0bd819d037e103c3248ef301ba035c0698e5b0b62228c0f1847f09f606dc43b86cb0d324c9c8c8807504ba24a436d85ed055214bc2c4872712ae1ab428888c108b21f340fe8923130a27241fa82010962178c69942a990f60aa43f74929836e24a227dc0971c1e2eac7088423033a3bcc0db864901ba13ec99384db232224a695c9483253e0fcc6cf44fb812e383c70881bf03fe396c20780dd01ae034c31a93b30d324a7427d85ed1d8622ec43d8d3f01e2) (ReplayFast.packedGroup 6 0x321ca4e84af213932265c58c3d12363214a3f8c890a1e133c9b18411043e2d42644cc8518f6327c25e8c3d06be097c541949d2139028626e877d01421b0491d4b2f965e0fba640c27705561d5446144ab89562e2a63fc0f101ee040457f8c950fd2390450c86bd2781311e6238c87260631fa623c1b71912320462344aba8fe40eca459271192e2a1454184ab1932136c99e8d010a220f5424a44ab92363214a45947f280e134426e8bfb19363274643930318fe1044255540795062a1481d8c970c6a522c36d891b190a49c4a3f8c3d280e31ec12f948716a2104434b8ec317f612ec64d8c9d18fe326485d930310ae321c85f889b0e4e50baa03d03b192e522ca3f92d325aa526ca038510a93f083c10686850d824b42a4ec27717fe09d437e80112355526ea3f948b141251eaa4cc381292712bc854536398fe327c6438c7b26c647641c0825f28e726544c483eea6c71264288503ba8fe246c6428c9d26c640ec5a85363a592326a81dc411190a326c43b8daf18fd3ef637d87789b5f0624364936292d306b496b463f8c7e074248dd473191649c4a458c9d1102135c45f86c1111a1ab473f87cd04ce103c2058c3d1b66326c63f8b511932321c5fd869325b61fa423281af03ce31ec64a84b50202080c4988933126a264c3b6891b12d210bc2168daf192e524c7de938725ea094a7decfbd20b24f14185903aa9270ed40e8828105160cd261fc381187d522e64d8c9f118e3272938d2711935521e1098bfaa8ff322ca39cc9d11aa326a95ec183257a36baa22c725105a1f0aa1ac43107920e9263cc5bf18f12ff60278bfca8431ca491e53f78d0e100c91f45b18c821c6c0b6861d0f5216c29f7c69712ad4f6e14493c38e86157c01a871b28e228343d393cc853b00fc14e53ab8d9e4bd2293c06503aa02621c8c16d0721021e5038a0b0a4e23ec0435357809249b258ec5a7028e2c725afc5ab0c822d7a9a8ce870f914cb638087c8a64b190401f91cb82da21041dc91caa603190401f8841077226726ffca031bfd4bfe67e932d19f14bd602a9350a5c7087c5aa52359b661b0491a4dcf8222373a96fc5770ef14b3e25b8e20a58f27249254a49822247949988a4902bd4b160f686c2a4834b8c92052c38036039a954c7d50da94a0e36580c52505277e347885513bd34960de92ce9a47349466a8d22914306f448c88a119054a8e3fa88c098b30b747914bf7896e1f5444986d497df2fbc25a84b717ed2fbe5f784c118b10f9639a83e49d831c5476040078e8e1e1c1918006a52309dc1559290a53f1c943e0528d8d9e14ac2e7527f89e2047c46286bd0d8217dc34182108d3f24d44e789330dae150c080869f0bcd368695782fd1915364608b833d2619355e036833904e918be31686530c5d352611b823508ad338e0de8208982f04dc0988ed294871b6c60b41bf837e290a58ac2d1208513d637784f496272c4c58a8b3099c3338c6ab8d4910b63382679c233046a0d3a665cedf02863cea653ccf31b4233fc42d8d909947328c6538cca943f06ec50f4b1590aa2c52935c267121e4dec45e50478c4a31e234ed0470d3a45a4402916aa08f45b48b8881b22e936f682392b31b7a434a823d05720f20b14823523182264eaa914cc05244b084c5a951c58db6135c44086870d7222fa8d4c08d012e0754932400b9d861004005518d862e1f6a8bfc101264945e602281a8a263150c96250c789b21442351c6a30bc138860f284671c4142f644884691c4141be448846b03ca10b2833c2651fe71b046d946a38dae27344e889e912721a8a795c30307be0c0277fc7b90e193bce524886e9dd7036c071802c93e7144c4f94eb9856e133415c4eb790320902746ce7b0cb625742e5869524793a1619c874f192530de31b86390d6e1ae461b4e5b8e5214f2722c5a50ab61492214c8090bba183a154c673080238220bac42902ea0aa44668d529107070434c8882945316045144e158f7a174a704c06104f601c434349af878226ba6ffc909019d372e76e824a9b4f2aa456488d51585236e2bc88da9b0f334466788d51975346e13f8d0b9a160922581c1410bba2c0a54aca9516353036606821d177e085458d4c0d9a3630346104d1b9c122dc2688c01b0026026a662c2ed09f10ebe68d8cc51a220ef41d7901e9ab307d40fb8f569a37346c6ac907d0772419a6acc3b1077e41ba68dcff31fea0ecc7fe4d11998a40641db902a998b0f041dd83b522952ebe97a8c3097572db45d4cb6b171b231c5b445578aae2c9e59d88c71671155e2ab88c71d192b0600d80130131127e405849e957b4474839827f215d28be404849e93f7100c25449c783ba160404f438f90820e3a4dbc721078200f4124494d8e2e0922003c269000e0a82493d35726aa1612486c6c10421236e3948778811f1a64069802d011e1612468c1130c3e51ca451c063264522860ad87fd83d208223f7c0970d321b3c29593370c464f0c2c2819701a6036491246ff8a1e105a362cad104462d6a30ec16d0c8221040c78a2f10bd16c60c789b70a51062e0b6818a8b5b2c649518b0e8adb1ccc91e45498e4e219a2a2c01d00460492214cd4f1b2a23446ce42a99a9a05d646788d91b3104a662e8c7311b231c202bc0970552104402b8dad090e1444266812902be05d4211942082eb004c37f412980ae)))) (q (q (ReplayFast.packedGroup 6 0x23f601a88fca8df1a2ca37526f808249ba992c71f26491e6e44c879aa93f1374a4f526b910249aa722c71b1c8951a616a9468a88f1c8ca5551e785da479a541c34515050e461dc8390a88b1e2ca22543587ee50d28dec15723790a7638f829ca74b011c9d2454990861522658ccb1086d50060238e42a6170bc4a004a6b85f229aa05ec0bd26151e6605e879898b7316c21b4c5f98be10da9f1c33919261be49df4cf389624f8a28ac515288d23d667988f484df33cc137491d8d222472528c6d314a1096e367825aa82b0384a0a54ab808214a294ed29d04fa01c48e8503b8e9e40ec25454a9837a4e9c8f254a58a1e083aa51c04324b50e7e44e839ea79f40141648f44980f010c0588c06a3e314148f8526f8e4649bc12353c580a20f641294347868e4f12971c71d23154b2659c821f17bd49fe59a8b67043e2f6a922cb0f25c62e8229ac6cf0a69487e141827f2276487c7c5524185ae12aa86fc2871eba437c842523382223aea90fc2e30955477e36e86c30cf2082a8e1c78f23e945fe7f88f411ff6437e16e84aaa19f08d40098027016e46aa7f5c25504a61bc400982b89f8b3aec15981eb04193d8610f8b249c931c749de4c259bee20d204ac699012a077a611cafb183f2d3c60ac21f17012cfe59f90cf063a3f1259fc317062a3faa590cb2118122cfc2554c09a06a418c1978fb6967f0b747a783171ec12c86830903f062a3efa579c341279d2ace0fa91de956330b46198855186124066128c1f10aa308a10dc90115e6086c5df490196e624046104aaf899e044c98b411f89e21fd408f924094c71fd40de84f1023e49fc1088681238510de21b8a6f14c6085c5544a6394c62c8421b81ff15862acc38187070e16009c37e86f500423054476826709a22b2454e8abb082234049228a9302562a3442b917e94c7302421b48eda43e2b22351c6270ef1154e0db858f0202150c34785fb0d4510de21b8aa114de2cfc5318a7b15862acc3698ac915622adc0c088551b8a278c476822115521a4c28a85170dc6277454e8673035a21dc964855303a21d6c9198aae956329bc59f8a63156208845544ab1967e2ac453d4b3f967e29ec5908dad18872b0c55488cf15992cfe53d847d164310dc5504ab193ba19cc37184cf0a2a00ac54384851562121428a865912ae0f347724ab195620f7432a4ab196423b92543c515003200ac0d092450cb12a169178685144110de5618437167e2aea21bcda71566310c5378a630426087c53d8a5d150a2ac4365858f03ca298c3698ac9112210dc55b86331c92371221bcac914c6084c21b8a7a950b29bc0f2841f0a2a1c0c0138e1515920ae45428a8721be10de21b921f918e2b3286fca6f15921b3453180190e0e00ac37a81a3156e219442a8dc50302278c8069017125a0b0c0fe44378a2a1c1c37a92d325aa255c21b8654950f11ac2338a869a4f06f496b4d09852e437a621cda71a12107c5598a6f1886487c20884fa9887103c0de92d7151a2a7462184dd25a6349ca4f8411156e4bc4a3e4c43953a12bc43b8c43155e1454566889317ee177c5298ab11326385471084aaa43f103c6d34d099a12369ca5181bd0dba006437e86f5004210442078259243e09ec34c81dd0ef25292a51c0270042528aa53c4dd244152965088a80a94713740508125293d437e12f83552115414687b90df05a64142a50d0f121b20b4c825549b8d32290a671c11119c5385631280e11c29526631087bd2519524e277826503922432a45c347024934266848a7a96872d0c82c904905863d62a43c6970ca949d634b9274a8ff1ae435986868127024c0b44edd8f021c743d58edd27792d0e5a182d5059243525a1cf85057e3dda3efc78f277d1f765938b428dcf1f7437387dea8c736749fa8d52a69f4d3ca3a4e3b8f7638ea1efc05107be094a389c7130abe0a722d7c6d30b1e27b42d7463f8d1218fc32254559e16501e09e8ee09fa706a40088fd2a52732b49498cd2a783136426e936399a6333c4638cd0940708ac3a38a02a57b1ef441c529396a632945958b909c133bc4142903895d71b74088921925ba4b5c57586bb03d619cc3428e090df21d4c15c835095d7044490c92dd06960d4c0f58aeaa4f708d4119811109b20d2a93ac19d0cb149c6278923b822251522d7c9c30b5d43ee0de8dd89fcf079c9498f2e8bcb06dc2f24fcd9f9a0c3c18c90fa9f9b3f9c1868fcc99534d3c6544407880e46268e89462910f06dc44346478d8e191a854c1bf013540ee26993f087c30f849c34ec1907a49ec41d4c9d836628da64bc0ad2311278679484630312278264acedd048d323e01a8ec08f371f843cd4c8989ae39fc3f29274923f020448f4c8790b64af2323c6890c8d31fe84d8fcf0642434a63dc25f2925311e12f949897f70d141554a8387fe0aaa504c1d72412162248dd30d074642a2443c38103ce11945fc44aba91630f42558c9b0ec23264a3f8a09110e246c64284db0efa34040508bfb0a22223464e8b8b08b2084c623841116a1282661e84ab19361d8464c891b190a31ec5048bfb036e517425d898d0a7e522c63f820303c62e2a504cc3d123612ac64d876119321d946478a85150651fc3ad8c8715fe189c41d82ab2916282426e93590a22024c24a83d31421321e61e891b190a31ec12f8a8328fe0d7c6448a0909ba) (ReplayFast.packedGroup 6 0x244c00086410f960a742a885a10c6a1844598431b8002092415e8635205e397402087230a6e0eec701831b0b9e39b43208b310782092c4a28a2d122a1f2c14e85a10aa2184604f8d11039a064c06292e91bb5173e1eb848e877714dc00086bb0cf2075c02280991d06019c71c8e4f041209fc9e4431b9caa14dc0008635205e3974391804104920af41dd824b1286244c18d8e5f0afe027c0e681f70316064c72986411cda0f3c247431b9caa14dc18d80010c6a40bc72e8249047218e472782fd0b9e37b40a08b310c821b122e7c0010086092415e8635205e397402087230776092c4a189130a6e39f47418237039a394c0fb818a8a6f092411c861305fa08e412480010e7e380c31a902f1cba1c8c02085cf1cbe15fc0ad85370c22393c6f6886d0e9e1d247368e391cd20f0468d45cf8002184c39f8e031bb618d48178e5d03ea1adc35485f90b4e17442e78bcd07ae52fa39fc6350c76075c02281a28c27000412486350c76010c070815d1cbe184c17d8e550e7e380c0eb81a28e7f0c6c0008635205e397431c81f70c621b164328e6c8c6319045eb4613800218d48178e5d0e46010412482bd0472399417f85a522f2380c2e783ad07ae092c7368945145a1f2a2e7c0010c6a40bc72e848f28ca39b218dc0010c6a40bc72e824904721aec35b86370c7619e435486f70e4a1c9c7328e6d063614dc72f85cf0b4a184c0218e111cfa0bfc04681a30412380c10d848b28c9184e1248239060114de0ae830086371c9c73687251cca000431a902f1cba1c8c0208249057a0c6c2bf809f1a22075c70189af0c8225145168a1b0a52376c2d092e886371c9c3928e650dee000431a902f1cba1adc3548e5f0b9e169418d85370ab737b473e814b1bb514de0008635205e397439287270d521adc2e78e651cbe169409f831b9cda399400086351662190470191791caa22ac59440019c9e36c40198249057a0a2c121893d128e24fc8e689f712da14dc72f8153000239a440b81b106ee38e4184831b1cb223c473087170ac24f9a000cdb10a6e397c019828b0486251c4fb894513ae23ec6d186310ab60004730455b9b6214dc72f815300660a2c121894511f618d43a4861324f208cc00b8e3900ba02142a8855b1cb63972309cdb10a6e397c0a980330516090c49f896d128a23ec5168249057a08e431a863b0cea19ac73283011c8a208c72e837d0e52013ca5d84fd0a7a379c0e680e103461b1229bcdb10eee154429b8e610e7e36c43bb85371cc21544019828b048624f48e68e690362184c71c81390e9e37b43088741101639923bbcdb100660a2c121894511f6092411c94bd1bda1ddc6ed8301028a021402e8e3910223984392883323c51dde6d8828b0066090c4a288fb297a37b40ac91c91cc21ddc93b874110624baa3a0ce611b621d04734527790064bac40a8e688eef092415e8776a3930a2c0198243128a23eca5e8ded128e27dc49e91cd0e2e4f9c734948b1c7201743a18a0d010a0d943b448119c9e092415e82391bb60c0493b8e691022472229bc2490472477c29b83008eef16842df926f1cb91dae1a38e688e8300cc1458243127e25b449e91cd04920af40d891f11c7239641a188f08e7f20c43bd461380660a2c121893f12da24f48e68249057a06c471c874f0c223994405837706120c746498dec8c231c94419877683630c5ca0b400182a60a2c019871710521584a5e87690ed6184404280010c261cf43a0873f0d26163c0d889e9139a179a29bc6350aa2157c72e85bd0a6d4f661eb88688487092415e918b04861c8438b83ad1cda123c73052418e5216128efc63527b145e631a863b07aa45e260fc3d527f52fbea3194b11a9d23962af947090db0f5c43646c59b62380c33c866b03be073c362448f8c7218d44a042499c9e530c1248e6d07ae21b49208e648493393c25582d505ae376c7328249051a09fc1458e611c7236c4119874f09524fc473e927907230ffc1a84249a986123c31a88e51cba530439086bb0d721adc33b86a904920e4449f84fd0a1e25b472c88bf23be53142428411211a2fbc60f948910060deaa62c63518964fec66ec6411c05123e1d683c127f6380a1c8c63511ca3974a608721298618e4124893d090253149fd848f1c06107c3208391298e3372a62c3c907aa394ca628e02a98f394ca1a85051cb153161c8841f0925530e72a82d3095549e631c86370e4a49e2a60c635008200e472e88e51bb54f662a8855f0ac239749ec8e5ea97f190473654bd80b604e404254bb8c6a013c72d8c790aa2397c0a98000a7f7012ca3b4e7d808618dc31d80ad27f5183e3358e7c889f1494227860ea95b04ec2d294aca9730b047cf42e5a9720b947b882cf1f050b9617282d121a552e67c690dd059a448a7a8cf5105aa0b74161904e9ea33d447af82bf1ef93d4616282d71ea121b6396886ca96f00840138120a8c7518ca5888c71aa152d634088bb0bdd52ce43f887b1c752c762ad8b1ca963518c46788cb1b3552be6bb88d51a85111e12392e322c511162238444a95b39142ad918313aa10a2112c22516b62c6c10f8bbe844b0894362c6c5168d37ee6fd8f86a95752ac89e8819228152ae403880d22754e0642a9380a91702b40ac85eb00da522a154c68505512c0e18e8b02a8a3316ca284501806e1402a38c03528e1)) (q (ReplayFast.packedGroup 6 0x393c35b86350d521cac2e794751cda3c3450a8b331e6200446ed82f71cba175c7018e650b5619046338ceb050a0ee471c8e5307f215aa0c5c0011c32028c1e98db11c9e1adc31a86a903161cac2e794751cda3c3450a8b331e6200bc6ed82bd05ee39742eb8e03028a39942d5864116be1f2c67589bb02fe242406a418b8002386405183d31b62393c7308291019e376c0a280db057a0bdc7328711103a062c72e855f1e1e16ac5168a1714161b7c3b4418b8002386435b86350c761aa48aa91bf00aa17540d386210c46380c5698b1103062cc206dce61019e000470c80a307a636c433a866b14b239742c4855f031621b47318e6d01b6380a0c5ce5d1bb6393c35b86a91cca175c16e81f881b736c40008e1901460f4c52c8e5d0abe393c14886350c82318a067c0011c320f44051c0011c32036c1ec8e4f1caa14240008e1901b639541ed8e6d0796394c70181f71c9e395405180011c3229ac73282db115612ac38c80db075a18d499284831cba268c8aa88ef0b4203843d88ae506e22e12051c0db1caa393c0008e190d6e18d43548ddb0146033c1e583db1c06394c73681fb031639748aa91bf205e15d47828e611cbe175441487bd17c62f9442a8bd88317229c99240a39b62000470c80db1c9e39546ed82d90146062c1278303028a13f411882111cc236ec0d18e691c7206c418b828523dd084672a8ddb0002386406d83d91c0607ec05184111c9e0a440e78b44834718e431b874f2421062e72780011c3230f414882851cc238e4395874f081649cc12b40a39c9e39546ed82d901b6000470c80a3002209340238c3d191636c4148828509fe398471c8e59019b0ffc2b540a38c6a18ec05181a31caa376c70181fb0d761aa406d8e4f0002386435c86b70c6a0f2c1ed8e5308aa39b40668e5d22aa46fc0c5902f0aea398472f85d51e0a20a43de8bc117ca117c5db418b8c6a000470c8e551c061aec6ed81fb01b60f2c72986b908aa0f6c73680cd1cba45542d080371c9e0b641d68db1028a03544818911039e062a066c641264a2ecc22f8bbc8147393c72a8ddb05b2036c1d680011c3219e433581cd0422380c01b81fb0796394c0c58913120a03346f681df006e393c0008e19046218dc31d8063005a028c559421181b600041ec8e1881b71aec35c86390c76036c229845507ee0e9a06dce550c7218ec1d48e5304223964210824301b636c40008e19009a393ca3a8e6104960a448ef8c54848718ec0008e190c6a509c6ed8e550c7218ec1d48e53042239642108e0303f60ec45cd42118c7218ec1d48e531caa393c0008e190422090c6ed83ff1c72092402380511b62380c14281fb07622dea124c00129023862121ce5301b636c40008e192542399402683e91c9e51d41ff8e611c720a4440e871123be01743a193cd2445084631c863b0752394c72a80011c3218d412486390c760ea472982111bb6036c6d880011c32013472794751cc20a44121424b8c6a19d433585890b1616fc8aa40db9caa000470c92a101b6399472a80011c3218d4a0080cf166639b47018e5d1156190467a42118002386406082111b62011ca404211818218e431d83a91ca639540008e19042238e406d824b00a251349e2424b9c9e395416c80c11c0607ec5c48b7b289a0a44008856b1cc1084672a86390c760ea472980011c3218d4108824987664e7c73642119c9e0a1410882439cc201dc0008e190cea19ac5998e5d0b12157c62442118002386431a872b0422123c7988e5d18963374736421180022ccc70c40db800238641d883b31c060f9473640cf808e18d431d83d903ae069a000c0cf1c061cfc00040cf8636398438b8001049208e435d86370c7619e401e80cf1cda036c6f682091c9e0844146813d0086090c49e8947239a27dc10e8e390466019c0168e111a222ba42a8820127ce39645418e68843b1d0ca3340db81b6033c7368001049208e431c8635043a0f5c436830110d61bdc73e421d85fa0bfc2e2935481b7036c72e80cf1cda0c6c73080010d6e19d4354866b1cbe160c2ac821d0086376c2e881f50b4e2f1210ec2390492000410e80630135036e00080cf1cda00f431a8049249a154418d8e610e2e393c1468243128e036c4fb8e3927ce1daa10ec15704230bf44368300819f00f418d8e610e2e000412482bd047218d41e0824b128a461c067812d0422055c6ed830103ea18c406a8e5d0b420124a164211819e092415e803d0636398438b83c1049625145169187000237b472782111cba0a742ac8e5f02ba14046ed42118002092435d86b70c6e18ec02480db1c7208cc0338e112331033e12482bd007a0c6c73087170782092c4a389f70776397410e80cf1c72036e18d8e610e860a0c0008049128e27dc49e91cd049208e431a8e4f28ce37b406d853d0aa215d429b88291cbd036e37b872f1cfa0c02067c001009208cc033809b0aea397c067813f0ab5033e31b863b000201241198067005a028c12482bd0636398438b824b128a461c31a80cf1bb639f406d91db0dde084210ec00100920c6c73086350b4247e48ed942d0aa215d437786f71cca397c40d85a91bb639f46f6813f0a6e38e4108c00100ce1aec33c827b07fe02642078211081a2bb410e8b0c8a6f1c5c14187430ed10eee12482bd007a0c6c73087170782092c4a28a2d1286) (q (ReplayFast.packedGroup 6 0x4bd468c43c38932060c35483050e82204435686c1294e11ac0f288971136223420783a5103a14240bd88d326e6347461884b1085a26544bf898918e60fbc1e1825f04fe333c26d9110903b21a440b885b0312234c323c46b03ca4dcc68e8c31229612c410a8495085a2cdc02b89951ace1ba432348179b1646e461648118d82529c20786128ed70854587474189321ade67b88d319f1184e6ca8d23260630ba182c30508421b0430983e9082d184e10d8db31a19123e0098848860b1d0435688970a12066c44d8ecb02f61a5c35b849103061264354846b03ca1b342108899111a123c6a7885718424c0c68688d31a9a4b6c65d84b50c2622b43ce876b078e25ec4c08991125638a42178c8b052a503ca4083048ed708e4a158cb91915184e0f28a45149a292c4c8892b12fe38a421781fd078e322c14a80c104720bf2247c46b1132226c36086b90db606f46d99221117222dc27886131a1a32ec1c09149091e429a3a0c6b7113612440c184990d5211ac0f28421112e1b0435e888d0d5a33844348ead1d521d046d983a522960e046864741981a353c3668d4711a606247948d4d13b2278c37489ed125a292c0fe88ad01821e742d18a4f295d1ade2108cde8d53226c2108d290e82226c69b849903061dac44d86a9039a084c35b8c188d53226c3548b5910ae11e4366889b0d821af444686ad294e306436b81e3102234d431981891e5227644f186e913da24b4525821503fa22b458c80c10b461e745278d309023226c36094a71832078c5508a9f0d2e103c68281b7042a2c644058cb50976204410189331312517462b481191361af407881011c8234ca405c8990d5a136c3f5850126511dde28b843718be52dc3f485f68ed7226c66c47418e8212623a8c8d31a711d0646986a88d77084c5ac46a9913634e20c1c89b176a1b043548183294e1aec5d0849917ba4eec5b9418383062d1a35dc183168e103c3544183974207340c186b79fe610620c1c6a90932225c44d8bdd16e62ed40d79303175a060c35b924910ce1c9c35d94948433086457046bb91362ed40f38a6f14da225c35e92db287e2e443e687e9096a2f4c0808203126224d44c989cf217a2e2c76085f92262178c5e39499179d1ade0c186a90932226c5da8bdd16e64c0c5d684d7110206bc42b8a6f14da073444b86db0d6e3b2c4698bdb25b63224a1f8b910dde1fa425a8bd30a5e04043398fe91926102235bc49911362ed45ee9303175a225c35691ed0cb61a545e3949509ae079c5378a6d267a3224a1f8b910a661f343f484b5179e2f4c706913083071aa424c889b176a2f745b99303175a135c42b81cd034a21a45eb8183205a234c25a8bdb25b62e42354c421177d17566d9908c8a03465c3a0449997be1b0435b86bb294e33ec210889b1a56118c24886bb0d52225c44c888d246a0e9468783812292140424c84f1233e175465e45018d76140435b46bb8d6e108467d86bb1aa11d0641a873f8e521c9c4ab46b78d6e307236fc21318651ade35b86c11b66105a35bccfb16d6226c360888d09ba34ec6cd846303ca4b2496e8db30416334468f81ad095e0e0443b8bf88d531aa435b8b6a8d8b0c0425546b791721adc360922119f61aee44d888d081e34ec6198d9b1a3e118c65946b788423542354c89b1a7622e467d8421112e226c3608d512592084c61992dd1b66527c66883a51a3e2bcc4598675870219ae25790e5147a246a31bc8b5112e1af435686db23da18dc8cb852f0dca175a297c6ef0d721ab40298957003a05bc29792648c6f1ab49a68a87116a225c433899f00a61d440b7947e8c631a044614421884233ec46a842119f1184e1b9929c8c230bf42c1d2af095511be629838118ad108621088d5113613f424884210a0e160c5ee889b112e1b046d983a508de226444688d5239e488445c84f1199e34e468e9373145645242eac48f28e5160e21088d50b06173e10b8c308b07108446a8bdc8aeb320c0ef455b83062d1a29bc8d51b29142634b91ec8a031b04910442197be085c210432186420ca485b4421884230ca27fd09b065e4492210c421113634ea210cbdf1136225c3608db3074a108427e849109fe0e0468f44ff8d8236cc68f88991136223424d8a2b228a265445c84f1131245241f78cd1091f0cbc1918fd7291e438a241cf0b05124482210c45b27150eee272924687671c746e587ac863722440f289ef085d064e0e78192853b0ce475d424b917a2fba124c31d06ed090e17884aa8423202c3c085ab0f5907de11a86390c6e07da0fdce23051a3a620fcc1f9051a0a2c6e341f99b560a4471641f78f1e46520d3c3070955033e01b80ce83470ffc1a18bfe831726b43ec40db8d7219dc45e40cf92be461c55940a386224faa000c0011c32028c06d80cf07a651e2067c0011c32036c02380a31c9e1adc31c86350c761aa4730818b1cba033c6ed94011cda45e41e98e031d5e190473285d70b56319c6758287077238e472983f9074d062e0008e1901461cdc0c582f51341062e31a80011c3246fc06d857522aa028c35b86a90baa0bdc1e98a5881b7028c72780011c321adc31c86350d5236c41e9818b039a068c73080db0522033c17b8ddb1cca051440e81a71cba45548df85d50c42188c9cf8b3d16222cc442c8e6c834f16ac47e41a38002386405183d31b62) (ReplayFast.packedGroup 6 0x3cfa455cfa505ae3d6244cc72b0ee9223691a8347041d04960318127024a07ac9108ac090eb2fd45c0821515f52176208809e90b31af445c85f69047208c5fa48499336278a411c1ff170231cc411821718ba084c2088b4e904731346298c751cde2fd240ec6cf24bd205e6268c531a7e2fd2408c89b285d202e025939b24061e622a2c5451fa51fde08981648f33226c22b446d9ea2418486e82c91f19116e3cc846d08b62ee23cccba308ba336a237c46f189907c615b8799056a07c4361479d93a63afa3c1c7830f3a41241688f588f3b0b8c1658f768f073e9483f82c921f91d065b4822117b902e633b80b88e6f0d0403185eb02b61ae2374c71b0076149235cc0b702491aa638b828f2315020e0e780828d371e1c19182a0845f1bbc117438385120c8c018c0310705081e65d8ccd11b2333a035c06b040d191e21b87fb26421fda31bc2ff1b7a12aa2eac0530349168e35e86ad275914be44b889912924ca224cc21314c1072e1c084af039640620c1c183030a02a424c851596ce0ba64698b688307060c1748185085a0ba424c81830426234c61843198632302a27dc4af180910b61098c2e885749043bd442191a633da1f8c233046a0d321f7c897113224bc9944185830a0ba67f982e88787496c0089322860b0e0477b4185830a0ba605484188397143c80d41c5870208f20c2c3050152060c24c86a9112e1ab444084d725b6061437b9433283619cc9a68867038a0fc453c41c594be084c53a4185860a135c44b889b030a1ab433983c323da21a40e283a90152060c35481cb0a22125417482f507de10240fa8f971f4e10ac7bf4409a05a4034215901e87df487484641cb860a135c28886bd25b61ddc0c2889b030602a40e281cb092a0fbc708838487df0c1426b8897113606140e592db287e1f9435e87770d5a19cc49783c323da09e424a8899030602a434181c507520fbca24882d24c20c04009948f013a057c1c2c3a507090fbe43483ef142210241d784950f761ce42108301291e4c6461144219c22308a204cbed04262d321f7c3ef0026010c930947a87df026404e93890c4e4c121e1c30525b650fc3f48185112e1af43bb892f110219cc35680a9034a1cfc0e281a1008a1b6c29787332626012c31b81cb232e123c095815f1c6d0616182943f0fca4b6c26b88810152225c44d81851d96102413c823f802248b20c2d2db047e02a43548183030a12d491243a5842610b20c2c897060a50fc3f486bd25b61ddc497823f07860fbc1d287cd0152060c109818508424e44312842d842a2b42210c4990306084c36b80a90d520794366888d16c62d4c5ae8b61020217ec2f1858f2262457c4e541858d5a39ec3878305287e1f9426b80a909321b0432d85150e6e1ca40c288570ba90616401818309321aa42358421113640b48ae917b2102061424a82bd225a38dc146812d1e590e96182943f0fca1fa411f83c307de0e94054869a87df0c14a1f87e525b6135c44080a903061aa424c889711361ab436d83ef034a21a41f8c21316ca0fc425a8b5287df17b434a91ed1d9609e420443c381520c640c143a589ae220435c86db238a46242a78409003a468218cc21316a908fe6058305287e1fa43f292db015208fc5a5830509ae220405481830932225c44c889b0d5a1b6c0bf8c0517ea0c641d2840923423b2c00e8023002a47b415d812b0d2a30a404e891e874b2fd46028c9304f24fc400d85ed0576247c614431990ae06946168869202e0fc4189831920060d1c7d943859696087c578423f81521b042ea423d895e097c59740a98d5a0c140548a930d82529c6058a910786060c24c86a908d6225c44c889b111a33e411e84db25b61fac0d58cd7265219c443884b10a0221a495d915d092a1eec41a944919ca31345968cf3146508f6054830519f21b04a538c0b0786060c35486bd194a103c66b8215161e08f4797893313125174626423d81e204047208cee81530c1435686c1294e1aa40c18499112e02a40bd81890a12103c40b40a987860c143548183093202a436094a7186208f42078c10847b215c36094a714f229ec44692f1185a217434b897b132228ac257880b180902a61e183050d82529c0c184990d5211ac44d86bd111a02a41f48cb30962085451589990a7e3cbc078823d0d2e13ec55f8b371c82202c6c08101199d08f635484990152226c44b83e9074a22340c1846b19660c1436094a710d2205c42d864681530c1420783050786060c24c86a908d6223468e8857015208fc1c28d19047a0f1a1c2c85708d6079436686331e5208544ec89e30dd22c5c6f2892d149607f4456879d0b4620f43128d14847b1ab444d86c1294e13ec44b8509047a314a11fc46b03ca1b344bd898112fe27244958a4b03fa22b406082150f3a2c5c8ab883d106a344c30f86250f9a345c9258d14847b1a5c54c86b90db608e44058ec303ae2842054cd1d10ae2a5c54d8a9911361b04a5384fb08d622343ad8c5307de08f411d823f015210b468c40a990ae11ac0f286cd0c663ca44f08daf042a27644f186e9070a21d46f2892d149607f445680a90f06168c6ff442d912e1ae435686db0d2e142439f899f03a64a9a1f7c6ad112e226c36094a709f62a641f78d1d1132260c68c86970e7e2bbc433892f20fa143c46143ef9a3a08e471594751306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31be00e81bb24c91dde28c8776985b0dfc11e43c58312216c1e24bd788ba11cc69d411da4ce04740164b658172351c1108b648cd709fc83a40b997ae02e4335881119b634646d68c2d0822362c434921d1952340498e86db09a23324338867709763b0c6378cdd84be42fa66dc2671951330e9cb8166997b1e9c255466b8cd634d255ace3b107119ae05c8811156a19ac654d2971b1919ae05094a703d2103c0de89ab10f60eac36084dd293e4d2446081eb0ffe346466484110cd60e04a3e4ab5956a34d255bc61f1c7d2ad66c68c2d01722244235840f1a322ad46c540a9882202a255accb319512a1e26d92a28ee31eec3b8883c8d3f004496145e58a8617ec08085e48a5b17ec898418588160aca05ccbd716ca14b436881851b1a2a1c05c92968ceb1af435f8450830b06146c642b3830631f20c2cbd716ca362c46988c71b12363c1598185042630b413284188567362c4638d8f11a636245b2840b1a32084c61692e5156e2ad426e83ef0dde34d4288949f014231bc649848b0566332468484aa8a5b33745eb86751b5a30b40f18d8b156e330c66d852d1afa36246b18e791b1a231c6c78267263a38f49428d1910e21f3466481b70d3e12ec92146759b1a337469a8d8b118e234c6c78d89081e346465e8c2d037a529ca4f80a109ba26ac36081e903d610446738cc9269221ec46083ab0ffe19d265eccdd081e32f468c4cdd97ae362c6c688c71b1e2d944088ab7156a084c61684dd07de1ee497293590c4a037c8da93dc9023362c66d8d888a5b2ad466d8d890c4236344638d8f09a24c7440886710d0214b4a1e4cdb91a63632661cd8d118e234c6c78d890b171fa471e442b8856162a1f7c3ef285d32f69818ca9882233c262ac62501c205a40eb8c5498c71ef43128e1501c2318c7958c558f7a189470a91e118a9319e35686bd0ba1315662a8c6382d205948178af3106d31568df8300989712bc7104c498c4a475a61ec7b31dfd30a670a8b33282930962fb843697db03648d840b9913607b436e84e9245e02e48d144d589aa47925ecc403110902f605e86c2979b1b741d383a3289621349624bc5a55e0bf461e47ed809a51d22f8c23704620eba0b0c1130c3e2ee40b041cb97c2232c5ef416182c2072c0898a4d0c3e1fb40d08bc482c3072c0898a4d0c3e06f410486bf0be205843f6816703ae2f1611887090dee08dc43383af1521058604893a702c24d7c6f441cb8226293430f8a8f03961fb45dcc16700860592557cc7317723172547c7e91511072e0e58acb154a233c55f41cb8226293430f816702ca010c3f68a890fd2072a544c1130c3e17cc50c86bf28b11fb6089802d2676373498841cb8226072c0de94a48397187c089816502ce010c0d087ed24622abc1d1845914da2a4453081cb196a2a3c5958a8883972a7c0bf81cb15312ee64678c769767293c13f828116511156357845495d72bac5d982d305aa3e8a5d9d3a1224d2bae83e906505b23d8a1dfcff1077e4192574d4a115d60b1c5744aeb95d641d2442c84311092e8e0ee91a897170f0488c49099e8224247f84b899eaa415416e906c96f71bcc7de4b63a6d24d9a5aecbff283a057a497c92f16ba2d7c1628ed31ece3e1c7c58a1b27852d7e7d783b91f292d7616182d1222e0ee48a1499b925e266a5a6c2dd20092486143821d862a248410e4b3d84f62cc6008801b01d92cbe02e874325dd2ca678582c71e012c5680882bf200d2c4687b831d1f95293628c8a4c961b3c0c87b81b1211d2c1e76a8fa103623da2578c74f28152bb6525834c95d75284160905c95d343c415f911e95a7145c28c85ef086d2ace25582cf9b7a2acc16782c105b6413a167d061059e410a559cdbd25660b846a542e585ca12aa550cb2b18691dbe3f3876f1075278e05889e2953702dc0b24a9781623ae2543c213185929ee525883894eb20e43a4883c94bf40cc81a82c12071293e527908f057e426a527c2d3058e422a526c5170be210da525c7ed086e330a012c025160d02263698088947b4aac51e8fa3058643e251ec2d905823dfa515ca2b050e0a1476c4a2b9d9e0a447b54a1b9da63d9c1448f8a85cb0b9450d8a2b058652e2515ca1b21ea0b647be4a1b85b60b741628f7493df008c00a80ec923f247c7f849e3808603b24f0c315211d0c6618c8ba093af3c3412989bb808e057a483d22917210ace1598907270a47f44dd42b393c20acc0b289d70c4e004c75e82b90fc630924f0c0b715e63af44dd82b893af0acc0b2815f0c4e027400d806705721f8c1a942b394ce0acc75d816502be006c0098627013917c630f85f08d771aec60c41a996da00a661a821317c1005e00b80290351274e00e8011035127261098b6c822f045c8d549159b9e2baa482c905122926ee41c89af906a189c6fb42cb9ea20b2a4d1c2b31d7602ec10449a185ba43424cdd00b200a0b747a1497ba1c23dfc16e910c92930b147d7492f925e0b0c1689014925f3d141628f4a925b19c44ab446d9952255a165c46d05960b8c58a42cb9ea60b2c7b84915922a41623c4cf630586414a0bbc01502ee1e2248fc8b7058a3fea48dc023002a0392455c8ab1f09245689482cb21a92446009937092130b0c7f74905920a41fc15f90fc920b0b149874903808e094a47ec2cb202922de805900505ae3fba45ac1530272) (ReplayFast.packedGroup 6 0x480c47a4a7b80c6326a414c57f105121f60338da30e9e12a49f8809b013215c42c081c10d0e1dd443e8a7a96ff510c5bf4da983ae4e526d1c0671801366677285d08c8f0d143234d71991e495c6574d5f8bb618aa648c573238120a64188c90843b20a410e42f985f228c26aec0350e2a52f497693e69ab7100c3434cbd8a4e026c2b7857d27ed3006021815d180132e62d2926e996306c4a118d62849304e41244caf900a4f9264dc15b013532663a7877899231d248fd472f8e5e48f2642c72b0ef12dfe2ee8bd4968b1f0494f8cae80fb2b5c5a2807d16fd2b7e2d58ade98c7343465d825f18b930ee6a18d470a3a35025ebc4f10fd624325c7c7e910b222f248fc797291d181e6ad8d5f0c0e35b247ecd3d1a4212bc66940f781ee03e45c748b789b614423d2cd391936333a202c2ff1972101465047a38f46365c65e8d768f471e9464c87a319211c0637987010f8519d648f88b7057e23f22cbc5971aba3ae433a47a58f4a1ea46b94bc9809601149ee4ab5956a073410992f321192ad61098c3494831b8c10d4a19857a12524f9d3871482094a4f6c6f3265902be07280b1015e114a4dec215167111ce6718472919f085459b48a1842a2c5a3b8c21516751c7e07093d08d9346d4085809c844330d44638c30842f088410b449ba7e2058a212c1c909de2204212445b8ede2ad2111c7e91431085e111845b042e235461944718e3e27ca111c45b119e088a1ddc43702262934658435783da0eea111c2231ae2116c46a8c6324e2126a132c6af1c2d088e1118d711b320992134c78700ba1d1c191826928461f62132cd71057a0d5c0de89a308e2116c27e849304ca434a32fccc1052e34c22d8c03f0b6116669d3940888bb030c4f6430781d61b3c9b6426591aa361c14b8d3a844735c4111826518c5088e6cc8da30446225422d4223844636a422e8c3b18be2a3c1838c851a2e197c6568c5306ba2a640de8697033a16645e481df0aea47843678cf51142370c68983c90bf6447a183c223187612ac5478c5f060e197e62a845b11aa1b240de891918ea2b146c68d771b0616346b491e10c4e1dc40cc81950cbe023a2c6c68b0eca14742fd89bc860f116c27e830711aa14346c38ac504be2f22183c697037a06740ef91e1274e246453f858d0b3207a46e186cf04120f3c1e483cb088649d4936830697931b7431a8697033a3b0c5eb8575213617de1e48dc28bdb1b7428b8519086e2f2408985f71176083a131c6350bda3804343422388b6088c1314da988b6235469d4da3a7ea116a6ccc47d18c5364639f8774912b236446a8d968537225414d842e84c7235459c41b984c606e26c7ca85043535c622d88d516d51b2e07093dc837306e41fa46c98d921b2c6b84d7da7ae059a443c4b1110d358e3a3918c8c3b00fc30e4d4b95a636a244fc89f2761245601a94ac8cf3136448a42a98cf20aa2354c0330d511ba62d586e89a93055ca514d1b85e2470a68cc0351c8933ce38b9468977b02e45de4ce38d2e346a63cc04f18f131263f287e10fd210dc3864c3f84fe437a50fc4b1187d021e01e80869413076c50448879122221a33fc67f143d187638f861c985b08cca4e4a498e5a4d424efc5fb13bd1d0611a8d908caf40940fa8f9c8b9f0f5c32b452b822233cc524450b833e14d222dc22308b511ce310852b2519116e3a0845b1b162cdc28584730b9e2afc56184fd295213bc5f744738b9e1d0422d8d8b157e2b0c68e84731a72333c22e81e509fa366c44884150d2e06742ba8c73185a370a2ccc697033a195c2ba83cf1b85142e2398d3908ba2cdc22d8d8b0e82142c2e781e50d2e2afc56181bd1b9e475c624811119c649c468e8627114235d49d386af1b3a21bc0af86cb02f6067406081fd19f2346449144738b9e1b8c2398c3a8a57166499b852b0c42065c0474d358fd2187ca2994b3107111ce2e7874107322b0c55f845b1b161a5c0ce84730aeb06f448c857491ef21e44498985132223dc1fa842f1a6a1b5269fc4f10fd604444864af58a2e14646124265881a0992297c52f15e9326e14b8c9a9a6b097414a94388b3b2d9c2ce8d989a6720cc0b44d2b886e187c5694d1b833614d268cc99123b113960f684e51a920eea298c5310cb116766918cf7165634da0b0c59d02c1343e9af815e9a0f0f241e58d05a74618da67accc11a2a097c6344a4194b22902679c233046a0d2a678c437264d32de36992548ffb1ff40b04c779b021f34544445b88b6318e27e94b093db032c59248d19a4231dc12f8cd28937088c59c445b88b611ce1118b3688b7116c2e7847304cb060c132445b8b9e11cc3a0927108fa126c22d8d3926e633e46cd83c527fa41ba322c85b1b3514de3f48ee88a1714dc6cd44a38f7e4f52239c5cf1b361d040de84fd0d9218f43198473044611f459b8abf158634e493881e51122128c29b8cb718c635d446891931b02163c4f6892313862764322817b03ea47842858d668c8b1b240fe86450182455c6b34cb7999e34e424984ab13460a5c86944a3999e0d74639449b8936341c2518cb68a6f235c29b4caf8e5e161a24ec0630d71126e24e849b195d047e278811f261a10dc08b4ceb8e924d2c59149759f9e25d486944ff89fe3f3a486c8c311821a144864ce183da115a66dc0431a22039a664c1f5202132a62da85c30d85)) (q (ReplayFast.packedGroup 6 0x3a8474e91630e46021c85a81b11962252c2ed89b30a4a15542ae83c30362253c4d3831701e212ac0c980b1067a10d49c6877f0b221f4c28282b923fe107c4e684c7098a06dc1f689e8810f0a749df8c3903da3282041c0590b42064c2df85b50b86038404182bd16fa2faa041c2bd16fa18dc0c980b1010e3894711907920e61e0438d87ad141e23bc8e68971036209248f890391f76020c8384087857a2df431b8193016200cc223893d128e24fc8e688ef12da06c412491f10c9a016c74f8ea3216a4564041cc3906721114038c2050809016e38e849e80b3064c31b807100b212ac0418ad30d3a021c88f905722464494890856100661c746578a07141626cc47d8d19223a013c725812d165e02142bd805b034e3f3a043c69d15a63734043907920ee41d43c087110e7a15849f38a05140e47344fa89b3036234642bd9073009e069c7dd831d0bba1f6a0d3c235053a4efc512806d24061e5c1fc83ff08a1021e01982d722d645bc0a985610e2e4f9c5978a07141615ec49f88fb129a52f41d68bd9277e28941fc91471d0e0edc8bb40838c6e064c058808720ae448c892912100661c7407581591f9e016c0d380831415069e39e8caf1d6e15442af839b224d021e2558637032602c45be8dcd010e41dc47c8fbb034e295c83940878956064c31b82d722de1c5c39e80871fc204e418e81a722c614341bd896f240a4f9c12085510ada45da0d3c55f1ab9021e38b82d702b2392c025804f204e458c2af93e7010e01749f1857a80b301c415e876716fa069c1be917522da45c483d871d1c92054c2b08033128a251c49f8f2d165e23ec4fb896d0a0a42dc042876906ee456c02c873b06120ffc13e437d96fa0af4354907920ee41d438881530ac24f9c4fb897106f91aa65be82bd17e245ac8b785610e2e1aa44e293e698730ce49e541a780e20af40d387678326415c8919125224252ac38e8edd1c9222944a3912713ee32bc2a8855f073715b488e41a7857a01c40c98b7d034e0e6c8ba917120f61c443eb439b96fa0e6c83c8fe122de092461c86a887372df43c08cc720ee3eec388873d063a09244b7896b12da48144fa8a010ece1f64463839a998f2df438e8e49128e24fc4fb896d04923f7c6d88caf0aa2157c2b68fda97d745d46d9907a8faf00cc5f541a7832605645be8071106a053c57140718c6e064c05880711072331c3eb81a7223e448c89288091b791f5e02e883903260af46e5911f20ae448c8928809006639243c0871d1dba1d1c49e8945128e27d451688fb11de3464517911d2842154404285ff0fae231c6ca4dcb80ba2df46e5917522da41ec0a980331c92251451688fb1a3202148b285512841372e0d883171296473449f896b06ee054c83a8e4922d5331e0c98071107218dc05881a7223e415c89191252136202466382bd1b7b03b45e8804f0b4a4472663c033223e39244a28a2d11f6346488e94210aa23a147e7805b0276021259fc15302723f720d3cb7d032601c441c8b8283270b7c0d340718c6e02c4038805d167e415c89280330326331a081c3ad07820ed4893910f0e4e3a1c92483f702052cfe0388c791b7a2df46e58b3e9b9b45d416b907a9b9731e46de88f8998f23e47e793df12a2020e47d80eb001204b40419010886b1d1c184833d198e10d49c64dc9846a46b4a364b3f84ba372c7f08b3f22ea04e46e493de9b9712ac16b907b1f7606c418b81391b9347344b5850d06f532c625586371b9245d40d883171962254c3bf89ad056e1b9c19e88b12719372616b907b10cb1e04658419398f20af46de9057223a448c8928033088e1c7428988070f02250c4a38a03122623bc41f8dc70e4e219c43283ad07ba18f40c990109b7b0af46e48821057a36f46e4d17520f206c401988e9088d36f615e8bf120e641ec38d87810e8e06c418b894b12a6473450089ad12d6326e3d588cb8fb2232c1ba4bf1857a36ca038c07117e2448c892880717052fc65be8071170515ee2bd903897d7053c2868f2c96fb208440a917486c72b8c5c98363178101c631b807109562fac82b907b20724f8c7dd831d16f20cdc9c685050a222df25f5c07109560e5431b857b0e9e4f8c5ec8beb066e4e341548511041e08042838bf097d71d3c598827897b33f3c16b8fe091f30564075457ba1360b5c85a407190060af46de80710af519367ed8fcf1fc63f84391849e8af7426c81c90b5216e3f0c7248c39049101c615e880318f218dc11a874f00e20c2419b857b20ae41e4839907b1f7641c45ec87810e3600d4282896f15fa23e445294bd20fa1544326457b861200cc5f58447128e24fc477896d17b244742bd87230e4e371a5ecc13906ed15ee184874f223a39cc8918e71224a446c12382a91dba22c449e88a513ea449c37385db0ef210dc2bd852f17b12fae7ed8fcf1fc63f641238c3923e101c6038905720f63eec18e8b7880e30af4401803311e201c43878727277a36c44a3893f11de25b464d8dc680e31f14201874f04f201c46e48beb0ef2189c57d4beb82722fac73892629b9337d46f992629b8f448c89291270f0222943d54db19fc236c44528fe49b7b0af431b8e85213640e485a8db39c9224fc4b6814f06fb14341be4db19fc63b747f04c9b849204e48ad85051e591b863708dc891eb1c9411a8c8d00ce12a4742804323fa) (q (ReplayFast.packedGroup 6 0x12ac0c9807101c22df40198637007a020c74280b520f63bc47dd813915c6069c41c862120e22b74458850501022b9c56d8acf0152230205ace850eb616845be822905163c8c7928db91dc21e0438e87ad016a0c740d38a0f1426285c47785f90b7e3c6c4d289f5230625c478e88b10a0a511c28980410dce1f641bc852501ea03cc07c87450d1223ac26481b50acd01c62558b7d006618dc0c980b100e2091483c81b120724e4c83b937520e6064441c824920e906c62558071048a41ec83c87811c4638940c98b7d036241dc39e824120ea4d547dd831d0bba05043ed89f512d614341bc41b18c6e3a140d8424596fa00cc31b819301620a3413f8245216642d49ba90af032220e485882498b4a2f42122c19300662df49aa828d0086019c0d8883522e23f7c0fd8e9b22de09048b485dd17a22f542d285f50be646948b0866f0d5614e46d4886e8483019c021815d197906c60338193008618dc058823526ea368c254874f15a620e49f8802d054a0cdc8cd8e7f17a22f9c5db8b75097237aa038c03300e241ec1458f2480e300cc01e80830e9e18dc7428b7d00e220e405a907920ea3bc47dd8915282641ca05ace8505163b8478f831d028217740d38f1b1162141437382b906f1020e0418ef1052241da041c28d05163c82038c033007a2df40c9863700e2020c05a90791de23eec3c0829102720c7483b8c790e9e069c83990710e3614141bc896d14021eac452848d20f902d604184ab00e200cc01e8b7d0c6e0a341458f211dc20c740d38f1b116214145c98bc117ce0a94486943f176e2dd42588d22810701c4019803d16fa064c31b8235106a31e43a7808320f23bc48398fbb0f021c6c09c831d034e41c4458850506f225ac4b689f514021b9c3d585db114a10dc83e872707de1de431387dc8107064c41a8071006600f431b80b1046a0a2c77081a71e3622c4282808301ce34ac8d580af8a22021e1008b7081071d3c008804b0ad609e477392db07f22f0c78a840b076a2e92038c033007a18dc0c980b102b20ce461c8d5700da09e40e486f90576138477d403d9c120a2c13f8ef8806700cc0419123224a3c2c403803d057a01c40578839223e06c404340af857a064c603863680e3064c0218b9f0c6d00f60419123224a201c82b871d0f0200cc7858193095609245698839223e02bc2d080e10f5a284c6b7824725c6091488e803d075a16e42e49011010e064c0219123100e39c47398637016208d40318071016a446c36188b103062f9a057d123224a201c82b8193015e44849ba911d0b4a31aa057d123224a201c38e873d015e44741b18a07048232bc89385510ad90d8e8919125100e1c7449f8a0125c6371c01e9209202109260c9803301063c2c0219123224a201c3c090570c6e02c40ae80e70e3a16842df87ad192a44720d8c2bd1a92064a038c44500e1020e5be808301df20e45ed40af8ab232e2041cb7d0066064c04185a10b7e02bc83d8dcd1e4a4594937855103623f8c0778835170506c62218192815f064c0198637015e0af40d88c071de106c615e81930c6e0b5c6038f22815f064c04185c30b6a16fc2d08b7d006618dc05884ab01c202bc7128e2320f23bc483987810e361eb450788ef239a25c48f89071088a01c47dd831d27be0dd481c84fd1b460cdc41a836280e30cf40389166815f020c5be8033170616840c985bf07362df441a86211b46110c14e81b104921d1c38e805b015e283c12391cd27be3f6a1cdcf231e3a325402d4083806618dc0c980b101063c940c8c04302ba039a077cc791b46459485b8247062a24fc4b6813d06ed020e5be80330326020c096815902ba3b847788f23063a143416b87810e3a2bf479688a5008200f47938f1d24123b9a041cb7d006618dc0c980b107360af4073802f0096010c0278ef11e463b9c78e84470f021c7449e8943128e24fc4fa891311de27dc4b6805b0f5647c478d80831df203bc19b8f15076a05b40c8851d195e23c4790439b8956392c021837d9de20b5c79142b9935a25c214ec317063a3f0a124cfe122c608169ef88e9048d06c68578fc3048e0c7449f896d0a1a0dd20d3c33711e102be3c0893d128e24fc4fa88ef12da326a041c747062e232a019c0331072020c88f9123224a20245ed408796fe3f3a041c033107201665be8bda806701642d081930b7e020c82b9123224a447438e80332242157c6b840338106064c02c85b50b8644942d0905722461e0440381a7010e3f3c2df911d0a261c740198229015e426c3a393df1a16252c1d689b313e214a441f88530c7a250489340af80b2020c8919125100e081431b819300b216d42e180831ce639c42d09057224644943c08807034e0af414e874f010e02bc2df911d0162246c33490110362251451687cb224e1c9c6e48248853b0cdc2228a6684934e3446088b1170d06c6a1489b7075a0ed4893910f07f24eba057c5171849021e15e9123100e1e047388e730c6e064c0588159010e426c21a91af14ce1b0c22280af03da384a0d3c71d27723922041cb7d00b2064c2e185b50b7e168404181a7049206c47dd424989562f640d8c1b1040b18945c141b182722b5a0d3c4ab1b9a0e545be85f90c6e064c0588159034e388c83c80870f0240e421a8cb10bb60f0a0d3c4ab1b9a0e545be8637032602c401982d71d3e) (ReplayFast.packedGroup 6 0x2e043f58b9106be2b82286c7eb04210c0e1b38302886b084428284350009141e367873e8a0b2efc5ee88d517bd1386270827f050e41da270d039051a42ca264d0b10b4a42ba263d0f1061642c2262c26715e512e626d8ccc88a305047e1827f1f75111e4698d50886b22dc31b879526123412203c72b16451016410882722dd0fb6175939a848b091431b40a98152361a07cc0f916350ece93585d887371fa421b87e50fc21b6c6248aef133e18e42034375872604cc1ba43939f3a0a1c7b4437d827a0dd67ef82871f850dbe1b78fcb06163f0a1b7c30f13c10d9e0a981451f3509263a48c84848b0cfc28841cb8aae4a6207bcb3f1e3e050477040a981ee0d7405440f796360d7c62e40d5808e304a019c3db1c5500160198005224644944038bda81a3353444a8d94806700cc41a872b1072001489291230462035430b86210c4a10dc06887790e9e426c10881cb07de136c26e81271f9e0cbc07b41cb800a3e0c019872b1e62404401b912303960ae435686bd0306175c1ed83cb00aa14f4893910f0c7a1c6412240f796de03dc56c40d5906a20e400291230066324488e80d11f0616ac5e740d198f244743958f31202200fc38d804d0fda390c1e591270492443a02cc0a918b9001602c8033106a1cac00288390c4a188430b82310ef21d3c0688437042203541f740d181a22b8206ac21109b61374093829d172103465df836f0151000e068800301a90c763bc857701990ae696f8bee852306dc50f4005800a0ae2081c4ed1cfd03be3378671006b1d6493e400580b200cc01a9479008e001415488390afe040c2088511042202746fb8e3d09b6378a01ac05901de00cc00282a91072189c69591c1006a1cac11887791bee08443a783ef1c7a136c2bb8a69291e060c126829d052100d601980ef1072189c8e080348397072c5df403580661cac3bc874f17de2efc2bb80a903060d9c01a824d09550b9617286411a590b968138f470b56408214ec29d216e0c547f14211a60e2f72081c50d177d03be5be8103042215cc07742118206154418e800505522df41ba814f0a22069c1088ad6820700cc39591c1000a1dec3bc88390e9e040c57d82111daa3c8c78e85ab164908461428f69216a2b7c8574103a3822df46af82e51daa3c8c79281031e3a3be43c0871b1ac62874108433da17242bc3208ffe863b2df418e8033000a0aa45be8839067a18ac2a8857306ea053c57043759daa3c8c79281031e3a1ba43c085ab0e361e4a19ec72b0462186c3bc92010dfa1d345f783ef117a2e3ca29833d123d0d8e76a8f230b563c72181ced5029a0a8a172c1451f423e7c4328f6885530c0c172410398b23b52066cb27166d00165be80330206001441a80cd02ae36d40388b9306a22f941548bc109b62f9c4638be2819b001441a8103006601345be936f01ce4d54571801b00e22e4c1a7835117062b041b78bc109a609ec377841104b100160818b7d006613e4175800502ba055c41c8071172613dc066834e800b040c01984f928f20014175872b009a2df411880e726aa336c01180710afe352c41c8bd515c62f445c985ff069e3a5443e431d82522cd41b78d4c8207040c15cc83500b10aa646a8be28207040c0198b7d1b6a2f6c019804d1072411c0ac8071055200d41a78b78855320e431380330e563262081c033009a2df49b7810301ce02b41a78071172620e441a8c79052300d45bc426f85220a148594035a8ea1cac01a8f1d1c863cc41e580f31e4e3b9c9928f14806b51d43958285216a42bc01a871b1c863cc41e590b91ffe429c124c641048b22948e542299b2a520c6cb41b590f622f2054c0a918e506c630d8437289106467558e910c82382a003cf031e4a3be4185837512de25ac8ea91bb000d040e019804d16fa03ac073801b0046009c0568103106a038c57141038e9e15ac13c826f09a614340718ada81f32ce446a8b3681e73c8c4528f26819b03341a840e3829e501a05ad15d114a4562054c8d518e9021e3a782a90806498a038cb1106220c3c7f140338c6e064c019807120ae448c89288070152038c07980f921364e4c89080ef0086149c2d09125100e1e042df80b5180215fc88e82bd00c6027c02081d707664044081808681e702a40389123224a201c079819281f302a403380e30326010c0388e711ce618dc05882350132026c34c8615086e00b40dd837327e20ce419b808681c701c48919125100e03bc0548637032602c40c840a980e23c2c038863720ae00cc140909b051e44840d38e730e9e0aa474280879f9e446c10785110a0e021a038c19316fa01c415e80a901c603ce0ae80ee81c7064c02183930c6d02d60218392815f0b5c8b740a980e218dc019803d01060df414581a7072a1d3c15482bd27c60d9c9c68fbb041e02ba038cb7d0066064c31b84ab00e2038407180a9016a03cc09c8637032600cc5be84ab00e2038407180a901e602d441c944315c62f541af836f17262f041a993c116ea03e40aa8fdc8273064c2d08b7d0b7e016c83c907b1f7641cc14e871b0272127a02dcb7d04fe42dc85a8fc3053a016c09cc8ef027a143407ac97106f103ce033809901e620d4571835f06de2e4c0838bc081e7368c254883915c60dbc2078bc0816b02a4255819300e2038c07086370162018c2218615086e1ae43a081228153)))) (q (q (ReplayFast.packedGroup 6 0x20f441a85571f9e500489388a5111204c45a04151a246011c40180050e5613e427582bd14ea447c46d87790b5244742a8871b0dd228b450b87b1114a390c893409f80ca04e402d80470a4e054414381bf107a20d474c8e9b280245cc288809f0c4215f42b793550d0e0df445d80cc813f336c221809f10ba16fc1be81dd03ae196458941bf808e14a4518872b0fda0baca00885d079610442bf920d1d0620e4010836f286e4d8c1a584d90395054689181512242500489388a5032b22246cd4151a2461cac3f694011e6221741e59127202215fc2bc910f114a447c88e85a5260104e6032805b10060014006843500d3200c00681bf00090036115804d00d20a1c1428f231e4228c439587ed1c860af41758f31075a0f2c0798f271e063b9c78a871906161e148ce816d1082283c8dd848105420e3c00682610dd901a6026822b000a448c7858289224228c439587ed0822390c15e82eb1e620eb41e5912721a6404488788a50e321e148ce816d1082283c509848113b60e3c42f8261030229944ff406580b604e40a882a9032a187403288350e6e0dd407c4065808e1cac2bf809b2402019403489c728fe0ae230ec139032a0aa40028f8309d6448441a85571f9e04c407c44eb9ce239cc023872b0afe027c04d877900ca4a9c0ec8cc8832b001410b8a75107a236c29e85d31a85054602d8139032a13ac30e815110691876518883118020bac27b87cb1b0d13ae09c8005042e448ca009127114a35420cac13914ea20e441e88db0492054441e8a3105d60af42a887ed008e200c2949123223e4474869871b0b4a1e143d68a0f142646ec8c18a230a4a3f3c01f80ad1d0640440ca808f18b6310a09cc005027206fc21ac287050a3b54790872b1e621d120dfcf0b1f060a24890872b1e62332209cc22b1006013409c81bf050e0a147918f2114621fb44188c791c860f2c15e82eb1e4a3c740798f271e2a3c0c3a387810a261c6c42089ff142646720dfc04d22463c2c14491210e561fb463c8e431e620f2c1d6911d224e404488788a501f201ec30e4139907204e40a8cbef0fd602a209cc005042e3c2c0a8911e80b7064c31b80b1037e426c2bd803d0086039c02d8193007a010c09c84e080b706fc84d805b216218dc41c8795086906fe0c9863701620a0402180e5057a039c02d9393281a06fc82b90770272016c31b88390f2a41d482b84358a220cfc0aa93a3166e134459341bf832618dc058804301ce149c9c9827f1ce244844e392a711b644740df8621013e1de40eb87270a0e404421a9126837f064c02185270c6e20e43ca911f0326144419f93a309a2277406691bd0ab9016e0c986370162001410b81bf213615ec81c803d09c2010c07385a109d642c43108a7b1062016a0dfd40d000a085c14081bf032618dc05882810086039415e80e72726415c83b84eb20ea04e63108a7b106204e2275c155163506fe0c986370162010c07393930a5209fc73891210a4e271c9538c0d0fa6188430b8a7b18021de46fb809f086e36948d58209037e1bcc9d184eb0d8247743a547d3981a001410b911f10722c6c09f8bef1f9e28845794281807a0a0482b466f8cde3cf409b8ed48d133bf4203868886431cac591877b064e0c8430a84dd024d1f2e02388290afe29ec190479784aa094c37892948f271ab491b477f8b56350a3b3cd591fe91d66357924e8e8b07d4773474183ea3ffa0a8c15116351b9e3738ccc8d531aa455c4447888e034239ed0b5216626fc85c47358e6a08a239dc7531b6e09e400d82670ffd1cd639a8d9d1192366a39ac8cd11a6367a2b9ce3d0ae51c5e59b88d316711b9e66788d319a1111e2238d4f11ae366a223c8d9088d1ae685890f1064645b2354caa511ae2b12344c68922da201c8b546899026207c8ba460381f21a24301869d9b02360c46a8d448d131a246a045b99e0616e479246899ace23546b4466f8262050c770464d84ee09d4377801104ad15b67d08f6906463dd229ec53d22d615b47cf42ad944e09d413b82ad28a61bbc9c7461b84ea09dc00d8c0e8be7468c48788c08bb718ac04d806910b1176665d893719a116e61918ef8864f16e419390b7063e43da2dcd0ed22b60c8c856459181b61b6c73f88c30ce23b0a196c4430c36228a193c32d064e423a2b9d46d118115b62d391628acf52bc6ba453d9b2616a42d28f988a1b35e429e8d74865f42a404f4321864242dc84783291f850c86197832106463f8a197d0f7065e3f2a0c8cb8503222e5a21ac6410171064612f8bb0800b10d400281910a1a448c5ed8819080e4482140c2811e15147640c91208a1b0014286851d0a0a06448918529000a08443f4843717022e442b68c890556159a2b6c72b0e6a44848938889114a2fa22b3d09b04be2eb228ec0050a1a0014282851d261208422aec13f1f9d15660a88f0a8aaf0d1c39b909b05123c2a2aac13b1f9d14f64638d768a733e0c0988fce8a5308c411a86368a3b18dc3ca8d0487db0f2ca1b4191800a10d40c88407080a2f6a0c8c51d0a0a10d4002821117021b6c3f087eb0fd21f945c8835509560fb415485111176134457982bb02be059438f801b002650049da8627013a36a45d181dd0cb2064405c43ed98be1fac3f08231009a0fb472189b90a220aac268836f02b220f439587ed1a0e50da28ec0050422) (ReplayFast.packedGroup 6 0x85c19b8bd71186230433886ad0e7e354407980b5067e229448082011fc10cfe893828b20f9038e043800d106a20e46d18e8501c603e218ace8515ea1d3c119899f07de4ac419b87c4810f003441a88390e9e18dc39586a3106a003431b804d28ea0e2c119874f0e5630dc41c8315010e2bc218ac835001a20e46d18005042e038c58d42eb898a22ca14fc73b053d0b963a9946b25150ae6023806701aa220c04d42a7a936086a150c01109590a1626e842c848b12e439a41cb830622f20dfc0b105d63b8a0caceb90a2102ee361844501761ffa071c0e328a905f641a816d97de1fac6c341378aaa447a071c0e3026e3f3a09cc9c70a4e4a9a098c36f18fd03d614e84fe81cb22dc02c409f880a1474891406989ba208a006c00d00b21f3c02dc51109ae13742688822808313342698822806f2df402d9122801b00dc00680692136010427094010e79010603490b5001a00dc3bd8efd0af2132485780410e5651e4a008f31079642e47ff90a7114a4c02020d0b50e361dec2a8909b104215ec81c80410a4a28b450b849f0f6242dc4528749091a42e2034c00d006e01a40728287080a45bc14384e12802027c8b940e5a24644849c99401137e449a034c00d006e01a4a3c872b0a52111c20392390d12102c691873504be12e49ad4069801a00dc0028193281a01a413f90791042111c3bd80e502ae025c2888fbb062a2d9c9e0842c81cb3bf483a8155166901a60c9905722463bf488f881f00d2449c04fc8a51b2d026615e80e480d31dec2a88579223a448c38e80411dfa447c2d28525230627545168a170b0239c40218727091a2c8c95391250a4e28bc096815708522f62006c037000a003484d8ef9007a09bc3958f311ffe111c04f872b1e6242d4410804d14621fb40348e43075a0f2c20890b9214e229409c400d806e0a04006806589060a1c1428f20801b00143958f3100ca0a1477380f5050a3c8c4108005042e01340068e4301e63552032c72b1e6200148088065013103d60fa8ed4814b02648084065a246111c203800d00b7201c8924037800a016c032909b02da00dc41e84e1271205747b481f502623ffa01bc16d00ca426c85a805b1006001410b817d008e1cac27c9479057a0eb4a0080691e620f2c85c8f691ffe429c45280a5006e210453a88db01e90296096880302b620c48238fc3053a42bc0528379007616ac620417da16a001410b81930c6e15ec0ae815709561c7c41c93750f2a13246a182450a2235dc9d184d11af2231c6ba416d80ca426c02d8ef9007a09bc3958f311ffe001440190b500d2027a07ad0b9215e0cf42d5899c80d31cac798804d14621fb417580e11c860af41d683cb211e42e48538785114a1c6442087ab1426276c42f863d23b60cf2032c05b000a0194034828701ea05b441e938902ba04c432b416d81ea0194a3c83cb075a13e415e872b1e625004023805b00d200140b6841102fa06547cf81f5204d06560968803000a085c0ca815b0c4a20c4823829d06f225bc4b689db140206fc4528fa303ea40aa0dfcd771a5a1c643d586eb0f02217c1729164832b001453a88db0ef24f4c29e85810cb202e46bb88a5205606045b0417d81ea0194a3c805b00d2500439584f91e620f2c0b6840b08220a1c294800502ba055c17580e10a2229d441c8a4d06de4dd43bc94372782160432c80b9211a4a6c60e88c723d22db20b6c5291b4e2fbca1b883902ba056c31382a9053a0ae46c386c125b60a9c20d815182f2320a07ac05b00ca01a413f819309c2055c7dd83150326057483a863710721e5453a80b120f2001410b88db20e6169407a8511048a3ae4a0a8cc080d300140349121107a4e249c9815d1f0607d4808813187b236a40eb823e80d30544a3c83cb221e1cac798901102da448ca0091270e32229427c8803000a04c420881f51f062b1c5b5817d00d104c6098800482a318dc0c9815d10721e5488f8a750162448c002821711b644742d280f50a220cfc75c93a3282a132c67a40f58162350c07093350fd62fba04cc1f51f0501a615e822b05d6055c8698fcf233a02ac02f88dc80cb016c40180050502019400684350502016c0348065825a14a4002821700ca0a1c1428f231e4205440798bef1b4e2aac07a8055009a4f4c04c40f59e4e1c64395880328ea095c1e582bd1e2a50dc4208f25062e1e0450180f482a3390c1ed8055009a2854614809986c6350a032c005042e448c78582892242026489388a517de369c555815100aa01349e9806482a3448c89387190e5608ac401852928ea095c1e582bd221e50dc42091251b8e1d1c3c091ea8133085c72183db00aa013450a8c2900cb44743bf8f8280b7019485a805b01323be4a0090b9114a00140988151032a42ca0a8d4010e5651e44e38f3110ba15e419e86591b1904c610b8d508133019484d805b04de1cac7988fff213642d44018005013204c4a3a82571c860eb41e584112172429c452809f027342e44208719057a3ffc175908f233a284c4ed885f0302053c56a41319e623ffc002804d013f07d47b44099a136053c07c406580ca016c09c809f055204c41438099107a20d48b7873728020dd47ef9173019a0c5445287eb1611026602385290e5651e4a00885d079610442bf8579013220e42e9853d004250dc28641318552448c7c181512242)) (q (ReplayFast.packedGroup 6 0x3a0403280e3024309bc77c406b800a20cc00f8005000e29ac0b44007800a007c01d800700d620ec02387310462095c3de87b5024229ec124931f086d048657a83ef15de00d445e856f0bb501ae02380db0db61cc4118883309f22b4c3da8aef117a04e44cf4007850201bc01d8069115e13f440181210456093c03581d5028a3c0c161800683ab200c01d88af00de01a4002801f05020484115806b040e20ec27e8b0503aa0c9c25584dd0eee0922115c065060642dc847909b06222c12103c1310cde2c12090c28100de00ec0348005003e1cc4118883315a60a9c1f78b0509ba04c4093859b040e1af418e403b803e0bf4090803b107605640ad822a81c7426c86991251e16448407183828457001439887cf1e62084474080650e8100ee03782fd024234ac002801f0e6208c441982f91a66011c27c947900c61ef43da841104224dd404e8f31280215442c094490cb220fc05c833d04560cfc0fa90232042401c814902b0b4e00ec3c3874708e10cfe7a38f990c823e8a0eac1d506f625bc8ea8b0705862c3217ec28100de007c09082fd0f9e033418180471d061044a40430380ca3a0477c814521350bf6002801f02420a040378833019a0a9c023947908223a0a153c3031e163e0c0a3911e85030014535801e849f3e847b48f7504d23b52035c06b2135092639882310f7a1ed45778035117a17a44cf85470c5501be5f78005003e1cc41188da707de01bc12482810f7a1ed457788bd0d7a225c28282171a860a9c6c3824f02b620ec10386b92892027a127c01f17de0a9c6c3813700b209242dc824f04dd0a9e002801f17de1cc46d3823100de092414087b515de22f40c1824d133e036c36d810d264e0a9c0ad883b0ede02740dd81dd254d0a9e0818249000a369c3988231049e00d47988de90835093e12780048503007c5f780050492016453587310956095c0238505042e093c41d8e810c4a032c6a1424f94d634ca124c231000a1cc46d383ef00b229ac07c82490f7a1ed457788bd0d7a225c28282171a8603147c18393106651247cd82070c05092653587310956095c1b4804721363c2c7c18065028e20cc88f41d5826e15b416181d4840f17bca5a854b24f907ce09886e683ab423c18b90f68247423455a92fa824304c41a7936281cf141410b8aa4813f35042fd8d4480df04c41a78d86806b2bbc01a406ba1a644941348f0a80d3136c1a6404182aa156200fc01f01ce027c0208c450f9e0c9c71e943f00d101061a7834d0222010200fc0e7003e048c6228137188a31c41b28afa803f1844073809f024600140ea84ab0f6a1eec57d8c450f9e28fc0988327026e036c05684dd22ce04840358777003e16e4037938f0d0e054c07788330d710756622813706b22bea091c09f01ce0d341a780f106124f0426984cd279231cc208881681cf039c308803d024605740ab80f702620d3c0ea912510563332091c611007a010c05a80e7013e00142938123016a00f4a069217242a3bf40f9874d01ee39f46f98e711d4a17d4581412389ee300409141f3a42a1dec2c092a683ab204c66641a796da087c5f04129a5ce2cda073c09f0c2200f4073815702620d3c28893c1180a4d8c71e943f199e32b46bd8411120d039e04f8611007a02d400288330246010c09480ad0886228c30a80e68253001404f8611007a02d4419812301ee04c458284510ab9048e1a7834d09b213dc0568443024616042b88615124d027e04f81290c22027c0ea80ad000a503401e80b50086069c6008ad302ae110c74185810d5239f401681bb1d910756098834f040d069e03184f70262081a04fc059013e00f40d38d87026204dc0ab835d1b41069e04f8d87015204de84d90d30646449204fc059069a0d3c01e809f284a055c2c140f7a23e19ac85840b589c2426c9c99120813f027c17e803d069e00143de9354807b0a0401e909a813f0d3c1a684ab255e027c05680630886010c0748615024613c45f7409f85022ecc81c403787fe1442006c06703aa103c0ee923e800b003400281a7016a00dc04f8753113102d60d38249001a03dc05a86db0466064c09b84db02060ce40f980db15ea230c0c1935b0ce21a14127923f003615ca124c0f7000a00341248510851f0d442c842499506068c0388244834f18dc07b800d034e02d20f9c33b09b623020d3c8b7032704dc71e943f144d04de19d873a80e301c44ba40f7800a111a079c755281502d600287348107020c82b8f0b051e4482002c00d016a00145418510816b003441a88390e9e03cc39586a3001a20d400280b5106a03cc395800d0e9e20e400282a90fda102c2b587790c421a7a079c835000a003431b80b5834e1442002c0b5107a00340028753068e2fbc3f5827904ee1ceca4988810c6e0aa460693890c4a2cc4079824f03062a0c45f40f38ea61fac13c801b0fd21f842cf801d068e09dca49826703e62204008843704660964386899f07360e5c307884f0da1038e88e855f224102d60068005068e08cc5f787eb28221f1439d8073292618dc3958c490c720a9c124408781ee04dc7854005801a20d441c874f010e064c39586a3001a0aa40c98e85000a085c05a866f163502d62bf80471c69021e5f78087016220d400680b528b61f1205ac0e3106a20e40068bef00b2021c18a87270c4a36d40ac8da3000a) (q (ReplayFast.packedGroup 6 0x20cc031870d02c60d4431c9375095227ec66284010ef215442c085710d0e38947538df51bc23a5c74980390bba169c391844e80c720cc81d816280b70ffc156403b888e007c003803b0e6a50fc5ae403d8c2226eca40403b800e041c00f8007000a18441a8873109b2057c81d80470076095ca2684110491007e00380050ea6007c417816300ce4fc413d87eb06761844398804704b2102c5f7401f800e0104002878b0c221cc401e805b003e1d4c3fd93f12881016e02081210c21007e00f817480831d4c19d829e807b001c002878b0a221d4c5fd834523ed00d64198166803f1d4c11987f50c8d001e0328007007a1fa43f5801f006a02ec002882f105a016c0ca80b5191a311404d804115f500d60038005007a20b40ca80b500ca1fac00f8c8d0265007e02d8065000e00f43f487eb003e01a4308849d000e001401e882d00d202d4417803500c501a602d803d00ca0014003882f18b61fa43f582310e620fbc034812709ba03e40548f830296447a034c065000e00f40028731105e007c023805b0fd600d412b82ed02622c1200fc03d000a001c417882d00d2007c031cafb00b70194003803d0fd60014416805b00c629ac6468157016a04ce0988c4480c7016c0328007007a1fa43f5813300c6065409b8610832b016c01e8065000a001c4178c5b04621cc402382591c860fb202dc007007a0014416801f00b20194003803d000a20b400f805a826f2bcc05b8a85025504ce01e8005000e03de4178164807b00f422340f5806a15fc33740e38c4605a205dc157114501be179806e814b35946b985fb1afd026e263911e807b001c00280bb013636ec052803c813702ec0328005000e1cc46dd80a518e22f6c04d841116ce0a1428840bb81ea019400280070266038c28885b30b82171407b84dd1b7e04dc05a8bc5188a02ec0358c7106ca39c2071c133000a001c03280e30c5902ee36d88b9017504de8f381f28267001400380f501ee04cc05a8ba68267001c002878b01ea04cc30c87fb0df61bbc2e085bd01ee3cc48f380330dce196c09880b902b637bc00f8c71104e42cc18590f28267001400380f50f1604cc19887fa82670014003806501c71fc40718005000e04863c587310f8103de3c587490ee61fec2f591a7253d03d645b8064814b029441588252241029688f882722d101960328734806b00d40998206813702d400f804704b1019604d800500ca001c41687cf016a007c1768047289a08441ec8657014a0a1c3a0839281370014003882d14d604da032c00500ca026c39883e281370014003882d026d01960038005105a075201ac2051e79001e00280070f1e019407b8e3d02420bb401a809b11e6136c461887f01c72e9c90a80b4813700d4003800500ca03dc11a8af501ea026c01d8ccd048a0d4a04dc72501c64d6a01ec0b518e100d600380050f1e019407b8e3d02420bb43dd803504d22b4c41980b5150100d600280070f1e019407b8e3d046a04843dd8af526b6136c15d801300362bbc45e899f112e1ef417682bd23fa00f405a80350a8e14ec0ca829d188900f657a88332892059404d803d0cde2bea090c79109b60ad207bc447000e001407b82ed0e620194127801304ad03de2238005000e08ac17987bd00b202d401e812110664dd407b8abd0503169c2b3426f9b4e09a63c7823515de4d6ca298ed6845700140038065049e02c405b822b00b202d44198164849f242c6808ebc845712ac002800700ca093c6808c8d0455093e2558005000e47f4115c05901f202d41b481211066081e7e78135223d08167c181411f3504e66ec821a80cb0194003800502720bb43988257008e075600f87ce832b426c82b91251f9e081488e413980ca04de05a87ce80cb001c0028065026e479c0028cc505da1e3c4198a6b00d22fbc066928f016e3ae475e92f91e0a0f2c2cb8d98826f001400380650f1e1c9417687c880cb019439a4133829a04cc7ee4065800e00144198065026e0bcc3de93750f9e048407b8abd0b4e143209bc00510662fbc0038137197e2a6c3c78194826f00142558bef000e32fc3e780cd0422030c090cf831ed209fc7ab406f81622c02032c73517de0014003883300ca0bcc0348169019901a6034806f223e0d9c78f406f828e05347854065800e00140328cbf02d101960028007019a019428840699f060d9c76a40658f1e29dc75c80b70cdd00ee09c822a803f0194090909a800f001400f803b03aa29ac0378069040e011c003948108221b9c193813709ba04e4124cb67085a2f6a115d125101a4482103c03b000e007c0028a6b242a1dec77e857900de15dc633892883ab001c223403b80de00ec45781d50242001c5d341d5a136434c8928f0b22420194406826882732054413917082430194090403b800e00ec00292150ef61be419893b312b1038e26d86e680df001c39a406b8e2e2cd201dc007000a007c398823124721cd49ad84471252136c19086e6800f001400f8731046201bc01d8069000e34ac03580e3107603bc0ae815b0c4a04c49da94011e62311432c8b910172195c05282870679038e00f806b008e08c401d80050e62001c695806f106613e4a3c8a6b0f6a104457788bd112e51249ff809c80d7001c035883b0c4e007c31291c100de00ec11880050e6234ac1f784dd025a50fc71e8a6b1046) (ReplayFast.packedGroup 6 0xf4c06f87b90595056e2458485042605b428786250296317c245848502620f5c1ea83c902f202e40ad897307de4b5453c417983022154204416d9856137469f9067293e3f14660865f1a2a2ffc67a90908297136c0a5415b8d9e1ee429988630b464b344ab414ba8a21fac1f84147890a053c245814701861214448814b091616843e387a9090a234c21684dd20ce527c66a811124661b9c14b84af21f9051e2428147029f1d4469b41478186122c2428891028e052e6ca908d20ce527c68e80f10222044c66787a51b020d6c62584af0fa20ccc4cb4147828e22444698abb157210b49ac906725aa527c66a850b022236243738dc51092312a0a3c8d31ae5030e24580c3029e2d42061c1470916030c2d080eb090a052c0658b59070a028483384dd16a604c40bc8b568297051c5b5814716ce0ba40a3c0c30196122c2d080eb090a051c10f83850142419c58c84dd160a04c40bc8b168187122c0618b510916053c061c16d15a205b40a58b610186122c2428b59070a13740509067293e056c5a9813116ae0f0c0bcc297095e3dda0b6c14b043e3d8424584851632297452d838509ba0284833949f02b60fbc5828131162e0f0c3dc84af07a61e0a0adc7e90c624a020a7c21f15fd052e93f814705d22daa0a3c21f00d504de0e6841882071fd408141338d0219c42154131a6f617ca03ec4e7268d01ee0e6807b00f9045e65b89c32505041e276852e81eb24743328667111503ce171905881cb32dc4ec40d5a64e35f205fc0bf182e332a05fc14f027a052476640bd810218fa05acf49076a3e42054c3b52299026e9868116810f21dc9034071884a0724277888c80df110405e40638222057a023d41902be272c4e880f113d624e4331403d828205347664035828e3cea00fcb651779001e0b48c0c800b001c00f806d000a0d1c01a803d282201bc02384471076056c19680630c21011e649806d28222ffc1a380471d5e0e2c5f7844701b620ec0ad82b8807b001c00f806f0686111c5f792db01e606aa01ac007003e0d1c01e8bff006a01c45f7403d80e2001c00f8347007a00140438a6b000e007c038806d0ad6020c02c4087800e007c0388347007a001400f800706721844398834300e208cca0586fd0a5e2fba038c007003e01be0d1851080c71f7c3dd8bef05d609ba02dcbef1b4e0fba01bc3430a2100d61ff8590803f00dc01a801f000e4fc4a0e87530eae016c6c38bef00e2036ca2d8ac12936344202dc007006e00d49f88753283a007c002943f26c61f3c066807106be323429c4037806e00d4002809b00b619bc0438c8d14d620cc038806280b7001400f8035006e016c00380f900de2c1202dd36300b6033204dc037006a001c3738735088e01be0c9807080d31bbc0544037806a007c0038233000a1d4c1558279004236ec0348037105e021c57d80f901061cc4644403780d600dc5d340698f161fe4066882f010d016e3378c8d00e100d601a8309000e0014034806f14d60164041805b016a111c0b68241107501be0038233003e01a407c83090cde019c6d3844717de05b436d92db01b609ec377875507de22f419b86bd0d82184405f80d5008e00b471a81bb0d3248fa034c035003e001c00280e501ea019c0348a6b0086483471a852701361a6441d85c500de0d4426d84d30f9e016c05a923e80d3001c07a801f000a041c03441218802356a083c0d5008e104475740f581ca00d4003800501ea29ac04187cf0fd6340426d91fd051d03d60728035003e001c11980050cde033457d87eb09b6020c57a873107dd039645b8734816b07ec738409b881e25da032c6710a01016e74d8e73051a389201bc66f14d6020a01ac01f000e001401a882d106600dc07c8087095200f60818bee806f001401a882d15ea20cc39280070e9e007c3bc8037019a03d404388f520760d4201bc31509b60a3a01ac00511be001a00fc005003e29ac01b803d006a3234038805b10760574031c0831889016e01a8007006e0014419874f00b500d601e8037000a007c53580351076057404180e50f9d00d601e8037149a001400f800700c600d447a839080c720cc2548166807b00dc00280070ea620bc01e805ba7e2059a01ec037000e0c241a2851102d900de002801f007a323401b80710dcd00de01e8005003e29ac003875327e200dc0418ba6807b001400f8735007a111c71e84db094900f600383450a22111a01dc87911260a4201bc7532429007e01d801f000e001403280631076189401e803700b61844935861a80b71cc432687c90f1a4ac201bc065003e001c01e8591006e016c3084037800a007c032803705da01c46c340658076007c57a80070466001401e92db00ca026c1f783370c22095c008804704f64a3c054c6f90f91026e377873104f6184400d824e80cb00ec01e92db000a001c119801f15ea00dc3dd87b507de2bbc19b88bd0c221af4360899f017e09cc7988183079609340168179083500f65f78037800e00f401b8b5c80c71d3c419849a807b00f4255803b003e001c002806310761894034873126c2095c3e4840b00221be413d40638e9e1c94419806302c60d4427c84a913f607dc33d840114521de201ec03b003e001c00280651076189c01e8069820e184201ec2ed007a10449d2815e80cb1ef43da87bb10062bd409682330e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x22642a835f095e2a8c553845901f602240648d411e3246dc59640898da61a2c42a81e5112208f41c48387095e21dc366896512ce264c3b688e1029627f44c4829b0c863acc456859328de06e438d8187012901fe6a88d4710aa111c3668aa3154e2aa455284591a8602246a2859b1a8e350461d876500fe18242b44089818a18cc0f28891047a0e241c384af10ee1b343698cb7022e17fc2c780891466148c29085af0636261ca3787a1053206e404a4049837a318c6a88bbf0d9a2aa455286350d2e06742e781df1d86370c1eb86af0d9e49d410480491a85011e061800f1aa204c464584891a5203f42238c5d18c632ec68684af177e07944488aa9154a11640238c2109e651741f78987131a1bbc4c9853f04ee10bc797830f2139012628d8049023a4d540628d451bae045a07ec0c3083503965798300819318843de83350f9a20e2023c0c3088e04c46458bbf091234a40f28d5111221b345548aa5008e03245478d4718aa35046a286331a8603949c040c987aa478204ac75d1ac1011e34b819d0bee15d2007c0c3008e003c03cc1951aa1011e023821717be2354023c4f101862a946a88047037a298c91d8d451636488408f86af0d82066404a85cf117e31746a08e791a8e21c43b28f1910aa49a2023c0c3001e13c41128111041a083c3608685117d003e1848131018622bc22c844711aa12ac4698da725b634043f58c211a5234345df86d703c6224443b84b1036e1b34606812d02f2063c6a1882317f20e1c0b68d450b1e003c1bc896f12d627d40238f2f1fce24c449989350cc2264c4c489cf07ea179c13087d90f0e10ba023caa3154e03c407f80fd2322238c6a080c900f2147c3478564801f1fac0c78d4302da35142c792db1a1a2efc3668d011a5212c444881e30dae1164007831b0c6619847268d4705de0bc41eb804725964dd493a416d9a0205b20c7c6252579003e6a28d011a524b6c6868bbf03c621dc4488459036e12c45fc838706fe1b3436b8aa50fd6163c0078f2f1fce24d433089cf0bc20f5c2fc809f12f2116a007cd450b1e0a540e686cd036e21dc0f186d715462a9c18483ad08b203c407f80fd23220d3c6a0809f04ba1a3c2c687650a860fd46a386a5130e26340ce8e0511c22704007803f0ac5003e475800f12be244c136818f10aa22b20bccb99177d04c60988179032b085c5ef41798262030c6a8416d94721af455b414b8c661b1c4f541318262030c2824131842e030c6a780c3057a124c098847d0186085c6108c0d03c6085c06182bd092604c42068d0d0296340465d816d02f2351c0ce869707ae25ca0bcc4bb0dae06dc43b86330d160164a2e898d0a7e279c101854102024a046a2416d8262052c10b80c3057a124c2068d0d1a0232ec25d81e3036e21dc55283990db611646a180cb0f5205b431a86971d86318c02c835528ba261c4c689630a7e0b9c101832901e204046a2861f0fd239046a58f6f0d564cc20b6c2171a86078c36684591a8e18cc345885502da140c3b6935d0c8605ec28d8c3b0d32025c9f9416d8dae24c447382030a8203c408082231a89052e06184468263030c15e8d8f0925030e20880a1891612ac061848b090a04c40bc8a7114e62ddc5a48bbb09ba052c1f786ef01424d6469f840b00222e5c7e28bb104fa34245c240a196ee052c26e84851776122c57280a120ce2e5c7e281951761052e26e84851776122c5f292c902962e5c7e2829706b605b42058bb082f305e409880c3091612145da8b7309ba02848338b911f8a2eb414b816d06aa2e020cac29706b205b20c9c19f0d2a14c20bcc0c317ba030ca4a414b891619e2098c0c3168e030c5ef80c3090a2ed409881ff0186052c8468c5f1122079c0d7848b0db611640bc8b91052e12d421789990a7e080c078810117a6187c3f492871c8205945dc80db0d561af4a18417994da07fc24292db09b6051c2978bad01720f5c1e984b110aa05e4411414ba92a2f72098c2190187030c24584aa818704c45b581310186052c245848516b22da40c98b4b09ba34fc833949f1f8a2d4c5ab8bff1a122d3a0c9c48516b222440f28c5f08b2064c5a98297096a10bc4ca8989032a102c5ab4195a8ba2d3a0c9ca61090a2d6496d84db028e14bc5ab80b907ae0f4c2588855169e05e6840912d051a0b5c8bd872522f9052e28a8131818604c424584851a76052c0bc8cd1052e084c61984dd1f8a419c68f8c7506aa05b20bccd3f0dbd052e2428d3b0916365c0a58cd106b60a5c1098c3309ba3f140b6840b1a3d05b625790d48297122c10986791865051e3f584db07e20192098c0c3090a051c0988d390426306469f92d325aa0f5c1ea8cb512ba315c05c83550302215480b40658fd61df426d81ab0a5e1ab4032413182961ea40a386cd018611640f28891026205b44918a4526ba22b4846817b030221440c980b882db26440b68ccf0426312c61890671a3905b669f815b842630c2098c50f0186051c0a582130f52032c245848508160f5c1ea83c902b604c40bc80b9032632040b64193a5a64b544ae416d920e30446848bf482b7317c69f815b01722ac40c081791e9a47f4818415b8fd60fc499e414b8186051c62f848b090a056c6ba8abf0c4a052c109816d1861056e62f848b090a056c6988a9f0c4a052c1098c1902db13749ac8fc507de) (ReplayFast.packedGroup 6 0x34745618abf1b3a476443c83f3132a221c0d6897f1862082c0a5814f0135049647692b7118e2b2c67e930325e230d405c81bd0237049491040798066136c03c803309b6019403b81830efa0bc40359341150e23043f9811b1a76365c67d8d9b1b064bc41b887610702181405c911522261234317411b89b6060c45f887b10e223043f98a87086e01dc9a0877d083201ec9b98d3919f22afc6ca8d81110e14bc1b886051862444c692930d01364bac08d834104a23bac251830080f7136c0c188bf0d0a2a1c21b877d11a6108469b8ab90c264bc404d92d3048901961088bdd14da29bc5708bdf0066136c13781ab0a5e1df43f5806510f61bc43dd8183107220d405c800f08221c9c0d88855000a2d1c42e807b11523ce20a7c6af048900ce019840b081e053c15981a7819a0c3c0d3821f171907ae95c8d38829f00cc08bc40b05660842019c077029e0aac28782fd001e10640198cb5151a4d8c5458cad199e3294978818307de35ec05c9291118222fc60286970fd21a1498692d303d608ac39f8296806700cc13980cc8067106417e81832522230445f87e90ce21a1421b803315320fbc08b930d293e4b4c0f59253048209642a2403390f61a149a0825f06060d7c14c9099042a12bc9b98c1919b207ac01982b910ae4292019c0330a922842181cb190b5a31ea17ecae1175a2e4417e835f04be0a62155c0770556144400282bb0822086426e80cd06060c3e10f8b6a860711ac17ccd3d118e34e2176cd7b180909ce1af827305d7097c14c84bd11f90aae5ef8ae1175a2e4417e8bdd04be0d7c14c800505f2104446382eb17c10a6684e8a2705562ffc86a912b06523f420a7c07705da003c28782990e6a1b9c178814f0306097c948909c85fb2eb45c884af17690bb603b82ec85f32f7c5da846517410bb6176873505d614420a7c2f10dce0ae4257814e85e3524468e42ed800a104439a851109ba0aec17242eb89ba0862174cbad17222ed46238ba085cf0aec00242e596e62f7c5d68bb517424c0c5ee42bb857634ec2318cfa857711e42358cd8857334ec66884af1a3d0a6614c8b0506e2333215ac3471c5d0ab64198a10854f2bbc915429f8de60e9a14ec84b1d690a661af836116690a4e25d8cdc84e74adc68e4077a5c211fc32e8077024609ca110c29f044101de32e84870822103c10887cf000a4d8c14e82991a3e33ec619825f1b361cd40f184c128ba06dc4c6898b130a085429f895514660334101805701e204046b48d830eca2cb430f83bd02ce01dc1494299918e0a6214fc9c904262ea214ecd9f08f233f20b6c16d17b90a6ea0e948c853311e467c42978482284214acc1515f50a3e5d68b7328ba2e4210cc219051d0a469e38bf484330e9410c8b46851f0e145b9428597ba2f844668bda84e71974108426fa92e2f72136cc4f18a233fc3b18ce884d3034c6c88588831f003c00240e581c21ef470a818f0e3e2ccc0724265800a11d42554261857a03aa0f5c42727d2083a085c1bd09ba083c08594a70d8223043f484370efa4b540f581e91b5a4d642ba83ef1c224caa12ec1bd09ba083ca5386c1118222cc968887f25aa07ac0f48d27022617b49b28ba719d61bc43828c830aea3cc450842598e7e2842127d4a901710496132809a823b026c107811d0249026e26c809a849b201489b42459c2e02e2120c3e5166601449b5422b8ce221ec8f641c3830631f420c41618c3e08ac34181c302c108ae08989190ff9088e43c84bd2551082600790c6840f11ac002407f89b24b5c03f92dc840b001423d84aa80f704b403d41fb877216c2052c607014907de19d83b283e7003c50c41e7801e29220eac00f0dfd072619d82e48373003c1f341af801e12520d4c00f092d068e0078490833f172c397419d896623da0bbc02302ed066631d8c6e832b0a245974187801e275a0a5c479078903f65158a1a81f7293c52f4031851200c2043d2ad0f1101e6288800f810e01e404380fb010e003c2458679186602545ef400f810e003c07dd2c901f5003e0438bdf001e30cc04ac21301f5003e043800f1b3e121469d8893091612ac5ef8cd1259e264c5298095019221cc6cd40c9896e224c36a8bf70f9a2a246c14087801e03f406480fd001e354c20880fd001e06a407e800f1aa6104407e800f1aa6021c0d38b3a810f1044007848b090a03f433c8cd31b3a2f8469e8891193e2db42058d2111fa312c4ca898911a2021a07ec14b01f905e63de80e10c4a1d620a5c8c702961044846414b890a231c69c848b001e0844447809502f21044463814a82f312ac33c9363096e4b3c4c98a530816347443c86d517ee31da0b6c8cf1861052e97b8b688263343410b8bac823f2eb408bc8a11821041e30f87f682071ef4365871f0c4a1b2207fc5c917f903f60078bee81bb037404940f385ba03ca049c627012503ee2088b6a8193085c5f040c5857a124a061cc21042e2dca050cc1104262d5a04ac735001f003c044c4fd008d003e0448411001d0226050800e80ff1abc339852a801f003c6a74071820e040c21b404994f21264536400f8186003c023c2170a09003e007840d001e030c038821a801f030c0988c8b177e122469481e51aa222440078cbb0db6116468680fd18c6317411e837f088e011c6068b1b0092351c03f87bd011235143f486171071)) (q (ReplayFast.packedGroup 6 0x4e9c01984ab01d611747af41a7834e0b8c8a182d5034d06ae70d8e31058a387a0d3cfaf05ae3e3a0cec0330f8d022e0458d7f033a17fc6b9419d966a022e045819d0c0a2c920cec08b1ad9063e84582dd1ec9039e6fc8f78810f021c95f9064802f005c073418585fe2aca00bc0171521012601981ae802f005c0198185009213340d74049830a012453f83f1046608d41a58033095608c411b823b033a35245089445031e41120cec235046208cc11b8b4316c60fac81a903305863d3a0c7c235046208cc48283eb207e4ddc81a4185806612ac11a82310466061453f823b02162a2a0c2c50f002d06061aa936280932a6400b840f006606bc3718048802f08d4118803309564abc16786f70e0a1f242e58a910e124d0c2f894330192005a0b0c6ad2635043e10b8cde80eb15340878074809b4d84129804d055103a613a8b5d0c9a01b459882cf0b8a059a015c097120609b43bd939c804f337c010c21717410066564843700321464381870700561c2c28b80270dea008456188d31b4e2aec476803328764a0462480e90f9238f4601816082f319d482283b91bf9058601984ab00321bd415485c70595056e82a906507723fc20a7c2f3173d048605e815e80e701cc090414b8dc60ea2094c2ef2511049609291332276202489e4125824a206c4079140824b093489a411d841a086208ac2c11e8619047bc411385b20b34802864121ad042e1aa905920860c7c81a410385be299c16740f588ee11a45cd40f194b211b2072c6cf232d037660e8bde81931b3c9f740bd822a33c2050c1e3280502560948285042a12fa040c21517b501ee90e8cf90c8a362a031c06317bd01e63b88c3480ef335c60584bb194901960c1877c80c726f461940579136480c229403b8d6e33ea019c0570f9e015c03b80650066018c69d8d9f007601e4208840b04122dac68f8d9b19a221e44668c9d1b2e262452a80c880f301dc69d8d9f11262b2456282bb05ce33ec28791e500f2347c6e79231124a366c39a8cd11b0605e443980dd096e35dc2ef8d6880f3224c0f28b2b038a2dac6938cd0807701dc6cf8c33012a34ec15d8cfb0076347c2078c1a80c7015c03b806500c6003c10382f880c700cc03b806500ae01ec36680a103ca2244031840f1b9e48c449280790e6a0eec9b18179017a33e46ce8abf1b0235d40bf84d501ba359c04080f0817b24940bc8dcf077648c4463869319fa2b2c6c28d7910ae05fc26a80dd1ad61d9404085fb01e9018e03b803300ca015c03d80a111220794173850f05761b34072806316ae335c54c8a9d1a4205fc8f288c90b3a058406e8d170206344c68a808101e232b496b807f035a02f405c40f18bf61a4425b87d50bbe2944333891703a1018e44881e500664c3403b80f10366042c93d92d70222071c0898a9319fa01fc708819d0172018c48b868d0302482a089cc87165602e4566807e82174a4c17581c506c233f467b8a3702c226246778a55044503c60f28b5516da07141f9896925250396173850f261a0e8c69381bd01e230b49b1820f256e31ec1c08ce6814301dc02b81ea80f70284007841100f5028607280a1081e056c03c40a183d6039407880a10216084c5508c0a82172d545a5864916d903c644881e505ce143c15d812526e6347411e936281cb4ae44638cfd186a084c9818079081e4ada02bc07700ca00cc02b8c5718ea11ac072818f09ba315c1598c4d18e62a0453f8c5308324bc412740e59046103c148405780ae003c99980570822019460e80570822003c03b806500f7001423586ba80af0acc032807b030600cc68f80571866039420c405780ee34ec67d8d1f07020aec36b81b704262dac02b8d9b1ad221dc6598a470d1e1a844c689e70a86360c0028a870a1e3344948934118f501ee159818300ca00cc03d84dd0832015c0de820f022610dc0728cd71a3a2a6468994a90eca02e46d7887125a10396019927109ba01dc12e810b15222a2c1828a9e80f7060c03b806501ca1df420c82f10306136c03d88bf19f234e46188871110d03960c1807700ca0aec019841901e2015c66b8d1d1a26215c3478765000a0bc428780e5117e230468a88710f9a1fa44458d17258e28ca078c18300ee019415d80330832015c002850f252222fc460814b03ca224408e80f111221f34469814f01ca1fa417681c51816339467685e519dd053e3098cf6829734bc66c8c19196a34e43b288570976097c85d85490525047667c81c5199d03c625884fa80cb084408e800f2666084408e840b00ee208c007806517be00144538bdd04de22dc5b98bad17220a3c4c689850a7e28cc7978b2d01e204045e3853717a5047610881c3042201dc2078b810066047469394a709ba1abc35f81e9185a2f34174411d80ee103c172406580ee2ed2019c06500660a52032c033023601940198077057a2e041f4880318ea208c5a78a7f1502315c0de841108d631342378c7325e202e434b80050f9e01ec96989ab0a1e311470b822b261a4d041f784af023a090438791111e2e1f5c834411b969e103c6294065974e00ce0328033081e06140d34079971a2db2019c065006601dc03c811b001e104406681eb000a11ac187411b88320aec173850f03d604946cf8ac51592347c67d8d9b11260fcc9788cb3035a02e408d8c32824b07ac092937319f2) (q (ReplayFast.packedGroup 6 0x13423a8766809b1d7c5f18763179500de00c802b0822005c2078023006647f40588037011a024464192030c760544225804d280a05da026c40f004600cc27a84a6806f00cc50893e302ce17141178b3c805710440118033009a06143e384110066013425592af030a29f401580f5081e171403b803702cd03d600c8411002e103c0118033011a0034253863b17da08ba055c2c11dd900ae01984ab0822013401192af030a017c9ce80fb050e00aa02fd2150f5e1dec2a385cb0b8a3182015c4110066013425580fb23660614957840f004607349ce8a1105064e4c04b81d70056110c8218475033e3fc40868fb720b60ec401f872d00be02ac2899055275e211c0b5886b0c7a0632074c033152d02b61b5812480ef5074074406f834e4dfa011c40f0822006401984ab002e03d46d6806f015a1b6c2689285263a226c8d187e90a2206040e581ad0392023490187991ba2008c9f681c50cee00cc255817700ee24120e4c01901ea36b40569285263a13448d187e9039600cc288818110f619c400b83ef190201bc0e484aa83971a1400a809119564e9c6879252835b006401980f51b5a02b494284d123461fa42888181263a21ec338801707de320403784ab035a072650892530e4a20c475a82cb1986202c076850713a506b600c8033095613446d6928523461fa428881810476042c98e887b0cee226c36d8017011a480c3cc8dd100464fb40d681c581ee0b2a0d6c1d7012e005c01984ab13de05dc0e2933f0cea4ea405c8dfd0312328c5ca418184a632ac0c340ad815a040e019823525fd02b6081806f01ea00cc25581810a1e06b479989ef039207ec5bd83a7044641140e580ad001219d49d48dfd07724bfa0e5c10301ea06042878033095601bc0d681c90395088e034945683f700cc79984ab1422110c0e5c34b039507260198b3112ee09ec2b5819100d2056441b41ad8c4a06b40b381c9068e01b42b5883a839318940d681670302037c081850f00de005c01984ab03960d3405e82b51c1e21a40e441cba5fe4d8c11d810a835b060407a810300de005c0468097088606440e281cb0a1e06b20e5c033095636ec3a4877911b61c9c06481c980f637f20e2c01901b2320c31d80df011a480c3128033280a054441e843d02ed06b604b8625107606b4a2b8838835b006431280f500de02340c080970886064441d834b002e036464181bb0c761bbc900874d03ba1a1c5569362832309d44bb84cd06a1060600c80f5020601bc00b9157030218949ee8165011a02449018191068e12a441d4191806612ac16587b9002e064437d92ff0476143c576810b26c5064600c803309560b2c3dc8c3d28ae46b431c94050b6e143c22b88470322021a0c0c103006612ac03782cb22ae079c034808703024d5c0c8c1d703ba196403d418182be05a4a058180820701bc07a8dad039a00cc2558a5904a601349b083e104aa28541ef818707a2240c0088013002a1bbc379850f28164d4c1d380fd025637e418492ff125e25ec0e281e503f62d32037c0f5006601bc081815797e61e5a081c06f01ea040c288410d877e415a081c033099a134430d810d14ee02c49cd81031d71043601984ab05be242c9b192ff016e0d5411d8165105e3022037c0f5088210e421f8433002e00cc0378d01055e0ac40a8815707a204340b38625166206440d68a1110620d4a0d6c1c9033315ac41a4191830201a413d410d803205649f1810d068220ec58588390e4a1f24224863b17d9055e00c8017006612ac8ab816902be4f8c0868341030220d40ab8a152752074c2cc92ff047601ec9bf4181a6c20ab20abc033106a28549d4818125fd054600c81d702a101be07a84390866107c0e68033095604b430d879702ae01bc57c8165106220bc0c88b89047a00cc61f90591f6e0fac100832b0359064601984ab243e06447b382e32145064616b828d2191060601984ab047645fc9bf83b9171101be019815722ae1e5c21f84ab1c7a06444858013016e05940af861f0c4a20cc0eb81dd1a3649b4a02865901721b440378181044506460198797095620d46fb92ff26c60adc11d80b71641055e09480b1191a4e6c081c9af266903d601981af006603d47f5804c81eb00cc2558511000a090426d84dd020639ac957824502ae0664034827701f603d467d84750321066600c86db002e189494380d90f661ee40b3818315de077464188bd0fca06620abc15717fe0ad450887252402072a122c019002e46442cd80ad1e6604ac3f784228483001497f846103d503d623d80f4820700cc08184aa847b40d47a782dd207d08d61328210846735046a286011a9908ae3068b1a841f083c6ea407b801e01ea113c6770cfa1122111ce77136a381a107c2c31c3d08266ee8e1b05aa3942103d30d043107964d08f728287006400b84d11d0e0a9a018cdf9058644a48518f1322760c7c0a18030838b437488090fd212e3c2488381c51ef900c62af803081d7012428781e501d6003c019890303d31cd491592530385079607581d180660f7a0e2c1490abe0c4c01841b3a67219120d8d07f11560b5489440eb81d600ee007803a835b13f426189a91276089a075c00f0e6a070c0248dad174e1cd498e868504de134401984ab0476067422c87a320fe41841b58d731b2a30bc065898304023d7c05c8fbf23a6) (ReplayFast.packedGroup 6 0xaf44f14293857a0a820fbc2bd03ed0a4615e8668851f0af41834285a83e12aa08dc11b095509d615e91d284e70af4481426d857a27ba012c2bd0049099615e8b30830f0af40c341f1857a07c212fc2bd1345097615e8d4884b70af448d4259857a1e7212bc2bd12b1095615e91f284a70af475e4251857a4f12127c2bd0cf1032e06584aa849b0af41ef4245857a2852120c2bd07c108f615e944483cf0af40f34235857a47d2117c2bd14b107f615e948483f70af4a3641e9857a096a0f0c2bd1cd501de03b84aa83bf3bd425541cb857a2be20e4c2bd24b5071e15e9360838b0af44c74009857a00220ddc2bd071906ce15e8f0483631edc25541af85ee12aa0d6c2fb095506a617a84aa834f0af412a419f857a095a0ccc2bd04a506463da84aa831b1ef42554185857a1f1a0c0c2bd0f9103b615e80ec82f71efc25541778f7612aa0b5c2bd0f85058615e81a882bf0a9425540d781ae12aa070c0e1095503463348c1f12221b3c8c7408197b6365c068808102be0922015c0290055057e01982050e6a2a140d740819b2e0344019800d010230bc6d681af040902060408b3481e722ac07981b082af44e480983c120b905461ec83db0cb1051e18993da822b156c5d04113947a044c6f7833f0586401c32090ee8227044c08a8dfa824721d40068290823325dc0cc4117842205fc5d54105806638f494287e1056d03d6006800f0832070c049c6e3005b048c08b402b8e6a30c46cd8625001a00cc2558205001e06bc00b86e303da133c4ee92fd24324c5c0158061038e03d408280b901264f7499a92a5120646d45a1802d19fa4c5466b402d88f61b340c4885b2582021c1bf8861108a115a014c029118e00b200cc0190231026e00c809a826f0064153407f803201fa099c019028d035600c80d481df00640774125803211ca08dc0191a69043600c852a8213006427240f580322fb2074c019286d038e00c835681bf00641f740d9803214ba065c0191c75030600c8ec0817b006408440af8032471a047c019011d02b600c9448810700642cd407780323842030c01923c9017e00c91aa80af0064577404d8032267a01dc019235900de00c870c805b00345b58bdf005a003c01984ab000a119c69d92d90dbd00b601683e900520034463813716d500ae00c84cf13ba4794339802a805b00a4463800d006612ac5ef8b6b19f6347c23a8005035e1b8c36f40299b3e2f840068b6d0066081400781af00521b8c20c402b979214d2006c02b001a2e9a015c019005a00ec2078625001a104400b802b0d2e338c9ac882309a20fbc3dc8507107900ae01b8019001a00b463980b90822005c01d8625039a00cc08d8c4d10ee00ac6d7850f0eb6513c1f7403b801a1f3a016c411005a00340e6803309563ccc05c8c731702046c6348c7518ca313497880cb13be1f3c62b858b18d900b600c8033006e3ccc34b800d0822103c00b802d007649b402689ed29524d0c411865927de075c0cb8eb50d5a1abc22b814f02be02dc05e890a809b1044019850f005500ee00c86970822005c207800d002a02440cd857524a6208c98e87ce805b006434b8033082227cc00b84ab00760b3c16f80b113c62cc44f780ed001216642ba804f266200b432c8e8707f603a4772403b803200cc2088017006e3ccc00681cd0a1e06bca54811b18d231945fa81b703c61f3c9428e3d188a1f343f484bb0a5a31b201bc00d170100b6006840f104500ae132820519f5008e00c8056801b00340118734801b006401584110066008c380934326c20034075850f08b2005c0c188c1117e1e2c3388aef01ca02e401d826f006612ac11d8983036636541b59064805710440118735030600cc2558023001a1044207802d005600ec11d8735059603ac2878037118222fc020887b1422075c8bf933f01720624137402b80461044006802d006603ac2878f0507be240c3c99253005500b600c802d012e110c0468023001a03ac06c80df07a200cc208840f0a1e005c25581af0076480c11d815108720644085834b0dcd00b600c8411002e0034287802301d6037c1e88033081e00dc250802d0b8616d40d7804d087e1104307867f0d86307c0ef404d8066008c208800d081e03ac287803707a2284403093f901be128401681590b8616d40d7803b0b7e030422c8191003a07a439a817b28ee4d7c44d80c90d8621440f08033095608ec1e3898112fa0bc4137892b146a07f43668d9b165a35a2016c0190046003407580330822103c287803707a2284406c80df002e12ac0b3806d27c6502c1a3802d0dde1bec0568e0f10d6329c6fe40378032005c50a877b0d32025c31187ef02d2108c02f8bed0ad618ec0dd8b0b254e1dd4394813302c200ae45f8734801b008c019800d0ef6025c015805f01c61eba015c033005610440068a1509560b7c011879f01d21442006c02b082200cc00681571fd5003600c802b0822005c0118033095601dc0588037072a020c04b8c830c760034057826d047601349c99038815f043483b80af2241020e03b8037006612ac04180f5021b043416982e12275043684282db20bd03d601980770056284420793e302ce018404180b10822008c01984ab009a1a643118a570b1101361368475009901de0158411004600cc255939900ee28449f1815e80ef025c0eb826d0476)))) (q (q (ReplayFast.packedGroup 6 0x5c02b80df001603a201cc003035e007404880070066387c70e800f0159007600e8003012204444018243035e06b401981a3083e00e482f903d1eba4134185814913f246ec4b583771422075c1584039822200cc0d181770322003c00b882d17de015ca29401d8eb602440d780330072075c00e403982f6027c0198a40803b284402c401b824e02fa001c1110066068c00181770322003c00b8bef00ae03a4a29400b8db6003c434864b249221b403681d504fa074c8e84003816a003c048886d00061d6c0038243035e00cc09d828d0066023c005829b0d661ad41ff8457064a39d2001c091000e090c00780330006006c00e803910da019c047800a807301240078039076e3a2c74480ac8073003c762913f1d8e0a2c0058f3703b2370200ec0030036044400382430092007401c83b7221644fc0519181105e46141888c448147000c00d81ad003a012401c83b71f5a44fc121910b022205dc401800f002e00cc0a6822d01b6461201cc01d0006006c0888177048606b40078017006645447c9911521d21c8401c80a7231624f48dd80a3229e036e0748bee803b000c00d801d0121023e325886880db005c1ff80de80cf1b7436d86b30d6a4f8422b83251d6100764368007001e00cc033801d249209e2033c6710cfa002a00ec11102ee003c433806700da04440c69209000e00cc37d884504ee0ffc00e8fc7155d0076088818d000e090c0d682b7003a3f3405f82b8803b161c8998f8b225e2c74788401b8222003c00b874f019620cc048818d000e00cc13b82790022006c00e80db2412005c9d4808f0839036e1cf81a2815b002c0ed8dc0800704d40018111105a17e40488191006602b40078bef28ae105420e80db0e9a076c52140b580660162001c135012204440c681ad009200cc00191151f160edc89f9209050244ba001c135012204440c68803035e06b40248033016a42ac7b583b7219a48248608003027728440eb8dc0816b04d4048811102ee06344018243009209fc09d814d00060504185837712de25ac6b791bb0169050687483b702e9000e0a680390e46169c1238f2d128a085c8c380028277090c0d68f7b061604ea09ac111048606b40a981411f1604d47b541538222001c1218033106620b40b4818b2126054c862418b806609fc02c4169a13e436489b83231b0d05060888803000e090c01981412266428486d882f014e44f419187470f0e1a6c2ec8961115e062a0a9c3111b0d050608882430282430c84a882f21960c4409d41418222090c09ac1350277001c0198d86826b0c2c18b9103105e4422048c0910066003c0d186e3082902460da886d0222003c019809124924d0c43483a11086086c34b8c0d0c3e2e8c79a412f828204d476940bd827604ba01acf3f02a600d2048c033034600cc10d81b510da04440d6800f006605ec1ce8c0d0382063400b816902ca455c0468091017a49249a188690a9e210c34b8ef30d4e1a1a0dac11102ee003c00b803317de03a404f84e30829056e0ad814b8296403c1db901682970ed45c540cf801e50d4986814b074d02d637093b6814b210c9a140078222001c3f58096800f001c01980a5015310c40d140a58066001c052884b109a23145f740a5800e04440078033286a070c20a408b839a0d42038c03b08ad001e003800f002e04444178177032200cc0d180a5012d001e0388033011606d404581ad0066001a038c071035e0124054822b20b902a60d78071022200cc0d1841f0612090c0d680a91eb6412c7fb80a7019e27e2054c0710092107c0bb81910612090c0d6800f002e00cc05a81df076a439c4fc895b1ade0aec05441df883e05dc0c880710612090c007801708b200cc80489f912b635bc0ef82bb905a08ce0528bee8457444c1da90128153012422c8cf30152077a0dac1d7043506c60908c0c82f700cc06c4175a1fe194488541118066111a06cc00f0829027e01981a28117027c019808a813f027c019920f0345027e01981110449022e87d81a280e3022404f803301b22a540198071013e022c0c885f9015903660198071013e022c0c68d4281170364045822a81b32c6c3058080811702046a186150115027e038800f002e00cc04f80891a8606340bd81b1034602940ba409f811217e40d6803301b2391c04f40d980e217e401980d9010217f472b8d4481b301c42fc8033032202b60078017107602b45f788970369029602b925880e301c404bc03317dd022e6a28605163501c63f587f50f1617e4007803300e205ec15d80a50116025c20e407180661fd43f5800f002e08cc06c834900e217e40d680810d3a181407c8163012e104a119c08904650aee0bd8b4501490ae60b48af6856f06b40b142b1801e486c10d4271a0823fb41dc9036839b0ffc1a74049801e012401341c3801e005c12182710195012600782b70562070c5aa8dad0091070e0e6800f25fe003c0e142b7801e07fc5d08319001e00343b542b58f72141c92842b1801e302a156c7110e860a243b4412f916a3cfc0978f88855734a410b8bb485530aa45ef8bbf08be2ed2154c2171a5211ac6a842a792f6450c1688f8e854b119c69d40d1857a0342150c2bd11fd0a6615e89ec84470af411140f1857a03c2019c033095501a615e806881ff0af407f4205857a081214bd3830955035606a84aa852b) (ReplayFast.packedGroup 6 0x1e201dc3dd10d201340cd924900760146019850f001a103c148829303920abc13d834a80770f74434804d0336005c0cb81d301c649240b0800102be014c3f5803b00a220f44428403181a137c0ac828480a30f74434819b00aa00cc2878051001a07241a84055963e2fba01dc7e30fce012c1ee801710621c9c43480a50076015421d81d302120354606405582e2065ca30845680a70f74029805502b220e202acc97106a227c1ee80170e4e08ca029c08b0829014602887e700660f7400b804b0136143c047804d00a600342078293039204641a540538096005c0d281c508760864a2f82b502e601c2028c7e30fce0f7400b80010e5a292c052884500a20584025850f009a115c35a945f001a002a028c3dd002e1cb452588450fce1f8c05280a9105e0234287804d08ae1abc35f81ef24261742027d1a3117e1e2c02b404d83e6027a01ec6ab0d5a15dc026879b00ae22f201bc95313ee252c4d9855f191e1e9c156402f803e098405e402d8412083c16482bf1bbd008e019845d179e031c570402180a20034073401f803e008c01981f308664c2c00780211e0e249420c4021803e008c01980490f1e06043968731030a00840168063024605b411d88571ec641940a4845d15c100b601981f30866003406e802d04420842016c105234602dc07b4023803e1e3c01981810e5a1cc4010851115d6008c00288a7004b018c00680dc804700cc26784d903c1007e01780210066008c3988037038e0a8420880250326007a012c03300d200bc0118025038e102c3988037002209ec20882a1036608c401680210446007c002815101de00f2011c02f0045009601780210c2200cc14c802f00421cc401b804f004a0f6c433404f80660f2c0e340258122009201bc19f006500be019800f038e00cc01080ad010e0124016829903e638f4017800d009d00be108803303e6143c0078bab042601ec5d780cf261a07b44ee84570ce61ab4029402d8f1600dc0548049004200cc016800d005e021c0f9804f9b5a039a016c78b006e01240078021033a00cc287802f00d207cc027882f0f1605941a3802d020e2a1490c8800805b00cc091823b0216241c032802d08310146846885701b9013e10c8a85019a2eac10f8210805f00bc019403780421e2c0198611005f1cc40c040258c2200cc97a805500a2044c05c40238c220086019818500660a6403488030042010c07680b304c2057412e8295001a04b4012809304ca13f42888a6b15d202749138005004600bc01b82d31f6a1774828823d15064e7449080fa806f2ba47e490430bba414411e8a8301824e7407d92b5050631ca017c033000a2ba427e82c705823edc2ee9063047a2a0c060939d017e22244538d9a8047360c1028bd2804300cc049826504c229ac0ce80690532008439681810f1e1e343c5934308160f3c13d80372666008c01788bd104603b433886811422340c0278585044500de019829900421cb40c0878f26860f740514021833a00cc0348261001a024c1368265004210ec0258009079a102c13a814f04f600bc01b403d8422119c0f5403794d600cc0b38d030f9d00be53580332666008c4118d031985008e268844c80430674019829900d209844018a6b025a0094049826d04ca0084042840b04f600dc07d80a309a238f401180df000a08f4417802f0e1e00f49ce8ae90ac20652051c03304c229ac049800d024e2eaa01bc03300d20994205827b04c20a645358025191a1e3c05180370e4a043a042c00d08320acc08140218042102c042402180420ea41d7403d807a0b4c05540bfa0ca421c82080bf1f8104be8418157057e4412093c135025e049c0e780ab81563bba09ac1350276073c58a413b96520afc78141359fea073c778412f85a60b1c99741279fe20b047f740938002098400681f3024e099c0494127801e0004130800d0831045e80b82bf2019019e033821882231cb49a1925d08920a62087ca110245039e031885702d9036e00680668197003c03d8869010d0066986801900bd02be43a8f071845009e77d90cf015d007e308803309fa007c8aa8251022500560cc81a7002a0a7a010c02700424de45d04027804e00cc010812d00922e848638ca5248a0d646d681bd19b2097c9be846721a5008601080cb021e2e72065cb0f001a0124288841909960b9c5d040bf850e0872046c161000101d60468074817b0b2c36240b584aa0002056c1e7000102a611a8000814f0ff414e40a5846e211c01b40a3849e00ca048c6ad08a900f65948eee806b00d4151803d025e3b7a01ac0bd006902161d581b8807b00f445a82a280db28344a989f712a223ec3a1805d0e2a157c472876906da0212033c0292119016608b8048807b22d401e4039817e0332018c2c5031e039c7bb8f7b028e3b4200ec03121b9002e0688260800f11040fd40038dc63c1c20b4001801e00cc088800102ee005c02d4001806602a400e8003000e090c0d780330002002c36e86db0d661ad49f08457064a389a000c039003a000c04881111006090c0d781ad001e005c31c800122f236ac6e980cb028a1d4c3a78e3303f208b2005c01d0066003c048811102ee002c00b8bef01be25e41ff80cb00b2105a005c033001604440bb800f24ba0294019824a80b3074c0ed837280172fbc00e8111012205dc0c88007001e)) (q (ReplayFast.packedGroup 6 0xc402c4019806600c4003802d0cea016400780170a1e001c01680bd003200cc48280290062012400687cf019a21a45d7823b06d24cdc10084431f6d00b62878033005200c4003800f10da4d0c9a288691086211499b8043005a014400681dd19c60cba028c007009a33840334043801e00a443486cf0a1e00c400b80190b96521c033402980aa00cc014803100f6010c02c81dd12e600ba021c033000e012433a801f0d9e3a340288908805300c40038049001e015401980871bfa00a400f85cd0b8a3a34097804300ae033400680b90312045202bc155027e3f52021c25d00650066021809b00be006405d405580622fba01cc0330071013e542804c806300c4019804d04ce0362020c0c302621a746a088770976154a01cc0891a9d00c60b0850f0072001c00780170092060c02688bf0ce221ec020801f00f2013c9a1826f01ca00c403d80288083143c0078183117e19c402680390db6001c02480bd01ea096c1478dd110d205e201cc007001e060c0b0850f117e0134338887b014e1e6435781ef007200342ea843b268602f201cc1610a1e0134003800f030622fc05387990d5e19c436d8017001602f40279197019500be0038161001a00ba01bc161001a001c024800f0b96096c2e693ef017201ec9af81890053045c7fe4023801e21b40884007800e00cc004c08f0099001e0b080092616007c01180b123fa323453b85bb0b9a172c02b8007044e183c45f8029006e00ec32a40378012007c011930b0162001c8fe805714ee089c45f93d90053007c2dd85cd0c1e172c00792a112ae00a401b87ce805301dc14840238012007c985800f002e143c0118029034a4884006816d00c600844698079010100a600480290dba1b6c287930b00ce003401040298012007c36786350046143c01c930b0f1e16dc0f8803b27de255c3388673117e00a201cc441009900a6105806680470134011802903fa048a014c04d0a1e31cc01480ae80470134004800f038e143c00f801700461ee406f8027809208ec10880271fe207d47a9402786aa0da49b18027019900de287804902b60d540109363004f486406d40238872003c0e3878f0092095c04280550082468c39a4009809a03d40048241004e10cc079800f10d2110421f843900920084460826703fa07dc0a1802502da1ccc46981230102047c11d8105171220741f580231e9d00860108210804f00240078e8710d210cc0588129004e03d404c826119c60862004c43f086600240e591a3042203d4010c0cd042a087c5d792211755002601c84330092002403793170041002601c843308720124058800902b6022c41082d7262e00dc09e806b01b600340828248801302c40388441087e003c0258009183e0a44006823f034a1b3c329809d02ce32a463c866c80e301c401c843300924c5c048802100dd0246219843f088200e40498795001e005c0588009183e0a4400680910e6a1b6c09b80ff0e71024e8d188350e6901c601c8433087213f4024815b01160b7441082d7262e00dc012813d114a421c7b189210162410403581bb2346036a01cc08f006610cc0078273048a024c03881cb013e003492981bf245600e2038c033001e20d403880eb00f64eac0f4409f886610fc047820d0066061c10c409383a2023a035c06b020a0332048c08f006610fc2198835039603d408e408f81b2099c5f7405b801e005c02d8446810b1cb43c7816a80f31ee406f406d806611ec2348bb480cb072402f405d891e032448840578872094a02ac15b00aa09c4143808480ab052c146827f011d014602a8056807f0b5415f8f42806f3ec47dc83b91f8100c60c48810803b0fa4007822f04e60fdc032801d006200fc1688df9031e436c7808289006d00fe7b380fd1f163e1c769803780ba00dc911403185ba00c200ec00f045e00740288a2b00f23df47d58fa91db63db4186803f00d901a64cd8049012201a40288b5e8123266c04982d1058a0242049c97b0772079200ec01d1f1902467c08f8f07723d12047d00121560ee4866408b8116023c8a983b52061023e1e083b72039022e8448ffb077241b2042d0871ff20ee4835407f808e351a03ec08916b501e66f88fa5058a3dda01ac163006a03e2013c033002e36b497e89dd004e01fc21d86730a6a098203bc00d034901d6006843a80e71b3c07840719c7a28ec1144069a28640541dc911680cb0fe400a405180920b0c16e805080af0f049e7405585aa0afc1e08f4280a34434028824d201501461d6822f22020ee487582731e12091400a910707d20fe4389909713621d0c14491cd04d500ee01d8dc107ba00ec02888690266143c327808f04222eac10f8213019a04345d7405180760f74434864f0c6a1b9474380b500a2015c01980eb04821e4c2eb80bd0d621cd412c8a8500a9015e01d8dc080a30f7401d804b002e01440b0809b00ab009484688d3049101461ee803b087605bc0268033027100ee1ee88690c9e18d492486e51d0e023c00b81d703a6065c0cd804d01c600ec05a805500a2058460680e101ae01dc06a8e8f00ae18a436c807500fa098c039888480af0f7400b80d3141101560d880eb001a2074134859480770f74434804d033600ec721805502c2000414b405587ba21a40cb803b0336005c0eb8121009a074c071813300c6014e0b68211118e) (q (ReplayFast.packedGroup 5 0x46a240138002030a008c0011aa100360008bee800f0224003400b80160034002400f80021412006c001083e0aa2005c001150a0aaa004c0011819001e0008d4e8007111c000c0030016001c019800900020092005c4cf000d00262688002800308440008204800f0004288400580020012001c001000a01b45ef82a500650006000873500060024019800f038e002c0078003001200cc120800101d6001c00a804d263a19c4039807a8003000c0068001001e071a006c00d009e004a006c00d0066030c0448d4f0a0a078c0078003002251e441a87cd107a17e411c8017009211640268bef02fa099c3f4821302621a7403e81b7097604044c182032262351c49a8d41024a273c2f18d428023004c0268a85002220f4006803300260134133817d008e20d43f492cb000606a400c86270c4a350c02080388033006c58d4013801a025a008c00f003a21a4006803317de000c395800d035200cc003800f002e060c06f857728ea1de400880130106006401e804d0fd620c4274812b00690076001800d006608e40248459003a141403f8983007100760078003003a4eaca3a401d80061cac0068033000e003c00b804d17de016c21880e91072514c01e8c9112590066001800f0d2a4d3a00ac97b054e0b0c4a4400d801a0934001400d801e000c1228241000e002c4cd8069003a0052005c3d10007002c003804900aa00cc0018675017a007c0bf81890172003400c8260801b01540248007001600cc0018675003e05fc018800d1755007e01882108007015428780310422000c0188ab500aa007c01080b900331b3c02a803300160064018800f17560134006850913ca1a5c3e7889d051e009a010c055003e00cc0058031000e0124007863d031200845d58869006d0086484803f279d002e0058001003200c40078029003e00bc010804b183e172c0168099091e017420781db0076008c3e7829b161500860058029003e0064018802127ba1cd2010c021006200ac04a402f801600a400f8021000200c4017802b012a00b60148021001a00b2017c1710d821ad4007807501a100ae014800b003e008400c803127ba014c0124029811a002a010c0290016000e0008003003e00c402681ff03da084401580208007003c00180c48053002c000850f02c1002e003800f002e0154019850f017a012c005806100c9002e02a803101b601540198007005202f42878031001e002c36080208053309c0d582d7057e399a00cc055001e005c00c80450052143c03081d7005b00c40334029803201140eb800f0052143c10381a0805300640eb8224803300c45f780070066006400f8675005e) (ReplayFast.packedGroup 2 0x4005800c80030024001800d000a001c0078217003e002c0008d010032005c00e8013002221dc0db84bb08f6046c00a8101014224cc4c4801b07e900060008004803f003400282670001005600a821717a5000600082a8803b0004098401b8002318a00cc0011b0d005e0008aa4802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36146 : (runProg 6 (evenMask 217) (s36146,get4 s36146 0) p36146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 18] [40] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h84 h88 h92 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2839,Z7210,(R u1 Z3 1)⟩,⟨(R u16 Z732 16),Z3773,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1394 92),Z5224,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2055,Z6180,Z2055,Z2055⟩⟩,⟨⟨Z161,(R u107 Z3044 107),Z7466,Z161⟩,⟨Z992,(R (R (R Z4296 u48 48) u84 84) u112 112),Z992,Z992⟩,⟨Z1544,(R Z5440 u124 124),Z1544,Z1544⟩,⟨(R u107 Z2238 107),(R Z6486 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z320,Z3373,Z7614,Z320⟩,⟨(R Z1144 u88 88),Z4809,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u64 Z1629 64),(R Z5648 u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2515 113),(R Z6806 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z472,Z3569,Z7835,Z472⟩,⟨Z1255,(R (R (R (R Z5083 u48 48) u78 78) u84 84) u112 112),Z1255,Z1255⟩,⟨Z1883,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1883,Z1883⟩,⟨(R u49 Z2682 49),(R Z6971 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z2855 64),Z7258,(R u65 Z27 65)⟩,⟨(R u16 Z789 16),Z3822,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1467,(R (R Z5272 u48 48) u112 112),Z1467,Z1467⟩,⟨Z2087,Z6308,Z2087,Z2087⟩⟩,⟨⟨(R Z193 u84 84),(R Z3153 u126 126),(R Z7507 u88 88),(R Z193 u84 84)⟩,⟨Z1065,(R (R Z4536 u48 48) u112 112),Z1065,Z1065⟩,⟨Z1576,(R Z5504 u126 126),Z1576,Z1576⟩,⟨(R u45 Z2307 45),Z6587,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z347,Z3439,(R Z7655 u88 88),Z347⟩,⟨Z1160,Z4872,Z1160,Z1160⟩,⟨Z1748,(R (R Z5701 u48 48) u112 112),Z1748,Z1748⟩,⟨(R u49 Z2531 49),Z6851,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3602,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1299,(R (R (R Z5122 u48 48) u78 78) u112 112),Z1299,Z1299⟩,⟨Z1943,(R (R Z5869 u124 124) u126 126),Z1943,Z1943⟩,⟨Z2742,Z7006,Z2742,Z2742⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u49 Z2902 49),Z7409,(R u1 Z45 1)⟩,⟨Z899,Z3866,Z899,Z899⟩,⟨Z1501,(R Z5332 u84 84),Z1501,Z1501⟩,⟨Z2175,Z6368,Z2175,Z2175⟩⟩,⟨⟨Z247,(R Z3261 u128 128),Z7547,Z247⟩,⟨Z1097,(R (R (R Z4699 u48 48) u112 112) u124 124),Z1097,Z1097⟩,⟨Z1592,(R (R Z5561 u48 48) u112 112),Z1592,Z1592⟩,⟨(R u109 Z2327 109),Z6676,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z363,Z3491,(R Z7682 u88 88),Z363⟩,⟨Z1190,(R (R Z4901 u124 124) u126 126),Z1190,Z1190⟩,⟨Z1784,(R (R Z5756 u48 48) u112 112),Z1784,Z1784⟩,⟨(R u49 Z2578 49),Z6902,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3658,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1327,(R Z5153 u78 78),Z1327,Z1327⟩,⟨Z1983,Z6006,Z1983,Z1983⟩,⟨(R Z2781 u126 126),Z7080,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2982,(R Z7430 u88 88),(R u1 Z102 1)⟩,⟨Z945,(R (R Z4102 u48 48) u112 112),Z945,Z945⟩,⟨Z1524,(R Z5381 u84 84),Z1524,Z1524⟩,⟨(R u43 Z2216 43),Z6430,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z289,Z3319,(R Z7576 u88 88),Z289⟩,⟨Z1113,(R (R (R Z4763 u48 48) u78 78) u112 112),Z1113,Z1113⟩,⟨Z1610,(R Z5614 u124 124),Z1610,Z1610⟩,⟨(R u49 Z2491 49),Z6739,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3525,Z7777,(R Z401 u80 80)⟩,⟨Z1208,(R (R Z5031 u48 48) u112 112),Z1208,Z1208⟩,⟨Z1856,Z5798,Z1856,Z1856⟩,⟨Z2646,Z6943,Z2646,Z2646⟩⟩,⟨⟨Z618,Z3713,Z618,Z618⟩,⟨Z1351,(R (R (R Z5186 u48 48) u78 78) u112 112),Z1351,Z1351⟩,⟨Z2018,Z6068,Z2018,Z2018⟩,⟨Z2815,Z7141,Z2815,Z2815⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2843,Z7221,(R u1 Z9 1)⟩,⟨(R Z772 u80 80),Z3795,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1412,Z5234,Z1412,Z1412⟩,⟨Z2062,(R Z6188 u88 88),Z2062,Z2062⟩⟩,⟨⟨Z166,(R u64 Z3063 64),Z7484,Z166⟩,⟨Z999,Z4374,Z999,Z999⟩,⟨Z1550,(R Z5461 u124 124),Z1550,Z1550⟩,⟨(R u43 Z2244 43),Z6514,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z330,Z3380,Z7624,Z330⟩,⟨Z1148,(R Z4824 u126 126),Z1148,Z1148⟩,⟨(R u16 Z1639 16),(R Z5661 u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2519 113),Z6814,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z478,Z3575,Z478,Z478⟩,⟨Z1267,(R Z5089 u78 78),Z1267,Z1267⟩,⟨Z1887,(R (R Z5853 u48 48) u112 112),Z1887,Z1887⟩,⟨(R u49 Z2700 49),(R Z6976 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2859,Z7262,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3842,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1475,(R (R Z5280 u48 48) u112 112),Z1475,Z1475⟩,⟨(R Z2096 u112 112),Z6324,(R Z2096 u112 112),(R Z2096 u112 112)⟩⟩,⟨⟨(R u1 Z201 1),(R u64 Z3173 64),Z7514,(R u1 Z201 1)⟩,⟨Z1072,(R (R Z4572 u48 48) u112 112),Z1072,Z1072⟩,⟨Z1580,Z5521,Z1580,Z1580⟩,⟨(R u109 Z2314 109),Z6593,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z351,Z3455,(R Z7663 u88 88),Z351⟩,⟨Z1164,(R Z4881 u126 126),Z1164,Z1164⟩,⟨Z1756,(R (R Z5712 u48 48) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6857,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3611,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1305,(R Z5130 u78 78),Z1305,Z1305⟩,⟨Z1959,Z5964,Z1959,Z1959⟩,⟨Z2754,Z7018,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2930 113),Z7415,(R u65 Z65 65)⟩,⟨Z907,Z3875,Z907,Z907⟩,⟨Z1509,(R Z5343 u84 84),Z1509,Z1509⟩,⟨Z2179,Z6392,Z2179,Z2179⟩⟩,⟨⟨Z265,(R u64 Z3266 64),Z7557,Z265⟩,⟨Z1101,(R (R (R Z4704 u48 48) u112 112) u126 126),Z1101,Z1101⟩,⟨Z1597,(R (R Z5572 u48 48) u112 112),Z1597,Z1597⟩,⟨(R u45 Z2336 45),Z6696,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u16 Z367 16),Z3498,Z7702,(R u16 Z367 16)⟩,⟨Z1194,(R (R Z4919 u78 78) u126 126),Z1194,Z1194⟩,⟨(R u107 Z1819 107),(R Z5776 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),Z6911,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3680,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1334 92),(R Z5161 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z1987,Z6012,Z1987,Z1987⟩,⟨(R Z2785 u126 126),(R Z7095 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z2995 u124 124) u126 126),Z7436,(R u65 Z118 65)⟩,⟨Z959,(R Z4160 u78 78),Z959,Z959⟩,⟨Z1528,(R (R (R Z5392 u48 48) u84 84) u112 112),Z1528,Z1528⟩,⟨(R u43 Z2225 43),Z6438,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z296,Z3324,Z7583,Z296⟩,⟨Z1126,(R Z4768 u84 84),Z1126,Z1126⟩,⟨Z1614,(R Z5622 u124 124),Z1614,Z1614⟩,⟨(R u49 Z2496 49),Z6758,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3540,Z7782,(R (R Z405 u80 80) u88 88)⟩,⟨Z1213,(R (R (R Z5048 u48 48) u112 112) u124 124),Z1213,Z1213⟩,⟨Z1863,(R (R (R Z5809 u48 48) u112 112) u126 126),Z1863,Z1863⟩,⟨Z2651,Z6950,Z2651,Z2651⟩⟩,⟨⟨(R u109 Z657 109),Z3719,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1360,(R (R (R Z5190 u78 78) u124 124) u126 126),Z1360,Z1360⟩,⟨Z2029,Z6112,Z2029,Z2029⟩,⟨Z2821,Z7150,Z2821,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2847,(R Z7229 u88 88),(R u65 Z19 65)⟩,⟨Z776,Z3811,Z776,Z776⟩,⟨(R u92 Z1451 92),(R (R Z5253 u48 48) u112 112),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R Z2074 u48 48),Z6216,(R Z2074 u48 48),(R Z2074 u48 48)⟩⟩,⟨⟨Z178,(R u45 Z3115 45),Z7493,Z178⟩,⟨Z1008,(R (R Z4450 u48 48) u112 112),Z1008,Z1008⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z5483 u48 48) u112 112),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u43 Z2251 43),Z6574,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z334,Z3415,(R Z7635 u88 88),Z334⟩,⟨Z1152,Z4834,Z1152,Z1152⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z5671,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2523 49),(R Z6824 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z484,Z3589,Z484,Z484⟩,⟨Z1279,(R (R (R Z5110 u48 48) u78 78) u112 112),Z1279,Z1279⟩,⟨(R u45 Z1904 45),(R Z5857 u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2718 113),Z6986,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2872,Z7288,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3854,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1493,(R (R (R Z5304 u48 48) u112 112) u124 124),Z1493,Z1493⟩,⟨Z2102,Z6336,Z2102,Z2102⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3220 64),Z7533,(R u65 Z226 65)⟩,⟨Z1083,(R (R Z4632 u48 48) u112 112),Z1083,Z1083⟩,⟨Z1584,Z5531,Z1584,Z1584⟩,⟨(R u109 Z2319 109),Z6612,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3462,(R Z7669 u88 88),(R u16 Z355 16)⟩,⟨Z1168,(R (R Z4889 u48 48) u112 112),Z1168,Z1168⟩,⟨Z1772,(R (R Z5727 u48 48) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2555 113),Z6870,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3632,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1313,(R (R Z5136 u78 78) u126 126),Z1313,Z1313⟩,⟨Z1968,Z5978,Z1968,Z1968⟩,⟨Z2760,Z7038,Z2760,Z2760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2946,Z7420,(R u65 Z69 65)⟩,⟨Z928,Z3881,Z928,Z928⟩,⟨Z1515,(R (R Z5349 u84 84) u124 124),Z1515,Z1515⟩,⟨Z2201,(R Z6404 u88 88),Z2201,Z2201⟩⟩,⟨⟨Z271,(R u64 Z3273 64),(R Z7567 u88 88),Z271⟩,⟨Z1105,(R (R Z4746 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1602,(R (R (R Z5579 u48 48) u112 112) u126 126),Z1602,Z1602⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z6718,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨(R u16 Z371 16),Z3505,Z7725,(R u16 Z371 16)⟩,⟨(R Z1198 u88 88),(R (R Z4961 u48 48) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1837,(R (R (R Z5781 u48 48) u112 112) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6933,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z589 u28 28),Z3688,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1342,(R Z5168 u78 78),Z1342,Z1342⟩,⟨Z1991,Z6036,Z1991,Z1991⟩,⟨Z2797,(R Z7110 u88 88),Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2999,Z7453,(R u65 Z128 65)⟩,⟨Z980,(R (R Z4182 u78 78) u126 126),Z980,Z980⟩,⟨Z1533,(R (R (R Z5408 u48 48) u84 84) u112 112),Z1533,Z1533⟩,⟨(R u107 Z2229 107),(R Z6458 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z300,Z3335,Z7599,Z300⟩,⟨Z1130,(R (R Z4779 u48 48) u112 112),Z1130,Z1130⟩,⟨Z1618,(R (R Z5638 u48 48) u112 112),Z1618,Z1618⟩,⟨(R u113 Z2507 113),Z6784,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3551,Z7788,(R u65 Z437 65)⟩,⟨Z1220,(R Z5063 u78 78),Z1220,Z1220⟩,⟨Z1873,(R (R Z5823 u48 48) u112 112),Z1873,Z1873⟩,⟨Z2666,(R Z6959 u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u109 Z664 109),Z3735,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1382 u28 28),(R Z5198 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2044,(R Z6124 u88 88),Z2044,Z2044⟩,⟨Z2830,(R Z7190 u88 88),Z2830,Z2830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z2851 64),Z7239,(R u65 Z23 65)⟩,⟨(R u16 Z782 16),Z3817,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R Z5263 u48 48) u112 112),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨Z2079,Z6298,Z2079,Z2079⟩⟩,⟨⟨(R Z188 u84 84),(R u109 Z3145 109),(R Z7501 u88 88),(R Z188 u84 84)⟩,⟨Z1056,(R (R Z4494 u48 48) u112 112),Z1056,Z1056⟩,⟨Z1572,(R (R Z5499 u48 48) u112 112),Z1572,Z1572⟩,⟨(R u107 Z2277 107),Z6582,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z341,Z3433,(R Z7641 u88 88),Z341⟩,⟨Z1156,(R (R Z4854 u48 48) u112 112),Z1156,Z1156⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5693 u48 48) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),Z6833,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z499,Z3595,Z499,Z499⟩,⟨Z1286,(R Z5114 u78 78),Z1286,Z1286⟩,⟨(R u109 Z1925 109),(R (R Z5865 u48 48) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),Z7002,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z2890 u88 88) u128 128),Z7402,(R u1 Z41 1)⟩,⟨Z883,Z3861,Z883,Z883⟩,⟨Z1497,(R Z5319 u84 84),Z1497,Z1497⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6350,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3252,Z7537,(R u65 Z233 65)⟩,⟨Z1093,(R (R Z4694 u48 48) u112 112),Z1093,Z1093⟩,⟨Z1588,Z5541,Z1588,Z1588⟩,⟨(R u109 Z2323 109),Z6624,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z359,Z3467,(R Z7676 u88 88),Z359⟩,⟨Z1186,(R (R (R Z4896 u48 48) u112 112) u126 126),Z1186,Z1186⟩,⟨Z1779,(R (R (R Z5744 u48 48) u112 112) u124 124),Z1779,Z1779⟩,⟨Z2574,Z6879,Z2574,Z2574⟩⟩,⟨⟨(R u43 Z532 43),Z3639,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1317,(R (R Z5145 u78 78) u124 124),Z1317,Z1317⟩,⟨Z1976,Z5993,Z1976,Z1976⟩,⟨Z2772,Z7071,Z2772,Z2772⟩⟩⟩,⟨⟨⟨Z88,Z2962,(R Z7426 u88 88),Z88⟩,⟨(R Z933 u84 84),Z3890,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1519,(R Z5372 u84 84),Z1519,Z1519⟩,⟨Z2205,Z6418,Z2205,Z2205⟩⟩,⟨⟨Z277,(R u64 Z3282 64),(R Z7572 u88 88),Z277⟩,⟨Z1109,(R Z4754 u78 78),Z1109,Z1109⟩,⟨Z1606,(R (R Z5603 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6726,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z383,Z3519,Z7772,Z383⟩,⟨Z1204,(R (R Z5007 u48 48) u112 112),Z1204,Z1204⟩,⟨Z1849,Z5789,Z1849,Z1849⟩,⟨Z2626,Z6938,Z2626,Z2626⟩⟩,⟨⟨Z606,Z3707,Z606,Z606⟩,⟨(R u92 Z1347 92),(R Z5179 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z1995,Z6048,Z1995,Z1995⟩,⟨Z2809,Z7137,Z2809,Z2809⟩⟩⟩,⟨⟨⟨Z157,(R u43 Z3018 43),Z7457,Z157⟩,⟨(R Z985 u84 84),(R (R Z4234 u48 48) u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1538,Z5418,Z1538,Z1538⟩,⟨(R u107 Z2234 107),(R Z6472 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z309,Z3353,Z7603,Z309⟩,⟨Z1140,(R Z4789 u84 84),Z1140,Z1140⟩,⟨Z1623,(R (R (R Z5644 u48 48) u112 112) u124 124),Z1623,Z1623⟩,⟨(R u113 Z2511 113),Z6797,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z455,Z3559,Z7801,Z455⟩,⟨Z1225,(R (R Z5074 u78 78) u84 84),Z1225,Z1225⟩,⟨Z1879,(R (R Z5831 u48 48) u112 112),Z1879,Z1879⟩,⟨(R (R Z2678 u84 84) u124 124),Z6964,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z685 16),Z3763,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u92 Z1388 92),Z5209,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2049,Z6152,Z2049,Z2049⟩,⟨Z2835,Z7197,Z2835,Z2835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2840,Z7213,(R u1 Z4 1)⟩,⟨Z750,Z3774,Z750,Z750⟩,⟨(R u92 Z1395 92),Z5225,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2056,Z6182,Z2056,Z2056⟩⟩,⟨⟨Z162,(R u107 Z3045 107),Z7477,Z162⟩,⟨Z993,(R (R Z4350 u48 48) u112 112),Z993,Z993⟩,⟨Z1545,Z5442,Z1545,Z1545⟩,⟨(R u107 Z2239 107),(R Z6488 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z321,Z3375,Z7618,Z321⟩,⟨(R Z1145 u88 88),Z4819,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u16 Z1633 16),Z5653,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2516 113),Z6809,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z475,Z3570,Z7844,Z475⟩,⟨Z1260,(R (R Z5084 u78 78) u84 84),Z1260,Z1260⟩,⟨Z1884,(R (R (R Z5845 u48 48) u112 112) u126 126),Z1884,Z1884⟩,⟨(R u49 Z2687 49),(R Z6973 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2856,Z7259,(R u65 Z28 65)⟩,⟨(R u16 Z791 16),Z3823,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1468,(R Z5274 u124 124),Z1468,Z1468⟩,⟨Z2088,Z6314,Z2088,Z2088⟩⟩,⟨⟨Z194,(R u64 Z3160 64),(R Z7508 u88 88),Z194⟩,⟨Z1067,(R (R Z4569 u48 48) u112 112),Z1067,Z1067⟩,⟨Z1577,Z5515,Z1577,Z1577⟩,⟨(R u45 Z2308 45),Z6588,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z348,Z3451,(R Z7656 u88 88),Z348⟩,⟨Z1161,Z4876,Z1161,Z1161⟩,⟨Z1749,(R Z5702 u124 124),Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z6852,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3604,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1301,(R (R Z5124 u78 78) u124 124),Z1301,Z1301⟩,⟨Z1953,Z5903,Z1953,Z1953⟩,⟨Z2748,Z7007,Z2748,Z2748⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2921 113),(R Z7411 u88 88),(R u65 Z62 65)⟩,⟨Z904,Z3868,Z904,Z904⟩,⟨Z1503,(R Z5333 u84 84),Z1503,Z1503⟩,⟨Z2176,Z6372,Z2176,Z2176⟩⟩,⟨⟨Z261,(R Z3262 u128 128),Z7552,Z261⟩,⟨Z1098,(R (R (R Z4700 u48 48) u112 112) u124 124),Z1098,Z1098⟩,⟨Z1593,(R (R Z5567 u48 48) u112 112),Z1593,Z1593⟩,⟨(R u109 Z2328 109),Z6680,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u16 Z364 16),Z3493,(R Z7683 u88 88),(R u16 Z364 16)⟩,⟨Z1191,(R Z4902 u124 124),Z1191,Z1191⟩,⟨(R u43 Z1789 43),(R (R Z5763 u48 48) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z6904,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3671,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1328 u28 28),(R Z5156 u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z1984,Z6007,Z1984,Z1984⟩,⟨(R Z2782 u126 126),Z7086,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2992,(R Z7431 u88 88),(R u65 Z115 65)⟩,⟨Z953,(R (R Z4104 u48 48) u112 112),Z953,Z953⟩,⟨Z1525,(R Z5384 u84 84),Z1525,Z1525⟩,⟨(R u43 Z2218 43),Z6432,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z292,Z3321,Z7579,Z292⟩,⟨Z1114,(R Z4764 u78 78),Z1114,Z1114⟩,⟨Z1611,(R Z5615 u126 126),Z1611,Z1611⟩,⟨(R u49 Z2492 49),Z6740,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3528,Z7778,(R Z402 u88 88)⟩,⟨Z1209,(R (R Z5037 u48 48) u112 112),Z1209,Z1209⟩,⟨Z1858,(R (R Z5802 u48 48) u112 112),Z1858,Z1858⟩,⟨Z2647,Z6944,Z2647,Z2647⟩⟩,⟨⟨(R u45 Z622 45),Z3715,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1352,(R (R Z5187 u78 78) u124 124),Z1352,Z1352⟩,⟨Z2020,Z6084,Z2020,Z2020⟩,⟨Z2817,Z7142,Z2817,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2844,Z7223,(R u1 Z12 1)⟩,⟨(R Z773 u80 80),Z3799,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u92 Z1440 92),(R (R Z5242 u48 48) u112 112),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2065,Z6198,Z2065,Z2065⟩⟩,⟨⟨Z167,(R Z3076 u28 28),(R Z7489 u88 88),Z167⟩,⟨Z1001,(R (R Z4402 u48 48) u112 112),Z1001,Z1001⟩,⟨Z1556,(R (R Z5468 u48 48) u112 112),Z1556,Z1556⟩,⟨(R u43 Z2245 43),Z6516,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z331,Z3382,Z7625,Z331⟩,⟨Z1149,Z4825,Z1149,Z1149⟩,⟨(R u64 Z1640 64),Z5662,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2520 113),(R Z6820 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z480,Z3577,Z480,Z480⟩,⟨Z1275,(R (R (R Z5097 u48 48) u78 78) u112 112),Z1275,Z1275⟩,⟨Z1888,(R (R (R Z5854 u48 48) u112 112) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R Z6977 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z2860 64),Z7263,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3845,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1477,(R (R Z5287 u48 48) u112 112),Z1477,Z1477⟩,⟨(R Z2097 u112 112),Z6328,(R Z2097 u112 112),(R Z2097 u112 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3176,Z7517,(R u1 Z206 1)⟩,⟨Z1076,(R Z4583 u126 126),Z1076,Z1076⟩,⟨Z1581,Z5522,Z1581,Z1581⟩,⟨(R u109 Z2315 109),Z6594,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z352,Z3456,(R Z7664 u88 88),Z352⟩,⟨Z1165,Z4882,Z1165,Z1165⟩,⟨Z1768,(R Z5715 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2552 113),Z6861,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3612,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1306,(R Z5131 u78 78),Z1306,Z1306⟩,⟨Z1962,Z5970,Z1962,Z1962⟩,⟨Z2756,Z7027,Z2756,Z2756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2934 113),Z7417,(R u65 Z66 65)⟩,⟨Z908,Z3876,Z908,Z908⟩,⟨Z1510,(R Z5346 u84 84),Z1510,Z1510⟩,⟨Z2197,Z6396,Z2197,Z2197⟩⟩,⟨⟨Z267,(R u64 Z3268 64),Z7558,Z267⟩,⟨Z1102,(R (R Z4706 u48 48) u112 112),Z1102,Z1102⟩,⟨Z1599,(R Z5575 u126 126),Z1599,Z1599⟩,⟨(R u45 Z2338 45),Z6704,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u16 Z368 16),Z3500,Z7703,(R u16 Z368 16)⟩,⟨(R Z1195 u88 88),(R (R Z4932 u48 48) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u107 Z1827 107),(R Z5777 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),Z6913,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3682,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1335 92),(R (R Z5162 u78 78) u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z1988,Z6016,Z1988,Z1988⟩,⟨(R Z2786 u126 126),Z7098,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2996 u124 124),Z7439,(R u65 Z125 65)⟩,⟨Z960,(R Z4168 u78 78),Z960,Z960⟩,⟨Z1529,(R Z5393 u84 84),Z1529,Z1529⟩,⟨(R u107 Z2226 107),Z6440,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R Z297 u78 78),Z3325,Z7584,(R Z297 u78 78)⟩,⟨Z1127,Z4769,Z1127,Z1127⟩,⟨Z1615,Z5626,Z1615,Z1615⟩,⟨(R u49 Z2499 49),Z6779,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z406,Z3545,Z7783,Z406⟩,⟨Z1214,(R (R (R Z5049 u48 48) u112 112) u126 126),Z1214,Z1214⟩,⟨Z1866,(R (R Z5810 u48 48) u112 112),Z1866,Z1866⟩,⟨Z2653,Z6954,Z2653,Z2653⟩⟩,⟨⟨(R u109 Z659 109),Z3721,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1371,(R Z5194 u84 84),Z1371,Z1371⟩,⟨Z2032,Z6116,Z2032,Z2032⟩,⟨Z2822,Z7167,Z2822,Z2822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z2848 64),(R Z7232 u88 88),(R u65 Z20 65)⟩,⟨(R u16 Z778 16),Z3813,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u92 (R Z1460 u84 84) 92),(R Z5256 u126 126),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R Z2075 u48 48),Z6220,(R Z2075 u48 48),(R Z2075 u48 48)⟩⟩,⟨⟨Z180,(R u45 Z3121 45),Z7495,Z180⟩,⟨(R Z1013 u28 28),(R (R Z4452 u48 48) u112 112),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R (R Z1569 u78 78) u126 126),Z5484,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u43 Z2252 43),Z6576,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z335,Z3417,(R Z7637 u88 88),Z335⟩,⟨Z1153,(R Z4835 u124 124),Z1153,Z1153⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5675 u48 48) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6825 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z485,Z3591,Z485,Z485⟩,⟨Z1280,(R Z5111 u78 78),Z1280,Z1280⟩,⟨(R u45 Z1905 45),(R Z5858 u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2719 113),Z6987,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2878,Z7398,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3858,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1494,(R (R (R Z5305 u48 48) u112 112) u126 126),Z1494,Z1494⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6338,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3237,Z7534,(R u65 Z227 65)⟩,⟨Z1089,(R (R Z4656 u48 48) u112 112),Z1089,Z1089⟩,⟨Z1585,Z5532,Z1585,Z1585⟩,⟨(R u109 Z2320 109),Z6616,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z356,Z3463,(R Z7673 u88 88),Z356⟩,⟨Z1172,(R Z4891 u124 124),Z1172,Z1172⟩,⟨Z1774,(R (R Z5733 u48 48) u112 112),Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z6871,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3633,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1314,(R Z5142 u78 78),Z1314,Z1314⟩,⟨Z1972,Z5980,Z1972,Z1972⟩,⟨Z2763,Z7051,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2956,Z7421,(R u65 Z70 65)⟩,⟨(R Z930 u84 84),Z3882,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1516,(R (R (R Z5358 u48 48) u84 84) u112 112),Z1516,Z1516⟩,⟨Z2202,Z6406,Z2202,Z2202⟩⟩,⟨⟨Z272,(R u64 Z3275 64),(R Z7569 u88 88),Z272⟩,⟨Z1106,Z4747,Z1106,Z1106⟩,⟨Z1603,(R (R Z5580 u48 48) u112 112),Z1603,Z1603⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6719 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z372,Z3506,Z7728,Z372⟩,⟨(R Z1199 u88 88),(R (R Z4974 u48 48) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1840,(R (R Z5782 u48 48) u112 112),Z1840,Z1840⟩,⟨(R u113 Z2614 113),(R Z6934 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u92 Z594 92),Z3690,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1344 92),(R (R (R Z5173 u48 48) u78 78) u112 112),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z1992,Z6042,Z1992,Z1992⟩,⟨Z2801,(R Z7112 u88 88),Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u43 Z3005 43),Z7454,(R u65 Z130 65)⟩,⟨Z981,(R (R Z4184 u78 78) u126 126),Z981,Z981⟩,⟨Z1535,(R (R (R (R Z5409 u48 48) u84 84) u112 112) u124 124),Z1535,Z1535⟩,⟨(R u107 Z2230 107),(R Z6460 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z304,Z3337,Z7600,Z304⟩,⟨Z1131,Z4780,Z1131,Z1131⟩,⟨Z1619,Z5639,Z1619,Z1619⟩,⟨(R u113 Z2508 113),Z6787,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3553,Z7789,(R u65 Z440 65)⟩,⟨Z1222,(R (R (R Z5068 u48 48) u78 78) u112 112),Z1222,Z1222⟩,⟨Z1875,(R (R Z5828 u48 48) u112 112),Z1875,Z1875⟩,⟨(R Z2675 u124 124),Z6960,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z665 u78 78),Z3737,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1383 u28 28),(R Z5201 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2046,Z6134,Z2046,Z2046⟩,⟨Z2831,Z7191,Z2831,Z2831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2852,Z7240,(R u65 Z24 65)⟩,⟨(R u16 Z783 16),Z3818,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R Z5266 u126 126),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨Z2081,Z6300,Z2081,Z2081⟩⟩,⟨⟨(R Z190 u84 84),(R u109 Z3147 109),(R Z7503 u88 88),(R Z190 u84 84)⟩,⟨Z1057,(R (R Z4495 u48 48) u112 112),Z1057,Z1057⟩,⟨Z1573,(R (R (R Z5500 u48 48) u112 112) u124 124),Z1573,Z1573⟩,⟨(R (R Z2294 u112 112) u124 124),Z6584,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z343,Z3434,(R Z7652 u88 88),Z343⟩,⟨Z1157,(R (R Z4863 u48 48) u112 112),Z1157,Z1157⟩,⟨Z1731,(R (R Z5698 u48 48) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2528 49),Z6848,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z500,Z3596,Z500,Z500⟩,⟨Z1287,(R Z5116 u78 78),Z1287,Z1287⟩,⟨(R u109 Z1930 109),(R (R (R (R Z5866 u48 48) u112 112) u124 124) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,Z7003,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z2891 u88 88) u128 128),Z7403,(R u1 Z42 1)⟩,⟨Z894,Z3862,Z894,Z894⟩,⟨Z1498,(R Z5321 u84 84),Z1498,Z1498⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6352,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3255,Z7541,(R u65 Z237 65)⟩,⟨Z1094,(R (R Z4696 u48 48) u112 112),Z1094,Z1094⟩,⟨Z1589,(R (R Z5546 u48 48) u112 112),Z1589,Z1589⟩,⟨(R u109 Z2324 109),Z6640,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z360,Z3473,(R Z7678 u88 88),Z360⟩,⟨Z1187,(R (R Z4897 u48 48) u112 112),Z1187,Z1187⟩,⟨Z1780,(R (R (R Z5745 u48 48) u112 112) u126 126),Z1780,Z1780⟩,⟨Z2575,(R Z6889 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u107 Z542 107),Z3641,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1324,(R (R Z5146 u78 78) u126 126),Z1324,Z1324⟩,⟨Z1979,Z5996,Z1979,Z1979⟩,⟨Z2773,Z7073,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2965,(R Z7427 u88 88),(R u1 Z89 1)⟩,⟨Z934,(R (R Z4030 u48 48) u112 112),Z934,Z934⟩,⟨Z1520,(R Z5375 u84 84),Z1520,Z1520⟩,⟨Z2206,Z6420,Z2206,Z2206⟩⟩,⟨⟨Z283,(R u64 (R Z3287 u48 48) 64),(R Z7573 u88 88),Z283⟩,⟨Z1110,(R Z4758 u78 78),Z1110,Z1110⟩,⟨Z1607,(R Z5605 u124 124),Z1607,Z1607⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6727,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z386,Z3521,Z7773,Z386⟩,⟨Z1205,(R (R Z5016 u48 48) u112 112),Z1205,Z1205⟩,⟨Z1850,(R (R Z5791 u48 48) u112 112),Z1850,Z1850⟩,⟨Z2628,Z6940,Z2628,Z2628⟩⟩,⟨⟨(R u92 Z607 92),Z3708,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1348 92),(R (R (R Z5183 u48 48) u78 78) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z1996,Z6050,Z1996,Z1996⟩,⟨Z2810,Z7138,Z2810,Z2810⟩⟩⟩,⟨⟨⟨Z158,(R u107 Z3037 107),Z7458,Z158⟩,⟨(R Z986 u84 84),(R (R Z4236 u48 48) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1539,(R (R Z5426 u48 48) u112 112),Z1539,Z1539⟩,⟨(R u107 Z2235 107),(R Z6476 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z310,Z3357,Z7607,Z310⟩,⟨Z1141,(R (R (R Z4794 u48 48) u84 84) u112 112),Z1141,Z1141⟩,⟨Z1624,(R (R (R Z5645 u48 48) u112 112) u126 126),Z1624,Z1624⟩,⟨(R u113 Z2512 113),Z6800,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z459,Z3563,Z7810,Z459⟩,⟨Z1226,(R (R Z5075 u78 78) u84 84),Z1226,Z1226⟩,⟨Z1880,(R (R Z5835 u124 124) u126 126),Z1880,Z1880⟩,⟨(R (R Z2679 u84 84) u124 124),Z6966,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z688,Z3765,Z688,Z688⟩,⟨(R u92 Z1389 92),(R (R Z5217 u48 48) u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2050,Z6156,Z2050,Z2050⟩,⟨Z2836,Z7198,Z2836,Z2836⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2841,(R Z7215 u88 88),(R u1 Z5 1)⟩,⟨Z764,Z3793,Z764,Z764⟩,⟨Z1397,(R (R Z5230 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2059,(R Z6185 u88 88),Z2059,Z2059⟩⟩,⟨⟨Z164,(R Z3047 u124 124),Z7479,Z164⟩,⟨Z995,(R (R Z4352 u48 48) u112 112),Z995,Z995⟩,⟨Z1546,(R (R Z5449 u48 48) u112 112),Z1546,Z1546⟩,⟨(R u107 Z2240 107),Z6500,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z328,Z3376,Z7621,Z328⟩,⟨Z1146,(R (R Z4821 u48 48) u112 112),Z1146,Z1146⟩,⟨(R u64 Z1634 64),(R (R Z5658 u48 48) u112 112),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2517 113),Z6810,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z476,Z3572,Z7846,Z476⟩,⟨Z1261,(R (R (R Z5086 u78 78) u84 84) u126 126),Z1261,Z1261⟩,⟨Z1885,(R (R Z5846 u48 48) u112 112),Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R Z6974 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z2857 64),Z7260,(R u65 Z29 65)⟩,⟨(R u16 Z794 16),Z3825,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1471,(R Z5275 u126 126),Z1471,Z1471⟩,⟨Z2091,Z6316,Z2091,Z2091⟩⟩,⟨⟨(R u1 Z195 1),(R u64 Z3169 64),(R Z7510 u88 88),(R u1 Z195 1)⟩,⟨Z1070,(R (R Z4570 u48 48) u112 112),Z1070,Z1070⟩,⟨Z1578,(R (R Z5516 u48 48) u112 112),Z1578,Z1578⟩,⟨(R u45 Z2312 45),Z6590,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z349,Z3452,(R Z7657 u88 88),Z349⟩,⟨Z1162,(R (R Z4878 u48 48) u112 112),Z1162,Z1162⟩,⟨Z1754,(R Z5703 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2549 113),Z6853,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3606,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1302,(R Z5126 u78 78),Z1302,Z1302⟩,⟨Z1955,Z5956,Z1955,Z1955⟩,⟨Z2749,Z7012,Z2749,Z2749⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2924 113),Z7412,(R u65 Z63 65)⟩,⟨Z905,Z3873,Z905,Z905⟩,⟨Z1506,(R (R (R Z5335 u48 48) u84 84) u112 112),Z1506,Z1506⟩,⟨Z2177,Z6384,Z2177,Z2177⟩⟩,⟨⟨Z262,Z3263,Z7554,Z262⟩,⟨Z1099,(R (R (R Z4702 u48 48) u112 112) u126 126),Z1099,Z1099⟩,⟨Z1594,Z5568,Z1594,Z1594⟩,⟨(R u45 Z2334 45),Z6682,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z365,Z3495,Z7697,Z365⟩,⟨Z1192,(R (R Z4905 u78 78) u84 84),Z1192,Z1192⟩,⟨(R u107 Z1815 107),(R (R Z5769 u48 48) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2586 49),(R Z6905 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3672,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1330 u28 28),(R Z5157 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z1985,Z6008,Z1985,Z1985⟩,⟨Z2783,Z7091,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z2993 u124 124) u126 126),(R Z7432 u88 88),(R u65 Z116 65)⟩,⟨Z957,(R Z4115 u126 126),Z957,Z957⟩,⟨Z1526,(R (R (R Z5385 u48 48) u84 84) u112 112),Z1526,Z1526⟩,⟨(R u43 Z2223 43),Z6434,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R Z294 u78 78),Z3322,Z7580,(R Z294 u78 78)⟩,⟨Z1115,(R (R Z4766 u78 78) u126 126),Z1115,Z1115⟩,⟨Z1612,(R (R Z5620 u48 48) u112 112),Z1612,Z1612⟩,⟨(R u49 Z2493 49),Z6742,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3538,Z7779,(R (R Z403 u80 80) u88 88)⟩,⟨Z1211,(R (R Z5042 u48 48) u112 112),Z1211,Z1211⟩,⟨Z1859,(R (R Z5807 u48 48) u112 112),Z1859,Z1859⟩,⟨Z2648,Z6946,Z2648,Z2648⟩⟩,⟨⟨(R u45 Z628 45),Z3716,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1353,(R (R Z5188 u78 78) u126 126),Z1353,Z1353⟩,⟨Z2021,Z6088,Z2021,Z2021⟩,⟨Z2818,Z7143,Z2818,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z2845 64),Z7225,(R u1 Z14 1)⟩,⟨(R Z774 u80 80),Z3800,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u92 Z1442 92),Z5247,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2068,Z6200,Z2068,Z2068⟩⟩,⟨⟨Z172,Z3105,Z7490,Z172⟩,⟨Z1002,(R (R Z4404 u48 48) u112 112),Z1002,Z1002⟩,⟨(R Z1566 u78 78),Z5473,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u43 Z2246 43),Z6528,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z332,Z3385,Z7628,Z332⟩,⟨Z1150,Z4828,Z1150,Z1150⟩,⟨(R u64 (R u16 Z1645 16) 64),(R (R Z5667 u48 48) u112 112),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨(R u113 Z2521 113),(R Z6821 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z481,Z3578,Z481,Z481⟩,⟨Z1276,(R Z5103 u78 78),Z1276,Z1276⟩,⟨Z1889,(R (R (R Z5855 u48 48) u112 112) u126 126),Z1889,Z1889⟩,⟨(R u113 Z2712 113),(R Z6978 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2867,Z7270,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3847,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1489,(R (R Z5298 u48 48) u112 112),Z1489,Z1489⟩,⟨(R Z2099 u112 112),Z6330,(R Z2099 u112 112),(R Z2099 u112 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3183,Z7531,(R u65 Z221 65)⟩,⟨Z1077,Z4588,Z1077,Z1077⟩,⟨Z1582,(R (R Z5527 u48 48) u112 112),Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z6595,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z353,Z3458,(R Z7665 u88 88),Z353⟩,⟨Z1166,(R (R Z4884 u48 48) u112 112),Z1166,Z1166⟩,⟨Z1769,Z5716,Z1769,Z1769⟩,⟨(R u113 Z2553 113),Z6863,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z512,Z3613,Z512,Z512⟩,⟨Z1307,(R (R (R Z5133 u48 48) u78 78) u112 112),Z1307,Z1307⟩,⟨Z1965,Z5972,Z1965,Z1965⟩,⟨Z2757,Z7029,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2937 113),Z7418,(R u65 Z67 65)⟩,⟨Z926,Z3878,Z926,Z926⟩,⟨Z1513,(R (R (R Z5347 u48 48) u84 84) u112 112),Z1513,Z1513⟩,⟨Z2199,(R Z6401 u88 88),Z2199,Z2199⟩⟩,⟨⟨Z268,(R u64 Z3269 64),Z7559,Z268⟩,⟨Z1103,(R (R Z4708 u48 48) u112 112),Z1103,Z1103⟩,⟨Z1600,(R (R Z5577 u48 48) u112 112),Z1600,Z1600⟩,⟨(R u45 Z2339 45),Z6713,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z369,Z3501,Z7718,Z369⟩,⟨(R Z1196 u88 88),(R Z4939 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u107 Z1828 107),(R (R Z5779 u48 48) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z6915,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z565,Z3683,Z565,Z565⟩,⟨(R u92 Z1336 92),(R Z5166 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z1989,Z6024,Z1989,Z1989⟩,⟨Z2787,Z7102,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2997 u126 126),Z7440,(R u65 Z126 65)⟩,⟨Z962,(R (R (R Z4170 u48 48) u78 78) u112 112),Z962,Z962⟩,⟨Z1531,(R (R (R Z5398 u48 48) u84 84) u112 112),Z1531,Z1531⟩,⟨(R u107 Z2227 107),Z6442,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R Z298 u78 78),Z3326,Z7597,(R Z298 u78 78)⟩,⟨Z1128,Z4771,Z1128,Z1128⟩,⟨Z1616,(R (R Z5627 u48 48) u112 112),Z1616,Z1616⟩,⟨(R u49 Z2505 49),Z6780,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3546,Z7784,(R u1 Z414 1)⟩,⟨Z1217,(R (R Z5050 u48 48) u112 112),Z1217,Z1217⟩,⟨Z1869,(R (R Z5818 u48 48) u112 112),Z1869,Z1869⟩,⟨Z2654,Z6955,Z2654,Z2654⟩⟩,⟨⟨(R u109 Z660 109),Z3722,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1378,(R Z5195 u84 84),Z1378,Z1378⟩,⟨Z2038,Z6118,Z2038,Z2038⟩,⟨Z2823,Z7188,Z2823,Z2823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z2849 64),(R Z7234 u88 88),(R u65 Z21 65)⟩,⟨(R u16 Z779 16),Z3814,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),Z5257,(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨Z2076,Z6228,Z2076,Z2076⟩⟩,⟨⟨Z182,(R u45 Z3125 45),Z7496,Z182⟩,⟨Z1042,Z4476,Z1042,Z1042⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z5489 u48 48) u112 112),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u107 Z2270 107),Z6578,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z336,Z3418,(R Z7638 u88 88),Z336⟩,⟨Z1154,(R Z4836 u126 126),Z1154,Z1154⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5682 u48 48) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),Z6830,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z488,Z3593,Z488,Z488⟩,⟨Z1281,(R (R Z5112 u78 78) u124 124),Z1281,Z1281⟩,⟨(R u109 Z1918 109),(R (R (R Z5863 u48 48) u112 112) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),Z6988,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2888 u88 88) u128 128),(R Z7399 u88 88),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3859,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1495,(R (R Z5306 u48 48) u112 112),Z1495,Z1495⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6340,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3248,Z7535,(R u65 Z231 65)⟩,⟨Z1090,(R (R Z4674 u48 48) u112 112),Z1090,Z1090⟩,⟨Z1586,(R (R Z5537 u48 48) u112 112),Z1586,Z1586⟩,⟨(R u109 Z2321 109),Z6620,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z357,Z3464,(R Z7674 u88 88),Z357⟩,⟨Z1173,(R (R Z4894 u48 48) u112 112),Z1173,Z1173⟩,⟨Z1775,(R (R Z5738 u48 48) u112 112),Z1775,Z1775⟩,⟨(R u113 Z2557 113),Z6872,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3635,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1315,(R (R (R Z5143 u48 48) u78 78) u112 112),Z1315,Z1315⟩,⟨Z1973,(R Z5984 u88 88),Z1973,Z1973⟩,⟨Z2764,Z7069,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2958,(R Z7423 u88 88),(R u65 Z71 65)⟩,⟨(R Z931 u84 84),Z3883,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1517,(R Z5364 u84 84),Z1517,Z1517⟩,⟨Z2203,Z6414,Z2203,Z2203⟩⟩,⟨⟨Z273,(R u64 Z3277 64),(R Z7570 u88 88),Z273⟩,⟨Z1107,(R Z4749 u126 126),Z1107,Z1107⟩,⟨Z1604,(R (R Z5584 u124 124) u126 126),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6722,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u16 Z373 16),Z3512,Z7769,(R u16 Z373 16)⟩,⟨Z1202,(R (R Z4986 u48 48) u112 112),Z1202,Z1202⟩,⟨Z1841,(R Z5784 u126 126),Z1841,Z1841⟩,⟨(R u113 Z2616 113),Z6935,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u92 Z599 92),Z3691,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1345 92),(R Z5174 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z1993,Z6044,Z1993,Z1993⟩,⟨Z2807,(R Z7116 u88 88),Z2807,Z2807⟩⟩⟩,⟨⟨⟨Z139,(R u43 Z3007 43),Z7455,Z139⟩,⟨(R Z983 u84 84),Z4202,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1536,(R (R (R (R Z5410 u48 48) u84 84) u112 112) u126 126),Z1536,Z1536⟩,⟨(R u107 Z2232 107),(R Z6464 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z307,Z3339,Z7601,Z307⟩,⟨Z1138,(R Z4784 u84 84),Z1138,Z1138⟩,⟨Z1621,(R Z5641 u126 126),Z1621,Z1621⟩,⟨(R u113 Z2509 113),Z6788,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3555,Z7791,(R u65 Z446 65)⟩,⟨Z1223,(R Z5069 u78 78),Z1223,Z1223⟩,⟨Z1876,(R (R (R Z5829 u48 48) u112 112) u124 124),Z1876,Z1876⟩,⟨(R (R Z2676 u84 84) u124 124),Z6962,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z682 16),Z3739,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1385 u28 28),(R (R (R Z5203 u48 48) u84 84) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2047,Z6136,Z2047,Z2047⟩,⟨Z2833,Z7193,Z2833,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2853,Z7244,(R u65 Z25 65)⟩,⟨(R u16 Z785 16),Z3820,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),Z5267,(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨Z2082,(R Z6302 u88 88),Z2082,Z2082⟩⟩,⟨⟨(R Z191 u84 84),(R u109 Z3150 109),(R Z7504 u88 88),(R Z191 u84 84)⟩,⟨Z1063,(R (R Z4496 u48 48) u112 112),Z1063,Z1063⟩,⟨Z1574,(R (R (R Z5501 u48 48) u112 112) u126 126),Z1574,Z1574⟩,⟨(R u45 Z2297 45),Z6585,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z344,Z3436,(R Z7653 u88 88),Z344⟩,⟨Z1158,Z4868,Z1158,Z1158⟩,⟨Z1742,(R (R (R Z5699 u48 48) u112 112) u124 124),Z1742,Z1742⟩,⟨(R u49 Z2529 49),Z6849,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z501,Z3598,Z501,Z501⟩,⟨Z1292,(R Z5117 u78 78),Z1292,Z1292⟩,⟨(R u109 Z1931 109),(R (R (R Z5867 u48 48) u112 112) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,Z7004,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2892 u88 88) u128 128),Z7406,(R u1 Z43 1)⟩,⟨Z897,Z3863,Z897,Z897⟩,⟨Z1499,(R (R (R Z5322 u48 48) u84 84) u112 112),Z1499,Z1499⟩,⟨Z2155,(R Z6356 u88 88),Z2155,Z2155⟩⟩,⟨⟨(R u65 Z239 65),(R Z3258 u128 128),Z7542,(R u65 Z239 65)⟩,⟨Z1095,(R (R (R Z4697 u48 48) u112 112) u124 124),Z1095,Z1095⟩,⟨Z1590,(R Z5549 u126 126),Z1590,Z1590⟩,⟨(R u109 Z2325 109),Z6648,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u16 Z361 16),Z3488,(R Z7679 u88 88),(R u16 Z361 16)⟩,⟨Z1188,(R Z4898 u124 124),Z1188,Z1188⟩,⟨Z1781,(R (R Z5746 u48 48) u112 112),Z1781,Z1781⟩,⟨(R u49 Z2576 49),Z6892,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3653,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1325,(R Z5151 u78 78),Z1325,Z1325⟩,⟨Z1981,Z6000,Z1981,Z1981⟩,⟨Z2776,Z7074,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2968,(R Z7428 u88 88),(R u1 Z91 1)⟩,⟨Z936,(R (R Z4032 u48 48) u112 112),Z936,Z936⟩,⟨Z1522,(R (R (R Z5377 u48 48) u84 84) u112 112),Z1522,Z1522⟩,⟨(R u43 Z2210 43),Z6422,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z285,Z3317,(R Z7574 u88 88),Z285⟩,⟨Z1111,(R Z4759 u78 78),Z1111,Z1111⟩,⟨Z1608,Z5611,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6735,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z392,Z3522,Z7774,Z392⟩,⟨Z1206,(R (R Z5024 u48 48) u112 112),Z1206,Z1206⟩,⟨Z1852,Z5792,Z1852,Z1852⟩,⟨Z2637,Z6941,Z2637,Z2637⟩⟩,⟨⟨(R u92 Z611 92),Z3710,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1349 92),(R (R (R (R Z5184 u48 48) u78 78) u112 112) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2006,Z6052,Z2006,Z2006⟩,⟨Z2811,Z7139,Z2811,Z2811⟩⟩⟩,⟨⟨⟨Z159,(R u107 Z3041 107),Z7459,Z159⟩,⟨Z988,(R Z4248 u126 126),Z988,Z988⟩,⟨Z1540,Z5435,Z1540,Z1540⟩,⟨(R u107 Z2236 107),(R Z6480 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z315,Z3359,Z7608,Z315⟩,⟨(R Z1142 u88 88),Z4805,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1625,(R (R Z5646 u48 48) u112 112),Z1625,Z1625⟩,⟨(R u113 Z2513 113),Z6801,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z470,Z3564,Z7813,Z470⟩,⟨Z1227,(R (R Z5078 u78 78) u84 84),Z1227,Z1227⟩,⟨Z1881,(R (R Z5838 u48 48) u112 112),Z1881,Z1881⟩,⟨(R (R Z2680 u84 84) u124 124),Z6967,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z696,Z3767,Z696,Z696⟩,⟨(R u92 Z1390 92),Z5222,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2052,Z6160,Z2052,Z2052⟩,⟨Z2837,Z7200,Z2837,Z2837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z2842 64),Z7218,(R u1 Z8 1)⟩,⟨Z767,Z3794,Z767,Z767⟩,⟨Z1403,Z5231,Z1403,Z1403⟩,⟨Z2061,(R Z6186 u88 88),Z2061,Z2061⟩⟩,⟨⟨Z165,(R u64 Z3057 64),Z7481,Z165⟩,⟨Z996,(R Z4364 u126 126),Z996,Z996⟩,⟨Z1547,(R (R Z5459 u48 48) u112 112),Z1547,Z1547⟩,⟨(R u107 Z2241 107),Z6504,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z329,Z3378,Z7623,Z329⟩,⟨(R Z1147 u88 88),Z4822,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u64 (R u16 Z1635 16) 64),(R Z5660 u124 124),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨(R u113 Z2518 113),Z6812,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z477,Z3574,Z7849,Z477⟩,⟨Z1266,(R (R Z5087 u78 78) u84 84),Z1266,Z1266⟩,⟨Z1886,(R (R Z5850 u124 124) u126 126),Z1886,Z1886⟩,⟨(R u49 Z2694 49),(R Z6975 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z2858 64),Z7261,(R u65 Z30 65)⟩,⟨(R (R u16 Z802 16) u48 48),Z3830,(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1474,Z5276,Z1474,Z1474⟩,⟨Z2094,Z6320,Z2094,Z2094⟩⟩,⟨⟨(R u1 Z200 1),(R u64 Z3171 64),Z7513,(R u1 Z200 1)⟩,⟨Z1071,(R (R Z4571 u48 48) u112 112),Z1071,Z1071⟩,⟨Z1579,(R Z5519 u126 126),Z1579,Z1579⟩,⟨(R u109 Z2313 109),Z6592,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z350,Z3454,(R Z7658 u88 88),Z350⟩,⟨Z1163,Z4879,Z1163,Z1163⟩,⟨Z1755,(R Z5707 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z6854,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z509,Z3610,Z509,Z509⟩,⟨Z1304,(R Z5127 u78 78),Z1304,Z1304⟩,⟨Z1956,Z5960,Z1956,Z1956⟩,⟨Z2750,Z7014,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2928 113),Z7414,(R u65 Z64 65)⟩,⟨Z906,Z3874,Z906,Z906⟩,⟨Z1507,(R Z5341 u84 84),Z1507,Z1507⟩,⟨Z2178,Z6388,Z2178,Z2178⟩⟩,⟨⟨Z263,(R u64 Z3265 64),Z7555,Z263⟩,⟨Z1100,(R (R (R Z4703 u48 48) u112 112) u126 126),Z1100,Z1100⟩,⟨Z1596,Z5571,Z1596,Z1596⟩,⟨(R u45 Z2335 45),Z6684,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z366,Z3496,Z7701,Z366⟩,⟨Z1193,(R (R (R Z4916 u48 48) u78 78) u112 112),Z1193,Z1193⟩,⟨(R u107 Z1818 107),(R (R Z5774 u48 48) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z6908,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3675,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1333 u28 28),(R (R (R Z5160 u48 48) u78 78) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z1986,Z6010,Z1986,Z1986⟩,⟨(R Z2784 u126 126),Z7092,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2994 u124 124) u126 126),Z7435,(R u65 Z117 65)⟩,⟨Z958,(R Z4116 u126 126),Z958,Z958⟩,⟨Z1527,(R Z5391 u84 84),Z1527,Z1527⟩,⟨(R u43 Z2224 43),Z6436,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R Z295 u78 78),Z3323,Z7582,(R Z295 u78 78)⟩,⟨Z1119,(R Z4767 u78 78),Z1119,Z1119⟩,⟨Z1613,Z5621,Z1613,Z1613⟩,⟨(R u49 Z2495 49),Z6755,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3539,Z7780,(R (R Z404 u80 80) u88 88)⟩,⟨Z1212,(R (R Z5047 u48 48) u112 112),Z1212,Z1212⟩,⟨Z1862,(R (R (R Z5808 u48 48) u112 112) u124 124),Z1862,Z1862⟩,⟨Z2650,(R Z6947 u88 88),Z2650,Z2650⟩⟩,⟨⟨(R u45 Z634 45),Z3718,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1358,(R Z5189 u78 78),Z1358,Z1358⟩,⟨Z2022,Z6096,Z2022,Z2022⟩,⟨Z2820,Z7147,Z2820,Z2820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2846,(R Z7227 u88 88),(R u1 Z18 1)⟩,⟨(R Z775 u80 80),Z3810,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u92 Z1445 92),Z5248,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2072,Z6204,Z2072,Z2072⟩⟩,⟨⟨Z176,(R u45 Z3108 45),Z7492,Z176⟩,⟨Z1005,Z4418,Z1005,Z1005⟩,⟨(R Z1567 u126 126),(R (R Z5476 u48 48) u112 112),(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨(R u43 Z2250 43),Z6572,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z333,Z3412,(R Z7634 u88 88),Z333⟩,⟨Z1151,(R (R Z4833 u48 48) u112 112),Z1151,Z1151⟩,⟨(R u92 Z1652 92),(R Z5670 u126 126),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨Z2522,(R Z6823 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z483,Z3579,Z483,Z483⟩,⟨Z1278,(R Z5108 u78 78),Z1278,Z1278⟩,⟨(R u45 Z1892 45),(R (R Z5856 u48 48) u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z6980 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨Z35,Z2869,Z7278,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z3848,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1490,(R (R Z5303 u48 48) u112 112),Z1490,Z1490⟩,⟨(R Z2100 u112 112),Z6332,(R Z2100 u112 112),(R Z2100 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),Z3211,Z7532,(R u65 Z225 65)⟩,⟨Z1082,(R (R Z4604 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1583,(R Z5529 u124 124),Z1583,Z1583⟩,⟨(R u109 Z2317 109),Z6596,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z354,Z3460,(R Z7668 u88 88),Z354⟩,⟨Z1167,Z4885,Z1167,Z1167⟩,⟨Z1771,(R (R Z5720 u48 48) u112 112),Z1771,Z1771⟩,⟨(R u113 Z2554 113),Z6869,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3620,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1312,(R Z5134 u78 78),Z1312,Z1312⟩,⟨Z1967,Z5976,Z1967,Z1967⟩,⟨Z2759,Z7032,Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2942,Z7419,(R u65 Z68 65)⟩,⟨Z927,Z3880,Z927,Z927⟩,⟨Z1514,(R Z5348 u84 84),Z1514,Z1514⟩,⟨Z2200,(R Z6402 u88 88),Z2200,Z2200⟩⟩,⟨⟨Z270,(R u64 Z3271 64),Z7561,Z270⟩,⟨Z1104,(R Z4733 u78 78),Z1104,Z1104⟩,⟨Z1601,(R (R (R Z5578 u48 48) u112 112) u124 124),Z1601,Z1601⟩,⟨(R u109 Z2360 109),Z6717,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u16 Z370 16),Z3503,Z7724,(R u16 Z370 16)⟩,⟨(R Z1197 u88 88),(R (R (R Z4947 u48 48) u84 84) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1833,(R (R (R Z5780 u48 48) u112 112) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6932,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3684,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1337 92),(R (R (R Z5167 u48 48) u78 78) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z1990,Z6032,Z1990,Z1990⟩,⟨Z2795,(R Z7109 u88 88),Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2998 u124 124) u126 126),Z7442,(R u65 Z127 65)⟩,⟨Z979,(R (R (R Z4172 u48 48) u78 78) u112 112),Z979,Z979⟩,⟨Z1532,(R (R (R Z5403 u48 48) u84 84) u112 112),Z1532,Z1532⟩,⟨(R u107 Z2228 107),(R Z6452 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R Z299 u78 78),Z3328,Z7598,(R Z299 u78 78)⟩,⟨Z1129,Z4776,Z1129,Z1129⟩,⟨Z1617,(R (R Z5633 u48 48) u112 112),Z1617,Z1617⟩,⟨(R u113 Z2506 113),(R Z6781 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3547,Z7787,(R u65 Z434 65)⟩,⟨Z1218,(R Z5059 u78 78),Z1218,Z1218⟩,⟨Z1870,Z5819,Z1870,Z1870⟩,⟨Z2660,Z6956,Z2660,Z2660⟩⟩,⟨⟨(R u109 Z663 109),Z3733,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1381 u28 28),(R Z5197 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2043,Z6120,Z2043,Z2043⟩,⟨Z2828,Z7189,Z2828,Z2828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2850,(R Z7236 u88 88),(R u65 Z22 65)⟩,⟨(R u16 Z780 16),Z3816,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R u92 Z1462 92) u124 124),Z5258,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2078,Z6296,Z2078,Z2078⟩⟩,⟨⟨Z185,(R u109 Z3143 109),Z7497,Z185⟩,⟨Z1044,(R (R Z4493 u48 48) u112 112),Z1044,Z1044⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z5494 u48 48) u112 112),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u107 Z2272 107),Z6580,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z340,Z3432,(R Z7639 u88 88),Z340⟩,⟨Z1155,(R (R Z4844 u48 48) u112 112),Z1155,Z1155⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5688 u48 48) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),Z6831,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z489,Z3594,Z489,Z489⟩,⟨Z1284,(R (R Z5113 u78 78) u126 126),Z1284,Z1284⟩,⟨(R u109 Z1924 109),(R (R (R Z5864 u48 48) u112 112) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2725 113),Z6990,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2889 u88 88),Z7400,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3860,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1496,(R Z5312 u126 126),Z1496,Z1496⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6344,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3250,Z7536,(R u65 Z232 65)⟩,⟨Z1091,(R (R Z4676 u48 48) u112 112),Z1091,Z1091⟩,⟨Z1587,(R Z5539 u124 124),Z1587,Z1587⟩,⟨(R u109 Z2322 109),Z6622,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3465,(R Z7675 u88 88),(R u16 Z358 16)⟩,⟨Z1185,(R (R (R Z4895 u48 48) u112 112) u124 124),Z1185,Z1185⟩,⟨Z1778,(R (R Z5743 u48 48) u112 112),Z1778,Z1778⟩,⟨(R u113 Z2558 113),Z6876,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3637,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1316,(R Z5144 u78 78),Z1316,Z1316⟩,⟨Z1975,Z5988,Z1975,Z1975⟩,⟨Z2770,(R Z7070 u88 88),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z87,Z2959,(R Z7425 u88 88),Z87⟩,⟨(R Z932 u84 84),Z3884,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1518,(R (R (R Z5368 u48 48) u84 84) u112 112),Z1518,Z1518⟩,⟨Z2204,Z6416,Z2204,Z2204⟩⟩,⟨⟨Z276,(R u64 Z3279 64),(R Z7571 u88 88),Z276⟩,⟨Z1108,(R (R Z4752 u78 78) u84 84),Z1108,Z1108⟩,⟨Z1605,(R (R Z5593 u48 48) u112 112),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6725,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z380,Z3517,Z7770,Z380⟩,⟨Z1203,(R (R Z4997 u48 48) u112 112),Z1203,Z1203⟩,⟨Z1847,(R (R Z5786 u124 124) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6937,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u92 Z605 92),Z3694,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1346 92),(R (R (R Z5178 u48 48) u78 78) u112 112),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z1994,Z6045,Z1994,Z1994⟩,⟨Z2808,Z7119,Z2808,Z2808⟩⟩⟩,⟨⟨⟨Z141,(R u43 Z3009 43),Z7456,Z141⟩,⟨(R Z984 u84 84),Z4216,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1537,(R (R (R Z5411 u48 48) u84 84) u112 112),Z1537,Z1537⟩,⟨(R u107 Z2233 107),(R Z6466 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z308,Z3351,Z7602,Z308⟩,⟨Z1139,(R Z4785 u84 84),Z1139,Z1139⟩,⟨Z1622,(R (R Z5643 u48 48) u112 112),Z1622,Z1622⟩,⟨(R u113 Z2510 113),(R Z6794 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3557,Z7792,(R u65 Z449 65)⟩,⟨Z1224,(R (R Z5071 u78 78) u126 126),Z1224,Z1224⟩,⟨Z1877,(R (R (R Z5830 u48 48) u112 112) u126 126),Z1877,Z1877⟩,⟨(R Z2677 u84 84),Z6963,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 Z683 16),Z3756,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u92 Z1387 92),(R Z5207 u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2048,Z6140,Z2048,Z2048⟩,⟨Z2834,Z7196,Z2834,Z2834⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z2854 64),Z7246,(R u65 Z26 65)⟩,⟨(R u16 Z788 16),Z3821,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1466,Z5271,Z1466,Z1466⟩,⟨Z2085,(R Z6304 u88 88),Z2085,Z2085⟩⟩,⟨⟨(R Z192 u84 84),(R u109 Z3151 109),(R Z7506 u88 88),(R Z192 u84 84)⟩,⟨Z1064,(R (R Z4534 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1575,(R (R Z5502 u48 48) u112 112),Z1575,Z1575⟩,⟨(R u45 Z2306 45),Z6586,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z346,Z3437,(R Z7654 u88 88),Z346⟩,⟨Z1159,Z4869,Z1159,Z1159⟩,⟨Z1744,(R (R (R Z5700 u48 48) u112 112) u126 126),Z1744,Z1744⟩,⟨(R u49 Z2530 49),Z6850,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z505,Z3601,Z505,Z505⟩,⟨Z1293,(R Z5119 u78 78),Z1293,Z1293⟩,⟨Z1939,(R (R (R Z5868 u48 48) u112 112) u126 126),Z1939,Z1939⟩,⟨Z2736,Z7005,Z2736,Z2736⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2893,Z7407,(R u1 Z44 1)⟩,⟨Z898,Z3864,Z898,Z898⟩,⟨Z1500,(R Z5327 u84 84),Z1500,Z1500⟩,⟨Z2174,Z6360,Z2174,Z2174⟩⟩,⟨⟨Z244,(R Z3260 u128 128),Z7544,Z244⟩,⟨Z1096,(R (R (R Z4698 u48 48) u112 112) u124 124),Z1096,Z1096⟩,⟨Z1591,Z5550,Z1591,Z1591⟩,⟨(R u109 Z2326 109),Z6656,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u16 Z362 16),Z3489,(R Z7680 u88 88),(R u16 Z362 16)⟩,⟨Z1189,(R Z4899 u126 126),Z1189,Z1189⟩,⟨Z1782,(R Z5752 u126 126),Z1782,Z1782⟩,⟨(R u49 Z2577 49),Z6895,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3656,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1326,(R (R (R Z5152 u48 48) u78 78) u112 112),Z1326,Z1326⟩,⟨Z1982,Z6005,Z1982,Z1982⟩,⟨Z2779,Z7078,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2971,(R Z7429 u88 88),(R u1 Z100 1)⟩,⟨Z941,Z4070,Z941,Z941⟩,⟨Z1523,(R Z5378 u84 84),Z1523,Z1523⟩,⟨(R u43 Z2211 43),Z6426,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z286,Z3318,(R Z7575 u88 88),Z286⟩,⟨Z1112,(R Z4760 u78 78),Z1112,Z1112⟩,⟨Z1609,(R (R Z5612 u48 48) u112 112),Z1609,Z1609⟩,⟨(R u49 Z2490 49),(R Z6736 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3524,Z7776,(R (R Z400 u80 80) u88 88)⟩,⟨Z1207,Z5030,Z1207,Z1207⟩,⟨Z1853,(R (R Z5797 u48 48) u112 112),Z1853,Z1853⟩,⟨Z2645,Z6942,Z2645,Z2645⟩⟩,⟨⟨(R Z613 u80 80),Z3712,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1350,(R (R (R (R Z5185 u48 48) u78 78) u112 112) u126 126),Z1350,Z1350⟩,⟨Z2017,(R Z6056 u88 88),Z2017,Z2017⟩,⟨Z2812,Z7140,Z2812,Z2812⟩⟩⟩,⟨⟨⟨Z160,(R u107 Z3042 107),Z7464,Z160⟩,⟨Z990,(R (R (R Z4294 u48 48) u84 84) u112 112),Z990,Z990⟩,⟨Z1541,(R (R Z5438 u48 48) u112 112),Z1541,Z1541⟩,⟨(R u107 Z2237 107),(R Z6484 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z318,Z3372,Z7613,Z318⟩,⟨(R Z1143 u88 88),(R (R Z4808 u48 48) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1627,(R Z5647 u124 124),Z1627,Z1627⟩,⟨(R u113 Z2514 113),Z6804,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z471,Z3566,Z7815,Z471⟩,⟨Z1254,(R (R Z5079 u78 78) u84 84),Z1254,Z1254⟩,⟨Z1882,(R (R Z5843 u48 48) u112 112),Z1882,Z1882⟩,⟨Z2681,Z6969,Z2681,Z2681⟩⟩,⟨⟨Z724,Z3769,Z724,Z724⟩,⟨(R u92 Z1391 92),Z5223,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2053,Z6176,Z2053,Z2053⟩,⟨Z2838,Z7206,Z2838,Z2838⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36146 ok36146)
