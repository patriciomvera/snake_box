import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s9705 : Store4 := (node (node (node (node (node (lf 1597573) (lf 2089207) (lf 1597573) (lf 1597573)) (node (lf 6510092319) (lf 3506559) (lf 6510092319) (lf 6510092319)) (node (lf 106115624304824) (lf 131951596797976) (lf 106115624304824) (lf 106115624304824)) (node (lf 2056413) (lf 139650862661696) (lf 2056413) (lf 2056413))) (node (node (lf 110511187370119) (lf 17114816699) (lf 110511187370119) (lf 110511187370119)) (node (lf 32438747504683) (lf 878307491057238046) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035209) (lf 139648580960286) (lf 128107132035209) (lf 128107132035209)) (node (lf 1810637) (lf 14228095060) (lf 1810637) (lf 1810637))) (node (node (lf 10671562903) (lf 70927023611969) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719513) (lf 14228414548) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728707) (lf 139649252048936) (lf 1728707) (lf 1728707)) (lf 1990851)) (node (node (lf 1532059) (lf 3457359) (lf 1532059) (lf 1532059)) (node (lf 69823350956091) (lf 1008913531800387648) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973385289) (lf 113261912113206) (lf 5973385289) (lf 5973385289)) (lf 68726792233005))) (node (node (node (lf 1597579) (lf 17248886969) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 878304192119652376) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 10603577374) (lf 1630403) (lf 1630403)) (node (lf 2056347) (lf 13422788680) (lf 2056347) (lf 2056347))) (node (node (lf 11476787339) (lf 2089087) (lf 11476787339) (lf 11476787339)) (node (lf 385065) (lf 89620801880094) (lf 385065) (lf 385065)) (node (lf 1504253957890457670) (lf 918821193724297246) (lf 1504253957890457670) (lf 1504253957890457670)) (node (lf 1843423) (lf 139653010145376) (lf 1843423) (lf 1843423))) (node (node (lf 12282159239) (lf 17249067233) (lf 12282159239) (lf 12282159239)) (node (lf 12953526425) (lf 16107462768) (lf 12953526425) (lf 12953526425)) (node (lf 102762974726248130400632852) (lf 139649520484396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443547845)) (node (node (lf 12617728148) (lf 3408225) (lf 12617728148) (lf 12617728148)) (node (lf 106115691405495) (lf 116559172304980) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564368537) (lf 113262180548666) (lf 14564368537) (lf 14564368537)) (lf 62129856700463))) (node (node (node (lf 13221568645) (lf 1108019664322756792) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 1080971123154092056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 1008893184392413214) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389402717) (lf 13691224140) (lf 8389402717) (lf 8389402717))) (node (node (lf 86871016292486) (lf 115457138711701987074490430) (lf 86871016292486) (lf 86871016292486)) (node (lf 7583834157) (lf 12215148598) (lf 7583834157) (lf 7583834157)) (node (lf 8781650092016033906830) (lf 9371954882630858309662) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1843297) (lf 1080966173472718906) (lf 1843297) (lf 1843297))) (node (node (lf 828746454143238280) (lf 17248821441) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311931) (lf 17046986878) (lf 68723839311931) (lf 68723839311931)) (node (lf 974937) (lf 14227767342) (lf 974937) (lf 974937)) (lf 15503777959)) (node (node (lf 14765490324) (lf 3449251) (lf 14765490324) (lf 14765490324)) (node (lf 140200686117023) (lf 86871619387416) (lf 140200686117023) (lf 140200686117023)) (node (lf 1777865) (lf 12483264570) (lf 1777865) (lf 1777865)) (lf 1144046262788374758))) (node (node (node (lf 13355786375) (lf 8389615675) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981061849222) (lf 13087522846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 109961766567966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101305045) (lf 131955220676686) (lf 15101305045) (lf 15101305045))) (node (node (lf 10268876947) (lf 70927023841393) (lf 10268876947) (lf 10268876947)) (node (lf 1089973376418857106) (lf 13423108168) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1080978823360118984) (lf 105564391079976) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1925349) (lf 8781505944386189901844) (lf 1925349) (lf 1925349))) (node (node (lf 972878684850651272) (lf 3391821) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685107373) (lf 878307492936286266) (lf 12685107373) (lf 12685107373)) (node (lf 1777815) (lf 17046683694) (lf 1777815) (lf 1777815)) (lf 16175145161)) (node (node (lf 999903581552459918) (lf 3383707) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1144019871287689398) (lf 94568200896536) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1007691) (lf 116561118134336) (lf 1007691) (lf 1007691)) (lf 134706416615636)))) (node (node (node (node (lf 1335431) (lf 2023655) (lf 1335431) (lf 1335431)) (node (lf 532505) (lf 878288798956634136) (lf 532505) (lf 532505)) (node (lf 1153027620231151800) (lf 10201563160) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810587) (lf 116561655005256) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370117) (lf 1144052310303654074) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062952877763674276) (lf 954870333990141982) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302231115) (lf 819742001921966110) (lf 5302231115) (lf 5302231115)) (node (lf 794719) (lf 139652204838996) (lf 794719) (lf 794719))) (node (node (lf 10268893319) (lf 70926889525345) (lf 10268893319) (lf 10268893319)) (node (lf 101717107875993) (lf 14228676692) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728659) (lf 11543101484) (lf 1728659) (lf 1728659)) (lf 8929278100447367282850)) (node (node (lf 12550660251) (lf 3391829) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956087) (lf 1080971125838446656) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288969) (lf 123157516910646) (lf 6510288969) (lf 6510288969)) (lf 1957999))) (node (node (node (lf 1597587) (lf 1153056760913527000) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 878307490654584856) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 900806791724908574) (lf 1663171) (lf 1663171)) (node (lf 9224371956932425629850) (lf 139651399532616) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624270987) (lf 115457138711704186634747998) (lf 13624270987) (lf 13624270987)) (node (lf 7583686697) (lf 107212987924510) (lf 7583686697) (lf 7583686697)) (node (lf 1504262754990153802) (lf 954849990743326750) (lf 1504262754990153802) (lf 1504262754990153802)) (node (lf 1827023) (lf 16107143280) (lf 1827023) (lf 1827023))) (node (node (lf 84122774184073) (lf 17249067201) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 16107724912) (lf 12416524441) (lf 12416524441)) (node (lf 8117540287063797563540) (lf 12214255662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443547813)) (node (node (lf 14765211796) (lf 3490145) (lf 14765211796) (lf 14765211796)) (node (lf 106115691405471) (lf 116561319788628) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272265) (lf 116560715481146) (lf 15101272265) (lf 15101272265)) (lf 69826438094895))) (node (node (node (lf 11074183301) (lf 1153056760108089528) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 107212585271320) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 86869740470302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820749) (lf 139651667968076) (lf 6241820749) (lf 6241820749))) (node (node (lf 113259295359110) (lf 115457101795695841518534718) (lf 113259295359110) (lf 113259295359110)) (node (lf 925741) (lf 12483584058) (lf 925741) (lf 925741)) (node (lf 123709085573325) (lf 1080950780309930014) (lf 123709085573325) (lf 123709085573325)) (node (lf 12987084341976450695256) (lf 9372026955618059157562) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 972861642219094152) (lf 1157564758318907584) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723570860077) (lf 17047249022) (lf 68723570860077) (lf 68723570860077)) (node (lf 729111) (lf 15033172014) (lf 729111) (lf 729111)) (lf 62129453998121)) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 8855148807692109463576) (lf 105015911309471) (lf 105015911309471)) (node (lf 14564270233) (lf 139650460008506) (lf 14564270233) (lf 14564270233)) (lf 16846332147))) (node (node (node (lf 11208351879) (lf 8523833403) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 819744752982736926) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 116558836432926) (lf 1646665) (lf 1646665)) (node (lf 15101305037) (lf 13825441870) (lf 15101305037) (lf 15101305037))) (node (node (lf 10268876933) (lf 70927023841377) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407757334) (lf 13691543628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080987069898653896) (lf 116559507521576) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1990885) (lf 1044949473900167206) (lf 1990885) (lf 1990885))) (node (node (lf 1302683) (lf 3457357) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 1008913531397734458) (lf 12953559213) (lf 12953559213)) (node (lf 2023635) (lf 102266795671606) (lf 2023635) (lf 2023635)) (lf 16175145129)) (node (node (lf 253977) (lf 3408255) (lf 253977) (lf 253977)) (node (lf 9371810785588751548574) (lf 10200924184) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 614427) (lf 123158187999296) (lf 614427) (lf 614427)) (lf 2023543)))) (node (node (node (node (lf 1597575) (lf 2023607) (lf 1597575) (lf 1597575)) (node (lf 794649) (lf 107212584632344) (lf 794649) (lf 794649)) (node (lf 140750441906360) (lf 139648178307096) (lf 140750441906360) (lf 140750441906360)) (node (lf 1826971) (lf 123158724870216) (lf 1826971) (lf 1826971))) (node (node (lf 110512261243017) (lf 114852675792889672658288700) (lf 110512261243017) (lf 110512261243017)) (node (lf 385069) (lf 1008913529518686238) (lf 385069) (lf 385069)) (node (lf 1495254456089550922) (lf 837756400431480862) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 778319) (lf 131956428636256) (lf 778319) (lf 778319))) (node (node (lf 12282175639) (lf 70926889394241) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 15033720928) (lf 12416639129) (lf 12416639129)) (node (lf 64327135043605) (lf 105564659515436) (lf 64327135043605) (lf 64327135043605)) (lf 16443580645)) (node (node (lf 12684845205) (lf 3473749) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705591) (lf 107215269625920) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272277) (lf 131953610063926) (lf 15101272277) (lf 15101272277)) (lf 69826572574799))) (node (node (node (lf 7158066364012550996100) (lf 1153056760913526968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 918841536568459288) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 918821190502826014) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321749) (lf 116561923440716) (lf 6510321749) (lf 6510321749))) (node (node (lf 113810124955787) (lf 115457138711704186634616894) (lf 113810124955787) (lf 113810124955787)) (node (lf 532527) (lf 1144021518340046878) (lf 532527) (lf 532527)) (node (lf 1504262754990153798) (lf 8855446048566051340318) (lf 1504262754990153798) (lf 1504262754990153798)) (node (lf 2089183) (lf 139654083887216) (lf 2089183) (lf 2089183))) (node (node (lf 101715094446217) (lf 17248952545) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 1335420) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406036) (lf 12482723886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 15638257831)) (node (node (lf 120958896783508) (lf 3514795) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115691372703) (lf 139651063988348) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843417) (lf 123157785346106) (lf 1843417) (lf 1843417)) (lf 140203907735787))) (node (node (node (lf 9597689991) (lf 1153055660596461752) (lf 9597689991) (lf 9597689991)) (node (lf 819747502366670982) (lf 1144021517937393688) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302198343) (lf 100066161770526) (lf 5302198343) (lf 5302198343)) (node (lf 8389369941) (lf 116562057658446) (lf 8389369941) (lf 8389369941))) (node (node (lf 12013707411) (lf 9445881521099734106334) (lf 12013707411) (lf 12013707411)) (node (lf 532521) (lf 12886237248) (lf 532521) (lf 532521)) (node (lf 123709085573321) (lf 9372026940224896368670) (lf 123709085573321) (lf 123709085573321)) (node (lf 1013431976714764496) (lf 954876379022393422) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 972878684850667668) (lf 3424567) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 68723839311917) (lf 878307492667850806) (lf 68723839311917) (lf 68723839311917)) (node (lf 974919) (lf 16107044910) (lf 974919) (lf 974919)) (lf 16175145191)) (node (node (lf 999886538786652302) (lf 3416479) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200551866527) (lf 711652312329994264) (lf 140200551866527) (lf 140200551866527)) (node (lf 1777817) (lf 109964048269376) (lf 1777817) (lf 1777817)) (lf 16443662515))) (node (node (node (lf 13355835527) (lf 17114816755) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468516) (lf 878301993499017246) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147913) (lf 123155906297886) (lf 128106595147913) (lf 128106595147913)) (node (lf 1843421) (lf 139651802185806) (lf 1843421) (lf 1843421))) (node (node (lf 14295441557) (lf 70927023841345) (lf 14295441557) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 13825761358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696403) (lf 123156577386536) (lf 696403) (lf 696403)) (node (lf 1892547) (lf 8781505966376422457404) (lf 1892547) (lf 1892547))) (node (node (lf 1269907) (lf 3359055) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 918841539252813888) (lf 1564735) (lf 1564735)) (node (lf 9076798002143725928598) (lf 105565330604086) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 15638012073)) (node (node (lf 532511) (lf 3441023) (lf 532511) (lf 532511)) (node (lf 1581121) (lf 105563317338136) (lf 1581121) (lf 1581121)) (node (lf 1827037) (lf 131954281152576) (lf 1827037) (lf 1827037)) (lf 8523800631)))) (node (node (node (node (lf 1335435) (lf 17248985273) (lf 1335435) (lf 1335435)) (node (lf 794689) (lf 13087473688) (lf 794689) (lf 794689)) (node (lf 1614019) (lf 94568603549726) (lf 1614019) (lf 1614019)) (node (lf 1728667) (lf 131954818023496) (lf 1728667) (lf 1728667))) (node (node (lf 900812293645844612) (lf 114852675792889672121417788) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362461225) (lf 1080971123556745246) (lf 4362461225) (lf 4362461225)) (node (lf 12322920488879339946054) (lf 900806795214782494) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1040479) (lf 15033401440) (lf 1040479) (lf 1040479))) (node (node (lf 12282224791) (lf 17249067249) (lf 12282224791) (lf 12282224791)) (node (lf 12953526441) (lf 15033983072) (lf 12953526441) (lf 12953526441)) (node (lf 102762089264516544363790356) (lf 123156845821996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443613413)) (node (node (lf 14832607381) (lf 3375457) (lf 14832607381) (lf 14832607381)) (node (lf 69823216672815) (lf 1144021520621748288) (lf 69823216672815) (lf 69823216672815)) (node (lf 14564368585) (lf 12214829110) (lf 14564368585) (lf 14564368585)) (lf 69826572574767))) (node (node (node (lf 10000343173) (lf 1153056760913395896) (lf 10000343173) (lf 10000343173)) (node (lf 1026913085091496068) (lf 1008913529116033048) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111478853765) (lf 954849988058660894) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510321741) (lf 123158993305676) (lf 6510321741) (lf 6510321741))) (node (node (lf 113810124955783) (lf 115457138711704186097745982) (lf 113810124955783) (lf 113810124955783)) (node (lf 925743) (lf 11275624488) (lf 925743) (lf 925743)) (node (lf 131405532684431) (lf 1008893186271871006) (lf 131405532684431) (lf 131405532684431)) (node (lf 1826975) (lf 17046683772) (lf 1826975) (lf 1826975))) (node (node (lf 119307280490633) (lf 17248952513) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558541550600218) (lf 1597564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 729159) (lf 12885426222) (lf 729159) (lf 729159)) (lf 16040911047)) (node (node (lf 14765490330) (lf 3482023) (lf 14765490330) (lf 14765490330)) (node (lf 140200686117047) (lf 711652307095502872) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101272217) (lf 131953878499386) (lf 15101272217) (lf 15101272217)) (lf 9372026984762366017742))) (node (node (node (lf 11208302727) (lf 8523849851) (lf 11208302727) (lf 11208302727)) (node (lf 1035920284480454790) (lf 10940039198) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893181639) (lf 105563719991326) (lf 13893181639) (lf 13893181639)) (node (lf 8389369933) (lf 123159127523406) (lf 8389369933) (lf 8389369933))) (node (node (lf 1220629) (lf 2105473) (lf 1220629) (lf 1220629)) (node (lf 925761) (lf 13087801408) (lf 925761) (lf 925761)) (node (lf 123709085556937) (lf 1144001175227432990) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153045214564942040) (lf 1080980467123880020) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 972878684850667656) (lf 3359035) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559227) (lf 107214598537270) (lf 12953559227) (lf 12953559227)) (node (lf 2023641) (lf 1015854) (lf 2023641) (lf 2023641)) (lf 16175145189)) (node (node (lf 999903581552459926) (lf 3359103) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200551833759) (lf 92369177608216) (lf 140200551833759) (lf 140200551833759)) (node (lf 1007709) (lf 113262583201856) (lf 1007709) (lf 1007709)) (lf 2007157))) (node (node (node (lf 13356032135) (lf 17114816747) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962452104) (lf 878304192522305566) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455598217) (lf 131951999451166) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810645) (lf 131955623329876) (lf 1810645) (lf 1810645))) (node (node (lf 14295408773) (lf 70927023743073) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 13826023502) (lf 1515577) (lf 1515577)) (node (lf 1745107) (lf 11275305000) (lf 1745107) (lf 1745107)) (node (lf 1925315) (lf 8781532989073698357310) (lf 1925315) (lf 1925315))) (node (node (lf 1269899) (lf 3408207) (lf 1269899) (lf 1269899)) (node (lf 35738356244535) (lf 954870336271843392) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288981) (lf 109963377180726) (lf 6510288981) (lf 6510288981)) (lf 68727060930637)) (node (node (lf 794655) (lf 3473791) (lf 794655) (lf 794655)) (node (lf 106115691421881) (lf 123155503644696) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810643) (lf 12885917760) (lf 1810643) (lf 1810643)) (lf 2023667)))))
set_option maxRecDepth 524288 in
private def p9705 : Prog := (q (q (ReplayFast.packedGroup 6 0x8ac05880ad0685022e0ea83dd046e0554020825d01ba0ad4164808b0562043401b83cd019602d4157410d83fa0f4413d827f02b2098408682bd053a079415d812d026e045415c410d826604d415d810d057101560fb815507ba05bc126831f05920b2c02081c302ae06d402b8205002a084410a8121005a04e2008c03d033a05bc0088055038604440d341b784a206da0abc19d02ae09ce07c825c84df085403541c9831e072204fc1a1013d07160d083ca823b057408e8056830f0814062817502ce083c0e28186845b00941314043835a0b9a003c04304e9000e0018007006508ae057834e844f02b41aa41a7852e0a6402181a6843b09341ee4069807a01a20eec17501960772031c04100c503a60f5822d0455034e06080e88143086406980a0839307ac091812707cd025e0ce83c6803f007c04b4149829208741f6419984920f720aac16f033104be0aa82668043010c0108262813f036c1e440518476051a008c0cf0306072401e819f02d20144008812e80e300f4038409d85520c5c03f837a81330bfc04382fc802f027c04e80170131084e0d7805b023d07ce01d806882ab054c10f815481ff03041e9406d84ba01b407f81c2822707cc08981f883eb07f4120811882ab04b4095815504dd055e0b6824902ad07c6100824707ad06ee022808b840a0314045416182be09da086c1610219064e0b98192837308fc1f2418783ea07e20a5c27307cd04c609883af04860eb2098c23f04760eaa08fc14104250446088814a8093079413c804881130e4c0d983a28027004c044401d803a0572085c0d900d103560cb80d5044d017e0e081bf021607c200cc05f030e0114045818100320852084c1bd021206fc0858130822706e40dd82228023047c008811283c3086410b83b2839702bc1a94089839602220a6c1e10249033e0b4814c8143028406743cb80c20364037418980be01ba0c0c10902820572046c181031201aa045c08d011602f2154c07d010e0c7214ec1e504620f2c1f0429b85360a7400641ab85520aac006419380860084029414d807a05320b5c16b026a06aa086c193021906b60d683f687d706341f54075808209b2031c06300e90fde0a0810902ea08040ae43f5849e04120c1c19f030507c6111818a826307c409843f3818e04120c1c16903050fc60ba814102120814022815c87df03241e643ed848e08d21f5c15f0345094e11b8104812b076c129401b80360252007c00f004d0fa600b809687cf07ac1174129822a04a2093c27f050209840eb8127029e068a1f2c1630231060e01e814a805f00bc016800c81af06440c7839080e3067c06b406980d2060c03843e38436046203cc06300f101b602d806c87c3048c09540d780c2035c036422783c2089a048c1cb01210f7e1188273034509de0c6813c828f07f408cc277034504360868146821f068403740c3804a030c0228262807f043c01f811884ef09dc13342138216062a0eec1dd04250f760b783db833a055a1ecc04500ad0f5e0ba81db0196084a0d9c18d02be04340d94235840208d21e8c1fd03490f1602081b48783010402b427984c209fc118422d845a09fa13ac02f036909be0bc822a845b098409541b3828e056413481a2834f06741e841a5842e069a0ccc19d0355012609181268023003c008814a8033012400c815c8293091c0cc4129834a04a209ec13d0291068e0d181b2834f069c116422f834e08ba115c1a7045508ce0d38232825b06940964127834a049a095c1a50255096e137825a84b309d412c425784f2095a138c1a304e1097602d8077808201da118c1a70461059e0ba825c827f03140b34119827e04620dac1af078902660458098835706a40da40978116025a04ac08b0129052e09f814a8227041c0894131835604c211ac1ad046901d60d7807480ef06bc03b413782d604da0dbc1a902da06da0cdc1a100d501e60d7807881ef06b402380f70781045e0d5811702b904de0d4819b026e06d213bc279034e09dc1164035806a08421eac21b034e03940fe822c84bb08140628212828f04f40a34157835206da0a9c27904b902ee0a98151017503d607a81ad02ad0f4e01e804502d20152079c1af01e50f4602e806a82cb067c0b2414d827e05321e5c27f04c309bc13040e981d2035c08043c380b60f2a138c163036508360d4816d041909b60d780eb07850956138825484d706b407883c083af09b4135419983ae06621e7c21901a208921e6c17500a90f2e0d780ed008e01da0b3c17502cd0f2602d806e82e305c40ec821283ab06a40b681d484e7099c10fc27904ed059601e806c81c707f40718164842b00ec01c800c841b06740db41ed84ea09ca0eac19d04a206da0e8c175039f03240e140f381e6011c1e14165834e085c11e8165045a09cc13a827a8387010402a4199840206b40ea81c3043e07b411a4167808a01520b2c23d042e08920abc041078504be0d481648233059c0cf814a8173080c05c4059808a016201ac08d006902e60e8815c811f08340ab8214811302240474035806a02e200ec109003a04bc0e7811881230224048414d833e053205cc1f5017105960cc816503690f1e0d4816d049a06da1e2c05b00e9017602e805f0019098e0b9805682b309d41314059818a05d402b405180b2056402843c380c601da1e0c05b00ed) (q (ReplayFast.packedGroup 6 0x9140418027001e0a4a013c241035e020c07e80cd052a0fc4139402583520674030811e804700cc0da401b820e060a00bc205035e011c0c0401583be065c091812b04be096409240138026001c04282fa802707541a9401181820f62003c25d00820374008800700060e5c1a9801306f60f0c03a826b06c60db41d481fd043607ac119827f04c202a419e80c7045a0e1408a812c8027000c008800d815a0d4a001c003001a01b2007c041035900360068003010e02a4115833903e20df2006c003002a01ba001c00f002a000c006803d006e010413583a307160d640af818d034609a40ac816103ee03241318025068202ac1d6824f03b2023a007c015001e000c006803d007600dc0038041036a016c0d7823700360f0c03a826b07460e2c0af818d02620ebc06481d9002e00840b8808f002600cc0ad81ff03ee044c014802b03f204f40c581c704ca068403380a304b60e4c1a481230299006e0368087046e0054001838106ea08040ee802c802b003c006803d010e00541bc834f03d6006c09783ea802b003c001800d007a097406e83c300ea009c00a802307060d7c0af818d028d009e11d8237078608a4006803b02620d5c00b80a9067d008e12e80750786003c006803d01ba01040648263004a00540298022802b05e410d834d06b607f400a4023804605440fe81a302960d2a011c11902be0d44054833a802b07ac074823102ee049a007c0070046001c007839d001a00f41ca818d02be097406e83c300ea0d841b481fd0436046411d839a801f001c00a825c8007001c12e8003001e0e7400ac0f10045003e0038003001a00f41ca818d02c6046c12e80dd04520e6c0078217023207f41b0808701da0dda001c11b04ba000c00780f1002a0914121834f06fa07c401640158236003c12e80f1010e0dfa007c00f002a0dfc12083ae802b08ec1228380801f05d40988237001a00ec02081b50786032402b8015001e005e06483f307ae076c06d8203011e024400b4003801a00f402980370082097406e827104ce095c0a9821f025205ec0bc800300ea09ac01383af07ce0d5a013c3c300aa02241b98359013e02841a4400382c6003401e805304e209a40ac81ed04ce054c08a812d025205e4001811b006e01ac01381f7027a01cc1d0406b84ba03740068163007a014c138826702a604a40bc826902b207b408a812d0006087c079806b06fe0ebc0fa836680d703cc12e80dd00de01561e883e70695009e006803b002201040da825d01f205d4062820500b2083c1088015012a009a001c00d007a014c01b8007008206d407a81ad00d601cc0fb8003008206b402a4073827a08941bc80d106d5015602a806d810e0d3a02ac1e303d201b40ba805480db021c1be405584020152035c1e306ae0b341d081e902ea08040b083ab03ee015612381490415003602083ef0019014e0c68052801b004402083cd019600340438041079a032c1a7802d81520ce2011c08706ed006e11d837e801b0dec19e80a706a5001e008825d01ba01040da8007005a0034114801b00460b1c1628363042a07f41d3821700d6069413d81ed00da03e41bd8055071e0354085834680db01040088023036a00b400382c7058a08541f7406b874e08f41f7837a8047003402081b5005a001c011823b00d60b34167821480d7003401182410476006c114804104ba01ac1f780f880d709b41bf402380360034020825d01ba008c1e680bf0192032c02a806b03fa021c1ae406b81ae021c1ae834f06720dfc0498217034a09f408c82550175008e0ba800d04ba037401e806d00460b04035818d02be01d41f182b2804705d40368007008206d4016803d001a097406e82150586057c0c68087056e008c08c406d8036003402081b5005a001c0d781fb03fa0604158821480ab016c0cd405383220e82011c075001a085c02a401d833e00f40b4806c8037004400e801b010e0b1200dc041036a00b4003801100460b1c00d4023810e007612e80ed008206d40168007056e0ad400dc215027d0036006801b02e601040da801d005a001c13582d1042a073a006c023003605cc02081b5003a00b40038381056a0032011c01b02e601040da801d005a001c0088087058a0ea4006c21500a6008c100800d0286045a00dc01d0022097400d82d1058a03c4035c08705690076008825d05a60b1c0788087056d006e02081b5005a001c008825d00b6085403980f101ee0f3400e82090196091c00d806b034204ec045834f06ea0d7419c837d0126074c1dd408b816e089a00ec041036a016c0d7817504020234035823502fe0072039c011075201041ac8087070202a41a080c7079901be04383808023066400883af00220f7411b819d04ba037412682cd059e0eac037838900e60e6c0f28115025a098413f822f0462086c0fe837101e60d9a039c19d008206d402d8007005a09ba037c13702d60e441cd812303ca0a7409581fd04c20d9c13f80f3045e015610d8370802306741e3819907ba01cc02a82d101160b040678207002101560ea83dd046e066402081b504ba03740d7807300de031409f805907e203cc0088015042a00b4058837d073e0eb41b7835503c20e640ca83e703d609ec13f81ed04c20f3c0968055022a04dc1c340b1816e08aa037c1d5033a016c037815701b202c4113837c8163) (ReplayFast.packedGroup 5 0x1dc00983c5003a074406e8031007200940a7815f05d60ba41db838d005e01241da4025804a0f8c1d840298006006c1d74011800601fc00d80db000a0cdc17a83f5066600a401580110502075c1f5803b065500ae0fe8071038a0cac018831302be079c07383de8007021406d800507ea00ac00182fb015e0c02015c03d00fe085c0fe823b0322036c002810101ba0f4414081d705e20a5c14c831f03720fac18c831b0056059201ec07f00360c840018304806b03ac01a401b800a036c00d403b81b601a201ac005020100ce0e583a48063063c0c6838c805b036c0f94005818e07540648005067a021417b4005800a02a4009402b807a00fc015400583aa03240168085000900b617f807f05e100ae0c9805c800b01ec18e4001800a0002014c027066e08fc1994027848608ec19a402583ce0f7a00bc035002d008e10681d5004609341be802303aa08aa011c24d0115002607f8008803f0cb4057831080230c941ea83228013032402282050022061c0048166802b013400a401982e6047200ac04f0029005e05e815d0172007a005c1b30615002600580bc800b00140048030800304240004015830a0062007c07f010a0c7c00383008017073404d83e88003002c0ea800f0002002c04b82a7016e0a82007c00b033a01f415b81b70017003c1634001801e000400582db002a008c147401581060052005c0150016008c05b819d078e020c1484015802e075404b8001057e0b6417182e5004a088417381e501660d140e2801505b9005e00782e1001e000416d8009000a009a007c0170012001403f8085010e003c141828b004f03ac0198078802f000400b80850511005e000801700fe0a7a011c009000a00cc031400f800e0a62000c00f00020b1c04282868037092c08240178082005a000c001001e008c013804b002e006a013c001001e03240ba83c10035008e06481750386006e163807f0531005e0048005004500060078001020e0b8400d82a103060b7c0af801705c9006e03f82e0802f064410c8175002e010416a804301ca0142007c00103aa0ada000c00f00fa0002007c00f058e0334005c16d035e05040ce805b07b6092402f4001801e0a940418283043a002c0008005001206a41f8829b01be03340d580d100360a8c00280090002002c0d58195054e0a6c0d480fd057e041c0df8141037a06740cc82ad03de03ec02f81e501c60efc1de814500ca0ee2007c00f01020a62007c083004e003c1434027804e020c06682bf037e070401482190446000c14a80e10426068414681c9050900a601381af01060bb414983f105ae0f5414081d7020e0fac0c182ea804f))) (q (q (ReplayFast.packedGroup 3 0xcb411c80110661002e06d8003000200741e18011004d000600e800307860c74042801d00060f0c00f801d00060f0c00082f3015e0bba000c01b00060f0c000801d004a036c00280ff027e034c01b8017001602bc18f400b861a002c1874017827e06ec0228175040a030c0108215031205f40bf8019002d009600183c3002a0bc2004c1750011007603f80db000a0fd40194015840a036c09f8059002a043a008c00501de092c081400383aa004400180db000a0fd41b280af002500460018363000601fc18a400381b600141fa8033010a036c00282530006004406d8029006a07f418180db000a0fd402d809f005a) (ReplayFast.packedGroup 2 0x1600780230749000e0018005010a0be2002c003000e01fc183400380460d1a000c1d50006007400083c3065e00141e182370012002a002c01d00060f0c000832f000a002e04282f4800b0f0c15580db000a03fc09f8015065600dc19480d30366005c1934001800a036c1fa801d00060f0c06d80010016)) (q (ReplayFast.packedGroup 1 0x2607e8009000f06c4003809c8013025c0064007800e06c404280988007008c1a9808500060bec003834f01020c22001c07f00260c22000c0010005) (ReplayFast.packedGroup 0 0x1015e000a000c005000e00040528002800f0024003809706f5))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9705 : (runProg 5 (evenMask 217) (s9705,get4 s9705 0) p9705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h70 h78 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u24 (R u16 (R u8 Z361 8) 16) 24)
  have u6 := (R u24 (R u16 (R u8 Z367 8) 16) 24)
  have u40 := (R u24 (R u16 (R u8 Z373 8) 16) 24)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u113 := Z2489
  have good : Claims4 f s9705 := ⟨⟨⟨⟨⟨(R u65 Z23 65),(R u124 (R u107 Z3031 107) 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 Z787 16),Z3885,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1672 u80 80) u88 88),(R (R Z4987 u26 26) u90 90),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u109 Z2316 109),(R (R Z5616 u26 26) u90 90),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z176,(R u109 Z3147 109),Z176,Z176⟩,⟨Z1044,Z4216,Z1044,Z1044⟩,⟨Z1882,(R (R Z5246 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (R Z5641 u26 26) u90 90) u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u107 Z545 107),Z3274,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1445,(R (R Z4446 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5351 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2518 113)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3684,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1576,Z4572,Z1576,Z1576⟩,⟨(R u43 Z2244 43),(R (R Z5591 u26 26) u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2754⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3096 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4080,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5222 u26 26) u87 87) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2327 109),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3211,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z4246 u126 126),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R (R Z2018 u7 7) u40 40),(R Z5290 u126 126),(R (R Z2018 u7 7) u40 40),(R (R Z2018 u7 7) u40 40)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5646 u26 26) u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u107 Z558 107),(R u124 Z3296 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u124 Z1458 124),(R (R Z4454 u26 26) u90 90),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2178,(R (R Z5442 u26 26) u90 90),Z2178,Z2178⟩,(R u113 Z2556 113)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z3759,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1599,(R Z4686 u126 126),Z1599,Z1599⟩,⟨(R u107 Z2272 107),(R (R Z5601 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2797⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3102 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z934 u90 90),Z4108,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1775,(R Z5230 u87 87),Z1775,Z1775⟩,⟨(R u45 Z2332 45),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3236,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u24 Z1216 24),(R (R Z4422 u26 26) u90 90),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2048,Z5306,Z2048,Z2048⟩,⟨Z2435,(R Z5748 u126 126),Z2435,Z2435⟩⟩,⟨⟨(R Z612 u80 80),(R u124 Z3309 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1523,(R (R Z4466 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u43 Z2213 43),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2617 113)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z3861,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1608,(R (R Z4924 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R Z2835 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u45 Z3115 45),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z988 u87 87),(R (R Z4204 u26 26) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1833,(R (R Z5238 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u109 Z2356 109),(R (R Z5634 u26 26) u90 90),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u78 Z486 78),Z3266,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1305 u90 90),(R (R Z4434 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2098 u72 72),(R (R Z5342 u26 26) u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u113 Z2507 113),Z7269,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3672,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u78 Z1553 78),Z4516,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2230 107),(R (R (R Z5520 u26 26) u87 87) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z2671 124)⟩,⟨⟨(R Z774 u80 80),Z3881,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1620 u87 87),(R (R Z4953 u26 26) u90 90),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2309 45),(R (R Z5611 u26 26) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 (R u107 Z3033 107) 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4056,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1674 u80 80),(R (R (R Z4989 u26 26) u90 90) u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u109 Z2317 109),(R (R Z5619 u26 26) u90 90),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z182,(R Z3153 u126 126),Z182,Z182⟩,⟨(R Z1146 u70 70),Z4232,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u45 Z1892 45),(R Z5256 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5642 u26 26) u90 90),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u107 Z547 107),Z3278,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1447,(R (R Z4448 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5418 u26 26) u87 87) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2521 113)⟩,⟨⟨(R u109 Z660 109),Z3708,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1579,Z4576,Z1579,Z1579⟩,⟨(R u43 Z2247 43),(R (R Z5593 u26 26) u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2787⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3099 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4084,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5226 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2328 109),(R (R Z5624 u26 26) u90 90),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3232,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1208 24),(R Z4248 u126 126),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R Z2020 u7 7) u40 40),(R Z5301 u126 126),(R (R Z2020 u7 7) u40 40),(R (R Z2020 u7 7) u40 40)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z5648 u26 26) u90 90) u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z593,(R u124 Z3297 124),Z593,Z593⟩,⟨(R u124 Z1459 124),(R (R Z4456 u26 26) u90 90),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2203,(R (R (R Z5509 u26 26) u87 87) u90 90),Z2203,Z2203⟩,(R u113 Z2557 113)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z3762,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1601,(R Z4688 u126 126),Z1601,Z1601⟩,⟨(R u107 Z2273 107),(R (R Z5602 u26 26) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2807⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3103 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,(R Z4116 u126 126),Z941,Z941⟩,⟨Z1780,(R (R Z5233 u87 87) u126 126),Z1780,Z1780⟩,⟨(R u45 Z2334 45),(R (R Z5631 u26 26) u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3237,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z4426 u26 26) u90 90),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2077,(R Z5308 u126 126),Z2077,Z2077⟩,⟨(R Z2456 u40 40),Z5749,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R Z613 u80 80),(R Z3314 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1528,(R (R Z4468 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u43 Z2214 43),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2647⟩,⟨⟨Z724,Z3874,Z724,Z724⟩,⟨Z1610,Z4933,Z1610,Z1610⟩,⟨(R u107 Z2277 107),(R (R Z5607 u26 26) u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u45 Z3121 45),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z4206,Z1025,Z1025⟩,⟨Z1837,(R (R Z5241 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u109 Z2357 109),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u78 Z496 78),Z3267,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1385,(R (R Z4438 u26 26) u90 90),Z1385,Z1385⟩,⟨(R Z2101 u72 72),(R (R Z5346 u26 26) u90 90),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u113 Z2508 113),(R Z7552 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3675,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u78 Z1559 78),Z4536,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2233 107),(R (R Z5587 u26 26) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z2672 124)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3882,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1621,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1621,Z1621⟩,⟨(R u45 Z2310 45),(R (R Z5612 u26 26) u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 (R u107 Z3035 107) 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u16 (R u8 Z795 8) 16),(R Z4068 u87 87),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R (R Z1677 u80 80) u88 88),(R (R Z4990 u26 26) u90 90),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u109 Z2321 109),(R (R Z5620 u26 26) u90 90),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z187,Z3181,Z187,Z187⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4236,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R (R Z1967 u6 6) u40 40),(R Z5266 u126 126),(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5643 u26 26) u90 90),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u107 Z548 107),Z3280,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 Z1449 124),(R (R Z4450 u26 26) u90 90),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2175,(R (R Z5433 u26 26) u90 90),Z2175,Z2175⟩,(R u113 Z2550 113)⟩,⟨⟨(R u78 Z703 78),Z3712,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1585,(R Z4584 u126 126),Z1585,Z1585⟩,⟨(R u107 Z2269 107),(R (R Z5594 u26 26) u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2795⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3100 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4092,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1742,(R Z5227 u87 87),Z1742,Z1742⟩,⟨(R u45 Z2330 45),(R (R Z5626 u26 26) u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z341,Z3234,Z341,Z341⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4252,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R (R Z2021 u7 7) u40 40),Z5303,(R (R Z2021 u7 7) u40 40),(R (R Z2021 u7 7) u40 40)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5649 u26 26) u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z605,(R u124 Z3307 124),Z605,Z605⟩,⟨Z1466,(R (R (R Z4462 u26 26) u90 90) u126 126),Z1466,Z1466⟩,⟨Z2204,(R (R (R Z5510 u26 26) u87 87) u90 90),Z2204,Z2204⟩,(R u113 Z2605 113)⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3763,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1604,(R Z4732 u126 126),Z1604,Z1604⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z5603 u26 26) u90 90),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z2815⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3104 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z983 u87 87),Z4120,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u43 Z1789 43),(R (R Z5235 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u45 Z2335 45),(R (R Z5632 u26 26) u90 90),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3258,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z4430 u26 26) u90 90),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2080,Z5309,Z2080,Z2080⟩,⟨(R Z2483 u80 80),(R Z5841 u126 126),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z614 u80 80),Z3575,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1534,Z4476,Z1534,Z1534⟩,⟨(R u43 Z2222 43),(R (R (R Z5517 u26 26) u87 87) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z2659 124)⟩,⟨⟨(R Z772 u80 80),Z3875,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1614,(R Z4935 u126 126),Z1614,Z1614⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z5608 u26 26) u90 90),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u109 Z3143 109),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1037 u88 88),Z4208,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1873,(R (R Z5242 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5637 u26 26) u90 90),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u78 Z498 78),Z3268,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1410,(R (R Z4442 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5347 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2513 113),Z7773,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3680,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,Z4560,Z1572,Z1572⟩,⟨(R u107 Z2241 107),(R (R Z5588 u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z2674 124)⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3883,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1625,(R (R Z4981 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u109 Z2313 109),(R (R Z5613 u26 26) u90 90),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 Z3091 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u16 (R u8 Z797 8) 16),(R (R Z4072 u26 26) u90 90),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5209 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2324 109),(R (R Z5621 u26 26) u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3182,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1206 24),Z4240,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2017 u40 40),(R Z5283 u126 126),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z5645 u26 26) u90 90) u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u107 Z557 107),(R u124 Z3295 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 Z1457 124),(R (R Z4452 u26 26) u90 90),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2177,(R (R Z5438 u26 26) u90 90),Z2177,Z2177⟩,(R u113 Z2553 113)⟩,⟨⟨(R u78 Z716 78),Z3758,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1590,Z4588,Z1590,Z1590⟩,⟨(R u107 Z2270 107),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2796⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3101 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z933 u90 90),Z4104,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1772,(R Z5229 u87 87),Z1772,Z1772⟩,⟨(R u45 Z2331 45),(R (R Z5627 u26 26) u90 90),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z344,Z3235,Z344,Z344⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z4262 u26 26) u90 90),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2041,(R Z5305 u126 126),Z2041,Z2041⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z606,(R u124 Z3308 124),Z606,Z606⟩,⟨Z1490,(R (R (R Z4464 u26 26) u90 90) u126 126),Z1490,Z1490⟩,⟨(R u43 Z2212 43),(R (R (R Z5511 u26 26) u87 87) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2613 113)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z3830,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1605,(R Z4923 u87 87),Z1605,Z1605⟩,⟨(R u107 Z2275 107),(R (R Z5604 u26 26) u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z2834⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 Z3108 45),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z985 u87 87),(R (R Z4202 u26 26) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1815 107),(R (R Z5237 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u45 Z2337 45),(R (R Z5633 u26 26) u90 90),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z459,Z3264,Z459,Z459⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z4432 u26 26) u90 90),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2086,(R Z5312 u126 126),Z2086,Z2086⟩,⟨(R Z2484 u80 80),(R Z5858 u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z616 u80 80),Z3589,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u78 Z1548 78),(R Z4508 u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2229 107),(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z2665 124)⟩,⟨⟨(R Z773 u80 80),Z3880,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1617,(R (R Z4939 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u45 Z2300 45),(R (R Z5610 u26 26) u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u109 Z3145 109),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1041 u88 88),Z4212,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1876,(R (R Z5243 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z5639 u26 26) u90 90),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u78 Z503 78),Z3272,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1413,(R (R Z4444 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5350 u26 26) u90 90) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2516 113),Z7800,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3682,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,Z4568,Z1573,Z1573⟩,⟨(R u43 Z2243 43),(R (R Z5589 u26 26) u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2748⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3884,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1652,(R (R Z4986 u26 26) u90 90),Z1652,Z1652⟩,⟨(R u109 Z2314 109),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 (R u107 Z3028 107) 124)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9705 ok9705)
