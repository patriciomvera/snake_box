import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s21285 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999920575774750) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 9371864810638310735902) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436448841) (lf 7010609516003201613862) (lf 5436448841) (lf 5436448841)) (lf 2023543)) (node (node (lf 110511187435657) (lf 9371702673355143708688) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339638579237) (lf 1004407179635572744) (lf 31339638579237) (lf 31339638579237)) (lf 761931) (lf 14093889002893577404478)) (node (node (lf 5435957257) (lf 7600878297068635340824) (lf 5435957257) (lf 5435957257)) (node (lf 68723570810909) (lf 1044957720505810986) (lf 68723570810909) (lf 68723570810909)) (lf 15906709733) (lf 3457327)) (node (node (lf 1946329101) (lf 1144013269854748700) (lf 1946329101) (lf 1946329101)) (node (lf 128107132035269) (lf 8781532959386884407304) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413930401964) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 927853686511222860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130965958639626) (lf 9298077839840896450600) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 696403) (lf 8781496949281563050026) (lf 696403) (lf 696403)) (lf 66528306077753)) (node (node (lf 13624270987) (lf 711652306021744664) (lf 13624270987) (lf 13624270987)) (node (lf 103915996881045) (lf 1004406080392364044) (lf 103915996881045) (lf 103915996881045)) (lf 1663131) (lf 8658067577)) (node (node (lf 12013723795) (lf 9150539907251877609496) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672799) (lf 1044957721713770556) (lf 69823216672799) (lf 69823216672799)) (lf 16577847527) (lf 3350935)) (node (node (lf 253969) (lf 1144050653250650140) (lf 253969) (lf 253969)) (node (lf 13758980235) (lf 8560136003903971360780) (lf 13758980235) (lf 13758980235)) (lf 1144045712696983758) (lf 3473791))) (node (node (node (lf 10000375941) (lf 7600743184681767469072) (lf 10000375941) (lf 10000375941)) (node (lf 34637770743847) (lf 1144014372453990454) (lf 34637770743847) (lf 34637770743847)) (node (lf 729159) (lf 1153025966801928248) (lf 729159) (lf 729159)) (lf 16980599027)) (node (node (lf 774698310208405636) (lf 7379409281792660979736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730988573316399126) (lf 1004407180038225934) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1827023) (lf 3514795)) (node (node (lf 954846693886673028) (lf 1134993975837704220) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 565315) (lf 1062977070374420584) (lf 565315) (lf 565315)) (lf 128108474212521) (lf 3359063)) (node (node (lf 10773348921001831055364) (lf 918828892587393054) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121510062301325) (lf 846758097833099284) (lf 121510062301325) (lf 121510062301325)) (lf 7852679219) (lf 954852741401444376))) (node (node (node (lf 11208417415) (lf 1134986279256293392) (lf 11208417415) (lf 11208417415)) (node (lf 1384593) (lf 1144052852273938478) (lf 1384593) (lf 1384593)) (node (lf 2023623) (lf 9445804925813288452156) (lf 2023623) (lf 2023623)) (lf 114852675792889672121417788)) (node (node (lf 113809185431687) (lf 819749700382408728) (lf 113809185431687) (lf 113809185431687)) (node (lf 11511308765289750364200) (lf 1004417077119418404) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 1925315) (lf 3293461)) (node (node (lf 1253401) (lf 112161729380380) (lf 1253401) (lf 1253401)) (node (lf 15503794375) (lf 7674593206973476683784) (lf 15503794375) (lf 15503794375)) (lf 16040943819) (lf 3244397)) (node (node (lf 88859811120682653817520134) (lf 7600869293167915466782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967695) (lf 846766893926121508) (lf 131405666967695) (lf 131405666967695)) (lf 139104664576213) (lf 138551552344092)))) (node (node (node (node (lf 1138821) (lf 1144021518340046878) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 9150539910550412492830) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436448785) (lf 8707709970787567370278) (lf 5436448785) (lf 5436448785)) (lf 16712130803)) (node (node (lf 7379454313395251101828) (lf 819734300642885648) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64325524299827) (lf 1044957718224109576) (lf 64325524299827) (lf 64325524299827)) (lf 1827037) (lf 9445881521099734106334)) (node (node (lf 9731956873) (lf 9371765728147973521432) (lf 9731956873) (lf 9731956873)) (node (lf 1423205656064065564) (lf 116011093688376) (lf 1423205656064065564) (lf 1423205656064065564)) (lf 16443613413) (lf 3359031)) (node (node (lf 85837127663780156267462668) (lf 918844280247222300) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119311039013001) (lf 9002947931467330224136) (lf 119311039013001) (lf 119311039013001)) (lf 8523735119) (lf 3449251))) (node (node (node (lf 2483101701) (lf 1135043458626453624) (lf 2483101701) (lf 2483101701)) (node (lf 1053936882281627786) (lf 9298275998224501112872) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728659) (lf 8560136024794692288562) (lf 1728659) (lf 1728659)) (lf 113643749955258445950812216)) (node (node (lf 1155085) (lf 810731499300290584) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574692) (lf 1004417075508805644) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 761941) (lf 141304359002361)) (node (node (lf 46732801187861) (lf 9372062965723380514840) (lf 46732801187861) (lf 46732801187861)) (node (lf 2089151) (lf 1071979319478042684) (lf 2089151) (lf 2089151)) (lf 15503777959) (lf 3227973)) (node (node (lf 204817) (lf 6641584558137745408030) (lf 204817) (lf 204817)) (node (lf 1679437) (lf 8781505939988143390732) (lf 1679437) (lf 1679437)) (lf 8657952873) (lf 107212047613968))) (node (node (node (lf 13221666949) (lf 9371630615761105649680) (lf 13221666949) (lf 13221666949)) (node (lf 61027123585067) (lf 1135020367338766414) (lf 61027123585067) (lf 61027123585067)) (node (lf 12618104419557378146326) (lf 8560172059089269456956) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 17114816747)) (node (node (lf 918828891447050372) (lf 9150296712871999160344) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642742935) (lf 1071979316391034894) (lf 105015642742935) (lf 105015642742935)) (lf 1585337443753328720) (lf 3227913)) (node (node (lf 1237015) (lf 810740295393411100) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 1099008066416705644) (lf 1613893) (lf 1613893)) (lf 1049465172316979368) (lf 3408225)) (node (node (lf 99517145063557) (lf 1135001674701570078) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707854109071898132676) (lf 8707709960891962720276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9224480056519836713138) (lf 1144021517937393688))) (node (node (node (lf 40133852274697) (lf 711647909048991760) (lf 40133852274697) (lf 40133852274697)) (node (lf 11289920813158069854242) (lf 9371864823832450269238) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 729173) (lf 9445804926912800079934) (lf 729173) (lf 729173)) (lf 141304224719069)) (node (node (lf 927828394321764490) (lf 1144008873553674264) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819341491) (lf 1153044111160246308) (lf 12819341491) (lf 12819341491)) (lf 8929278100447367282850) (lf 3227941)) (node (node (lf 3825410057) (lf 138550008840220) (lf 3825410057) (lf 3825410057)) (node (lf 1646665) (lf 7674611221371986198536) (lf 1646665) (lf 1646665)) (lf 9224444023324234301610) (lf 3162479)) (node (node (lf 1035927981128999074) (lf 9371756724247253647390) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8781650092566125297806) (lf 8707709969688055742500) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104933028053) (lf 94568940027934)))) (node (node (node (node (lf 1138823) (lf 139651063988270) (lf 1138823) (lf 1138823)) (node (lf 11342749833) (lf 9372080983420424912926) (lf 11342749833) (lf 11342749833)) (node (lf 114912858317001) (lf 8560145025396877279270) (lf 114912858317001) (lf 114912858317001)) (lf 17114783987)) (node (node (lf 1006739467) (lf 7379517363785671557136) (lf 1006739467) (lf 1006739467)) (node (lf 64325524332597) (lf 1004380791624548364) (lf 64325524332597) (lf 64325524332597)) (lf 1810587) (lf 9408965512754617893054)) (node (node (lf 114908697043081) (lf 7600977376260437671960) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685058221) (lf 127558314950712) (lf 12685058221) (lf 12685058221)) (lf 16443547813) (lf 3211577)) (node (node (lf 999886538786652302) (lf 954875276826345500) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560226109437932765320) (lf 8559955859918876213260) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 110621361574202983892762670) (lf 3391869))) (node (node (node (lf 4630618117) (lf 5829855753602429288464) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 100067101294638) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762089264516544363790356) (lf 882808885621522488) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303956283625)) (node (node (lf 9887797105876965343236) (lf 1116976278524887064) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638441930803) (lf 1099000914021089292) (lf 34638441930803) (lf 34638441930803)) (lf 8389369941) (lf 141304291885304)) (node (node (lf 99516071190675) (lf 86864505847836) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819292319) (lf 1044957721847988286) (lf 12819292319) (lf 12819292319)) (lf 8121032745) (lf 3424585)) (node (node (lf 417827) (lf 7600815249972386922526) (lf 417827) (lf 417827)) (node (lf 59929625468997) (lf 7010609502809062080526) (lf 59929625468997) (lf 59929625468997)) (lf 7315726417) (lf 107212584484888))) (node (node (node (lf 1006706695) (lf 79167924437008) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 927840484519739438) (lf 61026049777679) (lf 61026049777679)) (node (lf 2023641) (lf 8707800054874742849596) (lf 2023641) (lf 2023641)) (lf 2072701)) (node (node (lf 43432789811215) (lf 756688303369289752) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107986125593821334) (lf 1062972117538930708) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1892581) (lf 3195149)) (node (node (lf 10671562903) (lf 954855485616750620) (lf 10671562903) (lf 10671562903)) (node (lf 117111747322053) (lf 6936606350433440595976) (lf 117111747322053) (lf 117111747322053)) (lf 7449976939) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 900806791724908574) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8707854107422429315212) (lf 9002866873271107174420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727597867061) (lf 13087637532))) (node (node (node (lf 79791760605869319544422404) (lf 7526983229984559317008) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 133602945179827) (lf 1004380791356112904) (lf 133602945179827) (lf 133602945179827)) (lf 729113) (lf 9445872513900345131196)) (node (node (lf 9346855575561) (lf 1116976278525034520) (lf 9346855575561) (lf 9346855575561)) (node (lf 16845889707) (lf 1004407181648838694) (lf 16845889707) (lf 16845889707)) (lf 7047258181) (lf 3211559)) (node (node (lf 972861642219094152) (lf 112155286683676) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57730333745221) (lf 7231970428395444469768) (lf 57730333745221) (lf 57730333745221)) (lf 139104127639757) (lf 3457393)) (node (node (lf 1384489) (lf 9297978755151535980574) (lf 1384489) (lf 1384489)) (node (lf 44535523156041) (lf 6936741474914936373286) (lf 44535523156041) (lf 44535523156041)) (lf 139104664461493) (lf 878300893987373086)))) (node (node (node (node (lf 1204363) (lf 918844288233209928) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 927833887449923624) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912791199944) (lf 7010609518202224869418) (lf 114912791199944) (lf 114912791199944)) (lf 16577781943)) (node (node (lf 11476770955) (lf 7600977371862391160848) (lf 11476770955) (lf 11476770955)) (node (lf 103915996995749) (lf 1004396184787566604) (lf 103915996995749) (lf 103915996995749)) (lf 1728715) (lf 8658083965)) (node (node (lf 1204243) (lf 7822347312344609701912) (lf 1204243) (lf 1204243)) (node (lf 16980091053) (lf 1004407183125233724) (lf 16980091053) (lf 16980091053)) (lf 16040927463) (lf 3178813)) (node (node (lf 8191210140077751713934) (lf 1117009263874179100) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663051) (lf 846753699786588172) (lf 1663051) (lf 1663051)) (lf 139654017663206) (lf 3359103))) (node (node (node (lf 9463472261) (lf 6641512492847125954576) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 918833291573428276) (lf 15906218149) (lf 15906218149)) (node (lf 8117540287063797563540) (lf 1071960072789655608) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153058410315186392)) (node (node (lf 95117487743115) (lf 774706007527112728) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424767508519) (lf 1004396184921784334) (lf 65424767508519) (lf 65424767508519)) (lf 14832804045) (lf 3285391)) (node (node (lf 117108257235077) (lf 918821190502694940) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564861) (lf 1153044112905076798) (lf 1564861) (lf 1564861)) (lf 136904835915945) (lf 3490127)) (node (node (lf 1466531) (lf 94568603566110) (lf 1466531) (lf 1466531)) (node (lf 121510062301381) (lf 8781496933888400261134) (lf 121510062301381) (lf 121510062301381)) (lf 1657395038999347280) (lf 878301993096364056))) (node (node (node (lf 11208302727) (lf 918813493921284112) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 1144026463994478638) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728663) (lf 8781695117560772362300) (lf 1728663) (lf 1728663)) (lf 68727329366077)) (node (node (lf 81605370723237347941498886) (lf 9150341748868272947224) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339772715033) (lf 950362886474530852) (lf 31339772715033) (lf 31339772715033)) (lf 1925351) (lf 3162383)) (node (node (lf 12282159251) (lf 11543101468) (lf 12282159251) (lf 12282159251)) (node (lf 8412670170696942895236) (lf 6936642379230459625480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16846266603) (lf 3260777)) (node (node (lf 8412526040113556504708) (lf 1134993975837835294) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12322920481182758551622) (lf 9445480653445977653284) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 112434528969722038816768052) (lf 113262784528412))) (node (node (node (lf 84122371432581) (lf 9297870661063897497616) (lf 84122371432581) (lf 84122371432581)) (node (lf 16308953267) (lf 1004396184519131144) (lf 16308953267) (lf 16308953267)) (lf 14564368537) (lf 9445872510601273245884)) (node (node (lf 44531361898505) (lf 7822230218754297856024) (lf 44531361898505) (lf 44531361898505)) (node (lf 1126004373065121946) (lf 1153044111294464038) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 7315693605) (lf 3244331)) (node (node (lf 10671579275) (lf 138546786975772) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877768) (lf 8781496930589865377800) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 139104127393965) (lf 3195253)) (node (node (lf 31338833174537) (lf 9298059819944828796958) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465225) (lf 855775192826708006) (lf 5436465225) (lf 5436465225)) (lf 9298276040563618513076) (lf 918841536971112478))))) (node (node (node (node (node (lf 90119) (lf 1134996726899245086) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 9150512888952648220702) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448841) (lf 7231970444888118886438) (lf 5436448841) (lf 5436448841)) (lf 8523817079)) (node (node (lf 110512261177481) (lf 94567664042000) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339638579221) (lf 936823494854443016) (lf 31339638579221) (lf 31339638579221)) (lf 1007709) (lf 14093889002893308969022)) (node (node (lf 79724190736521) (lf 7822239225953552613400) (lf 79724190736521) (lf 79724190736521)) (node (lf 173726931255324) (lf 1062972119015325738) (lf 173726931255324) (lf 173726931255324)) (lf 16443580645) (lf 3162419)) (node (node (lf 4093878293) (lf 954863182198259740) (lf 4093878293) (lf 4093878293)) (node (lf 114912455598217) (lf 8560226073697495678984) (lf 114912455598217) (lf 114912455598217)) (lf 9298226494919463764140) (lf 3375481))) (node (node (node (lf 1089541) (lf 1135019269370642508) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 9371864816135868874792) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1745107) (lf 9445579735936314867754) (lf 1745107) (lf 1745107)) (lf 70926621024313)) (node (node (lf 11476885643) (lf 756688302966538264) (lf 11476885643) (lf 11476885643)) (node (lf 134702859460773) (lf 950363984375562252) (lf 134702859460773) (lf 134702859460773)) (lf 2056347) (lf 8658067577)) (node (node (lf 7748434236364146507923) (lf 9298113859841822457880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216607263) (lf 1062965523153518652) (lf 69823216607263) (lf 69823216607263)) (lf 16040911047) (lf 3547567)) (node (node (lf 1946361873) (lf 1144052852273938460) (lf 1946361873) (lf 1946361873)) (node (lf 15772278987) (lf 8707709956493916209164) (lf 15772278987) (lf 15772278987)) (lf 7449976937) (lf 3506559))) (node (node (node (lf 11074117765) (lf 7822104113566684741648) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 1117002670294368328) (lf 25841409253391) (lf 25841409253391)) (node (lf 974937) (lf 1153049056546455608) (lf 974937) (lf 974937)) (lf 16980599019)) (node (node (lf 918813498284261508) (lf 7526983234382605828120) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015642841255) (lf 1004417075643023374) (lf 105015642841255) (lf 105015642841255)) (lf 2089183) (lf 3383707)) (node (node (lf 954862087250813074) (lf 1144001175226662940) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1614019) (lf 1071984269629177960) (lf 1614019) (lf 1614019)) (lf 136904835670185) (lf 3424599)) (node (node (lf 88255274414891845003001860) (lf 927836091842150430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306155323533) (lf 1098959680723943444) (lf 130306155323533) (lf 130306155323533)) (lf 16443662515) (lf 954870333587488792))) (node (node (node (lf 13356032135) (lf 1143993478645252112) (lf 13356032135) (lf 13356032135)) (node (lf 11544101008) (lf 9298276004821570879540) (lf 11544101008) (lf 11544101008)) (node (lf 1630359) (lf 9445831947411052724284) (lf 1630359) (lf 1630359)) (lf 114852675792886373586534460)) (node (node (lf 113810124972175) (lf 900814493675225112) (lf 113810124972175) (lf 113810124972175)) (node (lf 11511308765289750364184) (lf 1044957720103157796) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 1925283) (lf 3522845)) (node (node (lf 1677893641) (lf 113261241024540) (lf 1677893641) (lf 1677893641)) (node (lf 13490512007) (lf 9445480638052814864392) (lf 13490512007) (lf 13490512007)) (lf 16040943787) (lf 3260781)) (node (node (lf 127005875314855) (lf 7822230222052832739358) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717199) (lf 1098968476816965668) (lf 131405532717199) (lf 131405532717199)) (lf 139104664576181) (lf 139651063988252)))) (node (node (node (node (lf 1204357) (lf 139649520787582) (lf 1204357) (lf 1204357)) (node (lf 11342766217) (lf 9298113863140357341214) (lf 11342766217) (lf 11342766217)) (node (lf 663625) (lf 8781496947082539794470) (lf 663625) (lf 663625)) (lf 17114800375)) (node (node (lf 7379454317793767399558) (lf 927820693310390288) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 64324987412517) (lf 1062972116733624328) (lf 64324987412517) (lf 64324987412517)) (lf 1810643) (lf 9445881521099733975230)) (node (node (lf 114908697059465) (lf 7600959361861928157208) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548469) (lf 122608163455032) (lf 1548469) (lf 1548469)) (lf 15906676933) (lf 3424567)) (node (node (lf 4228112399) (lf 954873077803057180) (lf 4228112399) (lf 4228112399)) (node (lf 128107132035209) (lf 9445669789237164769288) (lf 128107132035209) (lf 128107132035209)) (lf 8523735087) (lf 3506553))) (node (node (node (lf 4630585349) (lf 1144050657881211000) (lf 4630585349) (lf 4630585349)) (node (lf 11611234469) (lf 9372062974519473537064) (lf 11611234469) (lf 11611234469)) (node (lf 1744981) (lf 9002857882564526833714) (lf 1744981) (lf 1744981)) (lf 113643749955258445145505848)) (node (node (lf 42333143965709) (lf 819738698689249304) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675319574676) (lf 1044957718492545036) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 761933) (lf 17249067261)) (node (node (lf 83418980840614172431630340) (lf 9372080980121890029592) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819292319) (lf 1099000917242314812) (lf 12819292319) (lf 12819292319)) (lf 9076870068535266164902) (lf 3260741)) (node (node (lf 303139) (lf 6715371534432717832222) (lf 303139) (lf 303139)) (node (lf 59928820162629) (lf 6936723447322287325198) (lf 59928820162629) (lf 59928820162629)) (lf 7449944145) (lf 734173610343907344))) (node (node (node (lf 13221798021) (lf 711647907975233552) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 1135043457082949752) (lf 61026049810447) (lf 61026049810447)) (node (lf 1777875) (lf 8707746011679214305340) (lf 1777875) (lf 1777875)) (lf 2089211)) (node (node (lf 918828891648401540) (lf 9297870665461944008728) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 855784546461073558) (lf 1099000914155307022) (lf 855784546461073558) (lf 855784546461073558)) (lf 876647) (lf 3293449)) (node (node (lf 3691192343) (lf 900812289282998300) (lf 3691192343) (lf 3691192343)) (node (lf 97926681079912863791333380) (lf 1153051261945249900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1117020816129196200) (lf 3440993)) (node (node (lf 125906229469349) (lf 1144008873956327454) (lf 125906229469349) (lf 125906229469349)) (node (lf 8117504253868195217548) (lf 9002857866071852417044) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157) (lf 107212987154460))) (node (node (node (lf 79790579942186610048679940) (lf 6641539514444890226704) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92487031301390908245950482) (lf 7600977402648716738632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120901717) (lf 9445831974898843418734) (lf 8120901717) (lf 8120901717)) (lf 141304224653533)) (node (node (lf 927828394321764486) (lf 819738698689396760) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12685041835) (lf 1004396186532397094) (lf 12685041835) (lf 12685041835)) (lf 1876069) (lf 3309861)) (node (node (lf 84122707067016) (lf 139649520484380) (lf 84122707067016) (lf 84122707067016)) (node (lf 57729259987013) (lf 7674647250169005228040) (lf 57729259987013) (lf 57729259987013)) (lf 1941613) (lf 3285391)) (node (node (lf 1035920284480454790) (lf 7379517371482252951582) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092566125265038) (lf 8781496945983028166692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104933028021) (lf 107213927727134)))) (node (node (node (node (lf 1204359) (lf 954870335466537012) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 918828893258481704) (lf 15637749925) (lf 15637749925)) (node (lf 114912858316945) (lf 8781505954281794551846) (lf 114912858316945) (lf 114912858316945)) (lf 16577880247)) (node (node (lf 2885787659) (lf 7527091316375616405520) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864357) (lf 1004384090159480844) (lf 64325255864357) (lf 64325255864357)) (lf 1827019) (lf 2105473)) (node (node (lf 14026940557) (lf 7822338305145354944536) (lf 14026940557) (lf 14026940557)) (node (lf 16980091061) (lf 129757338239032) (lf 16980091061) (lf 16980091061)) (lf 15369543845) (lf 3227961)) (node (node (lf 999903581552459926) (lf 954876376337989660) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8560262138234951729288) (lf 9445399575458545303564) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203773485263) (lf 3416479))) (node (node (node (lf 2483200005) (lf 6198790635077291409424) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 113261241024558) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 936852081955274808) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153058410315284712)) (node (node (lf 9887797112474236461066) (lf 1134990677302804504) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 31339772796967) (lf 1153044109549633548) (lf 31339772796967) (lf 31339772796967)) (lf 6241820701) (lf 3187075)) (node (node (lf 117108257235091) (lf 810734797835190300) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325175) (lf 1062972120357503038) (lf 17114325175) (lf 17114325175)) (lf 7047028777) (lf 3359055)) (node (node (lf 1351843) (lf 9150341752166807830558) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 7674692289463813898254) (lf 59928551661581) (lf 59928551661581)) (lf 8657936465) (lf 878288798956634136))) (node (node (node (lf 2617319431) (lf 810727101253779472) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585039) (lf 927841584031383598) (lf 61027123585039) (lf 61027123585039)) (node (lf 1777815) (lf 8781587031169715273788) (lf 1777815) (lf 1777815)) (lf 70926889558125)) (node (node (lf 43433863553039) (lf 6641584554839210524696) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974220062870) (lf 1004393987374891044) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1925349) (lf 3244301)) (node (node (lf 10268893319) (lf 1116985074618007580) (lf 10268893319) (lf 10268893319)) (node (lf 125908377215173) (lf 7674476113383164837896) (lf 125908377215173) (lf 125908377215173)) (lf 7315742763) (lf 3162467)) (node (node (lf 8412526040113757855906) (lf 918821190502826014) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8707854109071898083468) (lf 9445804903823055896596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528305913909) (lf 13086605340))) (node (node (node (lf 84122371432583) (lf 7600770206279531741200) (lf 84122371432583) (lf 84122371432583)) (node (lf 12148170899) (lf 1004384089891045384) (lf 12148170899) (lf 12148170899)) (lf 8120901657) (lf 9445872513900345000124)) (node (node (lf 1140973581) (lf 1143997876691910680) (lf 1140973581) (lf 1140973581)) (node (lf 855787295240175770) (lf 1044957720237375526) (lf 855787295240175770) (lf 855787295240175770)) (lf 7047258149) (lf 3227943)) (node (node (lf 118757524684936) (lf 113254932529180) (lf 118757524684936) (lf 118757524684936)) (node (lf 57729259970569) (lf 7674692286165279014920) (lf 57729259970569) (lf 57729259970569)) (lf 139104127639725) (lf 3482023)) (node (node (lf 31338833174565) (lf 9371765731446508404766) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465229) (lf 801731996895559718) (lf 5436465229) (lf 5436465229)) (lf 139104664330421) (lf 819744752982736926)))) (node (node (node (node (lf 1335435) (lf 927851487487967304) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1134999473395974184) (lf 1400875) (lf 1400875)) (node (lf 114912791199888) (lf 7674692304856976687146) (lf 114912791199888) (lf 114912791199888)) (lf 9372063017957968363702)) (node (node (lf 13624254603) (lf 9298275985030361579536) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 1004400582834143244) (lf 99517816152213) (lf 99517816152213)) (lf 2056403) (lf 8658083961)) (node (node (lf 3422724115) (lf 9150512885654113337368) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 950367286131720252) (lf 1564735) (lf 1564735)) (lf 16577798375) (lf 3195197)) (node (node (lf 2080612369) (lf 1135023662652096540) (lf 2080612369) (lf 2080612369)) (node (lf 5302231115) (lf 1098955282677432332) (lf 5302231115) (lf 5302231115)) (lf 131407344877774) (lf 3383707))) (node (node (node (lf 10000343173) (lf 6715299469142098378768) (lf 10000343173) (lf 10000343173)) (node (lf 15906218125) (lf 1135006073687605300) (lf 15906218125) (lf 15906218125)) (node (lf 9003002018649834406036) (lf 1098981670956531768) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153058410180968664)) (node (node (lf 112709673787531) (lf 711652307095502872) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407855638) (lf 122605076414478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16980353237) (lf 3318163)) (node (node (lf 117110136316053) (lf 927828389891653660) (lf 117110136316053) (lf 117110136316053)) (node (lf 2105535) (lf 1062972120760156228) (lf 2105535) (lf 2105535)) (lf 128108608430249) (lf 3391829)) (node (node (lf 1351717) (lf 810742501530304542) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 9445579720543152078862) (lf 130306155323589) (lf 130306155323589)) (lf 1657395038865129552) (lf 900827138058944536))) (node (node (node (lf 13355786375) (lf 927820693310242832) (lf 13355786375) (lf 13355786375)) (node (lf 1417385) (lf 1144027563506122798) (lf 1417385) (lf 1417385)) (node (lf 1827015) (lf 9445777904215524180028) (lf 1827015) (lf 1827015)) (lf 114852675792889672658419804)) (node (node (lf 87420906365067) (lf 9371702677753190219800) (lf 87420906365067) (lf 87420906365067)) (node (lf 66524279136297) (lf 1004406082002976804) (lf 66524279136297) (lf 66524279136297)) (lf 1990887) (lf 3293455)) (node (node (lf 10671546503) (lf 98967589650460) (lf 10671546503) (lf 10671546503)) (node (lf 8412670172895966150788) (lf 7674512142180183867400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726091) (lf 3309929)) (node (node (lf 30239724216359) (lf 1144001175226794014) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322785372643846045710) (lf 801730897383931940) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 112434676557187076642734132) (lf 116559171977244))) (node (node (node (lf 110510650499205) (lf 9371657637358869921808) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929043885775664726162) (lf 122604673761288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16711885001) (lf 2089087)) (node (node (lf 1140957193) (lf 9150395792063801491480) (lf 1140957193) (lf 1140957193)) (node (lf 1126003272882405530) (lf 122606955462698) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 7852564549) (lf 3260715)) (node (node (lf 1302683) (lf 139646432821276) (lf 1302683) (lf 1302683)) (node (lf 128107132035271) (lf 9445579717244617195528) (lf 128107132035271) (lf 128107132035271)) (lf 1135037413930598604) (lf 3228021)) (node (node (lf 57728185999399) (lf 9371846796239801221150) (lf 57728185999399) (lf 57728185999399)) (node (lf 663631) (lf 1044926379994841126) (lf 663631) (lf 663631)) (lf 9298276040563618382004) (lf 927848736225869854))))) (node (node (node (node (node (lf 155655) (lf 1135014319085289502) (lf 155655) (lf 155655)) (node (lf 57728185999369) (lf 9298086841542593069086) (lf 57728185999369) (lf 57728185999369)) (node (lf 663629) (lf 7674692302657953431590) (lf 663629) (lf 663629)) (lf 8121147447)) (node (node (lf 110512261243017) (lf 1116987275252531216) (lf 110512261243017) (lf 110512261243017)) (node (lf 64325255864371) (lf 950373879711924232) (lf 64325255864371) (lf 64325255864371)) (lf 1007691) (lf 140204578824383)) (node (node (lf 9731956877) (lf 9150404799263056248856) (lf 9731956877) (lf 9731956877)) (node (lf 173731159187508) (lf 1071979318270083114) (lf 173731159187508) (lf 173731159187508)) (lf 15638241477) (lf 3195187)) (node (node (lf 4093878285) (lf 1135007169977434140) (lf 4093878285) (lf 4093878285)) (node (lf 128106595131529) (lf 8707800026287440527368) (lf 128106595131529) (lf 128106595131529)) (lf 1135037413527748780) (lf 3408249))) (node (node (node (lf 872488965) (lf 1144026468625399884) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 9298086847040151207976) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 846774590507515954) (lf 1728707) (lf 1728707)) (lf 113643749955258445950943320)) (node (node (lf 13624500363) (lf 94568200765464) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 1004407179904008204) (lf 134702322458773) (lf 134702322458773)) (lf 9224371956932425629850) (lf 1056893)) (node (node (lf 1220629) (lf 9371900836136794882072) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 1062972120223285308) (lf 1564855) (lf 1564855)) (lf 16040911015) (lf 3178821)) (node (node (lf 237593) (lf 774711505487986718) (lf 237593) (lf 237593)) (node (lf 13893197963) (lf 8781496932788888633356) (lf 13893197963) (lf 13893197963)) (lf 8657952877) (lf 3539327))) (node (node (node (lf 13221601413) (lf 9150269686876188377104) (lf 13221601413) (lf 13221601413)) (node (lf 61026049810471) (lf 1117004869317623884) (lf 61026049810471) (lf 61026049810471)) (node (lf 729111) (lf 9445588753031174275132) (lf 729111) (lf 729111)) (lf 2072827)) (node (node (lf 7527046280383705464964) (lf 7600770210677578252312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642841239) (lf 1044957718626762766) (lf 105015642841239) (lf 105015642841239)) (lf 1826975) (lf 3178761)) (node (node (lf 954862087049461892) (lf 94569274605596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1630403) (lf 1153049062921994344) (lf 1630403) (lf 1630403)) (lf 1117020816129425608) (lf 3318163)) (node (node (lf 10773348927598900822020) (lf 954857689606422558) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960629957) (lf 7231970434992514236436) (lf 130306960629957) (lf 130306960629957)) (lf 16577880243) (lf 1116999920173121560))) (node (node (node (lf 7305658333200028598407) (lf 6198817656675055681552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 9372080995515052818484) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 8781587032269226901566) (lf 2023575) (lf 2023575)) (lf 139105067245805)) (node (node (lf 711647915559436422) (lf 1116987275789402136) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 94300641405253634983526424) (lf 1062972118612672548) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1990851) (lf 3178789)) (node (node (lf 3825410069) (lf 116559775957020) (lf 3825410069) (lf 3825410069)) (node (lf 15503843527) (lf 6936741458422261956616) (lf 15503843527) (lf 15503843527)) (lf 16846250155) (lf 3309933)) (node (node (lf 127005875298439) (lf 9150395795362336374814) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092566125297862) (lf 7674692301558441803812) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 134706483601589) (lf 756694358199435294)))) (node (node (node (node (lf 1335429) (lf 107214597963822) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 9298275992726942973982) (lf 15637749927) (lf 15637749927)) (node (lf 5436416017) (lf 9445579733737291612198) (lf 5436416017) (lf 5436416017)) (lf 16712130791)) (node (node (lf 7379454317793767399556) (lf 1116971880478523408) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538930286629) (lf 1071979315988381704) (lf 33538930286629) (lf 33538930286629)) (lf 1810635) (lf 9445881521099197104318)) (node (node (lf 14026940559) (lf 9150485864056349065240) (lf 14026940559) (lf 14026940559)) (node (lf 1548461) (lf 122608297689144) (lf 1548461) (lf 1548461)) (lf 15906676901) (lf 3522871)) (node (node (lf 105014032031887) (lf 1117002666804314140) (lf 105014032031887) (lf 105014032031887)) (node (lf 8560262142083443769540) (lf 6936615359831718608908) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449731119) (lf 3187075))) (node (node (node (lf 1409392645) (lf 1144052856904466556) (lf 1409392645) (lf 1409392645)) (node (lf 11611234445) (lf 9372080988917983051816) (lf 11611234445) (lf 11611234445)) (node (lf 64327135043605) (lf 9445579740334361378866) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955257345633878072)) (node (node (lf 9887580933094851559428) (lf 918817891967795224) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1098981675319459988) (lf 1062972117002059788) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1024093) (lf 17249067257)) (node (node (lf 83418980840616371454885892) (lf 756691601501437980) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 17114325175) (lf 1153037515701092412) (lf 17114325175) (lf 17114325175)) (lf 1908841) (lf 3293509)) (node (node (lf 319523) (lf 7379454321087469649950) (lf 319523) (lf 319523)) (node (lf 44535388872717) (lf 6936741461720796839950) (lf 44535388872717) (lf 44535388872717)) (lf 8657952849) (lf 878288798419763216))) (node (node (node (lf 7231862348606289805445) (lf 756683904920027152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34637770711055) (lf 1144050656337707128) (lf 34637770711055) (lf 34637770711055)) (node (lf 1827033) (lf 9445615774628938547260) (lf 1827033) (lf 1827033)) (lf 2056435)) (node (node (lf 1171471) (lf 9371657641756916432920) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161190) (lf 1153044109683851278) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 942187) (lf 3326217)) (node (node (lf 3691241495) (lf 918826688060915740) (lf 3691241495) (lf 3691241495)) (node (lf 97926681115941660810297348) (lf 1153052361456877678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1117020815994978472) (lf 3473761)) (node (node (lf 99517413499013) (lf 810734797835321374) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707800064226900869260) (lf 9445579723841686962196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 64329148440629) (lf 107213658325020))) (node (node (node (lf 79791760533807327459983364) (lf 6715326490739862650896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282405043) (lf 9372081032898448162936) (lf 12282405043) (lf 12282405043)) (lf 729161) (lf 139104664527069)) (node (node (lf 927828394254614662) (lf 927825091356901400) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819259563) (lf 122606687027238) (lf 12819259563) (lf 12819259563)) (lf 7315726437) (lf 3326245)) (node (node (lf 972861642219094152) (lf 98959536537628) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729796874309) (lf 846751500763332616) (lf 57729796874309) (lf 57729796874309)) (lf 8389501005) (lf 3375473)) (node (node (lf 8486322021408760414342) (lf 7600878300367170224158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 9002857874867945439268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905641205941) (lf 107212987285534)))) (node (node (node (node (lf 1335431) (lf 1135014320561684532) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 1116987276863143976) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858284177) (lf 9445588740936546369574) (lf 114912858284177) (lf 114912858284177)) (lf 17114783975)) (node (node (lf 2885804043) (lf 7527172381168909221904) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864341) (lf 1004392886252634124) (lf 64325255864341) (lf 64325255864341)) (lf 2056415) (lf 70927023841401)) (node (node (lf 14026940553) (lf 9150503878454858579992) (lf 14026940553) (lf 14026940553)) (node (lf 16980091053) (lf 130856849883192) (lf 16980091053) (lf 16980091053)) (lf 7047274535) (lf 3277113)) (node (node (lf 999903581552459918) (lf 1117005965339246620) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8560262142083443769480) (lf 6936723446222775697420) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203773452495) (lf 3441021))) (node (node (node (lf 4630683653) (lf 774702708455309328) (lf 4630683653) (lf 4630683653)) (node (lf 12684992677) (lf 138550008840238) (lf 12684992677) (lf 12684992677)) (node (lf 134704470204565) (lf 1044938474622779448) (lf 134704470204565) (lf 134704470204565)) (lf 1153058410315284696)) (node (node (lf 9887797112474035109892) (lf 1143997876691763224) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 34638441930791) (lf 1004392886386851854) (lf 34638441930791) (lf 34638441930791)) (lf 8389369933) (lf 3219847)) (node (node (lf 117110136283283) (lf 819741997224149020) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325151) (lf 1071979319612260414) (lf 17114325151) (lf 17114325151)) (lf 108807751456828358694338600) (lf 3440975)) (node (node (lf 1368227) (lf 9297915704756752678942) (lf 1368227) (lf 1368227)) (node (lf 114912724082885) (lf 8560136005003482988558) (lf 114912724082885) (lf 114912724082885)) (lf 8657903697) (lf 94568939978776))) (node (node (node (lf 2617368583) (lf 819734300642738192) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594852390) (lf 1117004865827602478) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728711) (lf 9445669817824467091516) (lf 1728711) (lf 1728711)) (lf 70926889558077)) (node (node (lf 43433863667727) (lf 7600815246673852039192) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772813353) (lf 1004396186398179364) (lf 31339772813353) (lf 31339772813353)) (lf 1990885) (lf 3293453)) (node (node (lf 12282175639) (lf 1134999473395925020) (lf 12282175639) (lf 12282175639)) (node (lf 117111478853765) (lf 6936615357632695353352) (lf 117111478853765) (lf 117111478853765)) (lf 7449960491) (lf 3195235)) (node (node (lf 8412490009117514285188) (lf 927828389891784734) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695823) (lf 747687701855387684) (lf 1695823) (lf 1695823)) (lf 68727329169461) (lf 100066497314844))) (node (node (node (lf 92919001325703) (lf 7822131135164449013776) (lf 92919001325703) (lf 92919001325703)) (node (lf 16308936883) (lf 1004392885984198664) (lf 16308936883) (lf 16308936883)) (lf 14564368585) (lf 9445872513899808129212)) (node (node (lf 44531361898509) (lf 6715425574329711493144) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126004373065187498) (lf 1062972118746890278) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 7852630117) (lf 3162411)) (node (node (lf 118757524668552) (lf 116553870065692) (lf 118757524668552) (lf 118757524668552)) (node (lf 57729796874249) (lf 8560136001704948105224) (lf 57729796874249) (lf 57729796874249)) (lf 139104127590605) (lf 3506545)) (node (node (lf 22542605918217) (lf 7527172388865490616350) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465229) (lf 6936777503711955402790) (lf 5436465229) (lf 5436465229)) (lf 134705544077493) (lf 878301993499017246)))) (node (node (node (node (lf 1597579) (lf 954873085252239432) (lf 1597579) (lf 1597579)) (node (lf 1342097980609806346) (lf 1144006672784932904) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912791167120) (lf 8560136020396645777450) (lf 114912791167120) (lf 114912791167120)) (lf 2039929)) (node (node (lf 10403045515) (lf 9372062961325334003728) (lf 10403045515) (lf 10403045515)) (node (lf 134702322573477) (lf 122604942196748) (lf 134702322573477) (lf 134702322573477)) (lf 1728667) (lf 8658083961)) (node (node (lf 10403094675) (lf 9298086838244058185752) (lf 10403094675) (lf 10403094675)) (node (lf 34638307647519) (lf 1004417078730031164) (lf 34638307647519) (lf 34638307647519)) (lf 15638257863) (lf 3244349)) (node (node (lf 253981) (lf 1144030862041055260) (lf 253981) (lf 253981)) (node (lf 13893214411) (lf 7231970430594467725324) (lf 13893214411) (lf 13893214411)) (lf 139654017663182) (lf 3408255))) (node (node (node (lf 11074084997) (lf 7379382255796850196496) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 1144013272942362676) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 1153024867290284088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523849851)) (node (node (lf 112709673787525) (lf 6641539518842936737816) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104703966975552176150) (lf 950362884998135822) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 16980353229) (lf 3350935)) (node (node (lf 117110136283269) (lf 954849988058529820) (lf 117110136283269) (lf 117110136283269)) (node (lf 2105533) (lf 1044957723055947856) (lf 2105533) (lf 2105533)) (lf 136904835899593) (lf 3424597)) (node (node (lf 10773132748219717271556) (lf 819749700785061918) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 114912724033677) (lf 9003056021156922195982) (lf 114912724033677) (lf 114912724033677)) (lf 1990771) (lf 918841536568459288))) (node (node (node (lf 10134610055) (lf 954842291477118992) (lf 10134610055) (lf 10134610055)) (node (lf 11611218065) (lf 1135043453861691438) (lf 11611218065) (lf 11611218065)) (node (lf 2023647) (lf 8781713131959281877052) (lf 2023647) (lf 2023647)) (lf 114852675792889672658419772)) (node (node (lf 113809185431691) (lf 94568200912920) (lf 113809185431691) (lf 113809185431691)) (node (lf 66524279136281) (lf 1004407181514620964) (lf 66524279136281) (lf 66524279136281)) (lf 1892547) (lf 3178773)) (node (node (lf 12282224791) (lf 100067101294620) (lf 12282224791) (lf 12282224791)) (node (lf 5302198343) (lf 6936714436824497684488) (lf 5302198343) (lf 5302198343)) (lf 15906726059) (lf 3178861)) (node (node (lf 88859811120685952419553314) (lf 6715425577628246376478) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12322920481182758551566) (lf 6936777502612443775012) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 139104933028083) (lf 116561319460892))) (node (node (node (lf 110511187370117) (lf 756683905322778640) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 950362884595482632) (lf 1482805) (lf 1482805)) (lf 14564270233) (lf 14093889002893577470062)) (node (node (lf 44531361882121) (lf 9297969744653746339864) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004372394033306) (lf 1004406082405629994) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 7852564517) (lf 3309867)) (node (node (lf 1269907) (lf 900818886352863260) (lf 1269907) (lf 1269907)) (node (lf 114912455614601) (lf 7674701293364533772296) (lf 114912455614601) (lf 114912455614601)) (lf 1135037413930598572) (lf 3277173)) (node (node (lf 57727112241161) (lf 7822338308443889827870) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 1098969576328593446) (lf 5436465169) (lf 5436465169)) (lf 9298262528114529304756) (lf 954870333990141982))))) (node (node (node (node (node (lf 1106053) (lf 1144003926154002462) (lf 1106053) (lf 1106053)) (node (lf 11342766245) (lf 9371873817837565493278) (lf 11342766245) (lf 11342766245)) (node (lf 5436448785) (lf 8560136018197622521894) (lf 5436448785) (lf 5436448785)) (lf 8523800631)) (node (node (lf 6198790635083801870468) (lf 810727101253926928) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538661834789) (lf 1004417075240370184) (lf 33538661834789) (lf 33538661834789)) (lf 1007643) (lf 140204310388927)) (node (node (lf 114908697059469) (lf 9297978751853001097240) (lf 114908697059469) (lf 114908697059469)) (node (lf 1423205656064065564) (lf 1153044111562899498) (lf 1423205656064065564) (lf 1423205656064065564)) (lf 15638241445) (lf 3227955)) (node (node (lf 33537050976269) (lf 1144014369366392860) (lf 33537050976269) (lf 33537050976269)) (node (lf 128107668971721) (lf 8781587002582412951560) (lf 128107668971721) (lf 128107668971721)) (lf 1957999) (lf 3424633))) (node (node (node (lf 1409359877) (lf 1135023667417153620) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 9371873823335123632168) (lf 15772000427) (lf 15772000427)) (node (lf 1990867) (lf 1098976173398360114) (lf 1990867) (lf 1990867)) (lf 113643749955258445950943288)) (node (node (lf 7453250302387237781643) (lf 83565970948120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846776247694688404) (lf 1004410478438940684) (lf 846776247694688404) (lf 846776247694688404)) (lf 1810525) (lf 1056889)) (node (node (lf 46731190542357) (lf 9298275989428408090648) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564831) (lf 1071972722408276028) (lf 1564831) (lf 1564831)) (lf 16577781927) (lf 3195205)) (node (node (lf 237585) (lf 756691601904173086) (lf 237585) (lf 237585)) (node (lf 8634004080183119200394) (lf 9445579719443640451084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449976913) (lf 878285499884830736))) (node (node (node (lf 11074183301) (lf 9297843639466133225488) (lf 11074183301) (lf 11074183301)) (node (lf 34637770743823) (lf 1117005968829251662) (lf 34637770743823) (lf 34637770743823)) (node (lf 974919) (lf 7674728343549600366652) (lf 974919) (lf 974919)) (lf 17114816755)) (node (node (lf 918828891648401546) (lf 7822131139562495524888) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135801968418983) (lf 1062972117136277518) (lf 135801968418983) (lf 135801968418983)) (lf 1056849) (lf 3211529)) (node (node (lf 954862087250813060) (lf 92362064068636) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1663171) (lf 1071986468652433516) (lf 1663171) (lf 1663171)) (lf 1117020816129425576) (lf 3375457)) (node (node (lf 99517413531813) (lf 1116987276192055326) (lf 99517413531813) (lf 99517413531813)) (node (lf 130305886822541) (lf 8560136008302017871892) (lf 130305886822541) (lf 130305886822541)) (lf 16846315699) (lf 1135014318682636312))) (node (node (node (lf 1122313) (lf 774706006990241808) (lf 1122313) (lf 1122313)) (node (lf 11289650596080848748562) (lf 9298077847537477845046) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 9076798002143725928598) (lf 9003056047545201262654) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304224719085)) (node (node (lf 927820697673220230) (lf 1135001674298916888) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11511308765289616048152) (lf 1071979317867429924) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1597603) (lf 3195173)) (node (node (lf 31337759285257) (lf 136350985551900) (lf 31337759285257) (lf 31337759285257)) (node (lf 13893165191) (lf 7231889363602151653384) (lf 13893165191) (lf 13893165191)) (lf 15772246187) (lf 3342701)) (node (node (lf 819747502366670982) (lf 9297969747952281223198) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8191291231262545068174) (lf 8560136017098110894116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104933028069) (lf 878294296917508126)))) (node (node (node (node (lf 1597573) (lf 112163272884270) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 9372062969021915398174) (lf 128104447402121) (lf 128104447402121)) (node (lf 663569) (lf 7674701309857208188966) (lf 663569) (lf 663569)) (lf 16712130743)) (node (node (lf 1138699) (lf 1143993478645399568) (lf 1138699) (lf 1138699)) (node (lf 33538930286613) (lf 1153044109281198088) (lf 33538930286613) (lf 33538930286613)) (lf 2056413) (lf 9445881518900173848766)) (node (node (lf 9731940489) (lf 9298059816646293913624) (lf 9731940489) (lf 9731940489)) (node (lf 2072765) (lf 122609505796152) (lf 2072765) (lf 2072765)) (lf 16443547845) (lf 3178809)) (node (node (lf 105014031999119) (lf 927853678659469340) (lf 105014031999119) (lf 105014031999119)) (node (lf 7969930299079227113608) (lf 6936642381429482881036) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 69826438094895) (lf 3219847))) (node (node (node (lf 2483134469) (lf 684626310076760080) (lf 2483134469) (lf 2483134469)) (node (lf 15906218155) (lf 98967589650478) (lf 15906218155) (lf 15906218155)) (node (lf 102762974726248130400632900) (lf 855787287454646328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905775554793)) (node (node (lf 81000833945388945089052676) (lf 954846689523630104) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 1071979316256817164) (lf 1499191) (lf 1499191)) (lf 761885) (lf 17249050873)) (node (node (lf 83418980840616371656237060) (lf 94568603435036) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 17114325151) (lf 1153044112770859068) (lf 17114325151) (lf 17114325151)) (lf 8121032777) (lf 3342661)) (node (node (lf 352291) (lf 7527028273677414498334) (lf 352291) (lf 352291)) (node (lf 59928820162573) (lf 846754799298215950) (lf 59928820162573) (lf 59928820162573)) (lf 8657936489) (lf 107212047761424))) (node (node (node (lf 1105927) (lf 94567663894544) (lf 1105927) (lf 1105927)) (node (lf 61027123585063) (lf 1144052855360962684) (lf 61027123585063) (lf 61027123585063)) (node (lf 1777863) (lf 8560226102284798001212) (lf 1777863) (lf 1777863)) (lf 2056427)) (node (node (lf 25840603766799) (lf 774711505085333528) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974220161174) (lf 1004407180440879124) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 106994141370981130044981282) (lf 3178765)) (node (node (lf 10268893331) (lf 927833887449874460) (lf 10268893331) (lf 10268893331)) (node (lf 97926681115943859833552900) (lf 1153055659991761012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925227) (lf 3490145)) (node (node (lf 125906229502117) (lf 819741997224280094) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854109071898132620) (lf 8781505944386189901844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727597867093) (lf 11544059932))) (node (node (node (lf 79791760605864921497911300) (lf 7379409277394614468624) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617462112403) (lf 1004379691844468744) (lf 100617462112403) (lf 100617462112403)) (lf 991321) (lf 139104664527037)) (node (node (lf 1187857) (lf 954846689523777560) (lf 1187857) (lf 1187857)) (node (lf 12819194011) (lf 1004406082137194534) (lf 12819194011) (lf 12819194011)) (lf 7852597349) (lf 3162407)) (node (node (lf 118757524684948) (lf 100059182383132) (lf 118757524684948) (lf 118757524684948)) (node (lf 44535120437257) (lf 936823494652919816) (lf 44535120437257) (lf 44535120437257)) (lf 13429788191944845590604) (lf 3441009)) (node (node (lf 1035927981061849222) (lf 9150404802561591132190) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 9445579732637779984420) (lf 1712209) (lf 1712209)) (lf 136905641074869) (lf 810737553727979550)))) (node (node (node (node (lf 1597575) (lf 918841538581725238) (lf 1597575) (lf 1597575)) (node (lf 15637749897) (lf 819747494782418984) (lf 15637749897) (lf 15637749897)) (node (lf 114912724066449) (lf 846770192461004842) (lf 114912724066449) (lf 114912724066449)) (lf 17114783927)) (node (node (lf 9597722763) (lf 7600959357463881646096) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299813) (lf 1004393985764278284) (lf 64325524299813) (lf 64325524299813)) (lf 1826971) (lf 8658083965)) (node (node (lf 936828446616682632) (lf 9371864807339775852568) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16980091061) (lf 140752454680632) (lf 16980091061) (lf 16980091061)) (lf 7449927719) (lf 3309881)) (node (node (lf 999903581552427150) (lf 1144027563506122780) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8560262142083443753096) (lf 6936741460621285212172) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1144045712696983758) (lf 3506557))) (node (node (node (lf 4630814725) (lf 684626311284719632) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 139649520484398) (lf 11611185293) (lf 11611185293)) (node (lf 9003002018649834406084) (lf 1062952873400696888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1121531563521933528)) (node (node (lf 9887797112474236461060) (lf 6198817661073102192664) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339772698647) (lf 1004393985898496014) (lf 31339772698647) (lf 31339772698647)) (lf 8389369885) (lf 3252619)) (node (node (lf 99516071190661) (lf 900806791724777500) (lf 99516071190661) (lf 99516071190661)) (node (lf 140200551833759) (lf 1099000917376532542) (lf 140200551833759) (lf 140200551833759)) (lf 136904835915977) (lf 3457359)) (node (node (lf 1400995) (lf 9371702681051725103134) (lf 1400995) (lf 1400995)) (node (lf 130306155323595) (lf 8707709957593427836942) (lf 130306155323595) (lf 130306155323595)) (lf 1657395038999380048) (lf 107212584632344))) (node (node (node (lf 9597689991) (lf 900799095143366672) (lf 9597689991) (lf 9597689991)) (node (lf 11142328842320922066958) (lf 1135019264605519918) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 2023635) (lf 8707908141265799938108) (lf 2023635) (lf 2023635)) (lf 70926889492541)) (node (node (lf 81605370651179753903570950) (lf 7822176175558769311768) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 66524279136309) (lf 122606552809508) (lf 66524279136309) (lf 66524279136309)) (lf 1876163) (lf 3326221)) (node (node (lf 10671546515) (lf 1144006672784883740) (lf 10671546515) (lf 10671546515)) (node (lf 8412634141899923931268) (lf 7674485120582419595272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040960235) (lf 3211625)) (node (node (lf 8412526037914533249156) (lf 1116979577059917854) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 61028331806735) (lf 6936723459416915230756) (lf 61028331806735) (lf 61028331806735)) (lf 112434676557187077582389300) (lf 107214597963804))) (node (node (node (lf 110511187370119) (lf 9150296708473952649232) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282388627) (lf 1004393985495842824) (lf 12282388627) (lf 12282388627)) (lf 16711885013) (lf 9335178535360133824700)) (node (node (lf 1140973577) (lf 7600869289869380583448) (lf 1140973577) (lf 1140973577)) (node (lf 1126004373065187482) (lf 1071979318001647654) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 7315693637) (lf 3195179)) (node (node (lf 10671579283) (lf 136347495284764) (lf 10671579283) (lf 10671579283)) (node (lf 99135754527527676485877828) (lf 8707709954294892953608) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 139104127590573) (lf 3178869)) (node (node (lf 57727112241189) (lf 9150485867354883948574) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465225) (lf 846767993437749286) (lf 5436465225) (lf 5436465225)) (lf 9298276040563618513108) (lf 900827138461597726)))) (node (node (node (node (lf 1597587) (lf 1135017070347386952) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 9371765736944066543656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912656949392) (lf 8707709972986590625834) (lf 114912656949392) (lf 114912656949392)) (lf 70926621122617)) (node (node (lf 11476787339) (lf 9372080975723843518480) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573461) (lf 950362884863918092) (lf 134702322573461) (lf 134702322573461)) (lf 2056395) (lf 1056895)) (node (node (lf 12013707411) (lf 9371873814539030609944) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672815) (lf 1044951124644003900) (lf 69823216672815) (lf 69823216672815)) (lf 15638257831) (lf 3277117)) (node (node (lf 253977) (lf 1135043453861691420) (lf 253977) (lf 253977)) (node (lf 15772262603) (lf 7674692288364302270476) (lf 15772262603) (lf 15772262603)) (lf 139654017630414) (lf 3441023))) (node (node (node (lf 13221568645) (lf 7526956208386795044880) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 918834391085056054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002017000365523092) (lf 1098982770468175928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114833147)) (node (node (lf 112711552868493) (lf 6715326495137909162008) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407757334) (lf 1004406080526581774) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 138553297895628) (lf 3449251)) (node (node (lf 810731505810817156) (lf 1116979577059786780) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17181425852) (lf 1153044114113036368) (lf 17181425852) (lf 17181425852)) (lf 136904835899561) (lf 3539285)) (node (node (lf 10773348927599102173218) (lf 900814494077878302) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 130306960662733) (lf 9002758786880050085908) (lf 130306960662733) (lf 130306960662733)) (lf 8255348851) (lf 927848735823216664))) (node (node (node (lf 11208351879) (lf 1116971880478375952) (lf 11208351879) (lf 11208351879)) (node (lf 1417361) (lf 1144050653250650158) (lf 1417361) (lf 1417361)) (node (lf 1826967) (lf 9445795918614033694780) (lf 1826967) (lf 1826967)) (lf 114852675792889672658288700)) (node (node (lf 87420906365063) (lf 810742501127651352) (lf 87420906365063) (lf 87420906365063)) (node (lf 66524279119913) (lf 1004410480049553444) (lf 66524279119913) (lf 66524279119913)) (lf 1990891) (lf 3195157)) (node (node (lf 12282159239) (lf 109962706092060) (lf 12282159239) (lf 12282159239)) (node (lf 13893181639) (lf 6936723444023752441864) (lf 13893181639) (lf 13893181639)) (lf 16846282987) (lf 3195245)) (node (node (lf 88859811084653856798556166) (lf 7379508364282998194206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920481182758518798) (lf 9002812838871671652388) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 136905641320629) (lf 136352529055772))) (node (node (node (lf 92919001391241) (lf 7600815242275805528080) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538930286643) (lf 1004406080123928584) (lf 33538930286643) (lf 33538930286643)) (lf 16711884953) (lf 14093889002893577470014)) (node (node (lf 5435957261) (lf 7527091320773662916632) (lf 5435957261) (lf 5435957261)) (node (lf 1548349) (lf 1004407181917274154) (lf 1548349) (lf 1548349)) (lf 6778560549) (lf 3359023)) (node (node (lf 1269899) (lf 954862082686615580) (lf 1269899) (lf 1269899)) (node (lf 128106595147913) (lf 7674728314962298044424) (lf 128106595147913) (lf 128106595147913)) (lf 1067481769849749676) (lf 3309941)) (node (node (lf 31338833158153) (lf 9150503881753393463326) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465169) (lf 1153012772662345766) (lf 5436465169) (lf 5436465169)) (lf 9298276040562678857908) (lf 1116982328389730334))))))
set_option maxRecDepth 524288 in
private def p21285 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c1cb8001000a04aa0b0c16116dd13d608c8b5b00462dbc44c8b7f068213ec01a842d09ea2e0c31085850bb6194430f86ef0d661c941a783a90ada0ffc5c2461f96de07ec0d68397000a187a095cc710255187e5ad8b6f05c231c438b812b0d761b822c2c1fb0ef21ad438882e0887f04645ad8b53030e14345bf842d09f6172c0118a850ca219545c5843f0b0a2da41d48093170113d608c8b5b004622645bf842d09f609a45b585cb03662a1428381d503a6010c14c8b5316e6061c172826b087e13d45b48651012616141d48b8084d72d4c5ad818704d62dfa27ac02311322dfc08c8b5b085a141c1348b6b0366074c14c81d500862d4c5b9818705ca13ec2e581ad150a10fc5b4809317020ea42bf84d90a9e155c2a38b870c3a09142ed821f0eee138e3c686f4887f15742be866b04da10fc4c142e596e613ec5b78b8b0caa187c2ed877b0d6e1c74184426b970a04b41d9896084d306b408c8b5b00462dbc08d85c1056609ac38186b30e4a1ddc134889916fe0d0427d8035085a17641a6861d0c420da42a58b8284d32dbc15981ad0b8204645ad811b04d61c0c359870f03e2084c5c1862102c331c4172411980462dbc0d9804702322e1428681d503b207c4103821304fa0a6c1528b6117062dac5c481ad0a2a0acc27785c102c219442be85570aba2e1c5b4824503ba09a41e6c6f10f1e1c1208cc04700462dbc0d9811904fa0a8414d82a516e62dac5c486590362170427a816103aa13442838b830c42175c3bb86b30dde1c0c1e68b6104d20f4e15781e8879b06c40fd82b307a505862e081b10eba2dba08cc11916a6011c0118b6f036607640e884d50a22081c5c48b6102c22da41e6828516d6047c6378145027e055423c8172879b0f3413080c0879b025c5ab8243145d058601181b309c604645a980990451046608c816116d2011c0118b6f04fa0a8414d82a516e62dac5c486590362170427a83cd11321d760f8820704262d845c182b30c42175c3bb86b30dde1c0c1e9c397000a09aa1e6cb8916d602a42b5802316de06cc5bf812d07660f340ea820704262d845c182b30c4228fc522860f05a2114c31b43cd80462dbc0d984d109a6141c0e58b83142607ec5b0830583d608d6008822882c3024c08c830505422dca08cc0a90ad6011c0118b6f036607640e884d50a0e144c288820717062dfc5c483b30c4204645b9812d147229141428b6b18de183c174863708a60b4a096c3d3091a0f3208cc56b0cb20a4451d8a39097a0f4a011c1b3047208d411b822b170a2dcc5a98b690aa6024c011816116fe144c09681d703e2081c1098b6116de2e0c28a875d16b604640a284ed068610ac21a8b890cb20a4431085db0ef21dec35a86b70eae1d8429a856f06d20ea41ab4119835e046408f8b6b0566088437c878104fe1c1c133475d96de0d0c5a98b73024a061c016828f0eba0ea41ab835b08ea0e542318c7f18e222a23aec0930aa606bc647412d82c22dfc2898239170a08d45b9823716a608ac5b480230126154c13e830516b604b45b5829d171213d45c4865916b600b40c380930aa62a143ae856f016a1d9436ac7450da91d760c3834307520d5c1ad8475087612ec3ae825f10c11d760d4816b116504b601681870686024c0d7811b04421bd435986cf0dba02d409683a908560d6a182c27d0aa606bc1528b890cb2088437a86b30e320c120b0c23716a608ac5b4809304722e142a981af046a2dcc27b83b30062058411086f50d661b3c3ae80b50ade061c32c8b5b054a2e225c0c03106820a6c14e8b5b1712061c21680b5069e1ca636982e78f021ca20b0c23716a608e45c283b309ee08d45b9822b16d2008c0498553035e06cc0b081d70a222e2432c856f191a1d720b0c23716a600c411c8b85076613dc1a0823516e608ac5b480230126154c0f8821316de2e0c5c086b30d9e1c3c392875d016a0d3c1a5856f030e10ac180852f16b60b9c0b0814697032e145a980930aa606bc5c040238126154c0d780230096011c5bf8b5b0766061c647c0b50d9e32363598b818dea0882535c04716b6010c5a9802300120d040d984d309d614342888b8517120ecc216834f0e4a1acc37a822916d206bc2a98093044122660d9804b0a26075244bc2370b03010c060440d8f021ba2204c40d16b62dbc14782830811103602381d90a222dbc5c48291050a10265b982eb85d62daa201cb57170e027c2b1822887ff1604269858481d706bc02a824303bd03a6074801101d50fe61ff840d08060fe21ffc3ff07f20fd444b43ff88120ffc53543f991320fe444a4a4380a614540ef4a15942a14cc5214b67889a112c04e80a1094915362a68245170e0db45c0454d96d20db45b3454b8a9a13442a5459f8982167a645c099045a0302644c5630b352a8e5518aa508cd15962b28228990f0bec327c64f0c9a13a2642c17900410e5e28a81e087230e5c227839099070d0c21a850f06b532062b0855f094931fe23e817098fb11f40b9473b8e921ce63c9873a8d831b0439c4c7b89820d7c1ce841107cd167e1af83ea8b3b192c34642f58b3e13642ce417588fe05ca0b5c17508a605aa179c2f509460bca63cc26103aa00241144c778ae215d42744c758ae615dc2744c7382f6064a638cb5b02ca2dba271c4e309a6011c0ec4c6f823e09ea636c1ab0381) (ReplayFast.packedGroup 6 0x1bd6391870c8dbf251437a86de8e0f1d1c382c79b0f311c0e307815d0def09b416746f5864e131433c88cf034a2512379c607064219fa377c35f07291ba63c987908dc31e5436e84328dbf06744d246bf88fe1afa36ec7890e791b46198815d18e51b163c887930f391b0e325860b09861ab4194868a8d7f05440b746bd8a321a2235dc15502dd1ae62ee85e709d11ade3a787510f151ad60aa8617059d1ace31e865e8cf3054463946718bde11dc31a41c1806e0702337c4b906a210e2335c06f0dde1e34362463b8a52149c23346338ac61662310c64b0c3f185c345435b836a14a41ad45d98a02151a2ebc5030a8d1706280857e8b7f041406041dd856a145c0ee40cb8a1219ca063c0c70012032a15bc2b70dd1164623d846682e311fc0b842358a4a158c11a81ee8b0b140428f820d0a8d153e2ab823e843f15541258095043d153628f820d044113d6072805d08cd13be3b5871e899b069c4514449834a213221fc5190b31102604a8243043d093e23d85430c6d07760d581f3049e0772201c09f04510f6e27186e487a71d1439643cd83ca1b921d8c0f3109d0d8e1b18020872f024c05a434d868210b41a6436b8a0615221adc06303d90c1e0248c82860b18cc228863a860705fc0be802085d71e3c36842e98f361e0a172c6f9025603aa170c4df0b310b0e0be82f6857314342be42b78f021c72158c18f01c90a8e338848f0cf10a661a1835a852b1d8c135c6b904d50a3e28c854884d71c7c0c2830884d314642a342678e561dac3be422180be07aa10ec6bd0ecd07963c686ee83a306cc025851303ad04ae35b86f2823315642ad84a4804713a401081e509d2008430c815f05a500060d9802316de04645ad800104fa0a0c204828f052a04ac5b58b6916e62e240f882070426170c0d7851116c22e0c0ec85150016010c13d8b5305d20abc5be821d03ba09a40c3c6f102371e3c37b4001804600040d88b69040e046c5be81b303a2075400381eb0a4a2e1c2aa81e705862dac0218b5301260abc0c3811916b60adc38386b70df2088208dc001030e081c08d812a83a3000410384d1036607a4157811916b614445c480230002081c44c850707220b845b78b830c4213ac0c3812b02362df416182668363081c0d9812f03aa13442698304830f081c0958023036606bc0d88b6916d604bc0ea84d104da07a2097c007001207ac26c82288257008c44c8b7f0366074c53581d0823704645ad80230002081c44c8b7f025e2e2421684fb16de06cc08d804303aa141c2868b83170a1884095818716e60a64133cb6b0b820adc2ec87030f1a1dda0c3cb5b085a13ec5b786590bb61de435a871118e20b8a095c4d10002081c0d983d2823704640118001040e22645b781b302360abc1588b6b05322dcc135850d03aa001c0f3411b96a604645ad80230002081c44c8b7f025e2e2421684fb16de046c14c8b7304d6061c286843f060e1c7435b877b0bb618743108b830a3e151a08dcb5b171210b401a8b6b02360adc38186b30dba04aa097c001040e04645ad802316de06cc28881d503a6010c14e82a316a62dac5b9818702360ac413387030d661c6418140058aba08a2000c11916b6008c5b781b316c206b40008b890a2200145be82b5025e2dcc15181d303b207c4109804317062d4c28a821d03ba1bc435a86f70e0a09a45b482eb056f046c13342698126088c2a78553170a19bc2be421d848209a45b4412f80462d84002812f16d204645ad821d16a6061c0d98b7d12b209a6127824d080508765b0802316de00145be82b500022e2428881ad02322d6c0d98043013207540ec81f104260a745c18b6b0a2a046c13387050d6a1bc40ee824f0452158c5c3412f80462dbc0028b7d16c20ad40008b890a2206b408c8b5b036609040978b53008607540ec81f104260a745c18b6b0a2a046c0ee83cd04cd04be0c38093060608742718718800b00045c48b610232008c5b78c7102d6237c14e8b6b05660c94470400196c204645ad802316de06cc1348b6b00020ad45be82e916e600145c182130a0e22640ea8b7f008610b45a9818706760b92002c26916d62dbc15a8b7d05d22dcc0028655072d00165b781fb0a2a1884277826916d60ad45be82e902322d6c002853506d20b842ed87770d661bbc5b7862109de04645ad81fb0a2a001429a836905c2176c3bf86bb0dc21df435c872b05720adc15a812f06e20dac5bf43718686012c289835686d704645ad836905c2008c5b781fb09de2a0c1a08349006a0dc41b5834f08921d043a186c30d7e1d1c39a879f07b62e141d885af09910f6e3b487530a2a13bc0d6850d0afe153c2ab855d099e2e1c5b4854d0b7e16a4075867f0b220e6c1ed412f82322d6c1d4812f16fe0d0401a834e825f2dcc5b782b516fa04645ad84cd170a0f1c5a9802d030e31c409744cd8b5e0e5e19d8b8a85c310ac2168b7f02c30d0c025851306b100160118b6f0c4213bc1348b6b02322d6c0d987570d6a1c6c3af87790bb6175c215842d099a2dfc1a1804b0a260d6c0ec83a9053200142b78b84800b2dcc1e38b53030e0c1a000cb6102322d6c5b784f503e2084c5c184ef0c421454000842b085a2dfc1a1804b0a260d641b485350eb21ae438a816080032d8427a821317062dbc31081f1035a04645ad82e10e1e1c4435986b50dde)) (q (ReplayFast.packedGroup 6 0x51c0058142993b172c64e4d158b161a0a689c58b0b71344628082a29a1f18f432f42b98aba0ae2686c0990451342e1a384a49a13172c3a84d078a32191a682c5190a0613a2681c6470d11292e3538a4a9a03114c22883250ded2d6e0bd8b5a96df09b45ad82ab055204745b74cff8d5a2df267ec6170b2a33da67dc64b05ed33e62a1863899ef0cb4323868a94971a945254cf58e421bb2679c5950b2613a2678c50b06ad33be0948bcc99db28bc3124bcb8baa04a41808bca99d7136c2fc4ce9812e0302673c2d70c513396325869099c70d7c1f24ce182aa05ca66fc08102d533761ae8b5681c303840104cdb80be07ba66cc07f02d51aa6354863f19af182c3444cd580fe05ca13cc2790b9119fe303867e8a7f14fc27445138a260a62669c46502e5334639b874c999f0d7c20d4ccd871e0d242184ccb8e0a1ccc31e85890cfa111c1ef4cc9866e064a541ca830841331e02283568f2f1e5c3d04cc5893e0f42661c617066e1a4265cc6031971330619a8cbf8c961a2a65ec73109492dae2e58b6a997732dc1c94cb98b1219f265bc4610c7132d601f8039025932ce02080c084e3184c13885c89963121433e47978e6e0f72137c15904dd1b062b1822887c71b043cb43a799020f8c1d34b7f85ba2dfa657c35f07cd32b61d083ca873f0e7c252478182be1e02333c43706a2199a041c08308f6150c6494ca18952174c6504cab823a0642654c1570041329e301867f8c7a19fa652c17b032109be13781229947033408b45ff873a0f922fdc5ff09aa17ea650c4c90e76108264fc52503dd32762b582a29937012c28981d8993314bc353862c98f318fc3444b5787360f62521c29b04120b423cdc26d05951e3e1ce83e68f1b162c18f86828e2318f438847898c1e18da3c3c03b007e10e202dc05b08cd1e060ac80208ee7155c2bf47558d361dca3a2c25f18f110ce3038b56838313fc0e04409835a102211ac1b70469088e0fe8a42825f06dc09741df835a077a0d7c1af04450d2e1a0834a869f0d041a741bf835606fa0e2c1ab038910862108432885f108421741c38356070a0dec1ab03791b263c086c88e271e0438944cf8f1e133a393c78f0e4d1b9e3c786e68e5f1e243c346ff8f361bfa390c7210e5d1b6e3a286da8d971d1436546d98f1a1b62267c755099d325e28a81e1835a078221bc475097210da64ac15103251af626186bc970b11fc5c2421f835e087a201c1b7080508860da82208acb06dc2b2459d898616720ecc1b303b1075e0d981d686b30d0c1ac45c9884e1722091c4290245074e0d981d283ab06cc0ea41ed836a07b20f7c1b503dd07ae0da81ea83d306d40f441e7836a079a21cc423087110f6211843c874f0d1c1d3435786860d5a1f3c4c107cd08a60db822887d313041f443e589820f921f5c4c107d50fb626083ec8d23130c348468989861a22346c4c30d1909ee0dc827a98df06e4637417582aa05d20cbc4c5032d06462628190832713140c9468b89861a2a347c4c30d1d2a1631f8a848efb0cb43be454d836a15320d8c22b03610666262819899270d7c20a839499230e741e74195898a0652647c9450c51199e333812c991b136c2a346bd8c2a1af2641c46502dd1c36262870c98e715ac096465f8baa108425b83010cbd1b8628385488cbf197c09486e081bf036c06f802098e3118c1ca4a6b827629aa3afc1b30ebd1cc6321864109d11c8e3c487308dc71c8c37147998f361e6433f4b8b8d6e18aa5c4c60f170f17ac31a4b858c1e18e25c1c5eb06091d0e262835f082a1d0a5c0c2db16ff1814315461f898a0cdc30f4431884210c21bcc35d06f11dbe3c387890edd2df6305863496df011c0a04b6985522da415546b586661ad2310c4c30c412dae210812508652da602381d48e671e6c3994b618c8a0c4c2f5867296b7191418987168ee7180c3b94005836e00125abc31f057d1dce2c585b90d061c143b64437884610da337c4230cdd1dc63b9877096a7114c23286348d6b09b435a4a8589861aa4305868a8cf3131433c42bf83b60afa3c8c7a10e031dcc380443b884610ea166c2cd0f212a0e51786288f2704f409a8020859b1e4c3c242cb85961194166477d8c2e1df2535c15508f205ba3bec4c30d561df2522c48f09220bda51fc4210b9e10ca310c3330c4128ee1f080e89473020463e4a2f8e721e12509c07900e60082368c4c50da1269631e86f28e131e6c38442e985d21c224a2c7050f05233e308861509d11dfe3d087378ee61cda3bec63f0d151dee2f984bb0ce51de623584b70842173c32f818308651dde0a887588ed7131419a8c72887704ec21d471186461c423b4c46d081613223b3c0e318f51d9621384a48ec7147c2a447618c1e18d23a8c30f0ea11d7e28381d28eb313143ac475d88ba11943acc32718e51d5e04085488e171e2438547538c1a182427447518c8a19ca324c4c3065e1a2c25181928c8f192432384e88e9f130c32583350d211d0e07183e68e83108c25c843a8e7b108c21d443786a210da39ac413073a0f2a396c5010af91cae21184368b831d443a7408d8aae1702045c08b000e023238fc5190a0215222efc5df0bda13a238ec5030bf91c6e13682f28e331ab4197833e8e2f09b417b471588fe05ba388c58b0d011c3e262832b02ba064a35dc47f0d751c360bc80db0321) (q (ReplayFast.packedGroup 6 0x3545644a278982130c50c858d144d28662c585891431287e0c28b28929f03cc056494784b61f344a380330622125424b82f704da287c58c82f9044a130422f84c5089a06144a7892d01aa2b040de817280d703c4028806a928f0c4424a849705ee09b450f8b19006606144a34a1f898a287c6da89a70642285a50fc4c3098a26dc50f8a1c9b7736d44db8a1f863a287a6dac323063e26aa6d8c4c1098a034c06789b092af09241238ac892ab061422e84c3089a255c34e869912a62e1c4aa4b3b95ae2aec5768db115a30f3427e4ab18b122d32556cd2d01592a8622f844d15412a9e0f5801709d12a8e0298db89533082c02c82a18a4a07aa0f0c4c1098a04240744033862200ca0dfc05303c106f626084c500ae03b205ccb25157e13e427e83cd037d00ce05c827d08b6117422f844d037a00cc37281e5054208bc1168aad15462a6454b8db5155e169419d8ab2953308b426084c3056e2a4427e82f5155d13f602a82511b710ade26084c504be03a2150c27d017200cc37284e3037a130426282a1154a2bfc6df8b35043e36dc56042a184fa02e401986e509c6130426184c504be096c19d80e909fa0bd45a68aaf165208ec1508b4709f2195c0ce82b689fb13f410f8acd152208ec2d28ac689fb2a64583823b0b4a2c0a0dec497092a0c6c17b826d098606f427e8aa70646096c50f4aa789fa131412d89aa89fb130c262831f063a096c4db41bd8986131427e81bd04b6269a0dec321037913f612d8a16837b096c50e4033835607040de81bf005200cc27984fd09f236ec568823b154e29bc5498dc115612b465458ad116922cec6e0c4351b2536fe26084c305e936ee5a0823b155536de08280e8817302e46db8dba9b7b05a40354dbb95aa130426184c504be096c07482f5156a2b9c12581c710f936e628b81de94b7130426184c513b6296c068888e9b6f02e41168a949b6b130426185630a4a168217fc497092a09b417d42a1898a130c4db849509121a4c34c86751369071e26084c5134e034450c40b9838e1f346da81c7092a117c2628489089a0a8417f816f054a02e454c8ab104622ab433b865912aa06744da42a188be1134150816e9b6b071c22f844d1b6a0a84550c16f0f9b1f340ce8db68f9b13146dc892c85430a8455080b98f9a071c05c819d1b7313140d288b68173071c0d9845f098a11340b98131033a1f9c0d380b910c91f360e381b308be1314226892d0f9a067c0d088a3109a05cc09880b98172284a6dac21b1b6936de0cf88a29b6b0bfc0e38497092a117c22682fb053605bc11b8a93153a060c0b288a29b6714941104db1805e06f26d7cb29155e13140c580f3030a097c4254dad8982131404f805f01d936ae23f8638910b22144b3819b138d36a6018834b0e5202ba6d3c02918d93696031805f07cd368e2ae822f080536862ab852507c2166a6cfc02f18d936761c18370970f1abc5c34d9b8b1e1a026ccc58d1b2f0fec1ee4d958c061a6c33e4d538b8609ea473c0390206354a162c969034a239a090c121058a09ea653c477097617a439546958d2a329a65ec4bd1979364e1c28505007e0d626c8c46d07ee132208ec11d013a00826c7c46d095a13226c6c05f1a95362e1fd85891b1219f42218447099233441ec4d898f421e8c39b85c107b211042644d8788f201e409c816c991f11b4205814686af00fc282838506ad1e962ae850d046215fa314c629033e067445a87a5114e22ac647878c8c5318a449a8d73834a22fa314c6050c521e0c3828d850f1a35ca6c2c9431b0706944664d659aca24fc6c0c1a5119135fe29882db03b62fea6bec7710e9935ee298894a9af3158c6864d7792ba06944704a158dbe14c450a4d7587ce166a6b9c8bb034a24c26b8c10502260f9a6b6c46f080a35b2467c50d119e07526b7c50d03a935b63538d1e9823076c2988c1083a714440e94d6b969e151a6b4c6ab01830c3c19f400d801a03026b3cd671076069442a4d678352069c4554d1d9a3a18aa6b2c19d033e22c23dac7b5034a1f3a46ec959034a23726b1c19d138d358628681d2919f003400788ce99b7149466d461b8a36186a692c67b0f4a34926afc40f080a20fa6aec1a71151356e02480208d1b1a3434786150c8d356625584c89aaf0cbc06f4d55895610142644d53812e030a6a8c5cb086d353e023804b0871353626e84e10b35352e0f786150a4a1a426a4c72b0e7a012409f4d47891e124417c466f88ea19ba6a2c041008a10e206fc15701be32160ab8197032a056c6424d43812e039a6a0c32702f60bda69fc17b032934f62298463072505de0d0882e82af05dc0ab819285770a2415d4cf599ea0d2a69dc1570eb10b3631482cd0cc5342625e8d089a7312f469bc5790ce934d6325875d0d1534ce1f0841a9a630e6c1ee4d2f8b8e09ea654c15b195134b620686d29a57011c694c51103b131a62c58c689a4f14bc3aa4d258c0e2412691c6070e0f1a0c38384c886f70e1c1bd84669a43147428d84669a2311c44904a2f945e10825a7c5031a210ade0df82b70611051e0a384c896972d2c32c8b4e9a3f18a468ec6b709911e9630186051211159617b856505e508ce11980048deb1bd43d24d1b88d6173c2588a829a33174c2e889229a2f02140aa8c7c948b0c94185826d14891e6619083231461051e3cc87468287) (ReplayFast.packedGroup 6 0x113455a83cf060e0e3221ac5090aba08a421a857c81730aa4153827d03e2130426182f5098a03a454e8033092a117c22681730432140c50f850f0171287e5378a91155e2a6c54b81690566094447540b9806602e450f8ab7151902e624484950cea00cc13e82ff15722a3c05c89469573122424a867505fe061450d8ab782d22292184cab3165e2b345a68af9030a09441844ab58982124c244838307a2106a54ac5b515292a7654e8b3b16292a5626084c305ea16b45a140498416083419d826115160bb422f844d02e600cc24a82a705520124284850f8aba08a42be8009086b00643bd814080931224226845d0c72117c0b984950cea2a54024850f086a05042fb801909be08a254ac44d08ba18e422f81730982124c22d84c509120f441c9841b07f22cfc59e8b0f1527188c6b24a8b85da0a9c544c04119152a1e04c8232844715a427441ad835a088a53dc4d9045109d613a810f15da2b5c0fa8a7a94ef29dc5438ae303e62bca543c1fb04022b4a53bcaed162207dc56b4a75808635ba538c50714bf010c0ea4275821e09d40ff81f314ed296e28f81e894a7141c10a8985807a07522b7c20f0add255e36586ea911713642bf46fb830a060c54942ff85fe13140ce86ed834a232a32bc38b051d177e1c580888adf147c02c81ec89df154c0d74033862200ca275c4c513e206744c24309898a2d2445342ff898a22cc15bc19f128109be1378ab503c236b413aca7503f22b4a137c1f103e608040ff8a89156e078453b425383e22c3456e81f3040207fc6da421d8a4a07a20e2c4c314c21a7452e41bb8d4e297a019c657006609f426084c3098a0adc0dd8abf04be0bd459481c515fa092c59941c58982130c17a8b29161608ac117822d15b607140f98aee8377094c0da82b70cae00cc0f8827d0982125c24984c304be0bd410e81bb05fe2c5457381cd046e09d40538b43040a2a3402c81e703d6021c26e8021026209ba17fc25304fa00cc32b821d03e20bfc1844275806607c428f81eb002e130426182f5036a125424981cf0472151c2b485df04ea2a9a184c2b704a606ec13e80330cae087412f8309047213ac56385a3158913ae13e80330cae0adc129825f043a06ec18482391596092c58085a316050c2626084c515aa0c2413541bb84fa00cc32b821d0982130c17a825f03e206ec135829512ae13042628afb0613092c10f8a5b0df6162427789d5033a0c2217fc51f05fe07a214ac1f1052a2c5210ec4c109860bd412f81f1045608bc116821d162a2b9c14ac20103fe2d0c50c8a8c843b07c40e28ae5152a087414a85510b462b8c28f856f0b4e13ac27b8ae10a920e0456f421d89820ea41d7841b15c10716260888b16262a742a884f9005e0714376821d0ade0ea41d7841b161d222e0f884c1040207fc445805903d6147c5558b41005e154427c81c50dda08742b783a9075e106c59e488b898229bc545802f0aa213e40e286ed043a15bc1d483af08362a1a135c1f115762ad410081ff158a28645384253856e00cc26084c304be0bd4129826b045619645658abb11162ada135c27d0066130426182f504a6097c32b8a5315962aec55c855504d62adc0f98a91046e2ad2135c093035e09ac37d4acb898213145994a5395922bdc5828659046e08e45578b470aa6102437d84ef143e0c22129c253144a2b2457b8243160928965128251048a2ae2512cab704962baa129c22b045e19644ed8ab715ea094c578833b0b4a2be24edc2511576222e0f98ab48cb32bdc58a81f315cd172602f81e684eb125422e82750b91195e512803303e2130426184c505ea222c12f80e9157e2b2432c8acd0cae2b1c11c822f156a2ae41228ab71576255e10081ff05fe2a2232cc65109860cec3588ac11576255c55c822b045e2ad456382010cb22b143188aca932f1304261888f8b1a265a445c25f0982130c17a84c501d22b2444589db0b122752445c4c109860bd426280e91592222c2c481a1111d222e26081a11115289626084c5144a294c5988dbf166a097c599ca5b0b12222c0d089d4966328945298b190066194426084c305ea2cd4128824b15e22bfc0d8822f15ba2ccc32c8657166e2ce43588b0d0c6208045984a538982130c5298253048e0bd4582822d1b5d294e5128497092a0be438b822d0982097c52d8dc10642294c06888889b83130426182f504be296c26289d50b1236ba6daca8915e11c5e24b84950e2d36c601d8088944b0cec5124b49833e24c2512ca251b7e00cc1928b48951f2a3c5744a1b943629fa5a5c05903d52d2612f8b4b16572d245748b2b162d2d2e117823b1b6a36c454a8ad515b62d2c5734db596162c5457d8b4b153936c60f8820103e607fc5448af715de2a5c5758b4b830a03cc125885096932a3c595895592aa2c2a595c1f1040207cc0ff8a89128d2a3e56d865715c92a260f481e70a3e01645444a2780b2079a512c2390456125c24a8653053a0bea50dca8b0cae2a3a50cc0590cab147c0f546538caa2cac5978653164925565898657162d19565a586570caa2d224a3caef15f2195c57a487f8982131450d8a2501aa26d243ec4c1098628645138a1c838f1a6434e8a288067096c4a3831100661304262825f067603a443e81c7157e255456641c79b62071a43ec4c109860bd426280e9110221f4432887f1432)))) (q (q (ReplayFast.packedGroup 6 0xc5c3a242ff89520bfa40ac5190bb1204e0ae8cc88b8f0cc45ad41c1835607022e2c5c509be136c2cd85c70d211f361528d2a8b771da4205874d0ee216ea1ecc3f706ba0f621d3c4a501420e9a2e1c2ad054e170c2fb479982f6131432284bd09491c360a881730e1a284a3c9cc3717320ecc61847458d5e17ac15146fb8df6204c2e788148e13137426b85468df7174c2e8882680ff01fc2a446638f3a1ba432d4403882e100a32ec47f19fd19662cc83ec8ca708440ea4649894619d2318c30f0c530c9419f46238b1a1624408453f895635b229cc50f04be06743e8450f833a06843d444eb833a1ea224bc19f033a1ec2177c2ef094911ce3228674880311cc1f98401103511ce41083f71031100e1a18345010211f41c743b18d2613a435386a50d3e0ec420184e908e61f8c24b819d1011125e18b8493864e0cfa244c21314e111ce3618d69065e200422fc19d0fbd0ec627486a7076110d623f8425068a183c0aa846687631a7c35286930762100e414882d0fc2182c0ce81a5100a1f1c0a8864887630c2434f8343001e007c41587e3194e05140ce81a510121afc3e443a582ba0b4a1acc22f0afd07660ec825b03ad0c261948d68860f03741d283e685ff11a426442bd8a7214fa14ac65d0906198a13ac09f0d8109be0ce886684d711cc302814b16fe0b74119c7830e120af20f0c19f1149029e0038011018901061c283ca8067125c24a804100660c6c17c4049800e0024076403380920104019826b0676029c11981e084a7085c1314233846636fc564810f159a130c131820b144a1a7c51b41e184662b34260849508b6122422681e1098e2b0c6df8ac904c6107420d83c3077a19d41c98253041a28920f0c2330982130c0898ac305ea16b456440a78082130426281e1014e2a4455980e9021a131c55441e18982131455f8b2f01d204342638b1c814f00cc24b849308be131422681850fa224bc3e7819f03422294427816f02e604c40f080a7142509ae22f844d16322c3456081e104662a045528173030a2ada0ddc69f0375094e35284c300cb1a7c5304049808200cc26084c300920cec0328a33146e0bd434f8ab080cb0334260845d098611346df80650496289457d8b0704a618e45808623148e163c52642538a3e08340e281eb0dbe2b5402c81ff14f10196582824315ee01940e2820d15ce0a5436f41c58a3e081c28380b983aa001c0f54065962a2d34260845d098a11345a186390c46291c06a89c68093010457f80331b7e01241258b34809336fc59a84c1098628cc2c48a3680830104024833e80830124019845f089a010405c816f00ca2c645868acf0df6059445240658172113422f816f038a00cc03241c580921c5a05cc0490e2e01040248033038a098426284c101d209ac12980b884d72a9458c8ac1030a0ec2129c4c109860bd40c5879915222afc5648a37030a265a0e2c0490066117c22681c50dbe094c03280b902e6062c0f0826f1575071624b849505360bda05cc4c3098a272c4dc831f1379019626184c51aee237418e831f139501060248033092e125404c82290e2e0bdc26c8065053601046458261021e07a405c40658066026411484d900921c5c03281c503d22a84538827504c50716024871700ca113422f816f0d26130c26282610426085c15685cb0c623594237862902ee07140e4c831034e22820e2c16502d229ca0bbc19d033e05da032c033013208a426c84d300ca09846458007007207240f7821880cb07a45508a5f14ed0126024833b038901260328033009215741148011064a079a0e2c065036201240198495091219d40e286df064a2caa0e2c065036236b402480330982131436f8a351392292406a826a80cb012401984c1092a130c26284890676019404f8da3080603b433a84d30ac6001c19281d505fe1b7c32c8b2b060e293c2c78a4880cb00cc024826300ca0cec244804900661254249845f089a0714184855d05da08a415382a9001210d42848173147204ec2bf811506b20f2a184c4c109860bd424a84890cea0bfc36f8659060e276c2d28af4860f28d434b8a3685ff2ba457c8b1703e61b7a0e2c4890066125422e845f089a0c1c33a82ff02de05cc14d82a514a60b4431a865309d607145668af9162e2d140fd887e838b071418481db15ea16bc57943098986071c51642ff8912125433a82ff0f9a25544a3865303f214444c28a1a860f06dc286855d0e890196119833b00c908ce26084c51b6d019601982ed0092117422680650c7229c415380b9021e098a05cc45f089a05cc54482750f9901960248489013208cc24a8675006608a427084df09a606dc176845b08be11345b485f71a8a075454582a7021e01943c940498066130422d845d09861314244844d009208440e481cb040e084c19d826105ea18e4074852b060e322c05c4307836e15743d282290afa00743a885e318ed02e626084c305ea117c22681730612122424a84c50cea0bfc3518d648093098454584c50982098407484c305ea0cec02481f1006609f4249845d0912113454e832505da0a9c15480b90076085c31c83070276021420e850f0a1215741ac83cb0afd143e260841d0912124c26283cf07f22cfc59e862311090c1e01d84c5098203a426182f5006612541848435152a0c1c20e8a9316790c1e249845b0912) (ReplayFast.packedGroup 6 0x151c307859097bb30f45f781f318192f6e0a881730e1a04246554aa783fe07e45eb4a8d980a07cc5f242978c7e2a9a149c29717b50a26144827e850b2a34142829317b92a365f0828b18491506109875e80fb084c2a4407780ee01f410cc02106062a320e5c54103960862620c47f19f130ee01481bf079a31b23cbc4f91b3d034e2c780d30f2e19f2615c7330e0a2d5c223867c984f1a7c30186b69827183c1674bed83620aa243ac32510bb0c2c19f484390ba210c3bb887497c71aec0ba803b028917f6268851f0bfa18da15fc2d5057d047608e819690bb069442e433986720cf46204bdf8b1e0e6c6c48d9a873f0e7c27446f78c1e1bda5dec06303d521d643a819d10b92e2e1ee87468a3719cc18286350a361cc25bfc15300ee31f25b4c645062a19d22f6c5ed0d1f140418245db8c7a1a5c33e42e585ca1022216c60b0d1d088e21284270932126c111426789f6099a1a6c3ab06de0d2a133c42d069a099c2ed4ad186f6152a1adc35b03da018423341c395a2070a59ec011001202224d9c0110012021a4abc10f0072322a4a9c02b12ae01ba36dc095043e036436d86fc8007077c00181ae86c711f41b1802100ee0e3a46cc9b311b206944a949b3967a1ddc4d9477f865e35a2337c0571a850136040847d09720d443378417009a0e3c0998363017632b21fac3f50efd2d6e5a48a79083d2d365bd837318992d2623d841e8c8f0e8c1f6461f99b614940748d4d05ea166c30f84d30c8d15ee2bd85d8968f16241ee4b45895212ac257899094531a9c5144b4189562cfa514c6a51451268e351869d13452b1e3518ac692af255c0e04b3f88de347259ec19d12a52b1e2e88ac68d6f11bc29787690d6e189208ec47f02e605bc02b803b02392cee01e81d78a0e075a530c47902722982552c2a5154910ee028802501e201ba146c4f1035a0d2c143c7270de106660bd864b0e9e09d417c415b9a9636340ad8198850311e421d427f84fe2f7c615828d184d09fe13f8bed050230ea13fc27f050e2f8a583c1b3160e07621eec7330e0a0f7259cc32b067d2cde0ed8258966b11fc31a4b33807a0762598c15119492cae30282db057d0f761ef83dd088e32c258ec31f03b6304a58cc3730695284e564821704c628e42a44751897617a43a845678ace08a234ac2cf0c32198e0b98059041607aa2f2c4ad08de180c3508695028e198c3cf85b10bc9057e0af82ce8c2705543078a1282fb14f429b8646824705f4091442f88d210ba13cc61304f1265e0818996914311f44504b178d3e323a58ac61719ed2c4e23b86af0bd21d82587c44f196d2c362928632961719143578d36960f003c2744b058a6e18e2581c65b05221982580c63d0cc1226e352889a94cb1a7c3528a6492571a7c352892a95ff0b642194afd8d3e24a2536c6a50d3e29b21b3c39d06cd2bee3578b608e8311dc3a04a438c1e0aa418286350a0e114c23d82d114861d8a0b6c08502d92be60108af7882a0c1a0b6c47d02d92bd62128d0a95e712b4359412384ee048a578c5790ced10be254842e95df0e744204aed86463452575c39d0822338a3b2c4e90c9e1d92574c617065a1a3a413c2df0ba60bfc35b88268b7714bc2dd4ae799da1082572c73919992b8e1b28466952312ac5484a2f88de12a42e98a2f0c4d2b8666884c894df047c5374ac988a2334a05fc4bd017e15e45644a258262289256fc5311701013623e813900992b766be85b895b714c42dc4ad7837206dc1794ad5824a3362569c15514712b3e26485310c0a0b6c5c542bf829a0c7415f4acd8ba229ca3c7c4130f1d1796397862484e317941384acb8d620cfa512c17d144904de09b816a95930e7420983ce8f0f017c072404d86aa1e1c6a28d4f00990fc61f88cdc947f12c451f4ac7895a11bc68f462785be189a562c61706663392561c35f082a276a560c08518fd2afe09586d28c4f14c43134abb988e0ecc5cf4363868a0d8a55cc2eb0d8d19ae0d680530cd52ade30a8690956b010c5454ab389a233aa2fcc4d709ca17e20b6cd3d02d915ee268857a956313740f5465989ba0d1427083470cb12a0e2358a82955f025c554c05701c9144e0258512954f1af46b5426b83b609aa552c04703ad2a861c5854a953b025c0724a9b83ce07a4030863a8317319c0c58bbc95131aac5444a3f88d628fa2bdc4d90af52a5e2288453059d2a5602b80868cc718f43314a9384720ffa062c22d0189198e331869495230e6c1f9858f151f362434140e187e63562062c0990189037606e80e0951b089417c4a8b8a22075a1b3c36707d92a2631f86748b3b0ca42ce4a8186520cfa53cc393199e0e4253bc63d028d0c1e1af830694e718146734a7187d20fb41af841e94df31bc6a984d509be15fc33b4a618f0e05b2524c00700120392523c5d10ada0a5251ac345084a119a519c5d90a02222a512c2730247053c0914a1f889611640b74a1b88a2320a509c1b9036a0b424edc395071e141414c499780ae00e404447d78fb61f7401047d58fae1f54010462d8a5e35ea313c627088618b23bfc5890d061dfc698498582aa33524aac7f30fea00824a3c803100a0082450c15300ee05b2442c1b5154d21fe34f8d8a90571a5c665482988de3282413c46d19310d662ae83588f1b181c3c64821866a34d240dc46f1a211c4634b87108e8b)) (q (ReplayFast.packedGroup 6 0xa4a24bc4ab07363624615867d0e8e110c26444038eee0fde1fb81a90f510fde20187770a1d0de6255839b0c7a21fa0bac45f06f205d41fb840389d61eb21fbc175003a005c4a3850e86f306840d481a70f621ddc3e541758faa05d40aa860f064a2cec1694175892e1eec3e387570faa1efc3e587e108fe100c0ba89850fee019c3f3846d07ee36443a587230a660de23f0c1a50f651f5629c87570d861f1c3dd87bf001e007c00e80170f9620244aa86070faa16242ed87a30b8206943b487b308061fda3eac8090f961efc1a1800f09c2007c26e88050ffa329c35784bd15f6165c3f881450b1204a45e947c789ca139c26b84e109ba0ec23ddc7bf068e138421284dd0f321f142d087bb0eee1f540d287c70d321f223eac7e10d321f8a3ddc6d1068e10943cc87d50f761ddc0d287b88f770d1c21287990da21f543dd8777103d1eee3dd87770fbf06943db47bb8c0e1d5c18f858f07b206943bb87bb064e0fec20b8c648fab1d5c007801f003a005c3f083fb0fc61f543e987770c0e18f418f8a410f611f163058d4d0e9d117e22f88010fbe06943bb87c493931a641ee494781ce2cc240fc1a50f9120764118bdf10590fc66aa8cd107e11ea60d387b08a1f1e9c0d287a88527143c3d681a70f950a4613f829105260a12148c27f05220a123fec343001e007c00e80170ffa329c4a347d786862074653881e8eaf12b43eb41658686003c27084dd09ae329c357825f0afe1d140b28cd9143605ac3ab8daa8faf12bc2548343001e007c00e80170fae329c3f047d98c8a1f623fdc5ef13911f66262817b15e91efe3ec819d034a1fec3bb87be939311e44e44b3b89ba005c51a4a4d842a2cea525c32d067d28d613081ea8c93183c262815d14691246248864891cb12ec39547b582321cb23a1cc7d08fa31c22e2c22b0ca5137e0d4885085b3069c41b41698d3e25ea0b2c01f0289058e0b18bc102d22d620b1c16502c62db20ccc1990eee2372157c565045209ee26f827a83331ed43bb86df055e076c1938c4705b22fe43a18327063e29340ab82af1a7e038c0bd875d0e9e192c0cc827505fa0c2c2e2827a91c714c452541998eba06623a1c6df0eee0c9c15787b5188e076c1458743182a0c7c41088e88e871ddc1938743063e23a43ae8d3f067a06623a1c7b5064e1ddc36f82af188e0b640ed8bf885b30b6416d82d511be239442e86af0d5a0b1447484ad0b1618f4303831f162e2c7447182f501c61d0c25081948f6b1ddc3da4b918c0a293e16d8b3e94970fec59f4969830a060c5c840c1864e03021fac96b058a0fd44b4831f12b10fd614586450da205ec3ac8327061e34fc4ae845905f2033407180db0c0e159c4b183f50f322582520c471028d28f63b4895e946f0fec2c4848494270c7c54849698da22572162c9690589272609d843c84ef2f8c13b8c1292d31ddc4b489c88e8304ec3a043cd879a369a405c30b17d9062e2fd818a8eb7114434446099a9e34a22b7c9c70a5e26fa145c6931496333c509875b08fe202c59a830516a6183c3048a4f0d3e28f45208cd50e2a05cc36f8c6f0ade0b54529828b03b628da527ca4f17e52f6e0d3884290172fcc4058a4f999e06740d3877710cd202e527875b0bce202c5ed84dd09c23322405ca4b0d3e202a5edc69f0eb62fcc667847f149606744e58bdb0d7d2fce525869f12d51d6e525875a9427293c5258a130bd61d6a509ca4b0eb61a4c52783170546333c5c18b3516a617b43068a1297ab083c50c428b97fa2f541458bf2949f292c5274aff82a605ca527c6a50d3e293a0a5c14b15fd333e5258ccf0d3e293266dc1a50352213a59cc3171671334e2d98c36999f1a7c4744cc38342213a525c3091495053e0408a3916fe05ac0a78d5a899700ac2654a4b8d86292a63fccc318fd333619682d299972a9c5af442d8c1610b4683868a999313941d84cc3833a07824b4c19d12d132ee0f4821d0c2a31e2623c1e90b92079c26e80071909074e6b081d3054529360d2896a8eb71a9c34f8a4c80e31414663402782ce009c038453580a200ac27b836f069a03e462342dd8072043c67441bf83ca1d6c36681bf0a6a0b740384763841a1d8a2dfc0970b7d194e01e8652807f00fc6784cb1913210f2654c47b1975204e40984a319852e2e65484668e67185c169448597160bfa240c46f0c061214240814687b336442c787470e661c1465883d896d312f42bc8b6896fb11ec5be4cbf8c1632fa3a0c5ef0e8132de00880c2995b12ec2524c758c1a182463a470d88fe1c32655c47b0c712f7e25583f317bd32961f082f4954b144455248818d3e2202650c46706fe05ca58cc1b9036a0b2a265c4f11631116e0bd864b066a0be2001c5170aaa0914001440983ca138c07584cb0811115622d844f08c61154690821706fe152264ccc1d180e090c5da4ab783d2087455b43c989720d441e44c8f98c2308c1228c0c9507174c5414c83810a31f2098c14f02621c5263fc8b9034a24ba5f6c26d064a1e6c5f682f29413005400d80e693c728244f14c67837206dc17e4a0b8a96085c0b5416f82aa0b4c0b9816f00b236c24f2ca0913c9278e4f189e69413282c50685d51411282e2e885d31415311e39086cd00d9309639480b497cb0dcc6d449e38b9e278a02dc15300b51c0e1d98da886630cc438145918a92) (q (ReplayFast.packedGroup 6 0x20d635c82a28f33305c1218bae8193001c00880c885f7191417d4641868a0d1c1f280e085871e6463f427384e60b0a2f0c5e109d111ce18784728bc312ec32085e10ce520b62118cac904b1b6c4574823834a1ea240fcd85033a207a0a2c013000e051240fc19f116920763a986348c1312ec64d860911c910fe2ab843e9037103c59f43db81260f6c3cb48198c0a165a40bc38d0dbd151e36183290a8e09a430a8ce490271ab465f44d7865a135a408c60b19551d6e3ad8a9a8d2b34040aa879b04da1a520afc79b158a09b4292815e901f185c0ae82d3102636cc0cb4179827605aa073c05701d2039c0bc8c95136520360c08ba8871b097c12d838d0c4519e635388d8871b0c9c1c642e189b60b821c6c25f04b6188c12f825b0cf20e323fec2f31a5e0be21ecc3d910991cae32284bd15e1057e0f481eb0c2e057a311c72b0c4621920e3c1c714561a8451647f987b222023fbc6a514591fc6353869f145235a4515472b833a068442644279b76109c50b4691897211dc395411d82a2047464a466382521082311c1a1034e24b220ac47d1925100e2a5847d010228e456484630d22146420184d30c4610542cd418b8cc6098411084790a96062a3f6c3250d6a0c2c56547eb84521f8e052817f09491f862328451022a05ca3efc45719021d4a3ecc32710b91f5e15e83048bcb0cd42f247d5853a2a2a3e9c4f700620d2a3e5c09f01cd1f26279820318d91f1e02981f500dd1f162aa8245035d1efe268888a8cd707f4122866a830f024c0fa81868cd7009433547bd820a350a3ddc47708cd0ac625c8c9080fb141c03e405d80ba0ac23dcc5070426151a1e5c4bd07951ede23d838e8f6719d425e80c28f6307d44a947af88d2206a3d4c19d118d188e311854a8f3306646bb475999d2001c6a14757833a069445e4751834e21da32cc65916bd1d3e0ed82d517fd1cce0d088548df72e04174c2e916551b6e0cf893c8d6f097c1624687834e21e2341c19d119519f60d388468cb3196460346698486092c605465984062f5a324c14319dd0b3e22b8459059d109e50e8321134d0f3e24c84230916144c0b08381079d109621384251a090f6e1ed84ee8c4714141c7428d86e60a32214c0f700dd0a7e2ab859a8077108c214803b053e051230fc4d109a61662148c017003a0392144c47d010a1bba142c4610d0e0f9213fc289050a09fa144c2890521153e2cc86330a9d0bc628b8c3a830f15541228aa3030e06ba177c2f105dd17e601280fd00dd17de1b6845e8bcb05ec67d426784ce1fb40ce87d284cf099c07080e3064e065c3e981510fbd099e3d781a70fa5041e04b810707c2017c0734035806a099a2ddc24b0db50a36015828c8b7318f42f245a1836a187a2cbc6a70d6d159e3538a2e88bf00dc22f406b804a01aa2b2c69b1971135e0aa873289031a74240434d89ee0d321a7c4bd09ad0ae627f834e846308c415c45398aae1cb2081c103155d143e357875089d719640704489846e122211ec23d14e90296052856680472c64011431386262dba273c46b15cd139667e8ae889af0c3c58544d58d4e16ea266c6a1148d129e34c8af2869f00dc1a744978b7235f417f44858c1a147c6d542798c9a09e222fc4ff19ea0702224c4491a5a1e5a224c02f075e03d40584441835206944304439888210e441c44419aba10e60d481a510a5100e356854688031314252845903250fde0db8009003a027c64243f3834e20d21efc4f91b4d0e361c683d9835213321c6c44910650d7636c86ce854b13546464175864e038c69f416588d2197a070c53902ca1ddc070413f8e560a9421c40e1864e34fc070801d002e039a070c3271a7e03343ae838d02ea038430e813f07b20d741f986fb07be1efc27084dd198216843118c6a87e70c9c185833f071a0c9c070861d1a7e033409f835d0eba0f7e070861d09c21374358859b19c90d760ba87bf068e10943cc877f168a188c1ae43d989ca135c2fb87d90cd2030209fc17b0eb2114c193834309c200741ec813f06160f7a1c6c0e107ee0c9c69f875908a60e3430e84dd09ae09842a3438d86860d141c6810b07250f7e1f9840107be10e2200c30b053e097c2b243f386160d0c270801d0e560f7e6a3825f045104fe1a1800f003e04fc2fc843c87b312ec3ec435d81c211bc1ae840115c10e6e3a384c885270a4c3a7435d8f7e100469883df06ba2062149c4650ed505d6070869d0d461a4c0ba80c1105905d6349882082cb0a4c12f87ea81c3117c0ba816501c2100c0bd87bf0736138427284e709ba135c3e283b10eee0c9c0ca87c9102203342388d9919a23552070c45f02ea059420187bf0f8e0fcc255839b07b203843038589151d038607086d110190f6618d80e107e612ac69f86790f6e033423884c9168e1d1a070c3f30956163c24b863d08822a441ec831b063e34fc06683dd090a1d1c3eb80e108f611c432486790f7111061f984ab0886111c2648cd116ad100e3df84a70da2205c3e2880f104a163c18f860709d6100c34187a10f461cdc2e084c9088211c41ef87bd019a2cc2275c6930d32030441144a787f61efa201c4a7090612b43ec881c82cb117c0ba84030a721efc1a1800f09c2139400f84e709ba135c3fc83b10d86165c40483790b1220143fe8ca702ca1abc3d987cb0282049c5e944038806) (ReplayFast.packedGroup 6 0x209662683b301f62162411cc5f1846154c0f882170422082c62d823f181a239c28a82e51775208604880f10159203e1ef880d83fe30f206ac211042603523f6cda317751f761f08c888fb703ec5bd47d383ea1b7a06acb4d18b50346068885b01aa2142068c0cf01a225ca3e4c93f0a5e24da3e1c88f12f51f0654c8c0c896b12d458047a9841a30323c7c8630b1621423b2c8a70b1622d23a2cc3d17de2f740ff8a9916f51cde2ea8d19124d1cd645e8d0f11950cee19d8c3c8e570c8c12c46ff829e0e3a36dc39d079116262c5858914a11ace20882f4896f12dc359411d86562c64262811c8d5b2cdc1c646498c9202ea259c2d70965006e3018d15128a2b7a006c01b001912ce25981291505196e32d89e4866f0cdc407444981221122351c10d1a650bf632582fc8d2b00a43e4467387661f4a1a6c02b069919c60868a3a80ef2b5c03b45fd88fa328226dc4db0bf9053e1a1814e87e311b41f84661836a311a32dc61d13c519365e38181174109c6326827082ff05fc1d08764824704cc09146198982186457143eb81ba0faa2b2c345068e1592327c3f70d81189e23f85ef02761d043fd816b1436189a31ac5ef16a617bc09d87fb0e8205c41ab83048c4f0d5c31b439f8c9e0e7a300ca5714ce076c510443d87ce03821a9c3530879037e2b680de8a87183c3384119823215f20b9c5430551054e136871b05962a5c16782270c762212039c15300e605ca2f6c4bd0e6916de0ce88308aeb2dfc010454396d60a9a29ac4670c762ef228dc5050a910dae31a836b0c71086e132821b05e512762808762874b08a400481d4866b185c19b83a485fb0cd40bd82fc886b00e459e80c2882f2db461b8c31186614d45d744158f6608fa0c8c49d0321100e60385af18110e9e071878e873312fc1d340df880a16da05dc0bb01be0e643bb893c8733037c0d0884304be259206fcbdb01761ddc12f80de857711f40408ac284b314c43aa41e38a5a10520c9c531149d01fe23f86af0e8a2e1c12f8b830f7e17b403f8ac8826f15b415d411d886a047203cc079026d02f60038cb6817702f40c98309133a1a7c05d4193817a266c05d86990d460e644ce40bb817a22bc23880bb0cb635543a387050326260c0f189990d8626743c6897483c7260c05d865b08e235543a5872f04b1064e36886da817b064c0d281e3061202f20c9c193034a217405d865b10461b44201890286f329c420d4193817612fc41181a512462f6c193817b098a196c69f819302ea116448c8379124a192c1d382928807181c4778a131232069c0ba884287371ab44a34317893e19ca12cc1a915be096442140bb875202ea17bc317097a17ac3a285750a350afe192869484d714c4135425781ba31ea03fc08100fd078e3528922831712f418c8579151102f634f89248177095c32d80bd01761ddc49e82bf0cc2266417b8777127a0c940aa897515a6262c205852f0736266c3f684ad1b1e25fc3a585d10e5e165c3138c270c0225444ce8ccd03c6062a1cdc77d133a0c8c69342bf873602ee3bb893d0cc2260c05d899912ea1ddc49e831d057e267418483290c96105c1858261067e254455b84031821105e4cd899912fe17ec16b85d1187d0afe05d89990d4e11bc4ba86310f3e1cbc56f825984c2254205dc9750eee24f418e87db0fba1b0c4ce869f0b1618c43cf87a10f461c2c38085c10342210c15f899b095a1da44c58081082e28e43a184630a861edc4a8814f03b602ec6518258857f1b0c4ce8607097a2bec4bf8261057e254233bc32d102518c634f878c862b0c54395456587da038212bc25701791006208828887bb102c693439b864a09de0aa86f704ed095e3bb819d138a069c12f884281bf06744e240bd817a037c12b42f78d261a74310899c84af1b4441241958d5e18c206fc0bd0da2208a05ec2f7017a037c410830b08e2067c0d281a9127a266c4c18843064e34fc256817504c203344ba899312a2076c2c683fb09921d1c37f89c904ae267410d845a81bf208445784af12061f0441181a7064e210c1308175188e235c48c83fb01be1b0c3d78acf1241037e47789190b1a249417a8b1c817b0bdc41080bd01be25fc4cd84ad130611c441281a902f60c9c421819502ea03344c983fb09921d1c3a5882b0e5e267456683998d86266206fc1a5017b050c17b865b115e23e43e1892312061f0406f89250d8617ec49085d105ae2f0c41181a70302210c5cd80bd1aad037e33d87c30f82208c0d383271086037c0ba80bd11de0bd418f858b101a2f3a17bc65b05ee208418486db0f52191432d84bd15f61ebc1cd832702f6065420080cd07320e740d28999132616241fd867707ba1cdc3a387a10992120c2b246778b12365a1cdc3270c8a05ec25e8afb0f5e22bc2578195080203341ce89190b120fec1ee839a85ef12f436d830f0c8a0c9c0bd82f905ee34ec0ca8d531b4619da3d4c91310b91b6e3d488230db51ea63d488ae9043222c46388e51041251e1978cbe90431a4c4108925122706944ce48e58d32266c0d28922918f222c34980c091171a7c40f86c30d4e359243fc309103d217618489248de708ec13146618342210a32dc991033a27f43bb865a882b020420a465b834a244a15dc63d0c0e053419086f30f3a1e7c374870b0cb6198458182ba90a72dec5f7820318b5))))) (q (q (q (ReplayFast.packedGroup 6 0x442035c025012210ec55c80ae807f01ac03889030172315401f836917de01ac03880ad174e00bc06b89230da610340618c4d06ae036662d84f3111e367a061c4ff075a23ba01fc06b00e202b45d3803f080d02e65f78071022a02e44278bef017201c403587ed070631341c4837d0bbe316c08a841b015a2e9c06b80c30d46231a061c3ff18c2030c1f68647091a127c065857e8187368c1248c22817301c403587ed070631342ef8c5b071202b45d3802f01ae08bc61188f918c209245dd821f0dfa1b544a740ad8476043c063407180d62dec038850d04721dcc63080ad174e02e462a864101fa10d41b484fb189a144c44c84750426081c1ca8c5b181a0d8433580c30aba308a05cc06b00e202b45d3850d04721dcc6308b7b15261e943df857f1846156401a8c5b01b20da41ad835901de19ac606820701710d6e289877b19350d6603580710a1a08e43b980d915261efc01a8c6114f2114463c878f00d601c405687da81b301c4035850d04722a4c3df803518b615fc2ad87a5184602b45d3877318c22dec5968b2f06e2106420f8b4d01de043433583ed181a113c230820706b635843168b89131900d6328821300fa15043dc81d511320da413e861d0bd6011c6268c63006a2f32056c50d04721dcc630848909ee316c046c5ab18a901c65bd806b17de02b462a8071174e035c06c8c5b011a0da43e38c4d09fe1b8206ccb7b015a31540388ba701fa01ac06b80d917dd0236280876306b222546068c23030e3184046825d0e3d01c60568c5500d608ec063810500e20d7462d83910a161dcc4a3435d97763154035808d18c2167c1eb8405131d01c60568c5516f601c42028988815b2dec5f7802900d613dc5d380ad0f8e313427f882a815b01ac27b8ba701ae2dec5f78029083e03bc0868bbb00a202b462d80d980522ab434a40ad80d6107c0868bbb08320f5407784f7174e035c280876306b23034611824301b20d7405644f7822608ec063443586e231341d6836f1311030e28681b30bc2160a035cc5f01862e9c0358c55075e258412f80c318be2e9c0358c55075e22ba203c40b131101ae03585df18b6030c5d38c5f0fda0da445183830c763132035cb7b086a01ac14cc42918b501ae0618ba7080e04345dd809101de317c03583690702313427b870280d7101c0868bbb0532030c5d38c5f06e2106462683d5076601aa21ac0c3174e101c0868bbb012203bc14c8b7b004a317c3638c5b09da31341b8836908691b1e0618ba718be084c4a683b3189a0e041b8440781862e9c5bd8c5f083e0da42038bbb01e221641d98c4d0702316c2148025086b10ec36382eb104110a61028c3c880f317c203892118b5101e5bd80c3174e317c46b838110490a660618ba716f6009462f8bef0532235c08683fd97762084369840d101a1e5a14cc0c3174e317c1b489130dae3132061cc5f0186044c0878c5505320dfe24486ee818b169c63040c398be031c116823717de10a447380391046030c21a809b018a3154203837f18b607dc3e0894a86ff31541ab837f189a0f9c1d5898f07fa2162203c84d080e2532214c0c7046e2fbc5bd82990052315449283df0dd61b2c4a98bbb00a2107c1b4842892a7031c11b8bef07be1b9427181e5045a308c3518c61000630342a689518b46316a4a5cc55128f16ac630406d8d9201b2062c039021e031461185df18b61fb41c18c4d11f224622efc38b0fd9044601c81110bbd22562078894928b16c462a493d80a210a2492cbef101a2dea14ccbef16f62494626880d07de2dec01483df0dd61b2c20782990a0a1bbe2d88c5a853301145bd8cc705320da423a806f009e01440298bbb181a153437787bc924b2fbc5bd836f0756203422f4923815a101c05a47c797de2e9c5bd802506d21f1c07e8c5510560e042798c5a8f8f2e9c06b8bef004a02b4369840d0d921a5462d8923177615343e38c0c92472fbc5d3880d0875244e5f78b7b004a244c62a838118b61a5437586d510422eec490c6a31233168c630491397de13e45bd802501fa0ebc2d380b718c21b4c206874518d9240e28682390ca518ee27b88ef0b46024463086a317750b2611582748493223c2aa8b2d165e070437281e509c6000c0d78c0d0492082c11085c9188a0b2431d48f98d462a645dd8c0d03ee102437281c091df00c4612834a91cb03fc62a44fb8472035c5bd834906d231541c886e10426150427d8a93146617ac631488b81f602da415c0d71116316c34a882b0dd5222e06b850106b2308c44580ad0da610344068da6911703bc078841b17760f842a6888a8dc303f41d68da88daf2fbc5bd8031076619cc22f872110a607d436b8c0d104215345dd410b821602221b6c36d0695085628c82150dc1225620288948db30db436c47ed822a107a36cc3ad09e236a2276c4ed07662f920e2c1f91879035e04980910fda308a035c09116f601440778025015e1b4c36786c90db2035c0cf806b04be30f40ff81f917de071460648d7883e315407e83af112b102c44a407186ea0dbc62d8071189900fe1d783ad18be00fc62648c781e62eea457c0ff10b1228e1d783b318aa0e0c62647db8fb62e9a447c2011879222e6308187181921765bd8bef10a607d42808763181901a642688a300d2252a42dcbdd0719203e37c840d101d20ae36a80fb0159) (ReplayFast.packedGroup 6 0x317c0368ba7004a0ea45968b2f016e2eec04880f109da02bc62686d3076a0ee409581ad01d609340498c22816f00b401f8c5f00d2316c0368ba7004a02d41d48b2d165e19c465282c918460e5c369812b05ce06b42658241189a31141da83b9031a1a14252406b807e00b462f806918b601b45d380b50752081c6d9821d03622eec611809501e213b40358c4d06d207440b085430a5e236205ac06918b600b45f780b510a607dc3e040b5807e00b462f806918b601b45d3802f07521e5c37586d500e202d405b8c2301222eec47280ef8ce21f746528521198101b6036842901b32dec54c81c280db01b45f7823701b22dec087821104c503660368bef046e010c1d4804f181a25140188c2307520ef4626828d048616fc5dd404f80ce149410381eb1132013c6268b4d099600ac39086cd01de01ba036c06d16f62a6460681f71532303428a80311846154c1728bbb00ae1ef41f0894480db0ea434a86eb07a6132c62685b1077a3152034c02d007e14640348c0d00da0364082807d038a061a082c0d90e8a00b206cc03f005a01a4606806d174e146462f80d917de141c109807d0216308c082818796f602b408dc3850259041601f83a900a6009408286d3072d042e1158563074904161b482e70d9219cc2fc8c4d0702315206cc03f005a01a4606806d174e146462f83a9005e1e5c37586d500e202dc05a8c23012232245dd83e10562315409680fd1b262dea036cc5f09121d142448bef0062308c27c851900da2eec20486e507be07045bd8c4d042e0e1428d406d89122fbc0368c55187a030c5bd8217102d030e0148da70dd61b2c046c053020236f2036c10509122fbc28c83a9165a2cbc1de8ca507820f843388c4d01c228242cd845f09a632041b4818d085a1512018c563006101a60168519007e2cb45978a990a9a08345bd821d03d6018c030859109a6141c30f859b0c2e0e746d28c7b0a6a2b44209847f0e8a01a2016c03f0752318401680d912062dec0368c5b021630340fe808d174e035c01280c31776368c647828d1546313437883bb05d6315407e80ae8187009407880c2821701b462d802d01b2240c11c803f0752081c11e8899174e31345a680d709e236a4077c0ef04c501b601680d912062dec6308489174e035c0858c230aaa01b46068c8f02361bc40e28aa28237046c0d7406d81b200b411c850d042607540238bcd12062dec2448ba7004a035c01f83a90a9a1d8c5dd836900a203cc61e80af02ce01b4369410b81b200b411c850d042607540078489174e1d7c4818b7b007e0ea46d1810b04622eec60684bd16c203cc2a58369187a07e4035403789e60ea41e183c718aa313401b836c811b0f0c046417f98b600fc1d48b7b10a603c40358375169a0eec62a410b8b0a147c10681b50a021574396888514b61ae413c40d997de00b401f83a902fe316c27981871846036460681f702162e9c0388d2d1b3d042e1d483c3078e042c62a40d9805a083c5bd80d90416223c36f420f807e0ea434a86eb0daa0f4c03884cb041d061e5f7817f01b2061c016420f989a0f1c5d3418797de316c279803f07522a1c0028ba7011e00bc05a86d3081a223c636417f97de0364016803f02fe308c0c38bdd005a1404630803f075215343b18bbb06d2087c37c86fd05ce1b540388ba7078e313401b84ff0695061e6118c610dbe085c1068b7b181a323c0c38aa3174e1bc41e386e7038231320bfcbef01b205fc5ea821717ba1b7a0bfc03f005a2fbc06c855d0e5a12f46d18bbb036e14046308b2f16f600a41078ba710421b4c095824903ea21746068aeb0a3e03840bf800484931b7c27e87a8841f00b46d18bbb00a200fc1e183c7041e31546268c0d01f20dbc3d840d9805a318401f83a9047608bc5d38c2301ae155403886d30d9e103427181af043e323c5dd854d01b1070e0598c0c8357015427c8551075236e437881ab189a0ef41ab41ab8e4e145c0d58341006e0ae426781c3085617342de827d0e3a318a022c10d04c5009e5978b2d008a041404c8c3d0492009a022c0450b7d009e62a8c5f189a0d341b7872119661b340138bcc849302941e082ef067d00b66308c5f005a2542059c1fb1879024e1778c4480e300bc1cb4031845a3432016cc5f18c200fc1d480710912141c1098ba704922dec52685c51846024c50c8c0d0f8a1bf436a80b5016600b401880ef179a31345528d93070a12e4140808a849312245d38c61007e0ea4012835b042606c41158c0d038a1b7a038cc5f18c200fc1d48bef04922dec0388ba7005e0d641adcc23012602d436784e3043e13bc5dd854d191d0d665f7803f18c2317c1248b7b00e22e9c01783a917aa027c5dd8091016a1b4c2068bdd0f2d027e10b810900ae027c55487cb15d636c4044808b196a1afc5504071842e15444ab8c2300e2303428b835917762f74172435980ae04441ab407180e20d5e2d38c5484932fbc27c8249174e0d641ab8c0c86b300a401f83a903ea369c37586d511150d5e5f780290a9a0ff2124c4f918c209246118357181a323c02981f50a2e0f340ef43578a9a2eec407821e849313e401f8b2d165e08b41078c0d03ea369c37281e5187a169c0ee8c55188a02941e082ee841f08b4106880d0dbd042e2fb8c4c818713f455f80ae8173015c08540ad87160852038c059041e)) (q (ReplayFast.packedGroup 6 0x25e1168262805f0054018802f0226094a017c015045a0dd4063802f075a00e625e8472805f00546458039013208b42c081f4802b0054089810f005e317c6068c5516f6097c3e9837f17dd00be00a802b84be0a2a00ac01504c608dc42d4015813600542498102802b00ac04d8263012e130c01c8237051a0e341d582eb0c160e2c088808b005e107400a83b90cba164c2124097846e0a3404b810100cb1a9403240978c3e0f32015c09b0072098c11b84910056025c4cb88e70cde2a5408181bd082a0d7c0c584110bfe11f464a818f0936190c1468d210b3100ae131838d013600e41318237005618fc3d9828d076a0baa015c09b04c608dc1e3818d0546179c27583cd05d600ac00a8110879b195c17243c787560a3204dc263046e0a1a015c2a30c5e179c01c809b0f6600ac24d84950a6e00ba04dc2a30bce026c59e8537106a1cc42b443c5834e067443443c180c216421dfc3b907020dec245849907a20de21dcc41d06ce107a1dac38b16790eb634f87f687570bac55081f4872f188410e43958c7211ec045439195322ba4513438799fe0c1423d83838a0e0a3a08dc18d03ea022c1c5811a86fb058c49542438486100a1bac0310b390dbe352884686c31a9c536435986b20d821b6cb250b4a2ca21b5c4610a3a0daa1b0cc570b4a3162121cc990b5e307c1218bb686bb07e45ba435b986e16bc61a43598b5216bc62e434d95d21d6a0e3c1c704620b1e28f865514b60e1c2eb80610a6a0b1c13f82a914c90d2e17283418a4a36cc10e81eb065a185c031868b093e157c6ba42ef84620e32175c2e70b662fa460481f3186d0b9e5468c3285cb146417a85990c3e1584657828e85bb107c29b8b5a85a31a9c44d42c98d4e1a9452e42b98d4e223214cc52307cd0a360c6838c850f07d41c64281980a306c1228c52815f02bc27a41f583ea332c5fb41f5850207d45538be085032d740f98b6c84f309e462885af189d09e62d985b518ad094e1298c530b4a3142129c5ad0b6631720fbc39d1b4906fe5b281bf16f106360c681f7186a07cc5f3423f89a207aa07acb7316a203d45aa4235847e08d2124cc49180607ec61842478f322fda11fc23f175609045d6423f849a091c5f84235976230041218c1883ef07dc0c6423184622f9c5ae820517c108c611881ff04022dd2118cc3504062db2114cc59183a092c5da41f783f607dc5f041e994ae1a6452c40f381e603ec5aa41ad83d2079c268800703a9061e5d28b95048a2e5a06ac1ad04520354604412b825631440c38ba2845306b401b81fd043f315c1d98ba0836f06dc32c420f83ce07a40088a7a836f06dc0fb81fd16b9070e3a9863883832d945bc824b16a906fe1228b5e836f2f9c5ba81f5180d06be21187ba835b31245b881fd180506366038bd704022fda0c3c3ad189505fe11f828a82572aec1d783ab173901462a6851f16962edc5bb805107ae03e42dd41018202302c5f8824b175504060808669048a2ee2080cc2104a22eb2075c5eb151503664bb869d12f5035e352897881ab0ecc5ca40b78a0e09a2034c0690f2502d64248699108d02be2628b8a81470044114408f8c4208d2046c78105a101c60e884bd054619d455a8cc480df115c24d868880d7113c228852b1a0501a602d8167006d016e5e48b8f07662f12027c9a313421a644cf403f90be1a74431403796a22ddc1d98b70806b1ae43a98639089e14aa017c089011611fc02d402d86e6117a015c7310f65001601680690aae001448182390a1a2dec2be802f18b600ac0f881fd03aa303400382a0805700b40348005047214342ab857d005e316c4818b7b007e0ea40158ba701ae00940278c0d00a600d41dd8c5501fa0dd40578ab900dd00d601f83a9005a01a4002823912062dec28685570afa00bc62d802b174e035c6268b4d09e203ec6d4402f8a3200d2015c90316f60ea41e38489047a313462d820701aa13c401584cb181a30f439283d30e42014c28a81be800b00b43a28bef00d200b401f83a900d62dec0518c55000a308c01b8ba7005e01c4369840d18da07042798c4d18b6085c1c2871e806f2a646068bef0476043c0468bbb04a6316c28a8037050e03aa046c23b05b90016034802d007e2cb4597822f1b462a1c002808d17762e9c04784bd078a03d429c8c4d0db2316a051c069005a00fc1d48b2d165e0eec1e183bf189a2e9c0468c2300e234b40e0408d8aae08bc3f586450c96187c2be406b97de01a401f83a900ce00a40358c0d016a31540518c23016e2e9c03886d30d92023461e40b780a600a41d483c7189a13fc1b7834b0e421b34080806e814701a4016803f165a2cbc0db822f1b462a1c00280a517762e9c00e80a302fe140428c8cbd0a7102d60338bef00d200fc1d483bb078631345d384ff016a308c0388d2d1b4d02d6034803f07862e9c1df802d0aae2cb4597822f1b4600143f58bbb014619143da817e80d7019c01680690aae00fc292829f0b320e740358da50c4207ba035c069005a149414f803f078636842088ba7177612740bf4069805a01a462d806b01b201ac034829880d702d40168c5f00d2316c0358b7b1532303428a894515323034108811501262eec05b8c23020b154c17240b78456098a049c11507c219c4652832f01cd01ae62f806918b625140348c5b00d6303428a803f005a) (q (ReplayFast.packedGroup 6 0xa437586cb06b209e40838bb7127a0da41b9841f077a312a001c005051608dc5f480010006149454c81eb16ee02f401883a900aa315c1de8203005a312a001c359000a317460f828b046e2c8c5928001036a147c2a68565176e092c32a805114b6001c008806300c202f41b38c510006164420e853d0591014e30b8cba808b08341ac400580020114292800504c2044c12f81eb00aa0322002c00100a60114002828b00022a6417740558a4a07ac1a081f705e9014e1038237112e297c008823e808b00141ac4039970a12140f7400580020014018c20d0a9a087432a834b022602f4310861f05ea31ec147400589120004106854d0a3e06d42b2828b04be195452d800700220184574800306c216941b682530c1e2c9c1bd83b880072d3c3988414800302246068c5f000a000412d82610006316c0188c2300722e9c2d185b118c231540778bbb008a2fbc1088b7b01e2220c1268c45064e09ba022c0550a2a07c43cb86e503ca077c64b809f187900e66bc89188063303428a825b03e2168c2d88c6118aa30f40828bbb194a19c419a832f188a090415a8a30804f01b406340038002098412d8089181a317c0f88213042e2fbc5bd8c3d09f2000c6118027174e1e5c04b86e51776079413a80aa800713e402283df17761b9406181e509c631540018c61007232943388ba7065e0f6c1208c44804f014c62f8d79018e00c46308027177609440d5409f849a027a055cc6105e2077404fc2b3188a0bb461640978f2e1bac36586d50052112404b8c5481330c9c4344097812203c421d80b106d20ea420f40958b5e2dd2049c19d10f50226000807184b60a2a02dc5190fb9011620486e507bd00ee01d8b9f01e22eca01dc0fd01f22e3201cc11307c21d62018c039018d005639480b08003205c00a8001174e303462f8005006207145bd803b008a045462a81810b4e2f346308aa5022a0424182821516fa0b92022c1c516f630f40fd8c5b008a2e9c62f8c55075e2934002818101fe2f34552829b185a290c1598893081604b41c28890806300046068c5f038a2dec01d8031154202dc0628c54807700045ee40318166316a017c0f3171a03dc5a84001805e1b0c0008031005d0006000803b022a097c1758a5304f1011604485de807b03ac151403b805e1b0c000802f007600f4131822b008a0b2402d827906b2024c121405b954202dc129404583660a8c14b818b0a222a2c13c83590836178c2ca8593076100ee1d5818c800300bc00086c300630ca43f84001806200bc00a81fd00b601c42d985a5012e02dc1c38aa50516097c01d8cbf065e05ac0b1836f01f603cc33880008077016c03885070b4a025c145825f154a146405b81b30efa1dfc2ee85eb03160ec454581d102d6164c52481630872106c079883b05aa105a018c02b006100de1c6826280630a1c131402f806e00bc1b0861d075a00ec04c8115008a00f4018822b01120c141ac835b08062a9454587d50bde024c0fd8bc704fa30a405d8c99176a315c60e82b301ae025427781270df21c4c1714089807a02b41c5841d011202e41b340318ca6294c01840458076005401783ad006e026408a836102fe063408d838b076a11fc20e839d06d601140f4839d013e0fb2022c6c1008a0fb204cc1f500b6169404b80710d660e0a038c05b0b5e0d6c1ae8402806f00bc1b083ad0076005401b80711b3a177c3f68389049218e4307835b080607ec10f809880e300ec01783ad006e0a2c12f841f0d4a01c204bcc0b187207e45bc407186c201a42208aa512562d4c63e406982d60df202dcc0916ee07e461b403783ea177c0c6402f8076005415181bd021600bc69c8071012e17cc0b0841107020bd41ac402f837a042c115825f0546144401d8015005e2ccc2ef85eb06b20d6c201838d0d4607ec12180d5174100be085838d0076042c12f841b0982107c1af81bd0546063c1158aa50a2200540fe802f0bba17ac2f48b4916b60b7405d862f160e190c1d186750ad2122c3518467006e08d40b4805b0d3e296202dc0ab00b604a4443403783fa04840b5811102d605a41238037115a06a442c4037806e01a402d81f911520a0c5fa40d5857203640558a550d362962017c1fd02561a8c05b8243080603540178970825705ac095811182c6060402d8110825700fc06c80fb037d042e0de82a303a60a742f5851109220bec08583a502560d620fecb95173207e45a841bd85162da4145803b04be107c143838b0519040e1f6841c8077005408183ad037a094c13c838304d200ec096838503fa07e46698c3283fb00042d98b7680770a2c081825f037a0d8401d81d10a2618d40fe892a84d330242d98c0483fb1a94220403b8516040c12f81bd0456094c13c85190b320bd41c1835f05ca36fc30f81b306c21edc01e8b33152a18d425f805709c204c4010809d0fbe320459a8a1f0076321a0f4c5190a9d06f617583ac831f07442f98512825713643dc410385460054081838d05d614445528253031e17ac0e88b33025605ac0b180710221063e134827882070a8c00a810311321444552812d0256194c0b5816302231a7c48b4103802a05fc129809b814a0bd43198275053102660f486010d32288c0ed8a68812f123c66240318a220c12017c64d03fa2d440c08b58802b0054018802f18be318404b811306ad) (ReplayFast.packedGroup 6 0x1c4003802b00060004131823b045e08e40098cd7008a0bba009c065004e00b40e0400d80e2001c0158001001a003e00982d0801b01c4001852503d6005c10e80010aae06d414f8599006e1392003c0070056000c000800d001e004e379802e801f00c43be8cba801b001c0158003036a0004006820d0476003c2b2805100261df463c85270c2207bc63b80a680272a1c02081ba801f08ec2ab85250b3616643be8025018e07dc64f400d805e001c01583090061001e0158001000e1bcc0158003000200dc02583050bba096c01a8005001a00fc02a400d836a155c292829f19e61662003c00100e200ac0018007001a098c2bb81b5000a15cc3a9823900260c1431c800f04621994225844d0a4a0d34440400d8002000c0158071000e06d413185790aee15cc5ad8b490686070a003c1b50a3e140432a8a5b0a92001c00b8063162a2c4c23d800d087e15c42b9803d13b500d601d8811195213ac1dd8035007900ee58781b5083e10742b883b707da14942cc800f150a0cb401d4051878600f2025c20d0005012611883ac808f08c433c4045836a147c280817d0a9100360da851f0a9211ec006404380a631e2020c229007e014201dc017193d00d60da85570a4a187c17084e8801f1ae418240039502000a006c6b91039000e038802b0002000c2ab800d001e00d41468262806b143411c80410af9003e000843f0005003600080030cf20d8440a8557001a097c17a859906ca1efc209839d07ce35c408485ed113206da006c81504c608e41464005868a0d1c21e40038002000c117828a8007000c0008903000a0004001800d001e0004001850d047200d413081d5008e01a201ac001000608e401a800f000a00ec18280650f9a06fc0c3816301f605ac05a403b8006000411c804300ca33a40804035801e0004001850d04722a4c2a0821303aa15f426c807d15d6019408087d90091009e34f8044801f001400080030a1a06cc013803b17060c1458781d90bba0984007804b006a32a42b8855b083e0f941fc8055989e01462d48c528077009c1098002804f00140018001004e2e0c11c8d60804f0004001823d000a143411c854103aa22642f5804716a605c40138263021a040401d4027847215042f580270f7e01f423d87b708c22e1a020cb831ac1009e25e83170795003611c850d098601bc3548cd7091e128c08c40058002000c28681b304720034013810d0c8209840ea800700120014346832f01da01542ad839d0afd009e0008003001a240c11c850d036615940808261047a22641648027037631e40358461119e0e4c08b85710c8e1062006c003001a014400089030b3a010202ac3e5050a0d946814041808200c45d280fb16f1014600080030472098a006c001000608e402185bf0002000c11c8565020206ec00682c8800701c400140458d4a227a01ac7d7057a00d2020c1bb030e16a401880fb037e085c6038245183900fe2da85ad18b100f61bc803d091a127c065403d8afe156c1bc400d98f2184430a800d18ee031a01bc5090d1d000e01580370056000a01dc69f02d2069447940278a0217640dd84d9052e15f2001c18d007607d40138001067e000c2d682e68007000c1c583b500ae022c6d8805d0e2900ee6058beb03e630e2013c18d004e00042a585d909b200ec1b0872d0af61af4143848f093e2a84020403b852e07d45508005800a06ea019c6a715f900c634f86a71139009e3798000804b0f0c27b4005898e0a02001c50108aa177c1c583b702050006002800318be2cbc5968001040e00946308a9916f6005462d8817000610a2012c207165e2cb42d1801518b500160018bef18be000400281f1041a082c62d8b7b0b4616c46308c5504b609840138ba7012e2eec1f085a0800b205c0018bef000a000200ac5070052296a002cc3d03fe08045bd8a1918b5000e0008003000a0054292863304b6023a00ac001008a0012009c03b01e900160008003002a0004001801316462c94012825f041e00141ac80298a3e195403183c0804b004c5918b250002000c0d88263045a0d6428f854d17aa195452d806300c22ba42c88253169e140c1df83b9038e11443b040138002000c00980158a4a0e5c319401386b2004c12f80010006296c32a862100c2018c2a6851f002608b40d885a506da094c59383bf077216443078b4f058d004e00080030c52083a002c4d109a6028c0f54003800200a40098a9916ee00c40018c5706b608141c6400380262c8c5928001000605fc103851f0f7201f423d8005043a195430780610a69004e018825f000605fc0008207005214946d9821d03d6018c03080511b7e00540098007004a16bc5d08bb501e20b443078b85035e05041b78c3502ce2f1a012c001000605fc10380290a4a36cc10e81eb00c601840288dbf002a001c54c82a30efa00f4552802f007e16bc326401580fa00cc1b483cf157a2a7c58d8673012203c401283b300290146000800302fe081c014852503d60184031821d153229fc53e80950067141c2c840318002000c0bf8207005214940f58007043a0754525861e805300a41ac402d80ce00ba014c00302fe0004002c1b50a3e141c11182070caa296c003806300c2075c01985908007000c08982530002044c018827880070014000828b046e2fa400181f1041a082c62b8b770d2a)))) (q (q (ReplayFast.packedGroup 6 0x3602060c00d1ae502fe3538a0c817b22f401388be8173003437640b78a620b6c621408d84c222da03fc08700fd01be4ef802713d5007e1f787ef162e0fec4ef89e101020d7c57b86fe801711fc03989850c262f8c30786bb0032002c00f811f011a01bc0f540b5801a069441840b3801a06942db40b184be31fa057c00d034a067446240ad8b2e327426a40a78b16176a051c4dd09c2166432040a18b161c1a03dc13b0bde1fec3a083710121017e0dc81b3011d016e3b4840b0a662b72006c7770019014e0c18bf6806b00d42a5404992d2193201ac2a50c3617f2012c4c50b92064454d400d834a0032007c6a50d4e298a006c00f064e003435286a7004a1dfc4098926804b1a7c029400f834e1b440bd8327006a003c3258c6710261dfc00684c5095e211c41c87a7108a20ec180846f0c0a174401382d70b2e02ec56382cd107a108c3b58d3f0eba0fbc6af856b08ea0d4423183c909720e840968d45015d003e0068055034e1b440128d2502f6003c322800d006a13142578839108a20ec2378027017620b441b831f0b161c1c6af83fb15dd0096193817b001a00d4007830f0a1e1abc32280bb02860be401286490252061402f822d1725003e007800d0cf9003e0d38025001a212431e816501761b44180800d1076212441b86070c7a12bc18f878d001e2c5c3ce856d107a1ba441f8d51096d00be02482d2804b003401a8438801b0694051832f10261dfc00686a50d4e249a006c6d1015a00d4051832f1026055c3bf864b098a12bc006817b05261dac0ba8d3f18ce161c229845908c6038405880cd1aae0e64012802f06aa01ec69e838f0a32016c2cd827b05f900be01780a105ae181456380ab121d028648683f1122900be48e891b1216174440c4025920e241448088ff06020092006c6d1015a00d4051832f1026055c3bf864b098a00bc0bd82930ed6056c2298459001a02ec0a185fb014e04a40508bc301662f4415a8bbe801b12e4640800d1a9102ce1fd8900814f02ec053873b05fd02c620283fb122102b601a80a3065e204c47d846f0efe23f425786a50da223d40ba88f707f613243a5872f15be234c12e88de814f12bc05d87af0142198a051c6d1014e00d40bd830f064e34ec3fe83f704be028a055c40b0a5e2cfa053c0a7064e097c3688175034a0bd449588e111ba23a418f8c68814f097c01a86d102f60c9c69d8d3f01b60cf4051c2af0ff9003e0078630806b069c05380350d4a1a9c0d2832f1ad2028c49340a7834a029c12d8035014e02ac1cd830b04be211441b883b106611bc2f2876b0c0a0b6c56f81db04ca052411940ab814e096c19b8034814f00d4197830b0526193c22d40a386161c6200ac209002902862158736813f0c2c38d409786161c5a04ac30b0555024618582ac811f0c2c154408b86160a9a044c31102a5021e35782f680fb0c2c0b9406f8c1a136a033c30b0b8500d603380c10069019e0d2803500de019c043807d00aa1abc494846f12121a4c257808909921d2c3978adf04c2236a044c3fb080a247c05f891680fb1abc349825f034e2114237825b00f9021e2e3803480cf00d42e380671212015435789290c0a1a4c2578175123e09841fd819311b5019e01a85c700de0c2c03386af1a4a1a4c26284af064e05ec32282f9014a20b43d781a70b1620ec18f870707de0fec2058d5f01362104575883c80fb069c422883b106601c618f801a80cf01bc349858b098a0c2c0ba832702f6191469f82f504c20be406685c9014a20b405d8067146e2c7446a406f8d5e23c434982d911e6180c257826111a214c42e388eb05b62cfc1fd817511d901b612f806984c2066201ac0350d6e01a201ac7d9034a00d2030c6a501bd00d601a86b106620b6402a86a50b160c9c0d380611a7e20ec066838d0f1a0c7c3c88b3680d711bc00d40358da2097c01a4069834a19f2000c6930001019e4848a371201019656a86de80a300ec028406382aa1bda030ccdb00bf0fcc452405980b201760ce81a110c501664a181a710f5015e1e289310342214202ac055034a06a44314055916a014e0d3884880a325040d0886080970ccc0af4049884611dc29a4047819a2cda022c3fb0b1a125a021c5ef08ee1e22020c1c903520694425403f807e1a0c459403f834a0ada01eccc3125d00ee0ce8686807306743a84037834e21b201ac261058500be07183a708c6065a016c47506a5009e30284b2804b13341f18d30800f1a5c0034013941a1a5c507400f8d8a2c02006cab30b35001e2b684b4800725dc4d0858f132900060018007001e04241058b4b0a52289c54c8001001a0cac07383e509421c3a006c0e90f0e02841f240018006001c0078109041600341c883610002098c2bc867900be289c0128b4b1206153420d841f0712004c30c402582ba0554524808680272c7c56c82011611003e009800f0006001c2a680711b66172457480488027003c00380030a9a01c40238003000e01c411085270a5236cc02185c9001e00042a6805f170a18e418282310cca19b45b387f9021a1b4412f80ed0bfe1efa007c003000e0004103822109b2143411c857d040e08e46b081ad044214340ea8009047a226402f82630f7e17b459c80ec800f001c001820b0c52289a006cb4b0a4e016432a80390729001e0158001000e01c4007800d0aca) (q (ReplayFast.packedGroup 6 0x1a9c5074027966a31d4151401b834e006a00fc6810cfe162c4e7401b804e007c00d80bb033a003443588770252159c1c68866804f067405d801b001a007c43581290d8621ec23484af0106343c43c830f0d5e06544368607067e11a418d80991a2a162c3ce87070e7210142108d0910e1007e015801e801f2994361800e803f067400f801b0176003425780470096014c094805f0612018c2e98027105227cc1fd840b0c0627b403781e309cd018e00684af13de11a41848a0f0c0e1ffc4eb858b063e1c1c1f783fb0816280c4fb8af706be020423e86fe80bf02ec02981290036007c0238469001a12bc32d84210e721e1412f89c714e626f2029c01b001a097c4dd404b801a069405e8d64808f007c00d80bb001a12bc023825f15a6012c184826100a604a44e385670dbd014e4ef89e9139a26a42c5805a8097011c569825f003e006c05d8469001a12bc2fd865b009604a421087390e92014c68789cb0c422b1426b8525067a2f2c0a28a3480a71da44fc404b801a26ea023c01b003e011c05d8261025200340d28d650ace22da023c00d0ead007e00d800d003e1abc023804b08fe097c039826103ce26ec4de86df0e9e26e2025c00d0161011e0ca801f8d86006c05d8469001a12bc0258047003e201c4f48a1102520c042ea865f0842121c39f87390dba1b8c3a48795031213246aa876901920a5405483ef140227ec0a78c72803f11fc00684af003e279c4f8812913b2181c234858b063e1e34383879d07de0fec2058739140a27e4218808106be0d243db401f88d200342578d0f0c7a27744e686070b160c7c00f870680971b0c00d80bb0016011e234800d034a1cd440f401b808e006c025803106120b42025c19d0176011c00d804b00be02cc00684af10ee21ec43683290c960c2443c85cf00c61ce402940638c0a165c43784690f0a1d2456f86250992219429683ef010a1d0a029c00d10d221dc257886d0c0a21e42e7859710de0c2c51f842f024a0d244508d4b00a6219404281cb02da019c29d87b880a70b6c0ed805280bf02cc00686b50125012e00d804701760674234800d095e21dc30180b5057e21b401f886500961eac3d6867b10d2162c18f870707de0fec202840b10e621c443784c1097a2bac63d8c8316fe0a24170861f01ca027422c853b073d012e006806310f100fe56f807f0f05006e023801b007e00340ce80458d4e1a9405f8309141d00fe00d8047033a098402f8a2500f2012c05d8469001a12bc03e803f0c0a021c0228309100e20244db8adf05b614c43c58b3f015617041f789fb0192053c1b140458c0a200c4ec8a11136a20140ed83290c960b6c2988ab7167e02ac0228bfb07de27e450285470a0a0c1c1b1408784be1b7c302830b05b614c468d81250306337c5058c34807f27cc3f987f5139e26ac01f83290b0e163467289ed08c21f841f5407d801a097c4e3405f809602ec1858261001a0304061805f10fe02e202fc605001a069446688bb116e0ca432582db03b62adc0298d1a80970afc130800d0096360a00dc69f033a006a014c30b04e5006e023805f005202ec00684af00362894043846900f20234303807d014609843f240a380f211a4130867b084e269c3f3858b0e0e0fec202840b136226bc12b89ac80fb181c33d846915be0b6c29887830f0a02ac59f87050e720fbc1fd84050f1a01f405189d513a6095c4e8408d8c0e20043ff89d70b160c7c38383fb080a102c50189ff04ae27da043c07913de273c2c5803f04c226aa01fc7f50fe614c4022805b13da27ac06e8c7b0575006e05d804700be00a4234800d1aca00340d288bf11760c7c00d808c80530afc0ce800d007e0c943cd867b013e2c3413682cf012e02ec00683130b9606942f888c90c0622ec2c5800d061612bc13088b7005214c462c818309cd017e33d8047017619443588875033a19ec328863d0616003412f8acb0636017c33f879d0e721ba43bc89c680bf27bc2e785b8808f1b0c006804700be0674041c69f10f5017e02380bb033a1b0c234800d10f6017c43c86af15f621d425e886d10e235543a3807f8e0a1e34434405f8d86003443d8469016a017c031c869001a21b4303863d095e162c18f878d0e0e2c5c3d083fb080a21bc380887310e231ec06686ad10cd017e1928062808f0674361800d008e1a94041805f08fe1a7c03f40838d86003434f881e808f1b0c05d8469001a12bc062804708fe020c057805f010e01fe404807f1421017e40185eb00bd021e303847f00e604c403c80c70b160c7c38383ef07f6101420580a30042021c0408af715922e1c502408793f2021c4fa40c788fe2764133807e815f11fc4f887f30fea01fa041c47f02621b0c04180af018d03263b484c913f60fec57b8a06818f0034361825f139502be303863d00e601e4234800d095e02bc2c5831f0e0e2c5c1f783fb0146097c063407d837206cc03e40c78fd226fc57c89c2815f003412f89b88107003412f89bc808f011c06280bb08d2003425781a50d86233446588bf1176181c57d858b063e12f438384051185011e06280bb08d21b0c00681a5103e22fc31e88bb0c0e069400684af0b160c7c3c68707162e1e841fd840511821c0405788c3010631ec02388b6818b0c9437b815900c60c2c13682f30f36098412f81b1025e050404540c3801a) (ReplayFast.packedGroup 6 0x24c449a894308d212a4303802e8033000435783190f5a1eac42580270bd2006a00bc0190da2009400b8019006a0e3201cc4110db500d600681a90eee01aa012c0190da2006400680010efe00e405d838d0846261c4d084c503e2028c29882db00aa054423c8035004a2fea01cc019001a00043bf8987134211bc00b840f05fe1d2c3978adf0719006601d80170026006401c80130002015c237840f008202ec0d3838d0b16180c02189330be6202a021c53115b60b7c04440418b16103c17f874d0ee22b6c1c640198076005c009803900ae004c03c80190c0611bc207831f00e200bc69384810eaa120c25784ab126e034c296892d1272100449d403b800200ec3be80588077004c01c80170026000418c80590d560e3412d8297016e00660d38934802f011400980010632005c1c6833f01320064006832b10be010c42a401980020c6419f809906360e3443b884b0c06096400d84af015a0fbc1fd840510de21cc43880410af202c41584017808a011c009800100320c94368838d10ee212c434825b0a62180c2c5801b095e016c25d801710de21ac16f808311c62cfc2bc804110e60fbc01d4019808a004c0008019001a217c428885500860e3200cc877109621a400c846f0c06162c00d84af034a1c1c41883ef08160fec202886f10e621c40588666808b011c0098044808f004c000877f0efa1aac43b838d10da011c434404590f600344314013834200dc00080130a1e00fc421801b08d212a43c7800106321abc19f831b069e065442c8855080a348a01fc01b10c5004e05781a1002500ee0588c90802700041c6803b007e172c18a819d0026101442c403f8c0611bc29886250f061c140ce8aed10a100ee02e803786120002017c40f014100b65ff8b6303fe2f6200fc77700a1007603a8afe803302d4434831f0109000612d80008013183423d8b0480030024000808c8013002400c800d0c450066004800107b100260008d670012000400c800d00f1006603c8055064e198469f8019003a110200cc82f114e1d94207831f03b62c746528c0e80130024000809310250026004800d000201e2004c30d0002002402786b100f60cfc193806f0151002603f807b00c6192c03c8d4104ca0024428803f12dd00260318009003206a4455401980c6002403d82db0139002642f885504d620ba000c38d061a00240008677023a017c192833f005e09da000c0010032003e006803a80030c3400480190036189c00f80010602003a00fc0090032006c31386c3001a007c03b8036803f003400f819d034e21ac01682d50675007e006801f033a069c434886b005a0c7c16a8c2e803f003402c4019803221840d0877712810066004830d0eee1b0c022831b00b21a6431e8053003224c400f893480a718f4425885510a2181c4d284ad0b162c5c3d088570e021dc459b8061019a034463d8858808b1b0c3bb833f0d26016431e8045003224c449a831f003f12b4207801f0c0e051c3cf844508d21c2c21980bb05aa189c49940198032015c067858b0e221e843808b3700ed0116425885510a2021c0a681db0c0e26942c5879f0f421c2c38082c10436095201fc2db095a025a004c30d008a108c23c8009064a014c565402d90f20c0443540138e562142004c38d0eee00b401c8777001200b400980a9034e21ec436846f007d00b61c680af033a00243bb80b2801301143bb830d0652192c0048ab715ae0cfc1c68693005a01f40084039807224fa057c19d017d01f63bb807d0152069c4368d7f10d102a64a084ad017901f6194877700fa01dc05c83c4805b00b4384854b026604e42ba407d865201dc0d080b910a101161868045064a0cfc35882bf158a135c54c82a1028a05aa022c77700fa02bc03e8777071a011400980bb08d6006c498893500e2250a022c0bb008a02a4258801b017b212c49a8531081e2e4203ec77700fa1ddc05e40bf8342217a05ec38d017e0d8405e40bf8eee0c34194833f0d2602f600d806e81730b6c0ed831d17f102d6190808480130c34194864b001102ce1b0806f834201ba058cb7f153a31ea037c06f10a902be00d893e8153006c4a0408390f6219443b88710106180c29884051681028e4bd81db130d0276256807b012f1814298881a812b06a44594093865e01e2048c3e707d20d94319408d8da201e2044c76f0c55021e42588550642218a042c889064621b200ec699003a137a03fc441116501ee45881a910bd01ae45588a71162010e18f806a803b052c18f86f50cfd0066191832112dd004601c807a8013007400880090032010a03ec01b00f7217c0d0893e80f305dc0204077833a1cca037c46f00ae0ba456f40458d8619ec02240678d4e1a7c4d040638d4e1a944cf401380261a8434d8a10805f108c23c805304be048c0aa830d0d623384017860f092a01dc0b7405f852213aa029c1550986185c29a84d6805f183c0174023827611e42f7807b00462b04232824e804702440118094805b152c2a384d10059010e56b8218805b151c2eb802c80470a6c658401784da0b2c01180171561008e04f8227044a09b413880430116023c09e81350bea008a021c09f044a025c1858ad7039a073c3c08088802b0c9413682cb012e108c2f78043002a023a025c4c302aa135c30b89850a69011e0f882db03b632ec5ff402b8d3e))) (q (ReplayFast.packedGroup 5 0x181c007828b08da102c00382c50a1e02ec25487070b162562007c967001e24bc001895d08de0a2c00886df0a621bec4ac401184c20012007c00312ba01b4002400b80160014145896b000e0fd2005c00507f61014205896312c21d9c4af4007895a29da002c84f035222940d08777125d000e001800f0efa0654033800d033a00aa001c001000e000c18482c48007002c1308325001e00040028003057e340404f879b148a009418985f1025e0752002c00f0c8a0c940008003057e09b404f879b0052022c04785f3025e0502001c0030da20052001c011001600045698003003602ec2548005004e259a002c96d1302162c00b4003801e0c3c192800b00222b4c2a5815515ae1914000842308f212ec6c3807319c2042408a810f000a0c0c17c80a501360244252801d000628545a140038a961f0c001887d0b1218b416f8b10803b152c50a8b21030a2aaa008c195001f000400382c48017001c00583090da20142005c08d005e003c005877700b2345c0ca801100ae00740d087c9126e103c2c58d130eda1dd438285c11b2a120c3b4401d803a0f7442b401d90c6212c1918850801f002c0038861012a001c00f400b801a01e400d800b09760004322830f064a2c64091847902aa108c0068ce114c200bc00e820b00be0c0c169802105f211743f1400b801e001e352800700360004368892f00160afc0f0400b80621b440008007003602ec4ad800b0d86259c63f802780022b4c4af840b1052209c032400b80021944003801b125e00c4005802718fd002e00d800100160782013cad3004d00c636880070036000401e402f8002098a003c6d1000d009644c813e800f005400384230ca2000423c802515a62614535854b0dbe285402586b1004e310c0ce89c705be26ea012c001004a00f2013c4ad12b6259c4b5895f0ba2309a012c0010033069c13740078da2001c00ac00118fd001e33b8019033a005433b80190cee11dc30784ad000226ec4e589b9004a0c043a387490e961c143748723014e001c2538443088e27042e58691086e18dc1a489bf0a5a102c1bb40258002069c3b4886715a626fa00cc001125e0064256800112b225ac38881a10f46213c2e08ad314790066000892f0002078200bc94900b625f2000c25f0001004e35f81330e190006000801700261a4c18c8492802f005c000850f0036000400b850f002600dc01281a10031009634f894280331a7c01f40178026005c01b803100321ddc0d180328033004c018819b0055005e00980010612019a009c0170002004c18c86af0925004e03c87770002005c0ca83190d5e0cfc009801906360c24287801b0176) (q (ReplayFast.packedGroup 4 0xc00680111376272c4de83010032002c039800e80270014003801b001a008c63f400f8dbe0b5436f89bd051626e40f3831f03b60ce45fb400b800a00340054007800e0014145800d0036000c257800f002226f44dd860505ae004c25d83091396191418780150b9602ac4df8475086e182439e8a6f04fd005616b8605001a1fa4257801b034a22e400c8c270a7e26fc02689c080270014001800d137a0b5c302846f095e006c14582c50602174456382cd0ad615b42cb83fb138226fc01c89c280230674002400f800a00346b14007800e0026002800d18fd001e002800701761ddc004800b84c20062004c0050eee04ec185819d003205e466f810f0ade152c0244007800a10ac00d4005800a001c497800300d22572003c0070006257418e8958800f003c361800f000a00444af8007058a0fd4357892f00120782003c00312ba25ac3038007114a11c40cf800b125d001e2568007017600444af896b0006257400780050fa21f3c14580130c4e0134497895b026e2582003c00f0022257c23d800312ba25ac3038005051612a4234800b125e067c4528081147205ac231812500121abc16289a5000e1e741f78ae48013003c0028081159205ac51c847b00e6000c4ae828b188200245a986df03da1f3401681db12b10046001895d12d6) (ReplayFast.packedGroup 0 0x10012004c00280070036143c16286c308ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21285 : (runProg 6 (evenMask 217) (s21285,get4 s21285 0) p21285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h48 h56 h78 h87 h88 h92 h93 h96 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21285 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4244,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,Z5291,Z1004,Z1004⟩,⟨(R u48 Z2060 48),Z7531,(R u48 Z2060 48),(R u48 Z2060 48)⟩,Z2999⟩,⟨⟨Z185,Z4798,Z185,Z185⟩,⟨Z1309,Z6000,Z1309,Z1309⟩,(R u45 Z2299 45),(R Z3235 u47 47)⟩,⟨⟨(R u16 Z371 16),Z4995,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1538,Z6432,Z1538,Z1538⟩,(R u113 Z2549 113),Z3540⟩,⟨⟨(R u16 Z682 16),(R Z5126 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1875,Z6866,Z1875,Z1875⟩,(R Z2784 u120 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4624,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1067 u22 22) u29 29),Z5395,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7602,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3067⟩,⟨⟨(R u65 Z233 65),(R Z4904 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1350,Z6068,Z1350,Z1350⟩,(R u109 Z2326 109),(R u56 Z3275 56)⟩,⟨⟨(R u65 Z446 65),Z5044,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1591,Z6584,Z1591,Z1591⟩,(R u113 Z2612 113),Z3613⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z5191 u78 78),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨(R u109 Z1925 109),Z7004,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2839 u87 87),Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4744,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1159,(R Z5453 u22 22),Z1159,Z1159⟩,⟨(R u43 Z2212 43),(R Z7747 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z294 u78 78),Z4928,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1386,Z6140,Z1386,Z1386⟩,(R u109 (R u107 Z2419 107) 109),Z3337⟩,⟨⟨(R Z507 u78 78),(R Z5071 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6676,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2670,Z3716⟩,⟨⟨(R Z906 u22 22),(R Z5214 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1984,(R Z7248 u92 92),Z1984,Z1984⟩,(R u49 Z2902 49),Z4098⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4766 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 (R u88 Z1244 88) 96),(R Z5586 u87 87),(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨(R u107 Z2238 107),Z7795,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3182⟩,⟨⟨Z333,(R Z4954 u22 22),Z333,Z333⟩,⟨(R Z1435 u32 32),Z6328,(R Z1435 u32 32),(R Z1435 u32 32)⟩,(R u113 Z2516 113),Z3418⟩,⟨⟨Z565,(R (R Z5094 u22 22) u78 78),Z565,Z565⟩,⟨(R u107 Z1818 107),Z6800,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2719 113),Z3813⟩,⟨⟨Z960,Z5240,Z960,Z960⟩,⟨Z2032,(R Z7444 u92 92),Z2032,Z2032⟩,Z2978,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4252,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,Z5300,Z1019,Z1019⟩,⟨(R u56 Z2065 56),Z7535,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u107 Z3028 107)⟩,⟨⟨Z190,(R Z4814 u87 87),Z190,Z190⟩,⟨Z1314,Z6012,Z1314,Z1314⟩,(R u109 Z2313 109),Z3258⟩,⟨⟨(R u88 Z385 88),Z5001,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1545 u22 22) u32 32),(R Z6534 u92 92),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,(R u113 Z2553 113),Z3572⟩,⟨⟨Z696,(R Z5157 u78 78),Z696,Z696⟩,⟨Z1881,Z6872,Z1881,Z1881⟩,(R u56 Z2795 56),Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1091 u87 87),Z5415,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7700,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3075⟩,⟨⟨Z247,(R Z4908 u78 78),Z247,Z247⟩,⟨(R Z1355 u92 92),Z6080,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u48 (R u45 Z2330 45) 48),Z3291⟩,⟨⟨Z478,Z5055,Z478,Z478⟩,⟨(R u96 (R u93 Z1602 93) 96),Z6592,(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,(R u113 Z2617 113),Z3635⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z5195,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1943,Z7013,Z1943,Z1943⟩,(R u56 Z2845 56),(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4750,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1163,(R Z5492 u22 22),Z1163,Z1163⟩,⟨(R (R u43 Z2225 43) u47 47),Z7777,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z298 u78 78),Z4934,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1403,Z6160,Z1403,Z1403⟩,(R u48 (R Z2456 u47 47) 48),Z3353⟩,⟨⟨Z512,(R Z5075 u78 78),Z512,Z512⟩,⟨Z1731,Z6696,Z1731,Z1731⟩,(R Z2677 u120 120),Z3759⟩,⟨⟨Z923,(R Z5220 u22 22),Z923,Z923⟩,⟨Z1990,Z7261,Z1990,Z1990⟩,Z2942,Z4120⟩⟩,⟨⟨⟨Z159,(R Z4770 u87 87),Z159,Z159⟩,⟨(R Z1276 u29 29),Z5686,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z7816,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,Z3196⟩,⟨⟨(R Z350 u87 87),(R Z4965 u22 22),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1493 93),Z6348,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2521 113),Z3491⟩,⟨⟨(R u16 Z582 16),(R (R Z5100 u22 22) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1837,Z6812,Z1837,Z1837⟩,Z2731,Z3818⟩,⟨⟨(R Z984 u87 87),Z5246,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2046,Z7457,Z2046,Z2046⟩,Z2984,(R Z4194 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4420 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1027 88),Z5312,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2076,Z7541,Z2076,Z2076⟩,(R u107 Z3037 107)⟩,⟨⟨(R u1 Z195 1),Z4840,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1320,Z6032,Z1320,Z1320⟩,(R u109 Z2317 109),Z3263⟩,⟨⟨Z392,Z5029,Z392,Z392⟩,⟨(R u93 Z1550 93),(R Z6552 u92 92),(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u113 Z2557 113),Z3582⟩,⟨⟨(R Z772 u80 80),(R Z5166 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1886,Z6912,Z1886,Z1886⟩,Z2813,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4734,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R (R Z5419 u22 22) u87 87),Z1128,Z1128⟩,⟨Z2177,(R Z7734 u92 92),Z2177,Z2177⟩,Z3089⟩,⟨⟨(R Z270 u22 22),(R Z4918 u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1361,Z6096,Z1361,Z1361⟩,(R u45 Z2335 45),(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z488,(R (R Z5059 u78 78) u87 87),Z488,Z488⟩,⟨(R u93 Z1610 93),Z6612,(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u56 Z2646 56),Z3654⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5201,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1960,Z7137,Z1960,Z1960⟩,(R u56 Z2852 56),(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4754 u78 78) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R Z5514 u87 87),Z1167,Z1167⟩,⟨(R u107 Z2229 107),Z7783,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3158⟩,⟨⟨Z309,(R Z4938 u87 87),Z309,Z309⟩,⟨(R Z1410 u92 92),Z6220,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2506 113),Z3373⟩,⟨⟨(R u107 Z545 107),(R Z5082 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1768,Z6722,Z1768,Z1768⟩,(R u49 Z2682 49),Z3763⟩,⟨⟨Z930,(R Z5226 u87 87),Z930,Z930⟩,⟨Z1994,Z7270,Z1994,Z1994⟩,Z2959,(R (R Z4132 u22 22) u78 78)⟩⟩,⟨⟨⟨Z165,Z4776,Z165,Z165⟩,⟨Z1284,Z5960,Z1284,Z1284⟩,(R u48 (R u43 Z2249 43) 48),Z3206⟩,⟨⟨Z354,(R Z4976 u87 87),Z354,Z354⟩,⟨(R u93 Z1507 93),Z6372,(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u49 Z2525 49),Z3500⟩,⟨⟨(R Z615 u92 92),(R (R Z5107 u78 78) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1851,Z6849,Z1851,Z1851⟩,Z2768,Z3829⟩,⟨⟨Z989,Z5256,Z989,Z989⟩,⟨Z2050,Z7492,Z2050,Z2050⟩,Z2990,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4592,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1039 u92 92),(R Z5333 u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z2096 u112 112) u120 120),Z7597,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z226 65),Z4876,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1338,Z6052,Z1338,Z1338⟩,(R u109 Z2322 109),(R u48 Z3267 48)⟩,⟨⟨Z406,Z5036,Z406,Z406⟩,⟨(R u96 Z1560 96),Z6572,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2602 113),Z3598⟩,⟨⟨Z776,(R Z5180 u78 78),Z776,Z776⟩,⟨Z1890,(R Z6992 u92 92),Z1890,Z1890⟩,(R (R Z2835 u87 87) u120 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1134 88),(R Z5435 u22 22),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2203,(R Z7738 u92 92),Z2203,Z2203⟩,(R Z3103 u92 92)⟩,⟨⟨Z276,(R Z4922 u22 22),Z276,Z276⟩,⟨Z1369,Z6120,Z1369,Z1369⟩,(R u109 Z2360 109),Z3324⟩,⟨⟨Z500,(R Z5065 u78 78),Z500,Z500⟩,⟨(R u96 (R u88 Z1653 88) 96),Z6628,(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,Z2663,Z3686⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5208 u22 22) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1980,Z7142,Z1980,Z1980⟩,(R u56 (R Z2865 u24 24) 56),Z4076⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4760 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1173 u24 24),(R Z5565 u87 87),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u107 Z2234 107),Z7788,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3176⟩,⟨⟨Z323,Z4949,Z323,Z323⟩,⟨Z1421,Z6314,Z1421,Z1421⟩,(R u113 Z2511 113),Z3382⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5088 u22 22) u78 78) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1781,Z6755,Z1781,Z1781⟩,(R u113 Z2712 113),Z3797⟩,⟨⟨Z934,(R Z5233 u87 87),Z934,Z934⟩,⟨(R Z2017 u47 47),Z7410,(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2970,(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z178,Z4782,Z178,Z178⟩,⟨(R u93 Z1293 93),Z5980,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u107 Z2272 107),Z3210⟩,⟨⟨Z360,Z4985,Z360,Z360⟩,⟨(R u93 Z1516 93),Z6400,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u49 Z2529 49),Z3521⟩,⟨⟨(R u109 Z659 109),(R (R Z5113 u78 78) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1862,Z6853,Z1862,Z1862⟩,Z2780,Z3843⟩,⟨⟨Z997,Z5283,Z997,Z997⟩,⟨(R u56 Z2055 56),(R Z7523 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2994,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4246,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1005,Z5295,Z1005,Z1005⟩,⟨(R u56 Z2061 56),Z7532,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u43 Z3005 43)⟩,⟨⟨Z186,(R (R Z4799 u22 22) u87 87),Z186,Z186⟩,⟨Z1310,Z6005,Z1310,Z1310⟩,(R u45 Z2300 45),(R Z3236 u47 47)⟩,⟨⟨Z380,Z4996,Z380,Z380⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),Z6436,(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,(R u113 Z2550 113),Z3553⟩,⟨⟨(R u16 Z683 16),(R Z5132 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1876,Z6869,Z1876,Z1876⟩,Z2785,Z3858⟩⟩,⟨⟨⟨Z35,Z4644,Z35,Z35⟩,⟨(R Z1068 u29 29),Z5396,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7604,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3070⟩,⟨⟨(R u65 Z237 65),(R Z4905 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1351,Z6070,Z1351,Z1351⟩,(R u109 Z2327 109),(R u48 Z3276 48)⟩,⟨⟨Z455,Z5045,Z455,Z455⟩,⟨Z1592,Z6586,Z1592,Z1592⟩,(R u113 Z2613 113),Z3620⟩,⟨⟨(R u16 Z788 16),(R Z5192 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u109 Z1930 109),Z7005,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u56 Z2841 56),Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4745,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,(R Z5478 u22 22),Z1160,Z1160⟩,⟨(R u43 Z2213 43),(R Z7762 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z295 u78 78),Z4929,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1397,Z6148,Z1397,Z1397⟩,(R u109 (R u107 Z2420 107) 109),Z3341⟩,⟨⟨(R Z508 u78 78),(R Z5072 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6680,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2674,Z3719⟩,⟨⟨Z907,(R Z5215 u22 22),Z907,Z907⟩,⟨Z1985,(R Z7255 u92 92),Z1985,Z1985⟩,(R u113 Z2928 113),Z4100⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4767 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u88 (R Z1250 u87 87) 88) u120 120),Z5650,(R (R u88 (R Z1250 u87 87) 88) u120 120),(R (R u88 (R Z1250 u87 87) 88) u120 120)⟩,⟨(R u107 Z2239 107),Z7796,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3184⟩,⟨⟨Z335,(R Z4957 u22 22),Z335,Z335⟩,⟨(R Z1436 u32 32),Z6332,(R Z1436 u32 32),(R Z1436 u32 32)⟩,(R u113 Z2517 113),Z3458⟩,⟨⟨(R u16 Z576 16),(R (R Z5095 u22 22) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u107 Z1819 107),Z6805,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2720 113),Z3814⟩,⟨⟨Z971,Z5241,Z971,Z971⟩,⟨Z2038,(R Z7451 u92 92),Z2038,Z2038⟩,Z2979,(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4366 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1021 88),Z5301,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u56 (R u48 Z2066 48) 56),Z7536,(R u56 (R u48 Z2066 48) 56),(R u56 (R u48 Z2066 48) 56)⟩,(R u107 Z3031 107)⟩,⟨⟨Z192,(R Z4819 u87 87),Z192,Z192⟩,⟨Z1316,Z6016,Z1316,Z1316⟩,(R u109 Z2314 109),Z3260⟩,⟨⟨Z386,Z5022,Z386,Z386⟩,⟨(R u96 (R u93 Z1546 93) 96),(R Z6536 u92 92),(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,(R u113 Z2554 113),Z3575⟩,⟨⟨(R u16 Z732 16),(R Z5159 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1882,Z6873,Z1882,Z1882⟩,(R u56 Z2796 56),Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4728,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1122 88),Z5416,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2155,Z7703,Z2155,Z2155⟩,Z3077⟩,⟨⟨Z262,(R Z4909 u78 78),Z262,Z262⟩,⟨(R Z1356 u92 92),Z6084,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u48 (R u45 Z2331 45) 48),(R u96 Z3294 96)⟩,⟨⟨Z483,Z5056,Z483,Z483⟩,⟨(R u96 Z1604 96),Z6596,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2626,Z3637⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5196,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1955,Z7086,Z1955,Z1955⟩,(R u56 Z2846 56),Z3982⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4751 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,(R Z5506 u22 22),Z1164,Z1164⟩,⟨(R u107 Z2226 107),Z7778,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z299 u78 78),Z4935,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1407 u92 92),Z6164,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2495 49),Z3357⟩,⟨⟨(R u43 Z522 43),(R Z5079 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1754,Z6700,Z1754,Z1754⟩,(R Z2679 u120 120),Z3760⟩,⟨⟨Z924,(R Z5221 u22 22),Z924,Z924⟩,⟨Z1991,Z7263,Z1991,Z1991⟩,Z2946,(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z162,Z4771,Z162,Z162⟩,⟨Z1278,Z5789,Z1278,Z1278⟩,⟨(R u43 Z2245 43),Z7852,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3198⟩,⟨⟨(R Z351 u87 87),(R Z4967 u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1497 93),Z6352,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2522,Z3495⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5101 u22 22) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1840,Z6833,Z1840,Z1840⟩,Z2734,Z3823⟩,⟨⟨(R Z985 u87 87),Z5249,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2047,Z7458,Z2047,Z2047⟩,Z2985,(R Z4196 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4448,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1028 88),(R Z5319 u22 22),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2079,Z7543,Z2079,Z2079⟩,(R u107 Z3041 107)⟩,⟨⟨(R u1 Z200 1),Z4841,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1322,Z6036,Z1322,Z1322⟩,(R u109 Z2319 109),Z3264⟩,⟨⟨(R u88 Z395 88),Z5030,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1552 93),(R Z6556 u92 92),(R u93 Z1552 93),(R u93 Z1552 93)⟩,(R u113 Z2558 113),Z3583⟩,⟨⟨(R Z773 u80 80),(R Z5172 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1887,Z6916,Z1887,Z1887⟩,Z2827,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,(R (R Z5424 u22 22) u87 87),Z1131,Z1131⟩,⟨Z2178,(R Z7735 u92 92),Z2178,Z2178⟩,(R Z3100 u92 92)⟩,⟨⟨(R Z271 u22 22),(R Z4919 u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1362,Z6100,Z1362,Z1362⟩,(R u45 Z2336 45),Z3318⟩,⟨⟨Z489,(R Z5060 u78 78),Z489,Z489⟩,⟨(R u93 Z1611 93),Z6616,(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u56 Z2647 56),Z3680⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5205,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1962,Z7139,Z1962,Z1962⟩,(R u56 Z2854 56),Z4056⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4755 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,(R Z5525 u87 87),Z1168,Z1168⟩,⟨(R u107 Z2230 107),Z7784,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3169⟩,⟨⟨Z310,Z4939,Z310,Z310⟩,⟨(R Z1411 u92 92),Z6296,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2507 113),Z3375⟩,⟨⟨(R u107 Z547 107),(R Z5085 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1771,Z6725,Z1771,Z1771⟩,(R u49 Z2688 49),Z3765⟩,⟨⟨Z931,(R Z5227 u87 87),Z931,Z931⟩,⟨Z1995,Z7291,Z1995,Z1995⟩,Z2962,(R (R Z4136 u78 78) u87 87)⟩⟩,⟨⟨⟨Z172,Z4777,Z172,Z172⟩,⟨(R u93 Z1286 93),Z5964,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u43 Z2252 43),Z3207⟩,⟨⟨(R u16 Z355 16),(R Z4978 u87 87),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1513 93),Z6384,(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u49 Z2526 49),Z3501⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5108 u78 78) u87 87),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1853,Z6850,Z1853,Z1853⟩,Z2769,Z3830⟩,⟨⟨Z991,Z5257,Z991,Z991⟩,⟨(R u48 Z2051 48),(R Z7512 u92 92),(R u48 Z2051 48),(R u48 Z2051 48)⟩,Z2991,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R Z5338 u87 87),Z1042,Z1042⟩,⟨(R (R Z2099 u112 112) u120 120),Z7599,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z3047⟩,⟨⟨(R u65 Z227 65),Z4901,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,Z6060,Z1341,Z1341⟩,(R u109 Z2323 109),(R u56 Z3269 56)⟩,⟨⟨(R u1 Z414 1),Z5039,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1572,Z6574,Z1572,Z1572⟩,(R u113 Z2603 113),Z3599⟩,⟨⟨(R u16 Z779 16),(R Z5181 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u45 Z1892 45),(R Z6999 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2836 u87 87) u120 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1137 88),(R Z5441 u22 22),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2204,(R Z7739 u92 92),Z2204,Z2204⟩,(R Z3104 u92 92)⟩,⟨⟨Z277,(R Z4923 u87 87),Z277,Z277⟩,⟨Z1383,(R Z6132 u92 92),Z1383,Z1383⟩,(R u109 Z2361 109),Z3326⟩,⟨⟨Z501,(R Z5066 u78 78),Z501,Z501⟩,⟨(R u96 (R u88 Z1660 88) 96),Z6640,(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,Z2664,Z3708⟩,⟨⟨Z883,(R Z5209 u22 22),Z883,Z883⟩,⟨Z1981,Z7144,Z1981,Z1981⟩,(R u56 (R Z2866 u24 24) 56),Z4088⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4761 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 (R u88 Z1238 88) 96),(R Z5571 u87 87),(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨(R u107 Z2235 107),Z7790,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3179⟩,⟨⟨Z328,Z4951,Z328,Z328⟩,⟨Z1422,Z6316,Z1422,Z1422⟩,(R u113 Z2512 113),Z3388⟩,⟨⟨(R u107 Z556 107),(R (R Z5089 u22 22) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1782,Z6758,Z1782,Z1782⟩,(R u113 Z2713 113),Z3799⟩,⟨⟨Z941,(R Z5234 u87 87),Z941,Z941⟩,⟨(R Z2018 u47 47),(R Z7434 u92 92),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2972,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z180,Z4783,Z180,Z180⟩,⟨Z1304,(R Z5992 u92 92),Z1304,Z1304⟩,(R u107 Z2276 107),Z3211⟩,⟨⟨(R u16 Z364 16),Z4988,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1517 93),(R Z6412 u92 92),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u49 Z2530 49),Z3522⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5114 u78 78) u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1869,Z6855,Z1869,Z1869⟩,(R Z2781 u120 120),Z3845⟩,⟨⟨Z998,Z5284,Z998,Z998⟩,⟨(R u56 (R u48 Z2057 48) 56),(R Z7526 u92 92),(R u56 (R u48 Z2057 48) 56),(R u56 (R u48 Z2057 48) 56)⟩,Z2995,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4248,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1009,Z5296,Z1009,Z1009⟩,⟨(R u56 (R u48 Z2063 48) 56),Z7533,(R u56 (R u48 Z2063 48) 56),(R u56 (R u48 Z2063 48) 56)⟩,(R u43 Z3009 43)⟩,⟨⟨Z187,(R Z4810 u22 22),Z187,Z187⟩,⟨Z1311,Z6006,Z1311,Z1311⟩,(R u45 Z2309 45),Z3252⟩,⟨⟨(R u88 Z382 88),Z4999,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),Z6440,(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,(R u113 Z2551 113),Z3555⟩,⟨⟨(R u16 Z685 16),(R Z5136 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1879,Z6870,Z1879,Z1879⟩,(R Z2786 u120 120),Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4648,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z5401,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7688 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3073⟩,⟨⟨(R u65 Z239 65),(R (R Z4906 u22 22) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,Z6072,Z1353,Z1353⟩,(R u109 Z2328 109),(R u56 (R u48 Z3278 48) 56)⟩,⟨⟨Z459,Z5046,Z459,Z459⟩,⟨(R u96 (R u93 Z1599 93) 96),Z6588,(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,(R u113 Z2614 113),Z3632⟩,⟨⟨(R u48 (R u16 Z790 16) 48),(R Z5193 u22 22),(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨(R u109 Z1931 109),Z7006,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2842 56),Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4748,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1161,(R Z5485 u22 22),Z1161,Z1161⟩,⟨(R u43 Z2214 43),Z7775,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z296,Z4930,Z296,Z296⟩,⟨Z1398,Z6152,Z1398,Z1398⟩,(R u109 (R u107 Z2421 107) 109),Z3351⟩,⟨⟨(R Z510 u78 78),(R (R Z5073 u22 22) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6688,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2675 u120 120),Z3756⟩,⟨⟨(R Z908 u22 22),(R Z5216 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1986,Z7258,Z1986,Z1986⟩,(R u113 Z2934 113),Z4112⟩⟩,⟨⟨⟨Z139,Z4768,Z139,Z139⟩,⟨Z1254,Z5652,Z1254,Z1254⟩,⟨(R u107 Z2240 107),Z7805,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3189⟩,⟨⟨(R Z347 u87 87),(R Z4963 u22 22),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1437,Z6336,Z1437,Z1437⟩,(R u113 Z2518 113),Z3488⟩,⟨⟨(R u16 Z577 16),(R (R Z5096 u22 22) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u107 Z1827 107),Z6809,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2725 113),Z3816⟩,⟨⟨Z982,Z5244,Z982,Z982⟩,⟨Z2043,Z7455,Z2043,Z2043⟩,Z2982,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4376 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1022 88),Z5310,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u56 Z2068 56),Z7538,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u107 Z3033 107)⟩,⟨⟨Z193,(R Z4823 u87 87),Z193,Z193⟩,⟨Z1318,Z6020,Z1318,Z1318⟩,(R u109 Z2315 109),Z3261⟩,⟨⟨(R u88 Z389 88),Z5026,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u96 (R u93 Z1547 93) 96),(R Z6540 u92 92),(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,(R u113 Z2555 113),Z3579⟩,⟨⟨Z764,(R Z5162 u78 78),Z764,Z764⟩,⟨Z1884,Z6892,Z1884,Z1884⟩,(R u56 Z2797 56),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4732,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1124 88),Z5417,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2175,Z7704,Z2175,Z2175⟩,Z3078⟩,⟨⟨(R Z268 u22 22),(R Z4913 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1359 u92 92),Z6088,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u48 (R u45 Z2332 45) 48),(R u96 Z3297 96)⟩,⟨⟨Z484,(R Z5057 u78 78),Z484,Z484⟩,⟨(R u96 Z1605 96),Z6598,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2628,Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5199,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1956,Z7098,Z1956,Z1956⟩,(R u56 Z2848 56),Z3984⟩⟩,⟨⟨⟨Z87,(R Z4752 u78 78),Z87,Z87⟩,⟨Z1165,(R Z5507 u22 22),Z1165,Z1165⟩,⟨(R u107 Z2227 107),Z7781,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z300,Z4936,Z300,Z300⟩,⟨(R Z1408 u92 92),Z6168,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2499 49),Z3359⟩,⟨⟨(R u43 Z531 43),(R Z5080 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1755,Z6708,Z1755,Z1755⟩,(R Z2680 u120 120),Z3761⟩,⟨⟨Z926,(R Z5222 u87 87),Z926,Z926⟩,⟨Z1992,Z7264,Z1992,Z1992⟩,Z2956,(R Z4128 u78 78)⟩⟩,⟨⟨⟨Z163,Z4772,Z163,Z163⟩,⟨(R u93 Z1281 93),Z5872,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u48 (R u43 Z2247 43) 48),Z3201⟩,⟨⟨(R Z352 u87 87),(R Z4972 u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1503 93),(R Z6364 u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u49 Z2523 49),Z3496⟩,⟨⟨(R Z613 u80 80),(R (R Z5102 u78 78) u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1849,(R Z6839 u92 92),Z1849,Z1849⟩,(R u56 Z2748 56),Z3826⟩,⟨⟨Z986,Z5251,Z986,Z986⟩,⟨Z2048,Z7459,Z2048,Z2048⟩,Z2987,(R Z4200 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4464,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R Z5324 u22 22),Z1031,Z1031⟩,⟨Z2082,Z7545,Z2082,Z2082⟩,(R u107 Z3042 107)⟩,⟨⟨(R u1 Z206 1),Z4868,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1323,Z6044,Z1323,Z1323⟩,(R u109 Z2320 109),Z3265⟩,⟨⟨(R u88 Z398 88),Z5033,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u93 Z1554 93),(R Z6560 u92 92),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u49 Z2579 49),Z3585⟩,⟨⟨(R Z774 u80 80),(R Z5175 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1888,Z6950,Z1888,Z1888⟩,Z2830,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4736 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1132 88),(R (R Z5429 u22 22) u87 87),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2201,(R Z7736 u92 92),Z2201,Z2201⟩,(R Z3101 u92 92)⟩,⟨⟨(R Z272 u22 22),(R Z4920 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1365,Z6112,Z1365,Z1365⟩,(R u45 Z2337 45),Z3320⟩,⟨⟨Z495,(R Z5061 u78 78),Z495,Z495⟩,⟨(R u93 Z1614 93),Z6620,(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2652,Z3683⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5206,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1970,Z7140,Z1970,Z1970⟩,(R u56 Z2857 56),(R Z4062 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4756 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1170 u24 24),(R Z5563 u87 87),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u107 Z2232 107),Z7786,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3171⟩,⟨⟨Z320,Z4945,Z320,Z320⟩,⟨Z1415,Z6300,Z1415,Z1415⟩,(R u113 Z2508 113),Z3378⟩,⟨⟨(R u107 Z548 107),(R Z5086 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1772,Z6739,Z1772,Z1772⟩,(R u49 Z2694 49),Z3767⟩,⟨⟨Z932,(R Z5228 u87 87),Z932,Z932⟩,⟨Z1996,(R Z7401 u92 92),Z1996,Z1996⟩,Z2965,(R Z4142 u78 78)⟩⟩,⟨⟨⟨Z175,Z4778,Z175,Z175⟩,⟨(R u93 Z1287 93),Z5972,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u107 Z2270 107),Z3208⟩,⟨⟨Z357,Z4979,Z357,Z357⟩,⟨(R u93 Z1514 93),Z6388,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u49 Z2527 49),Z3517⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5109 u78 78) u87 87),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1856,Z6851,Z1856,Z1856⟩,Z2777,Z3831⟩,⟨⟨Z992,Z5277,Z992,Z992⟩,⟨(R u56 Z2052 56),Z7513,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2992,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4600,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1063 u22 22) u29 29),(R Z5339 u87 87),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨(R (R Z2100 u112 112) u120 120),Z7600,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z3052⟩,⟨⟨(R u65 Z231 65),Z4902,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1342,(R Z6064 u92 92),Z1342,Z1342⟩,(R u109 Z2324 109),(R u48 Z3270 48)⟩,⟨⟨(R u65 Z437 65),Z5040,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1589,Z6580,Z1589,Z1589⟩,(R u113 Z2604 113),Z3601⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(R Z5182 u78 78),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨(R u109 Z1918 109),Z7002,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2837 u87 87) u120 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4742,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,(R Z5442 u22 22),Z1140,Z1140⟩,⟨Z2205,(R Z7740 u92 92),Z2205,Z2205⟩,(R u45 Z3108 45)⟩,⟨⟨Z286,Z4924,Z286,Z286⟩,⟨Z1384,Z6134,Z1384,Z1384⟩,(R u109 Z2363 109),Z3328⟩,⟨⟨Z505,(R Z5067 u78 78),Z505,Z505⟩,⟨(R u96 (R u88 Z1666 88) 96),Z6656,(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,Z2668,Z3710⟩,⟨⟨(R Z904 u22 22),(R Z5210 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1982,Z7165,Z1982,Z1982⟩,Z2893,Z4092⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4762 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1239 88),(R Z5584 u87 87),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u107 Z2236 107),Z7791,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3180⟩,⟨⟨Z330,(R (R Z4952 u22 22) u87 87),Z330,Z330⟩,⟨Z1423,Z6320,Z1423,Z1423⟩,(R u113 Z2513 113),Z3412⟩,⟨⟨(R u107 Z557 107),(R (R Z5090 u22 22) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u43 Z1789 43),Z6784,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2714 113),Z3810⟩,⟨⟨Z958,Z5235,Z958,Z958⟩,⟨(R Z2020 u47 47),Z7435,(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2973,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z182,(R Z4785 u87 87),Z182,Z182⟩,⟨Z1307,Z5994,Z1307,Z1307⟩,(R u107 Z2277 107),(R Z3232 u47 47)⟩,⟨⟨Z366,Z4989,Z366,Z366⟩,⟨(R u93 Z1518 93),Z6416,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u49 Z2531 49),Z3524⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5118 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1870,Z6857,Z1870,Z1870⟩,(R Z2782 u120 120),Z3847⟩,⟨⟨Z999,Z5286,Z999,Z999⟩,⟨(R u48 Z2058 48),(R Z7529 u92 92),(R u48 Z2058 48),(R u48 Z2058 48)⟩,Z2997,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4250,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1016 88),Z5297,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u48 Z2064 48),Z7534,(R u48 Z2064 48),(R u48 Z2064 48)⟩,(R u43 Z3018 43)⟩,⟨⟨Z188,(R Z4813 u87 87),Z188,Z188⟩,⟨Z1312,Z6008,Z1312,Z1312⟩,(R u45 Z2311 45),Z3255⟩,⟨⟨Z383,Z5000,Z383,Z383⟩,⟨(R (R Z1542 u29 29) u32 32),Z6448,(R (R Z1542 u29 29) u32 32),(R (R Z1542 u29 29) u32 32)⟩,(R u113 Z2552 113),Z3557⟩,⟨⟨Z688,(R Z5137 u78 78),Z688,Z688⟩,⟨Z1880,Z6871,Z1880,Z1880⟩,Z2787,Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4688,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z5402,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7695 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3074⟩,⟨⟨Z244,(R (R Z4907 u78 78) u87 87),Z244,Z244⟩,⟨(R Z1354 u92 92),Z6076,(R Z1354 u92 92),(R Z1354 u92 92)⟩,Z2329,(R u56 (R u48 Z3281 48) 56)⟩,⟨⟨Z472,Z5054,Z472,Z472⟩,⟨(R u96 (R u93 Z1601 93) 96),Z6590,(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,(R u113 Z2616 113),Z3633⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(R Z5194 u87 87),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1939,Z7008,Z1939,Z1939⟩,(R u56 Z2843 56),Z3976⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4749,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1162,(R Z5491 u22 22),Z1162,Z1162⟩,⟨(R u43 Z2222 43),Z7776,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z297 u78 78),Z4931,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1401,Z6156,Z1401,Z1401⟩,(R u48 (R u16 Z2455 16) 48),Z3352⟩,⟨⟨(R Z511 u78 78),(R (R Z5074 u78 78) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6692,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2676 u120 120),Z3758⟩,⟨⟨Z920,(R Z5219 u22 22),Z920,Z920⟩,⟨Z1988,Z7260,Z1988,Z1988⟩,(R u113 Z2937 113),Z4116⟩⟩,⟨⟨⟨Z141,(R Z4769 u22 22),Z141,Z141⟩,⟨(R Z1275 u29 29),Z5685,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2241 107),Z7810,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3195⟩,⟨⟨(R Z349 u87 87),(R Z4964 u22 22),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1439 u32 32),Z6340,(R Z1439 u32 32),(R Z1439 u32 32)⟩,(R u113 Z2520 113),Z3489⟩,⟨⟨Z579,(R (R Z5099 u22 22) u78 78),Z579,Z579⟩,⟨(R u107 Z1828 107),Z6811,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2726 113),Z3817⟩,⟨⟨(R Z983 u87 87),Z5245,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2044,Z7456,Z2044,Z2044⟩,Z2983,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4392 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,Z5311,Z1025,Z1025⟩,⟨(R u56 (R u48 Z2069 48) 56),Z7540,(R u56 (R u48 Z2069 48) 56),(R u56 (R u48 Z2069 48) 56)⟩,(R u107 Z3035 107)⟩,⟨⟨Z194,(R Z4825 u87 87),Z194,Z194⟩,⟨Z1319,Z6028,Z1319,Z1319⟩,(R u109 Z2316 109),Z3262⟩,⟨⟨(R u88 Z391 88),Z5027,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u96 (R u93 Z1549 93) 96),(R Z6548 u92 92),(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,(R u113 Z2556 113),Z3581⟩,⟨⟨Z767,(R Z5165 u78 78),Z767,Z767⟩,⟨Z1885,Z6908,Z1885,Z1885⟩,Z2807,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4733 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1125 88),(R (R Z5418 u22 22) u87 87),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2176,(R Z7733 u92 92),Z2176,Z2176⟩,Z3080⟩,⟨⟨Z269,(R Z4915 u78 78),Z269,Z269⟩,⟨Z1360,Z6092,Z1360,Z1360⟩,(R u48 (R u45 Z2333 45) 48),(R u96 Z3303 96)⟩,⟨⟨Z485,(R (R Z5058 u22 22) u78 78),Z485,Z485⟩,⟨(R u96 Z1608 96),Z6600,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u56 Z2645 56),Z3641⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5200,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1959,(R Z7128 u92 92),Z1959,Z1959⟩,(R u56 Z2851 56),(R Z3996 u87 87)⟩⟩,⟨⟨⟨Z88,(R (R Z4753 u22 22) u78 78),Z88,Z88⟩,⟨Z1166,(R Z5508 u22 22),Z1166,Z1166⟩,⟨(R u107 Z2228 107),Z7782,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z308,(R Z4937 u22 22),Z308,Z308⟩,⟨(R Z1409 u92 92),Z6204,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2505 49),Z3372⟩,⟨⟨(R u107 Z542 107),(R Z5081 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1756,Z6712,Z1756,Z1756⟩,Z2681,Z3762⟩,⟨⟨Z927,(R Z5223 u87 87),Z927,Z927⟩,⟨Z1993,Z7269,Z1993,Z1993⟩,Z2958,(R (R Z4130 u22 22) u78 78)⟩⟩,⟨⟨⟨Z164,Z4775,Z164,Z164⟩,⟨Z1283,Z5956,Z1283,Z1283⟩,(R u48 (R u43 Z2248 43) 48),Z3202⟩,⟨⟨Z353,(R Z4973 u87 87),Z353,Z353⟩,⟨(R u93 Z1506 93),Z6368,(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u49 Z2524 49),Z3498⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5103 u78 78) u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1850,(R Z6842 u92 92),Z1850,Z1850⟩,(R Z2759 u22 22),Z3828⟩,⟨⟨(R Z988 u87 87),Z5255,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2049,Z7460,Z2049,Z2049⟩,Z2988,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4484,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1034 88),(R Z5328 u87 87),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2088,(R Z7588 u92 92),Z2088,Z2088⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z221 65),Z4869,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1325,Z6048,Z1325,Z1325⟩,(R u109 Z2321 109),(R u56 Z3266 56)⟩,⟨⟨(R Z401 u80 80),Z5035,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u96 Z1558 96),(R Z6568 u92 92),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u49 Z2588 49),Z3586⟩,⟨⟨(R Z775 u80 80),(R Z5177 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1889,Z6962,Z1889,Z1889⟩,(R Z2834 u120 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4737 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1133 88),(R (R Z5430 u22 22) u87 87),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2202,(R Z7737 u92 92),Z2202,Z2202⟩,(R Z3102 u92 92)⟩,⟨⟨(R Z273 u22 22),Z4921,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1368,Z6116,Z1368,Z1368⟩,(R u45 Z2339 45),Z3322⟩,⟨⟨Z499,(R Z5064 u78 78),Z499,Z499⟩,⟨Z1617,Z6624,Z1617,Z1617⟩,Z2662,Z3684⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5207,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1972,Z7141,Z1972,Z1972⟩,(R u56 (R Z2864 u24 24) 56),(R Z4068 u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4759 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1171 u24 24),(R Z5564 u87 87),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u107 Z2233 107),Z7787,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3173⟩,⟨⟨Z322,Z4946,Z322,Z322⟩,⟨Z1417,(R Z6312 u92 92),Z1417,Z1417⟩,(R u113 Z2509 113),Z3380⟩,⟨⟨(R u107 Z551 107),(R Z5087 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1780,Z6742,Z1780,Z1780⟩,(R u113 Z2708 113),Z3794⟩,⟨⟨Z933,(R Z5232 u87 87),Z933,Z933⟩,⟨Z2006,Z7402,Z2006,Z2006⟩,Z2968,(R Z4144 u78 78)⟩⟩,⟨⟨⟨Z176,Z4781,Z176,Z176⟩,⟨(R u93 Z1292 93),Z5976,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u107 Z2271 107),Z3209⟩,⟨⟨(R u16 Z358 16),Z4984,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1515 93),Z6392,(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u49 Z2528 49),Z3519⟩,⟨⟨(R u109 Z657 109),(R (R Z5112 u78 78) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1858,Z6852,Z1858,Z1858⟩,Z2778,Z3842⟩,⟨⟨Z993,Z5282,Z993,Z993⟩,⟨(R u48 Z2054 48),(R Z7522 u92 92),(R u48 Z2054 48),(R u48 Z2054 48)⟩,Z2993,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1065 u22 22),Z5362,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R (R Z2101 u112 112) u120 120),Z7601,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z3065⟩,⟨⟨(R u65 Z232 65),Z4903,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,Z6066,Z1343,Z1343⟩,(R u109 Z2325 109),(R u56 (R u48 Z3272 48) 56)⟩,⟨⟨(R u65 Z440 65),Z5041,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1590,Z6582,Z1590,Z1590⟩,(R u113 Z2605 113),Z3602⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z5190 u78 78),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨(R u109 Z1924 109),Z7003,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2838 u87 87) u120 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4743,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,(R Z5446 u22 22),Z1146,Z1146⟩,⟨Z2206,(R Z7746 u92 92),Z2206,Z2206⟩,(R u109 Z3134 109)⟩,⟨⟨Z289,Z4925,Z289,Z289⟩,⟨Z1385,Z6136,Z1385,Z1385⟩,(R (R Z2381 u78 78) u112 112),Z3333⟩,⟨⟨(R Z506 u78 78),(R Z5070 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),Z6672,(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,Z2669,Z3715⟩,⟨⟨(R Z905 u22 22),(R Z5213 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1983,Z7213,Z1983,Z1983⟩,(R u49 Z2898 49),Z4096⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4765 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 (R u88 Z1241 88) 96),(R Z5585 u87 87),(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u107 Z2237 107),Z7793,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3181⟩,⟨⟨Z331,(R Z4953 u22 22),Z331,Z331⟩,⟨Z1428,Z6324,Z1428,Z1428⟩,(R u113 Z2515 113),Z3413⟩,⟨⟨(R u107 Z558 107),(R (R Z5093 u22 22) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1815 107),Z6797,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2718 113),Z3811⟩,⟨⟨Z959,Z5238,Z959,Z959⟩,⟨(R Z2021 u47 47),Z7442,(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2976,(R Z4180 u78 78)⟩⟩,⟨⟨⟨Z184,Z4792,Z184,Z184⟩,⟨Z1308,Z5996,Z1308,Z1308⟩,(R u107 Z2278 107),(R Z3234 u47 47)⟩,⟨⟨(R u16 Z368 16),Z4994,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1519,Z6420,Z1519,Z1519⟩,(R u49 Z2532 49),Z3536⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5121 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1873,Z6863,Z1873,Z1873⟩,(R Z2783 u120 120),Z3848⟩,⟨⟨Z1003,Z5289,Z1003,Z1003⟩,⟨(R u56 Z2059 56),(R Z7530 u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z2998,Z4242⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21285 ok21285)
