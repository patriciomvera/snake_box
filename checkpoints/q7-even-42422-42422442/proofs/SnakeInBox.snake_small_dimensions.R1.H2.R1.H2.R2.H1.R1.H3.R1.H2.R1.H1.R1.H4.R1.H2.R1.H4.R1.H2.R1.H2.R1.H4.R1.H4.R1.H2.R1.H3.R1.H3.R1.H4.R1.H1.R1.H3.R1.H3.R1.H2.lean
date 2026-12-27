import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s36248 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023726655) (lf 7674728330355460833316) (lf 57349)) (node (lf 303139) (lf 107214464090164) (lf 303139) (lf 303139)) (node (lf 8523341883) (lf 1144052852273938472) (lf 8523341883) (lf 8523341883)) (node (lf 138553297895628) (lf 936823494652559368) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 79791760533807327459983364) (lf 3424537) (lf 7010609521500759752752) (lf 79791760533807327459983364)) (node (lf 33538124898317) (lf 9371846788543219826704) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933166948361) (lf 116007603634184) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454227497) (lf 9445777875628221857800) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187857) (lf 3424585) (lf 9445831958406169002064) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 109955994943516) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532684431) (lf 950363984912433172) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 936856480001851404) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893331) (lf 3359103) (lf 10268893331) (lf 10268893331)) (node (lf 12282405017) (lf 1144030862041055260) (lf 12282405017) (lf 12282405017)) (node (lf 974937) (lf 1004407182319927344) (lf 974937) (lf 974937)) (node (lf 134706483601589) (lf 7010564470111323176980) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1335431) (lf 9408965512754617893054) (lf 9002803832771928522790) (lf 1335431)) (node (lf 99517413499013) (lf 131952334995552) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551833759) (lf 1080962874132398132) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 6936714436824497684488) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803498022609028) (lf 3162411) (lf 9445669811227397324848) (lf 900803498022609028)) (node (lf 12819243179) (lf 810731499300290584) (lf 12819243179) (lf 12819243179)) (node (lf 128107668906181) (lf 1044957718224109576) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 882786895388639244) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398541) (lf 3473751) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538661834789) (lf 1144008871808172060) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395977) (lf 950357388916310052) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 6936714440123032567822) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268876937) (lf 107212048171024) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550665754) (lf 810734800788160542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 1071972721737187378) (lf 1826967) (lf 1826967)) (node (lf 2023655) (lf 8560226080294565445652) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 9445831935316424818726) (lf 2483200005)) (node (lf 15503515783) (lf 79167521783824) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 1144016568389992506) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 6936741458422261956616) (lf 7852597349) (lf 7852597349))) (node (node (lf 42332338626565) (lf 3309875) (lf 9445777898717966041138) (lf 42332338626565)) (node (lf 16040583335) (lf 83569326489624) (lf 16040583335) (lf 16040583335)) (node (lf 13758980235) (lf 103359663538188) (lf 13758980235) (lf 13758980235)) (node (lf 16175161517) (lf 936839987327189004) (lf 16175161517) (lf 16175161517))) (node (node (lf 10134659219) (lf 3228003) (lf 10134659219) (lf 10134659219)) (node (lf 16443154611) (lf 1080963973643681820) (lf 16443154611) (lf 16443154611)) (node (lf 132505178595473) (lf 950352991003951142) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 7010609502809062080526) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4093878285) (lf 94568939094044) (lf 4093878285) (lf 4093878285)) (node (lf 9224227824150620029082) (lf 9371900839435329765406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761931) (lf 1099000917242314812) (lf 761931) (lf 761931)) (node (lf 1153056760913527000) (lf 6567806592340562624548) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 9445579735936314867754) (lf 10134560903)) (node (lf 10994736881380184383522) (lf 7600770206279531741200) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7822338331541218279556) (lf 1144026463994642508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 7010609499510527197192) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3277117) (lf 8781695117560772362300) (lf 87420906365067)) (node (lf 3288670225) (lf 774706000279355420) (lf 3288670225) (lf 3288670225)) (node (lf 14832738501) (lf 1004399483456716814) (lf 14832738501) (lf 14832738501)) (node (lf 1080992568731861164) (lf 1071953475719790604) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 117108257235091) (lf 3457393) (lf 117108257235091) (lf 117108257235091)) (node (lf 65425170161715) (lf 1135017065582231580) (lf 65425170161715) (lf 65425170161715)) (node (lf 1744981) (lf 950357389318963242) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 7231862348601457147924) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509813789) (lf 6442999836) (lf 6509813789) (lf 6509813789)) (node (lf 8389107757) (lf 954873077803057192) (lf 8389107757) (lf 8389107757)) (node (lf 2056347) (lf 1098994321514725456) (lf 2056347) (lf 2056347)) (node (lf 70926889558077) (lf 7674647265562168016932) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 90119) (lf 115457138711701987074490430) (lf 8781587017975575740452) (lf 90119)) (node (lf 1351843) (lf 1144021519950659638) (lf 1351843) (lf 1351843)) (node (lf 34638576148511) (lf 9297996777246626889772) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 6936615357632695353352) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605869320014209028) (lf 3178789) (lf 8781496952580097933360) (lf 79791760605869320014209028)) (node (lf 33538124849165) (lf 927820694518611984) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754491495030974873608) (lf 950350789967396872) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 108807456308923179341512744) (lf 747675606019325964) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 44531361898509) (lf 3359055) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213615283) (lf 6442778652) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125265038) (lf 1004417076045676564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718443) (lf 1071971067906097164) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546515) (lf 3473791) (lf 10671546515) (lf 10671546515)) (node (lf 12215287960) (lf 1135039055815114780) (lf 12215287960) (lf 12215287960)) (node (lf 974871) (lf 1044957720908464176) (lf 974871) (lf 974871)) (node (lf 16443547861) (lf 7010609506107596963860) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597579) (lf 8658083965) (lf 7231970444888118886438) (lf 1597579)) (node (lf 1026915284114751620) (lf 139648916504672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 516157) (lf 9371783759039157452854) (lf 516157) (lf 516157)) (node (lf 1876163) (lf 8560027915313891016712) (lf 1876163) (lf 1876163))) (node (node (lf 5033271307) (lf 3309867) (lf 9445831940813982957616) (lf 5033271307)) (node (lf 11879637135) (lf 918817891967795224) (lf 11879637135) (lf 11879637135)) (node (lf 119311039013001) (lf 1153044109281198088) (lf 119311039013001) (lf 119311039013001)) (node (lf 7181262891) (lf 765702099425329164) (lf 7181262891) (lf 7181262891))) (node (node (lf 97316511015049) (lf 3440987) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987412517) (lf 918833285130780700) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 950363985986175012) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926083956785) (lf 6936723447322287325198) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 972861642219094152) (lf 878301993096364056) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105016045559963) (lf 837756398552432670) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002143725928598) (lf 1153044112099770418) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783975) (lf 9445777882225291624468) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 8560081977201117233194) (lf 11074084997)) (node (lf 57727112241189) (lf 837748699420655632) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 8855355999663247949896) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 6567833598545164107784) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 3424565) (lf 7674701321951836094524) (lf 42334217805837)) (node (lf 1071961176731369638) (lf 819738701508034584) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1679437) (lf 122608297689100) (lf 1679437) (lf 1679437)) (node (lf 16980517093) (lf 846770192460890124) (lf 16980517093) (lf 16980517093))) (node (node (lf 12013756563) (lf 3211625) (lf 12013756563) (lf 12013756563)) (node (lf 12685058213) (lf 918836583665713180) (lf 12685058213) (lf 12685058213)) (node (lf 132505178546321) (lf 1004406082137194534) (lf 132505178546321) (lf 132505178546321)) (node (lf 17248952529) (lf 8781496933888400261134) (lf 17248952529) (lf 17248952529))) (node (node (lf 1302559) (lf 107214597963804) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 9298239963929923944478) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 1153044112770859068) (lf 1810643) (lf 1810643)) (node (lf 8523833403) (lf 8560054952304818077732) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208351879) (lf 3260685) (lf 9445615764733333897258) (lf 11208351879)) (node (lf 12550774955) (lf 1080943082922639376) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 1080977167783559246) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 8781496930589865377800) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956871) (lf 3440961) (lf 9445831947411052724284) (lf 9731956871)) (node (lf 11216124826914660876304) (lf 900806791724777500) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 61028197556239) (lf 950363984509779982) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 936846584397053964) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 3309941) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503480342) (lf 112156629106716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632900) (lf 1004407181917274154) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 64329148440629) (lf 9445471637450629873684) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 794655) (lf 138549404860444) (lf 794655) (lf 794655)) (node (lf 103916399665325) (lf 112156629106728) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321741) (lf 1099005866588143720) (lf 6510321741) (lf 6510321741)) (node (lf 17249050875) (lf 7010609514903689986084) (lf 17249050875) (lf 17249050875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358953199) (lf 9445777891021384646692) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 927851487487967304) (lf 1351717) (lf 1351717)) (node (lf 12819325111) (lf 1135001672419639340) (lf 12819325111) (lf 12819325111)) (node (lf 106390194929471084095537232) (lf 6493920521460625080328) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 84122371432581) (lf 3309861) (lf 9002866888664269963312) (lf 84122371432581)) (node (lf 11611234469) (lf 1080943082923098128) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 1004399483054063624) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 855761998686830604) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473615) (lf 3293521) (lf 3288473615) (lf 3288473615)) (node (lf 133602945163411) (lf 810742494416699420) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412365) (lf 1153037513016737812) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 1099005860212703244) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282159239) (lf 89619861569552) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 819741997224230942) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 1153044111965552688) (lf 1777863) (lf 1777863)) (node (lf 139104664461493) (lf 9002857866071852417044) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1089541) (lf 8658067569) (lf 9002857875967457067046) (lf 1089541)) (node (lf 56628540153895) (lf 1144052856904466556) (lf 56628540153895) (lf 56628540153895)) (node (lf 1056831) (lf 1135007169977778230) (lf 1056831) (lf 1056831)) (node (lf 1892547) (lf 6567788562548890320904) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3178801) (lf 9002857882564526833714) (lf 13624270987)) (node (lf 16040468623) (lf 1080947480969052184) (lf 16040468623) (lf 16040468623)) (node (lf 8560226109437932765320) (lf 122606552645644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925291) (lf 855774093314916364) (lf 1925291) (lf 1925291))) (node (node (lf 96766755192968) (lf 3408225) (lf 96766755192968) (lf 96766755192968)) (node (lf 64325524299797) (lf 1080962874132037660) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843385361) (lf 1004417077119418404) (lf 62127843385361) (lf 62127843385361)) (node (lf 111225898279995991730552880) (lf 6567833601843698991118) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10671579283) (lf 89620398997528) (lf 10671579283) (lf 10671579283)) (node (lf 138001394393267) (lf 900806793335734302) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288921) (lf 1004410481660166204) (lf 6510288921) (lf 6510288921)) (node (lf 2105591) (lf 6567788577942053109796) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 7674647268860702900266) (lf 13221798021)) (node (lf 26940786647049) (lf 954842291477118992) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115943859833552900) (lf 1135017065582428232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 8560081958509419560968) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136398098442) (lf 3408183) (lf 9445588753031174275132) (lf 81000834017453136398098442)) (node (lf 1071961176328683662) (lf 900803494800850968) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12249052440094493458500) (lf 130856044576780) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16980517037) (lf 1071950177184858124) (lf 16980517037) (lf 16980517037))) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154597) (lf 1080966172666970140) (lf 16443154597) (lf 16443154597)) (node (lf 1080978823360086160) (lf 950373881725190182) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132506789224625) (lf 8781587005880947834894) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 105014031999119) (lf 109964249595932) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107771) (lf 837768490630152232) (lf 8389107771) (lf 8389107771)) (node (lf 1827019) (lf 1098994320306765886) (lf 1827019) (lf 1827019)) (node (lf 16980598971) (lf 7231916400593078714404) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7305658333200028598407) (lf 3211535) (lf 9003056036550084984874) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 774698307187736592) (lf 15772115115) (lf 15772115115)) (node (lf 13490512007) (lf 1144030862041153620) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 8560145008904202862600) (lf 16577847527) (lf 16577847527))) (node (node (lf 13892722831) (lf 3547567) (lf 9445669818923978719294) (lf 13892722831)) (node (lf 132503030833297) (lf 86867861291036) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644900102929465358) (lf 950349691261059092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584177088541573198) (lf 882808885621522444) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 954862087250813074) (lf 3187075) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16577388723) (lf 954876376337989660) (lf 16577388723) (lf 16577388723)) (node (lf 134704738771093) (lf 1071972721200316458) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724904574675183108148) (lf 8560054943508725055508) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 237585) (lf 89620801650718) (lf 237585) (lf 237585)) (node (lf 103916332548268) (lf 1144027563506122792) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389369941) (lf 1153055659186454644) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719037) (lf 8781496945983028166692) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1335429) (lf 9445881521099734106302) (lf 9445498668943998795814) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 112163273048140) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325179) (lf 819754094670823476) (lf 17114325179) (lf 17114325179)) (node (lf 827459) (lf 6125057697579801018376) (lf 827459) (lf 827459))) (node (node (lf 684626317392527492) (lf 3227943) (lf 9002893910262034235440) (lf 684626317392527492)) (node (lf 12685025453) (lf 9372026932528314974224) (lf 12685025453) (lf 12685025453)) (node (lf 128106595147913) (lf 950367282642059272) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 1152999578522468364) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 26939175837705) (lf 3490133) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929043885775664726162) (lf 927836086473162780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434569) (lf 950352990869733412) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 6493920524759159963662) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573011789929414664) (lf 878304191582781456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 67624193450035) (lf 86867861372958) (lf 67624193450035) (lf 67624193450035)) (node (lf 2023635) (lf 1004407182454145074) (lf 2023635) (lf 2023635)) (node (lf 8523800691) (lf 9002866873271107174420) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4630585349) (lf 141304359002353) (lf 8560226090190170095654) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 8855121781696298680336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1056817) (lf 927843784262795322) (lf 1056817) (lf 1056817)) (node (lf 1990851) (lf 8560036922513145774088) (lf 1990851) (lf 1990851))) (node (node (lf 42332338626571) (lf 3162419) (lf 9445588747533616136242) (lf 42332338626571)) (node (lf 12819193999) (lf 7600770210677578252312) (lf 12819193999) (lf 12819193999)) (node (lf 5302231115) (lf 96762593673228) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 1071946878649925644) (lf 16846250155) (lf 16846250155))) (node (node (lf 936845489248256136) (lf 3514795) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11363716799950764670996) (lf 900819985864507420) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 132505178595533) (lf 1098994318561935396) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194321) (lf 7674638246268285353998) (lf 16175194321) (lf 16175194321))) (node (node (lf 12550627467) (lf 1144021517937393688) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 927828391100006430) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368537) (lf 1044957721713770556) (lf 14564368537) (lf 14564368537)) (node (lf 2007257) (lf 7674593222366639472676) (lf 2007257) (lf 2007257)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 7674692304856976687146) (lf 2617319431)) (node (lf 10920940892388331929636) (lf 1143993478645252112) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 117111478853765) (lf 8855365009061525962828) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876133) (lf 7010564463514253410312) (lf 1876133) (lf 1876133))) (node (node (lf 9961376916589078724614) (lf 3391803) (lf 8560226102284798001212) (lf 9961376916589078724614)) (node (lf 62125695672361) (lf 1080947480969609240) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027432139) (lf 950340894765252622) (lf 14027432139) (lf 14027432139)) (node (lf 15369609389) (lf 855780690384781324) (lf 15369609389) (lf 15369609389))) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 927851479636181020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745107) (lf 1098994318696153126) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 6493992585651732906004) (lf 7852679219) (lf 7852679219))) (node (node (lf 999903581552427150) (lf 116559171977244) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4094074925) (lf 100062001020968) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1153037516237963332) (lf 2056403) (lf 2056403)) (node (lf 16846315707) (lf 9445525689442251440164) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 22541666230281) (lf 3227925) (lf 6936777509209513541680) (lf 22541666230281)) (node (lf 33538393350187) (lf 6863008529720864587792) (lf 33538393350187) (lf 33538393350187)) (node (lf 8486430125394151096454) (lf 1144046255204073568) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 8781587002582412951560) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 3260741) (lf 9445804930211334963268) (lf 10671480967)) (node (lf 32439284424723) (lf 94560953106460) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405666967751) (lf 1004399483859370004) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 1098981670956531724) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691192343) (lf 3416479) (lf 3691192343) (lf 3691192343)) (node (lf 12282290327) (lf 1144027563506122780) (lf 12282290327) (lf 12282290327)) (node (lf 9003002018649834406036) (lf 950357389721616432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662549) (lf 7674638249566820237332) (lf 16443662549) (lf 16443662549))) (node (node (lf 6509764625) (lf 918841537910636588) (lf 6509764625) (lf 6509764625)) (node (lf 138551150149804) (lf 131948912312360) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389369885) (lf 792708304429219848) (lf 8389369885) (lf 8389369885)) (node (lf 16980549821) (lf 7674701308757696561188) (lf 16980549821) (lf 16980549821)))))) (node (node (node (node (node (lf 90117) (lf 115457138711704186634747998) (lf 8560172045895129923620) (lf 90117)) (node (lf 319523) (lf 100066497658934) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 810742497369554988) (lf 4228309023) (lf 4228309023)) (node (lf 794719) (lf 1044909887320064008) (lf 794719) (lf 794719))) (node (node (lf 79791760605864921497911300) (lf 3391773) (lf 7231970450385677025328) (lf 79791760605864921497911300)) (node (lf 33538393350181) (lf 7600977371862391160848) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259970569) (lf 950340894362599432) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 9445804897225986129928) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9346855575561) (lf 3244363) (lf 9445804950002544263272) (lf 9346855575561)) (node (lf 92487031319406406267060242) (lf 112155286634524) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125297862) (lf 1004407180440879124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114734831) (lf 1044942872669356044) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (node (lf 1499317) (lf 131948912312348) (lf 1499317) (lf 1499317)) (node (lf 729111) (lf 950367285326413872) (lf 729111) (lf 729111)) (node (lf 16980549861) (lf 7674647256766074994708) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597575) (lf 2105473) (lf 9445525690541763067942) (lf 1597575)) (node (lf 125906229502117) (lf 131954482479200) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 1135006070466150452) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 7010501413119470108680) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3195179) (lf 9003056039848619868208) (lf 1138699)) (node (lf 11879669903) (lf 819738698689249304) (lf 11879669903) (lf 11879669903)) (node (lf 119310502109321) (lf 1071972718918615048) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960523) (lf 936830091722391564) (lf 7449960523) (lf 7449960523))) (node (node (lf 3288473609) (lf 3490135) (lf 3288473609) (lf 3288473609)) (node (lf 33538661834773) (lf 819754091852234780) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843418185) (lf 1004400584444756004) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084153425) (lf 8781388847497343172622) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 119307280490633) (lf 1080953530431176720) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558541550600218) (lf 6863008537417445982238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 1098994319501459506) (lf 2023623) (lf 2023623)) (node (lf 2023607) (lf 9002947938064399990804) (lf 2023607) (lf 2023607)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 6936768498711723900970) (lf 4630683653)) (node (lf 1035927981061849222) (lf 774698303697944592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 9372026955618059157562) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 7674611221371986198536) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3326259) (lf 9445804920315730313266) (lf 24740957921293)) (node (lf 16040386703) (lf 774702705234247704) (lf 16040386703) (lf 16040386703)) (node (lf 15772278987) (lf 116011093688332) (lf 15772278987) (lf 15772278987)) (node (lf 16980467917) (lf 1153012772662198284) (lf 16980467917) (lf 16980467917))) (node (node (lf 10403094675) (lf 3309923) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 1135007169977434140) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178579145) (lf 1004399485067329574) (lf 132505178579145) (lf 132505178579145)) (node (lf 17248952553) (lf 7231970431693979353102) (lf 17248952553) (lf 17248952553))) (node (node (lf 33537050976269) (lf 98966985670684) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 1080950779504492574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007691) (lf 1153024867290472508) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 6936741473815424745508) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 3178765) (lf 9445588743135569625130) (lf 11208302727)) (node (lf 10994736873683535806474) (lf 711647912404434960) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8412634141899923931268) (lf 9372026965513663807564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 7231970428395444469768) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956875) (lf 3350935) (lf 9003056046445689634876) (lf 9731956875)) (node (lf 7583703081) (lf 810734797835190300) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989769924) (lf 950357387439915022) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1135039063197843628) (lf 1098975073886666764) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579116744491030) (lf 1144024264971190300) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 64327403610133) (lf 950362886877184042) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315699) (lf 7674584206371291693076) (lf 16846315699) (lf 16846315699))) (node (node (lf 253977) (lf 13087014940) (lf 253977) (lf 253977)) (node (lf 8389107741) (lf 109957605818408) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 1099000918584492112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020102025499227619420) (lf 8560090981101837107236) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 155655) (lf 115457101795695841518534718) (lf 9002947946860493013028) (lf 155655)) (node (lf 1368227) (lf 102265520914490) (lf 1368227) (lf 1368227)) (node (lf 69823216705591) (lf 8855355984270085161004) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089183) (lf 7010402333927667777544) (lf 2089183) (lf 2089183))) (node (node (lf 84122371432583) (lf 3195173) (lf 9002857881465015205936) (lf 84122371432583)) (node (lf 11068316686594672508964) (lf 8855364976076177129488) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 99135754527527676485877768) (lf 1004393985495842824) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282128667113555558440) (lf 765690004797243404) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1140973577) (lf 3408207) (lf 1140973577) (lf 1140973577)) (node (lf 133602810945683) (lf 131948911853596) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092016033906830) (lf 1044951121959649300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 1098992666072973324) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282159251) (lf 3506559) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1144046255204073500) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 1071972721602969648) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547829) (lf 7231970434992514236436) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335443) (lf 70927023743073) (lf 7674692302657953431590) (lf 1335443)) (node (lf 1026919682161262724) (lf 139651063988320) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8657559613) (lf 927841585239539766) (lf 8657559613) (lf 8657559613)) (node (lf 1876131) (lf 9445471630853560107016) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3326251) (lf 7010609522600271380530) (lf 2885804043)) (node (lf 16040468647) (lf 927825091356753944) (lf 16040468647) (lf 16040468647)) (node (lf 128107132035209) (lf 122605076070412) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958123) (lf 792723697592205324) (lf 1958123) (lf 1958123))) (node (node (lf 114908697059465) (lf 3490139) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412501) (lf 927840484519739420) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418129) (lf 1004407181514620964) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577380161132323209296) (lf 7674593210272011567118) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1269787) (lf 900827138058944536) (lf 1269787) (lf 1269787)) (node (lf 138001528627387) (lf 8855274911780210950174) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288981) (lf 950363987596787772) (lf 6510288981) (lf 6510288981)) (node (lf 17114783927) (lf 9445831925420820168724) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221568645) (lf 3260675) (lf 9002803834970951778346) (lf 13221568645)) (node (lf 26940786663433) (lf 900799095143366672) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042086981) (lf 927851480844189768) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 6936768480020026228744) (lf 6778560549) (lf 6778560549))) (node (node (lf 80999653353768227677749252) (lf 3506485) (lf 8560145037491505184828) (lf 80999653353768227677749252)) (node (lf 1071953479747289230) (lf 837753100017549336) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 42336231399437) (lf 116011630624780) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175112397) (lf 855777391849848844) (lf 16175112397) (lf 16175112397))) (node (node (lf 7748434236364146507923) (lf 3228009) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058197) (lf 927843783054671900) (lf 12685058197) (lf 12685058197)) (node (lf 1080978823360118984) (lf 950363986120392742) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17248952497) (lf 9002857862773317533710) (lf 17248952497) (lf 17248952497))) (node (node (lf 4228112399) (lf 102265520603164) (lf 4228112399) (lf 4228112399)) (node (lf 4094124085) (lf 9372026940224896368670) (lf 4094124085) (lf 4094124085)) (node (lf 1810635) (lf 1004410481794383934) (lf 1810635) (lf 1810635)) (node (lf 17114833147) (lf 8781415881189735350308) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355835527) (lf 3293453) (lf 8560226092389193351210) (lf 13355835527)) (node (lf 11611234443) (lf 1134986279256391696) (lf 11611234443) (lf 11611234443)) (node (lf 5302198343) (lf 9372026966613175435342) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 9002857859474782650376) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 3473729) (lf 9445615775728450175038) (lf 113809185431687)) (node (lf 11879686289) (lf 918821190502694940) (lf 11879686289) (lf 11879686289)) (node (lf 61028197523471) (lf 1044951121556996110) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 1044932977064558604) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 3342709) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292339) (lf 1080976068271767580) (lf 12819292339) (lf 12819292339)) (node (lf 102762089264516544363790356) (lf 950367284923760682) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 6936723450620822208532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946361873) (lf 138551552344092) (lf 1946361873) (lf 1946361873)) (node (lf 139100906021045) (lf 1144026463994478632) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389402717) (lf 1153049062921994344) (lf 8389402717) (lf 8389402717)) (node (lf 16980599029) (lf 7231970443788607258660) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1106053) (lf 141304358953151) (lf 9445804912619148918820) (lf 1106053)) (node (lf 29140078370853) (lf 1135017070347386952) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911309471) (lf 1144008871808598060) (lf 105015911309471) (lf 105015911309471)) (node (lf 843877) (lf 6936642379230459625480) (lf 843877) (lf 843877))) (node (node (lf 110510650499205) (lf 3326245) (lf 7674728336952530599984) (lf 110510650499205)) (node (lf 12684992683) (lf 1134986279256850448) (lf 12684992683) (lf 12684992683)) (node (lf 110514274869385) (lf 950362884595482632) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 936826793187459084) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957263) (lf 3391829) (lf 5435957263) (lf 5435957263)) (node (lf 133603213598867) (lf 819749693805658140) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434573) (lf 1153044110086504468) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017742) (lf 1153049056546455564) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6715326495144419672198) (lf 107212047613968) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33539064487963) (lf 837756396002148382) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023641) (lf 950362887414054962) (lf 2023641) (lf 2023641)) (node (lf 139104664330421) (lf 9445579723841686962196) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 872488965) (lf 8658067553) (lf 9445579733737291612198) (lf 872488965)) (node (lf 10846928731713944436742) (lf 684626310076760080) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 499761) (lf 1144014369366736950) (lf 499761) (lf 499761)) (node (lf 1990891) (lf 6936723444023752441864) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 3211569) (lf 9445579740334361378866) (lf 11476885643)) (node (lf 12819194023) (lf 1134990677302804504) (lf 12819194023) (lf 12819194023)) (node (lf 8560262138234951729288) (lf 116009617113100) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 882795691481792524) (lf 16846282987) (lf 16846282987))) (node (node (lf 114358941237384) (lf 3440993) (lf 114358941237384) (lf 114358941237384)) (node (lf 64324987297813) (lf 1135006070465789980) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 1044951123033391140) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161131920359472) (lf 6936768483318561112078) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10671579275) (lf 107212585041944) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276715) (lf 8855337962174994251806) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973286937) (lf 950373883201585212) (lf 5973286937) (lf 5973286937)) (node (lf 2023657) (lf 6936723459416915230756) (lf 2023657) (lf 2023657)))) (node (node (node (lf 882795696851320965) (lf 3326211) (lf 9445534699940041080874) (lf 882795696851320965)) (node (lf 57727649128485) (lf 79171279880208) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747322053) (lf 1144024264971386952) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 9002803816279254106120) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017453136196747268) (lf 3424567) (lf 7674728343549600366652) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 918817893310365720) (lf 1450033) (lf 1450033)) (node (lf 12248998395249496195084) (lf 134154579509260) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16174915757) (lf 1153014971685486604) (lf 16174915757) (lf 16174915757))) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154581) (lf 1135009369000722460) (lf 16443154581) (lf 16443154581)) (node (lf 1080978823225868432) (lf 1044951123167608870) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419117745) (lf 9445669792535699652622) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 999886538786652302) (lf 112161125400604) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 33539064504349) (lf 98962489376808) (lf 33539064504349) (lf 33539064504349)) (node (lf 2056415) (lf 1099000917376532542) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 7674638258362913259556) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1122313) (lf 3244303) (lf 9445777894319919530026) (lf 1122313)) (node (lf 8633913990596238000266) (lf 8855211853688846254096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 9372026969911710318676) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 3178821) (lf 9445831948510564352062) (lf 10671480971)) (node (lf 131953275011216) (lf 1080950779503951900) (lf 131953275011216) (lf 131953275011216)) (node (lf 100949364644900102929432590) (lf 950350790772703252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584177088541540430) (lf 936852081955274764) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819292327) (lf 113256140750876) (lf 12819292327) (lf 12819292327)) (node (lf 134704470204565) (lf 1098994318964588586) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 9445498659048394145812) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6509797393) (lf 107212987695134) (lf 6509797393) (lf 6509797393)) (node (lf 1135011022429913260) (lf 116554675683368) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6241820701) (lf 1153055659991761012) (lf 6241820701) (lf 6241820701)) (node (lf 17249050845) (lf 9002857874867945439268) (lf 17249050845) (lf 17249050845))))) (node (node (node (node (lf 1597573) (lf 9445881521099733975230) (lf 6936768496512700645414) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 113262784675918) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866527) (lf 837768493180338228) (lf 140200551866527) (lf 140200551866527)) (node (lf 876647) (lf 6272631650169745866760) (lf 876647) (lf 876647))) (node (node (lf 900799099506311300) (lf 3260711) (lf 9445615768031868780592) (lf 900799099506311300)) (node (lf 12684992677) (lf 711652306021744664) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013061) (lf 950373879711924232) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241481) (lf 738671705165299724) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361882121) (lf 3539285) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061900174174208146) (lf 954857684640038940) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62128917192783) (lf 1004396186398179364) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 7674512145478718750734) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84122774184073) (lf 79171279937552) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 1134993975837786142) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728663) (lf 950367285460631602) (lf 1728663) (lf 1728663)) (node (lf 8523800631) (lf 9445588731040941719572) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1409392645) (lf 17249067249) (lf 9445669805729839185958) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 9297843639466133225488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441222253663977520) (lf 954865382027067450) (lf 1441222253663977520) (lf 1441222253663977520)) (node (lf 1597603) (lf 9002758780282980319240) (lf 1597603) (lf 1597603))) (node (node (lf 24740957888523) (lf 3195187) (lf 8560226096787239862322) (lf 24740957888523)) (node (lf 16040583339) (lf 711652310450946072) (lf 16040583339) (lf 16040583339)) (node (lf 99740291179273090748661770) (lf 116010288283660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 1153011673150554124) (lf 15772246187) (lf 15772246187))) (node (node (lf 114361021636744) (lf 3539297) (lf 114361021636744) (lf 114361021636744)) (node (lf 12685058227) (lf 918834384642424860) (lf 12685058227) (lf 12685058227)) (node (lf 114912858316945) (lf 1099000915631702052) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194289) (lf 9002803819577788989454) (lf 16175194289) (lf 16175194289))) (node (node (lf 837756402512576650) (lf 89620801110044) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001260109995) (lf 8855364983772758523934) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777865) (lf 1071972722408276028) (lf 1777865) (lf 1777865)) (node (lf 2105577) (lf 8560036937906308562980) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1543626759) (lf 3211529) (lf 8560136020396645777450) (lf 1543626759)) (node (lf 10920940892388331913224) (lf 711647908646338576) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 125908377247941) (lf 954875277631717452) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 7674647250169005228040) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593089371192508422) (lf 3440955) (lf 8781587031169715273788) (lf 9961593089371192508422)) (node (lf 3288702993) (lf 1134990677303361560) (lf 3288702993) (lf 3288702993)) (node (lf 13758980293) (lf 950349690858405902) (lf 13758980293) (lf 13758980293)) (node (lf 16980222125) (lf 882802288551657484) (lf 16980222125) (lf 16980222125))) (node (node (lf 83418980840616371454885892) (lf 3375473) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 954873077803057180) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 1153037514224697382) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 6567779561946705330196) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140077751713934) (lf 116561319460892) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 1144014369366392872) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 1153044113307729988) (lf 1728667) (lf 1728667)) (node (lf 16846250171) (lf 6936777502612443775012) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 40134926016521) (lf 3277077) (lf 7674647272159237783600) (lf 40134926016521)) (node (lf 26941055131661) (lf 819734303461523472) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 1144052852273938528) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 9002947931467330224136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892706439) (lf 3293509) (lf 9003056057440805912656) (lf 13892706439)) (node (lf 92484965266054652776169490) (lf 98959536488476) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858267791) (lf 950357387842568212) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735783) (lf 1153024867290284044) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691175955) (lf 3441021) (lf 3691175955) (lf 3691175955)) (node (lf 16577388711) (lf 116554675683356) (lf 16577388711) (lf 16577388711)) (node (lf 9002984002601856041108) (lf 1004400585250062384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662517) (lf 8560081965106489327636) (lf 16443662517) (lf 16443662517))) (node (node (lf 794649) (lf 94568939520044) (lf 794649) (lf 794649)) (node (lf 1564735) (lf 138546787385384) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 846751500762972168) (lf 14832804045) (lf 14832804045)) (node (lf 16980353213) (lf 8560145024297365651492) (lf 16980353213) (lf 16980353213)))))) (node (node (node (node (node (lf 155653) (lf 115457138711704186634616894) (lf 9445615761434799013924) (lf 155653)) (node (lf 352291) (lf 107214598307894) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 819749696624312364) (lf 8523341879) (lf 8523341879)) (node (lf 778319) (lf 1152996279987568648) (lf 778319) (lf 778319))) (node (node (lf 79791760605869319544422404) (lf 3490077) (lf 7674692308155511570480) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 918813495263854608) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 950349690455752712) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 9445831918823750402056) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1140973581) (lf 3375437) (lf 9445831971600308535400) (lf 1140973581)) (node (lf 102816619602099) (lf 113254932480028) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191291231262545068174) (lf 950367283447365652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 1153029265336860684) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268893319) (lf 3408255) (lf 10268893319) (lf 10268893319)) (node (lf 1499289) (lf 138546787385372) (lf 1499289) (lf 1499289)) (node (lf 679959) (lf 950373882396278832) (lf 679959) (lf 679959)) (node (lf 16980549845) (lf 9002812830075578630164) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1204363) (lf 70927023841393) (lf 8560090982201348735014) (lf 1204363)) (node (lf 810742502000967812) (lf 138549404860512) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1144019321196298398) (lf 1144013269855109172) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925349) (lf 7231862342004387381256) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3244331) (lf 9445777897618454413360) (lf 1006739467)) (node (lf 16040468651) (lf 837753097467166744) (lf 16040468651) (lf 16040468651)) (node (lf 128106595131529) (lf 1098994316682887176) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 1044916484389896204) (lf 7449960491) (lf 7449960491))) (node (node (lf 5435957257) (lf 3359067) (lf 5435957257) (lf 5435957257)) (node (lf 64325524299827) (lf 837768490630152220) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535388905489) (lf 950362886474530852) (lf 44535388905489) (lf 44535388905489)) (node (lf 70926084153393) (lf 9445471634152094990350) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14563877013) (lf 89620398440472) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 819742000042917918) (lf 105016045559987) (lf 105016045559987)) (node (lf 1630359) (lf 1099000916571226162) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 9445669795834234535956) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630814725) (lf 3195139) (lf 7010555475006696325162) (lf 4630814725)) (node (lf 26940786663461) (lf 810727101253779472) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 7600977402648716738632) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 8560054936911655288840) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3375413) (lf 9445831941913494585394) (lf 42333143965709)) (node (lf 16040583311) (lf 8855211858086892765208) (lf 16040583311) (lf 16040583311)) (node (lf 13893197963) (lf 122608163454988) (lf 13893197963) (lf 13893197963)) (node (lf 16980467885) (lf 792726996127137804) (lf 16980467885) (lf 16980467885))) (node (node (lf 12013707411) (lf 3342691) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 1144014369366392860) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724066449) (lf 950357389050527782) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175145169) (lf 7674692289463813898254) (lf 16175145169) (lf 16175145169))) (node (node (lf 51129237020685) (lf 107214463729692) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224218816401005428890) (lf 1134993975838244894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608356753915930) (lf 1153037515701092412) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849851) (lf 7010528450110397169700) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 3195149) (lf 7674728333653995716650) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 8855148803294062952464) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670170696942895236) (lf 9372081008709192351820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 7674692286165279014920) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431691) (lf 3375425) (lf 9445777904215524180028) (lf 113809185431691)) (node (lf 62125695639569) (lf 819741997224149020) (lf 62125695639569) (lf 62125695639569)) (node (lf 1695823) (lf 950362884998135822) (lf 1695823) (lf 1695823)) (node (lf 1135035764260307116) (lf 1153018270220419084) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 99516071190661) (lf 3506545) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578662) (lf 927853678659469340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 64327672045589) (lf 1004406082405629994) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 8560027921910960783380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6509813785) (lf 131952334995484) (lf 6509813785) (lf 6509813785)) (node (lf 68723570810909) (lf 927853678659469352) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810525) (lf 1153044114113036368) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 9002812838871671652388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 155659) (lf 141304358985967) (lf 9445669804630327558180) (lf 155659)) (node (lf 1400995) (lf 107214866743354) (lf 1400995) (lf 1400995)) (node (lf 69823216705567) (lf 8855392013067104190508) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826975) (lf 7674485120582419595272) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499207) (lf 3227941) (lf 9445579739234849751088) (lf 110510650499207)) (node (lf 11068316686594672459788) (lf 9371873810140984098832) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 99135754527527676485861384) (lf 950352988990685192) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960348811304) (lf 792711602964119564) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 26939175854089) (lf 3457359) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816619585683) (lf 138546786926620) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 1071972719723921428) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1153035862406725644) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546503) (lf 3539327) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399027) (lf 1144052852273938460) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 1098994319367241776) (lf 1777875) (lf 1777875)) (node (lf 16443416757) (lf 7674692292762348781588) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597587) (lf 8658083953) (lf 8560136018197622521894) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1135039058432458864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516145) (lf 954863183003811894) (lf 516145) (lf 516145)) (node (lf 1925351) (lf 6272640657369000624136) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3391789) (lf 7674692309255023198258) (lf 5033517067)) (node (lf 12819243151) (lf 954846689523630104) (lf 12819243151) (lf 12819243151)) (node (lf 8560262142083443769540) (lf 116008409006092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056427) (lf 801730896981164044) (lf 2056427) (lf 2056427))) (node (node (lf 114910844559503) (lf 3318163) (lf 114910844559503) (lf 114910844559503)) (node (lf 33538661720085) (lf 954862082686615580) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192777) (lf 950367284521107492) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577380161132323209264) (lf 6936741461720796839950) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 3959660571) (lf 918841536568459288) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 9371783745845017919518) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 1004407183125233724) (lf 5973385289) (lf 5973385289)) (node (lf 16577781943) (lf 6272640672762163413028) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 9445525692740786323498) (lf 11074183301)) (node (lf 57727649128487) (lf 918813493921284112) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 8855365006862502707272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908965) (lf 7231916385199915925512) (lf 1908965) (lf 1908965))) (node (node (lf 81000833945388945089052676) (lf 3522869) (lf 8781505966376422457404) (lf 81000833945388945089052676)) (node (lf 1071961176731369614) (lf 9297996766251510611992) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535388872717) (lf 116012436029452) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175112365) (lf 936842186350477324) (lf 16175112365) (lf 16175112365))) (node (node (lf 1220629) (lf 3309929) (lf 1220629) (lf 1220629)) (node (lf 16443220149) (lf 954865381221548060) (lf 16443220149) (lf 16443220149)) (node (lf 941365585509941392) (lf 1004407181648838694) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16174948529) (lf 9445579720543152078862) (lf 16174948529) (lf 16174948529))) (node (node (lf 87421577519247) (lf 107214866432028) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094124077) (lf 94564442800168) (lf 4094124077) (lf 4094124077)) (node (lf 2056413) (lf 1044951124778221630) (lf 2056413) (lf 2056413)) (node (lf 16980599027) (lf 9445498667844487168036) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208417415) (lf 3326221) (lf 9002947950159027896362) (lf 11208417415)) (node (lf 15772000427) (lf 1143993478645350416) (lf 15772000427) (lf 15772000427)) (node (lf 13893181639) (lf 1080980466318442580) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 9445579717244617195528) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671497359) (lf 3506497) (lf 8560226103384309628990) (lf 10671497359)) (node (lf 16174686381) (lf 927828389891653660) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929465414) (lf 1098994317085540366) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584177088541573222) (lf 1153019369732063244) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 810731505810817156) (lf 3252619) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388647) (lf 1135019264605519900) (lf 12282388647) (lf 12282388647)) (node (lf 102762974726248130400632852) (lf 950373881993625642) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 64328208916533) (lf 6936741465019331723284) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 237593) (lf 139648916504604) (lf 237593) (lf 237593)) (node (lf 139100906021037) (lf 954876376337989672) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321693) (lf 1099009165123027054) (lf 6510321693) (lf 6510321693)) (node (lf 16980598973) (lf 7674692301558441803812) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 1138821) (lf 141304358887615) (lf 9445831934216913190948) (lf 1138821)) (node (lf 29139809902597) (lf 927853686511222860) (lf 29139809902597) (lf 29139809902597)) (node (lf 140200551866551) (lf 9298239971626505338924) (lf 140200551866551) (lf 140200551866551)) (node (lf 876645) (lf 7674512142180183867400) (lf 876645) (lf 876645))) (node (node (lf 110511187370117) (lf 3162407) (lf 8560172052492199690288) (lf 110511187370117)) (node (lf 103915728511141) (lf 1143993478645809168) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035271) (lf 950363984107126792) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 1044913185854963724) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 3424597) (lf 44533509398543) (lf 44533509398543)) (node (lf 6863008549520194945170) (lf 837764092583575580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523155985) (lf 950350791846445092) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974385) (lf 1153052355081388044) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 878288798419763216) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 927828389891735582) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 1004406082942500914) (lf 1777815) (lf 1777815)) (node (lf 9298262528114529304756) (lf 7674701299961603538964) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1409359877) (lf 8657969249) (lf 8560145025396877279270) (lf 1409359877)) (node (lf 10847144912192706764834) (lf 5829855753602429288464) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8657543217) (lf 9298059835337991585850) (lf 8657543217) (lf 8657543217)) (node (lf 1925315) (lf 7010510420318724866056) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3244337) (lf 7674701316454277955634) (lf 13624500363)) (node (lf 11476983951) (lf 1143997876691763224) (lf 11476983951) (lf 11476983951)) (node (lf 8560262142083443769480) (lf 116009885581324) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 936838887815544844) (lf 16040943819) (lf 16040943819))) (node (node (lf 936845489248256136) (lf 3473761) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11363464594523139899412) (lf 1144013269854748700) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 101553901283135817486237712) (lf 1044957720103157796) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194345) (lf 7010555459613533536270) (lf 16175194345) (lf 16175194345))) (node (node (lf 12550660251) (lf 1080971123154092056) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 918821191845249054) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 1004417078730031164) (lf 14564368585) (lf 14564368585)) (node (lf 2105589) (lf 7010510435711887654948) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1105927) (lf 3350935) (lf 7010609518202224869418) (lf 1105927)) (node (lf 57727112224777) (lf 1080943082922541072) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 9372081006510169096264) (lf 112713432342661) (lf 112713432342661)) (node (lf 2007269) (lf 9445525674049088651272) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017453136398098436) (lf 3506487) (lf 8560172059089269456956) (lf 81000834017453136398098436)) (node (lf 3288703017) (lf 927825092565123096) (lf 3288703017) (lf 3288703017)) (node (lf 12249052440094493458444) (lf 140751649374220) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980418765) (lf 801737494051029004) (lf 16980418765) (lf 16980418765))) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460757) (lf 1144016568389681180) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 1044957720237375526) (lf 1728595) (lf 1728595)) (node (lf 9445818464106941382832) (lf 9445777878926756741134) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 999903581552459926) (lf 112163272884252) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570860085) (lf 837769590141796392) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826971) (lf 950373883738456132) (lf 1826971) (lf 1826971)) (node (lf 17114816747) (lf 8560081973902582349860) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 40134925950983) (lf 3293455) (lf 9445804915917683802154) (lf 40134925950983)) (node (lf 1417261) (lf 810727104206766096) (lf 1417261) (lf 1417261)) (node (lf 13893165191) (lf 9372081013107238862932) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 9445615746041636225032) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 3195205) (lf 9002947964452679057476) (lf 113810124955787)) (node (lf 1466419) (lf 1134993975837704220) (lf 1466419) (lf 1466419)) (node (lf 114912858300615) (lf 950352989795991572) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735787) (lf 1044938474622779404) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087049461892) (lf 3375485) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819292311) (lf 1080977167783411740) (lf 12819292311) (lf 12819292311)) (node (lf 9003002018649834406084) (lf 1153037514493132842) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101521842143284) (lf 6936768486617095995412) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 794653) (lf 10939531304) (lf 794653) (lf 794653)) (node (lf 138551150198964) (lf 1080980466318344232) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389369933) (lf 639585914816921608) (lf 8389369933) (lf 8389369933)) (node (lf 17249050813) (lf 9445579732637779984420) (lf 17249050813) (lf 17249050813))))) (node (node (node (node (lf 1138823) (lf 9445881521099197104318) (lf 7674638259462424887334) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 116559172075604) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 9297996781644673400884) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 6493992579054663139336) (lf 942187) (lf 942187))) (node (node (lf 900803497552822404) (lf 3309863) (lf 8560226095687728234544) (lf 900803497552822404)) (node (lf 846773498580123812) (lf 83565568294936) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128107132035269) (lf 1004417075240370184) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 792714901499052044) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288473613) (lf 3359063) (lf 3288473613) (lf 3288473613)) (node (lf 8929061901273685835922) (lf 94564442800156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412305) (lf 950356289404665892) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084202577) (lf 6125057700878335901710) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893333) (lf 89619862126608) (lf 10268893333) (lf 10268893333)) (node (lf 32439015923739) (lf 774706003769131038) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827015) (lf 950373882530496562) (lf 1827015) (lf 1827015)) (node (lf 2023667) (lf 7674728321559367811092) (lf 2023667) (lf 2023667)))) (node (node (node (lf 2483134469) (lf 17249050865) (lf 9003056034351061729318) (lf 2483134469)) (node (lf 12282290311) (lf 9371630615761105649680) (lf 12282290311) (lf 12282290311)) (node (lf 565315) (lf 1080966172667281466) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 9445480638052814864392) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932939) (lf 3227955) (lf 9002947954557074407474) (lf 42333143932939)) (node (lf 16040419471) (lf 9297870665461944008728) (lf 16040419471) (lf 16040419471)) (node (lf 13893214411) (lf 122607358050316) (lf 13893214411) (lf 13893214411)) (node (lf 16980517099) (lf 792724797103849484) (lf 16980517099) (lf 16980517099))) (node (node (lf 1204243) (lf 3162467) (lf 1204243) (lf 1204243)) (node (lf 12148170917) (lf 927841584031383580) (lf 12148170917) (lf 12148170917)) (node (lf 132505178595529) (lf 1153037514090479652) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 9445525677347623534606) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1946329101) (lf 107212987154460) (lf 1946329101) (lf 1946329101)) (node (lf 7010609527555859234970) (lf 9371873817837565493278) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564270233) (lf 1071979319478042684) (lf 14564270233) (lf 14564270233)) (node (lf 2105561) (lf 9445480653445977653284) (lf 2105561) (lf 2105561)))) (node (node (node (lf 2617368583) (lf 3227913) (lf 8781496949281563050026) (lf 2617368583)) (node (lf 1400875) (lf 7379409277394614468624) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 1080976068271931468) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 8560090965708674318344) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593097067841052682) (lf 3506491) (lf 9002947960054632546364) (lf 9961593097067841052682)) (node (lf 7583703085) (lf 1143997876692320280) (lf 7583703085) (lf 7583703085)) (node (lf 14027432133) (lf 1004392886386851854) (lf 14027432133) (lf 14027432133)) (node (lf 1135039063198040268) (lf 936845484885409804) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 83418980840616371656237060) (lf 3408241) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638307680295) (lf 109957605818396) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 950356289807319082) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 6936714443421567451156) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080612377) (lf 6442737692) (lf 2080612377) (lf 2080612377)) (node (lf 8389107765) (lf 102261024309288) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 1044951125986181200) (lf 2056395) (lf 2056395)) (node (lf 9372081034555501134010) (lf 7010564478907416199204) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 40134926082057) (lf 3293461) (lf 9002812845468741419056) (lf 40134926082057)) (node (lf 33538124898341) (lf 837748701971038224) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874309) (lf 9372081028500401651824) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 9445669789237164769288) (lf 1908841) (lf 1908841))) (node (node (lf 13892837519) (lf 3342661) (lf 9445777915210640457808) (lf 13892837519)) (node (lf 92487031319406406334308386) (lf 100059182333980) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967695) (lf 950362885400789012) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 936853181466918924) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691241495) (lf 3473789) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 1080980466318344220) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 950362887279837232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 9445525680646158417940) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 794641) (lf 107213927219244) (lf 794641) (lf 794641)) (node (lf 4228341815) (lf 139646433230888) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 855758700151930888) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345000124) (lf 9002866882067200196644) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 548869) (lf 115457138711704186097745982) (lf 8560226089090658467876) (lf 548869)) (node (lf 417827) (lf 1135014320695902262) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 837764095133827116) (lf 8523341855) (lf 8523341855)) (node (lf 1040479) (lf 6493893499862860808200) (lf 1040479) (lf 1040479))) (node (node (lf 79791760605869320014209030) (lf 3178785) (lf 8560136023695180660784) (lf 79791760605869320014209030)) (node (lf 33538393350157) (lf 8855355968876922372112) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135164195684672269221896) (lf 1004392885984198664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960349040680) (lf 738668406630367244) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 26939175854093) (lf 3391821) (lf 9445831974898843418734) (lf 26939175854093)) (node (lf 102816485367955) (lf 116553870016540) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297806) (lf 950373880517230612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 1044949469739221004) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282175639) (lf 3441023) (lf 12282175639) (lf 12282175639)) (node (lf 1482905) (lf 139646433230876) (lf 1482905) (lf 1482905)) (node (lf 974919) (lf 1044951123838697520) (lf 974919) (lf 974919)) (node (lf 16980549813) (lf 9445534687845413175316) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335435) (lf 70927023841377) (lf 7010609516003201613862) (lf 1335435)) (node (lf 1026919682631049378) (lf 138551552344160) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228358193) (lf 837769592691966006) (lf 4228358193) (lf 4228358193)) (node (lf 1990885) (lf 7674584199774221926408) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3260715) (lf 9445804919216218685488) (lf 2885787659)) (node (lf 12819243175) (lf 900803493189877784) (lf 12819243175) (lf 12819243175)) (node (lf 128107668971721) (lf 1153037512211431432) (lf 128107668971721) (lf 128107668971721)) (node (lf 8255266859) (lf 1153002877057400844) (lf 8255266859) (lf 8255266859))) (node (node (lf 44533509398537) (lf 3391835) (lf 44533509398537) (lf 44533509398537)) (node (lf 29140480991253) (lf 900818886352863260) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 1004406082002976804) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 6494001589552452780046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877001) (lf 107212584484888) (lf 14563877001) (lf 14563877001)) (node (lf 105016045559979) (lf 9371765731446508404766) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023575) (lf 1153037515030003762) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 9003056024455457079316) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3227907) (lf 7674638261661448142890) (lf 10000343173)) (node (lf 22542605918217) (lf 819734300642738192) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 918844281589432392) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 9445498652451324379144) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 3391797) (lf 7231979464182001549372) (lf 42334217707533)) (node (lf 855780697633505422) (lf 810731502253277208) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8634004080183119200394) (lf 116011227922444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772262573) (lf 801734195516096524) (lf 15772262573) (lf 15772262573))) (node (node (lf 12013723795) (lf 3178857) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 900822184887795740) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579089) (lf 950362886608748582) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175145137) (lf 8560136005003482988558) (lf 16175145137) (lf 16175145137))) (node (node (lf 85837127663780156267462668) (lf 100066497314844) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227823600260169882) (lf 1144001175227203614) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827037) (lf 1153024867290570812) (lf 1827037) (lf 1827037)) (node (lf 8389615675) (lf 7674611236765148987428) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134610055) (lf 3244301) (lf 8560172049193664806954) (lf 10134610055)) (node (lf 10994736881380117200906) (lf 79171279978512) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8412670172895966150788) (lf 954876377143345230) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 8560136001704948105224) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 3408193) (lf 9445804925813288452156) (lf 87420906365063)) (node (lf 7583703057) (lf 837756396002066460) (lf 7583703057) (lf 7583703057)) (node (lf 61028331806735) (lf 1004406080526581774) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039062795190444) (lf 846774590507466764) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 117108257235077) (lf 3277173) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578646) (lf 954875276826345500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 64327135043605) (lf 950363986388828202) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 9002749779680795328532) (lf 2007157) (lf 2007157))) (node (node (lf 253969) (lf 131954482479132) (lf 253969) (lf 253969)) (node (lf 95509714816837451367415836) (lf 954875276826345512) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510321749) (lf 1071984268823871592) (lf 6510321749) (lf 6510321749)) (node (lf 14020102025499227422780) (lf 9445534696641506197540) (lf 14020102025499227422780) (lf 14020102025499227422780))))) (node (node (node (node (lf 548883) (lf 141304358985919) (lf 9003056033251550101540) (lf 548883)) (node (lf 1466531) (lf 918844288233209928) (lf 1466531) (lf 1466531)) (node (lf 69823216672799) (lf 1080958476085887020) (lf 69823216672799) (lf 69823216672799)) (node (lf 8657838161) (lf 9445372551661757775880) (lf 8657838161) (lf 8657838161))) (node (node (lf 110511187370119) (lf 3260709) (lf 7674701315354766327856) (lf 110511187370119)) (node (lf 11879686315) (lf 954842292282884112) (lf 11879686315) (lf 11879686315)) (node (lf 114912455614661) (lf 950356287525617672) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960214593576) (lf 846754799297871884) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 44531361898505) (lf 3490127) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213631667) (lf 139646432772124) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 1098994317488193556) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 1071984262045827084) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282224791) (lf 878285499884830736) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399019) (lf 810734797835272222) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827033) (lf 1099000916437008432) (lf 1827033) (lf 1827033)) (node (lf 139104664461525) (lf 8560136008302017871892) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7158066364012550996100) (lf 8658083937) (lf 8781496947082539794470) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 8657559601) (lf 1080963973644025910) (lf 8657559601) (lf 8657559601)) (node (lf 1990887) (lf 6494001586253917896712) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3457325) (lf 8560136024794692288562) (lf 11476787339)) (node (lf 16040583345) (lf 83569326391320) (lf 16040583345) (lf 16040583345)) (node (lf 7969930299079227113608) (lf 116009482878988) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925323) (lf 846766893925957644) (lf 1925323) (lf 1925323))) (node (node (lf 114910844559497) (lf 3375457) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325524299813) (lf 98962489376796) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750363153) (lf 950373881590972452) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577380161132323012656) (lf 7674611224670521081870) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 3959676955) (lf 954870333587488792) (lf 3959676955) (lf 3959676955)) (node (lf 103916399648923) (lf 7600959365160463040542) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288969) (lf 950367286131720252) (lf 6510288969) (lf 6510288969)) (node (lf 2023669) (lf 6494001601647080685604) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 6936777505910978658346) (lf 13221666949)) (node (lf 57727112241161) (lf 927820693310242832) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 1080973869248675912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 7674638242969750470664) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 9002866895261339729980) (lf 81000834017446539126980612)) (node (lf 1071961176731336846) (lf 7822320290746845429784) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 51132458639373) (lf 127557509644300) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517069) (lf 1044928579017981964) (lf 16980517069) (lf 16980517069))) (node (node (lf 46732801122323) (lf 3342697) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148056213) (lf 102261024309276) (lf 12148056213) (lf 12148056213)) (node (lf 1080978823360118928) (lf 950367284655325222) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 141303419314385) (lf 7674701296663068655630) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 105014032031887) (lf 109962102112284) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124061) (lf 1144008871808172072) (lf 4094124061) (lf 4094124061)) (node (lf 1810587) (lf 1044957721847988286) (lf 1810587) (lf 1810587)) (node (lf 16980599019) (lf 6936768495413189017636) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13356032135) (lf 3162383) (lf 9445669807928862441514) (lf 13356032135)) (node (lf 12550758539) (lf 7600833256674315042832) (lf 12550758539) (lf 12550758539)) (node (lf 15503794375) (lf 1135023662652194900) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 7674701293364533772296) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 3522881) (lf 9002947961154144174142) (lf 113810124972175)) (node (lf 16174686353) (lf 954849988058529820) (lf 16174686353) (lf 16174686353)) (node (lf 100948774286038799349235726) (lf 1153044109683851278) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995278) (lf 855787287454646284) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 954846693886673028) (lf 3449251) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388631) (lf 1144026463994478620) (lf 12282388631) (lf 12282388631)) (node (lf 119311307415701) (lf 1044951123436044330) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936101522781798452) (lf 7674611227969055965204) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6509797401) (lf 139651063988252) (lf 6509797401) (lf 6509797401)) (node (lf 139100905971885) (lf 113256140750888) (lf 139100905971885) (lf 139100905971885)) (node (lf 6241820749) (lf 1153052361456877678) (lf 6241820749) (lf 6241820749)) (node (lf 17249050869) (lf 8560136017098110894116) (lf 17249050869) (lf 17249050869))))) (node (node (node (node (lf 1204357) (lf 9445881521099734106334) (lf 8560054953404329705510) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 112161125564492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 9372080991117006307372) (lf 12819325087) (lf 12819325087)) (node (lf 942181) (lf 9445399573259522048008) (lf 942181) (lf 942181))) (node (node (lf 110511187435657) (lf 3211559) (lf 8781532981377116962864) (lf 110511187435657)) (node (lf 11879686309) (lf 9298239956233342550032) (lf 11879686309) (lf 11879686309)) (node (lf 114912455614601) (lf 1004407179635572744) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145189) (lf 1071934784021839884) (lf 16175145189) (lf 16175145189))) (node (node (lf 1140957193) (lf 3473749) (lf 1140957193) (lf 1140957193)) (node (lf 8929061901273753084066) (lf 918828887084204060) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412361) (lf 1004393987374891044) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084202601) (lf 1153055653616320524) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1677893641) (lf 89619861667856) (lf 1677893641) (lf 1677893641)) (node (lf 34638576115739) (lf 954849988058611742) (lf 34638576115739) (lf 34638576115739)) (node (lf 1728711) (lf 950363986925699122) (lf 1728711) (lf 1728711)) (node (lf 2023543) (lf 8781505944386189901844) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 17249067261) (lf 9445615762534310641702) (lf 2483101701)) (node (lf 10847144904496058220550) (lf 684626314640162832) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1056829) (lf 918836585008037946) (lf 1056829) (lf 1056829)) (node (lf 1925283) (lf 7674593206973476683784) (lf 1925283) (lf 1925283))) (node (node (lf 909820593553129611) (lf 3309873) (lf 9002866889763781591090) (lf 909820593553129611)) (node (lf 16040419495) (lf 711652306692849688) (lf 16040419495) (lf 16040419495)) (node (lf 8560262142083443753096) (lf 122606955347980) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 1044925280483049484) (lf 16040943787) (lf 16040943787))) (node (node (lf 114361021636750) (lf 3490145) (lf 114361021636750) (lf 114361021636750)) (node (lf 11363716799950764785684) (lf 837769590141796380) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912858317001) (lf 1071972720797663268) (lf 114912858317001) (lf 114912858317001)) (node (lf 17248952559) (lf 7231916388498450808846) (lf 17248952559) (lf 17248952559))) (node (node (lf 12550627475) (lf 1135014318682636312) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610987) (lf 8855355976573503766558) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777877) (lf 1044951124644003900) (lf 1777877) (lf 1777877)) (node (lf 2007273) (lf 7231871364596804927524) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 7231970447087142141994) (lf 1006706695)) (node (lf 57727649128457) (lf 1134986279256293392) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 927853679867445324) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876165) (lf 6936777487219280986120) (lf 1876165) (lf 1876165))) (node (node (lf 1171471) (lf 3359035) (lf 9445615774628938547260) (lf 1171471)) (node (lf 26941055115281) (lf 954846690329395224) (lf 26941055115281) (lf 26941055115281)) (node (lf 12249052440094493409292) (lf 140752454680588) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980418733) (lf 846773490995822604) (lf 16980418733) (lf 16980418733))) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 918844280247222300) (lf 134702322458773) (lf 134702322458773)) (node (lf 696403) (lf 1071972720931880998) (lf 696403) (lf 696403)) (node (lf 1990771) (lf 6272631656766815633428) (lf 1990771) (lf 1990771))) (node (node (lf 999903581552459918) (lf 113262784528412) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723570860077) (lf 927841584031383592) (lf 68723570860077) (lf 68723570860077)) (node (lf 1728715) (lf 1044951125180874820) (lf 1728715) (lf 1728715)) (node (lf 17114816699) (lf 9002803831672416895012) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 22541129293829) (lf 3178773) (lf 9445831937515448074282) (lf 22541129293829)) (node (lf 26941055131685) (lf 9297969740255699828752) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503777927) (lf 1135039055815114848) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3227973) (lf 9445669822222513602628) (lf 13892706443)) (node (lf 32439284441139) (lf 1144001175226662940) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967755) (lf 950356288330924052) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 1071960072789655564) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954862087250813060) (lf 3391869) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16577454263) (lf 1135020364117164060) (lf 16577454263) (lf 16577454263)) (node (lf 8117540287063797563540) (lf 1153044111562899498) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549875) (lf 7010555462912068419604) (lf 16980549875) (lf 16980549875))) (node (node (lf 204817) (lf 13087014952) (lf 204817) (lf 204817)) (node (lf 138551150198956) (lf 1144030862041055272) (lf 138551150198956) (lf 138551150198956)) (node (lf 6241755165) (lf 765686706262343688) (lf 6241755165) (lf 6241755165)) (node (lf 16980549853) (lf 7231979450987862016036) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1204359) (lf 9445881518900173848766) (lf 8560081975002093977638) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 116561319559252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 7822338320538517733428) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 6567779555349635563528) (lf 876611) (lf 876611))) (node (node (lf 900803498022609030) (lf 3424553) (lf 9002947953457562779696) (lf 900803498022609030)) (node (lf 11879669927) (lf 774702701744455704) (lf 11879669927) (lf 11879669927)) (node (lf 114912455598217) (lf 1044951121154342920) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 846758097832804364) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5435957261) (lf 3424599) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 1080958476085461020) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 1004399484933111844) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084202545) (lf 6493992582353198022670) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10268893321) (lf 79171280199696) (lf 10268893321) (lf 10268893321)) (node (lf 67623924949035) (lf 9297933719155262193694) (lf 67623924949035) (lf 67623924949035)) (node (lf 2023647) (lf 1044951123972915250) (lf 2023647) (lf 2023647)) (node (lf 2089207) (lf 9445615752638705991700) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4630618117) (lf 141304291885296) (lf 9445777892120896274470) (lf 4630618117)) (node (lf 15503646887) (lf 711647907975233552) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 1135009369001033786) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 6494019600652427411464) (lf 1876069) (lf 1876069))) (node (node (lf 42334217674763) (lf 3277107) (lf 9445669812326908952626) (lf 42334217674763)) (node (lf 12819161231) (lf 900803493189976088) (lf 12819161231) (lf 12819161231)) (node (lf 15772262603) (lf 116010422517772) (lf 15772262603) (lf 15772262603)) (node (lf 16175161549) (lf 846767993437601804) (lf 16175161549) (lf 16175161549))) (node (node (lf 3422724115) (lf 3195235) (lf 3422724115) (lf 3422724115)) (node (lf 12148170901) (lf 100062001020956) (lf 12148170901) (lf 12148170901)) (node (lf 114912858284177) (lf 1153044111160246308) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363537) (lf 7674647253467540111374) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 4093878293) (lf 10939072540) (lf 4093878293) (lf 4093878293)) (node (lf 9224227824150620029098) (lf 954849988864278558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777817) (lf 1098994320172548156) (lf 1777817) (lf 1777817)) (node (lf 1908953) (lf 6494019616045590200356) (lf 1908953) (lf 1908953)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 9002857878166480322602) (lf 9597689991)) (node (lf 10994520700901422022666) (lf 7526983229984559317008) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8412670172896167502018) (lf 1135019264605683788) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 9445534681248343408648) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593097067841052678) (lf 3244349) (lf 9445669817824467091516) (lf 9961593097067841052678)) (node (lf 62125695672337) (lf 86864103194652) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832771277) (lf 950352989393338382) (lf 14832771277) (lf 14832771277)) (node (lf 1135039063198040236) (lf 1044931877552914444) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 99516071190675) (lf 3441009) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680279) (lf 1080973869248479260) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728659) (lf 1004399485335765034) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 7010501419716539875348) (lf 16443662515) (lf 16443662515))) (node (node (lf 253981) (lf 10939531292) (lf 253981) (lf 253981)) (node (lf 4094009373) (lf 918844280247222312) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 1071972723750453328) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 7231925407792333471780) (lf 2072701) (lf 2072701)))) (node (node (node (lf 79790579942186610048679940) (lf 3326229) (lf 9445534703238575964208) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 900799096754339856) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 116009483362340) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243881) (lf 9003056017858387312648) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7600770206283894702214) (lf 3375433) (lf 9445804936808404729936) (lf 7600770206283894702214)) (node (lf 92487031301390908245950482) (lf 102258474024988) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532717199) (lf 1004406080929234964) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 1044939574134423564) (lf 16175194343) (lf 16175194343))) (node (node (lf 3691175943) (lf 3506557) (lf 3691175943) (lf 3691175943)) (node (lf 9076653868811560468630) (lf 1135023662652096540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 1004406082808283184) (lf 729159) (lf 729159)) (node (lf 139104664576181) (lf 6936777493816350752788) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10625756948515482959888) (lf 98966986031156) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 4228341791) (lf 1135039055815114792) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 882780298318807048) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 9445588739837034741796) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p36248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x223410c83331c2a06940b651879c9e08cc1b6820f2376472400f8069062a383419d8e6506e222244b888a1230e470472151bb9c9e08cc8dd836d041e210c71382010c5a18bc33791cb062e39dc8e0831f0676191472182191cca109c4448e6f12e20afc4508e0d230f02ac8c351c984660db41078242a2171a9488551c19c9e08cc8dd836d056639bc8e0820f06760c5c319829304e546ee1b6820f1086389c01280a3062a0cfc19d8e151cca01041418371111222344b8896d1142219c8c38e43056a383470091b9838646f28c3c8431c4e0a0c100826317a21a941c791871cf108ce72788431c4e08041198971111247242b98969971e086a2b9c8432376389a1b8c8431c4e0f2414189691cf6083c3af91b90682210c71382011936327432a9193042e086c897864b0c8a44247398e7706e211040278573092211928c9c8431c4e2e3e01e8e0092d30804324832f043108ce71b8e4f1086389c1008895114208cc5c7831f067e0cec1a08e151cca39ec14189691c86473c1c78e6f23261f8473e91d5234339e433386a52341475616287bb1c1a39dc3329130a327210c71382010082085c447895712ce19248e682630c3a1dba4b4c8431c4e08047278e650506010410b888d12da219c70089691086389c7278e65050601040e19193237b029408380ca8467228444a88431c4e08041ad91bd0466186c333800900ba39e470691c904c60af472151c99086389c8e2c2851c012e3e71b8e4f041e210c7138b8f062a47244218e27071608048e291cf91422254130825f0c36002411b51c7876625a25c7c8a11c9e083c4218e270402009400b802d027a05240a28e1500822e3c8e383170c4e18cc3b1875f1cf61924199821d111e255c43d91cb239e09cc8ea82931cc947564218e270666010464d8c9d1c02070c0ad85610ace474e73991d1a312119a8e7c8431c4e08044508e4304c647360538e00a397210c713827504ee09cc72151c79086389c8e391c9850609dc89c51c78716210c713820104c247125c7c8431c4e228444a8e371c9e080430d8235046e002402e8e0d171e0e2c5e891c59c860ecc8e1c3ad238239ba5e8c20104ee097a5c7c6a11086389c0a28e15028e05240128e4f041e327418b875f1cf60ccc5e891c31c861a9473c82c51cde10240ea8b8ea3870ae41398e6f052647062138e64a37f1c5436e51bd9086389c100835b06da38dc1228234a3771924322916d1cf546e61a0836f028e0c628dbc64522d946d63b091b38f7e16a28d8c4910d3d46be39a869ea35b1edc73d51ab80de090a8d4c6790b51469e02786b492d70c7c10588431c4e39948978321065e396c73d836d0ebe442242ac85512d5252e4b6894aa34b1aac36f51a3837206dc01751a1840a225445082370012098a432c97310c9467e2ff87fca33b22944249130a3371a9473c4841908200428ccc75f1cf5465e32c86dea32b080c11a823706ba01747379193857238328c8c6630e361a1a8c7c43d0c8e159c228518d90f225b4433518b8b6a15e28c4c4e109b6178a4b4c4271cdd22e64b888b88ee71dcc0ad885112d1461e1608e6e908745ec73288430866393a8c2c11d0195460e03585a8a3031104233517f887a11443b9917d91f2255c4b3517b86921964104829b044d45e64328973116545de32e820906a2089a8bac7b51cf945be104916e8dcf0824373517392e222528b8c2090cb20a44113516f8cb2089a8b6c7b71ced45ae8a58264a2d30824028865f0455459e11b805d1c1944d689a88949093212444c49458c4221544a2516589621406221806b0a0219cc23c5139a272390a8b1c6ad22c31abc2f1515f912a25c4458515d814e09ec12f4843852e210a8adc89722b325cc45142fb827e0bea8abc0a704ce1a843528e790e7645563fc86de909b213445f5153a296218a8a8c44100a2197c231514f8882014432f8464a29b16dc2bd485190a221f28a5c9711141452644b914792e622ea005c2070016015417f835b04854516496886aa287219c47bc96d11ed210e104913f1ce64504018804d1c02385432c8227063e0cf41a883491cb639ec7328207027e1d642b381c302b6210c43b5141841219641144843908622e41808391071a390c1508e6ea27f0824028865f045144f64b6888ca2771aec05a8272a2730eb4732513790c623cc069815508a144d642189470d0d44ce42489410c411b9e18a8317002e189c11646e38dc618943735131840a017411b512f9c4e39941968e14a1db43b487e842b21b13d968978f6506623fba897c32f06663e3a896c0590cca08da895c0b50bc538a612682451c5144a6304911ca24f080c10082051f59124625084910b51331e6638cc90b5144961e291238fb61f6431e4913a232076c25bc1b3005d08e63328238896312dc2c884b08d6b11042b9865b08cd1ace35a86b30bc5243e498868f92f2244a346c68f0c261a3242bc857121d4486304846d097a14dc282511f8fa209a41f683c2a23b11b428443d38fae20721dfc1ad07a60e821dec3bf0bc20ef288dc6630d4a1bba88cc1890362076a88bc6c30daa18f288ad115169e0f3458e5115879e0f7c60351138d8a1b5c31e5111836a0752887c3fd05ee0d9a886c2f707960cda885c205071e0982884c14506313896100821a9bff389401e80371bfd389675980331c49) (ReplayFast.packedGroup 6 0x1dbc1b58233238d119e30d823a84671dbc1b68e3708ce0c141c582330ae60eb41d883af1c8625ac4218e270402326c64e82991c0200f440c825f114a22a44b6892d111a21ac10d82491cee1d1c32682f30202033c26483f90dc21fec8b0496b8ede0dac7378467060a09d41fc87f5086239f243ed14b11111dbe4218e2710fa44bc73d864908ce0e2c1008bcf0ede0ebc1dc8e651c8625ac13e9193043e22244b888a1239a097a897c20f06821d7c18c4bcf90fa119c1c58233041e210c71382010ec60ec41dd83191cca390c18f833f068209f470a8e7b008219248e4476f90fa119c1c58233041e210c7138201193632743b784c9231239cc700864b008a20648978bcf0382399419d83ad074a0a6418c83f91c8618bc31987610ff61fd436785e310360bcc25e81010e26033c73c88630d4a45aa47dc92d11f544be4218e2704fe0a2489c4bcf8716210c713820101a6219c431896d12e22234450821f12d639941d6825f1c85206605380a51c860a8c706476f88ce0e2c119876f04ea0a6414783c31c8638040538819179d25ae10788431c4e0c7c1979199063120664218e27007a08cc73288a9125a21ac0e080cb055a0414706476f8ede119c1d68e650d620ecc43e8233041e210c7138201053e0a941518e371cf23834333805d10321b84313863f0cae193418c8e731cee0c7c0228249043a08dc46fd17311112066737874b085639f23b7c8431c4e390c8e5876f0062004c7218467071608cc40c83c312d6237c444897111422f3e4218e2704020abc8cd826091bf21f410788431c4e080446f8e770c9a1b8431983190f6e0c7c73d8649043d25ae4218e2704021d1c39d8e771cf2237c352888912e22284130481990fa119c119820f1086389c19d83a5063239bc313862f0c661d8412186e50dc238dc3fa87470e7639f440c8e771cf220041248bce91bf210c7138645040225aa3b7ce431c02210c71391671cca09f4233838b0466080401e80a70ede1b8c3a3873b1cee39e432291d28edf210c713803d22ce399413e887d08ce0e2c119820f193632743ef912f11be1b8431986350d5e0c642f1833f068217f470a8e7b0ede06fc58d48df90fa119c1c5820f1086389c10086270c7e0c6418f833f043e385444681bf12da237c1f3512f814e210c713803d1cca09f410087470e761b2435e8e771cf244bc8e9c6a504ca22944b6888d12d7087c10d896b23ad459e43e8467071608cc10788431c4e080419d83a5063239bc31386330dc21c543a3874b0e7639dc73e8e791002198c3528e010dda09fc4ac826111c622aa43ec4671086389c43e91671cca0eb472191cb84fe3802897c8431c4e326c64e864b0c8a39cc73b91890e8e1b8243ec8431c4e051470a804108ce0c4c1838149027a00b400b838b0402326c64e91cb1cca44bc0df91d91cf6195443e87df0fa20f9c46f896d111a21e410f815b0c9615848e9487d9086389c02082010f2a1edc2b08e7702b6191443e821f125a22428ecc8431c4e01041008649043e223c4ab887b02ae06541c451d588de12d28e5c8431c4e051470a804108ce0c1c1c582330ae60eb472191cb0666475473d51d7849238da8eac29923a31fe41fc51cb9086389c10091c9843e22244b888a104c2097c35291c1815639e41588e0c8edf326c64e85610ace39cc32b91d088cf08cc233876f239639923b7c2331086389c233820f23920c5c3af8e7b062a051470a833323821dba8e4c467046647248e5c29907e147261b591c79cde10a473251c38cca1a2a8e0c467236b09d48b383f11cc9459e42191671c4d119e4218e27067639942339167851238024b3c05d0475119e4b388431c4e08041a08e7b0c920c7c19f8e150082087c447895710f622344b68867111225c4450833b1cca083c64d8c9d1c02070c8e08e3722ce092473b8383063a005c016813d028e056c2b085671ce6119c3288465092219ac31e44678c4a46d42648466a38308cc15582a7053e39e4737910b1c85459e19f8e150676210c7138201068239ec324831f0082087c4448971112a08cc8e091670cce0a9473c51679086389c10082a322cd470670088a1112a39944218e270402390c0538263239e186c1c791311cde0ab470651b581a6029c3588e4292cf0d0473d831f067e385419d8e650ede08ca3f0c471005d1dbe3ab86330c4e210c71382010c92010410f888f12ae259c446896d10ce1dbc3ef87e11cfa1d2c36e86df09920a3c7008e4303860dc605380d28467083c4218e27193632747278233048a094c71b8e7706da19bc121801f00de01b41b891b5063946ee21e8567089d0dc672788431c4e08cc1228e3706da083c1298e770cde090c0348e0d00da01bc011801f193632741c591b506320c7c19f83411c2a39ec020864906e2390c13891878c9a18f21b8c20104ee02ac12f88a512da223410f42339c9e083c119836d230e0e2c8e18e4306e2090c4218e270c5e19d43378e791cee19148e043718716326c64e8013003e01bc036806906e238343b0875f061216a48dd8e7aa387393c11991870566470a8e0c20f1086389c10082770d4a0984452896d111a086410d831f0082442470a437187160db410788431c4e007c03483191c1a0cec7328371111225c445091c71c8602ac5e851bb9086389c324820104ee02ac12f88a512da)) (q (ReplayFast.packedGroup 6 0x1e4c2fe87fc877f0bdc1df51cd82d215e28e5c5af0a5a18428e4c55d0bc5471e337869ea38b150428451c18d7a18f28dbc653044d46d62fe8578a36703c489051af8bc21ff28d6c32f1fcd46ae1b388d392de234a440c96f110146a63d0879d0c79226e44d8980a343105c446519d8faa1f4c31e519b8aba1f4c3b251998c9a1a7a8a6c559229946560778504a32715642fd8578a2eb15642bc516d88a615d28b0c53b097a138a8abc64d0dbd45562ac8574926f24e449b4e7d8d561cd41194e7b828a0c5273cc60b08461c0c40f40a1831a11c42d4409f813e004c05048a18d2e2282739c6690c9a46ba72dc7090e1a18f23c5c77b0f1618f2182c305077938de17b90aa9c2b1bd437d863c9c1b06cc07081d2993b24dc49c88ec979f24bc5e6c98313012be6303879b080a201245fc8bf15f12e3e303879b081e20124bdc23f06fd25de3cd8405112925a623684b492cf25e44bb495392f624542b6494185ee0e8248ac96f122924fe209818f222122fe0fa8bcc912b181c3e28829112a20144bb88bb92f22612451c669102d22863cf860b0d2218f43ea86f5102d1e0e3bb87830c79220e4bc88829137260c472489590521f143f2488d8306444210dc045043521162fd84530aed1dbe0418573912a25c442c44678fae0eae3d5881a85fb082c33c91aa800f1e848d44005800a393c003842d1cdd08e645c8888846719343704005800e39bc1198e5b1086389c10082391cf60ca4324875905fa0e2c1ca838d1c863994151829f054a383471b8e7900ba0d74333823b112a225c4b88973111222ec17f8005027e087c70a834b23690bf61198e5b047239ec3ac88431c4e19241948201193632743b78e43075638dc10582ab055215cc73c8e0d0156099c452896d117a250417e830106b6003c31086610cc6090c73b806f00da1ecc8d943ab8ede390c1198e5b047239ec3ac88431c4e0ca40038e6f04020d7417e88bf12ae226c45384671c1a0ac473c86a50cce0eaa233c0ab00ba119c133476f8466396c11c8e7b0eb2210c7138329000e39bc10082a3053e0a947068e371cf20d7402e866705fa452411d42399086389c3b791b704711dbe0038e6f0466396c4218e2704021a8430d85731c6e0d744228e79054a0ac47218e0d072a017405586550e7608ec44b89731146097c3b7827522aa3992422c2331cb6001c73785731c6e0d7430d861f0d42210c71382010d4a390c10682a3051e464c706805d0476225c4b98845111a0e2c1c682731cca028c008813f1c2a0d548e0488d9086389c10085731c6e186c1198e5b000e39bc1ae86a51c860a8c706805d0476225c4b988bb051e187417e831f0642474473246b5820a03322b9c29f0556466c7214239847215cc73c82ab0d6a38da2b9c66322d908e60038e6f0466396c4218e270402464c32a87b71cee15cc73282990ff208e47218395111a38dc15582a91cf238340558267114625cc4a991751133200438b86ec911b001c73782331cb619543db8e77232615cc73282990ff208e472183951086389c100835d049208d444b89731146455c7004239800e39bc1198e5b1086389c10082a3053e0a943588e0d1c6e39e436f805d06ba092438a874b047239f444c880112da25543764573800e39bc1198e5b1086389c10083210ae609f472182a3053e383471b805d06ba092411c88df043915ce1198e5b1086389c19080071cde0e34100821f111225c444a88a104c239cc7218e3705460d744b38e0c875708ec0048266800f210c71383ab1c86472c00343ab8756210c71382a10566393c1228e36800f0eac4218e270402001c4b688a522c2393c1228e3705820afc5e74007875608cc72d88431c4e22344a08573127e0a9c1578e371cf2092435286671cee46b410083290eb2001c10f493f8ae622341d588431c4e393c1298e770466396c4218e2704021edc73d8329171e087a1d5c2331cb6210c7138201075638dc15382b305820afc7278e431cf2383413b896b114a25b44469199065239ec8db88431c4e08044b446b58cca45b21d5d1c51cca465472188431c4e080449f838b075609dc72782ad055e383473c80ab0d4a199c8ce826687574714732893f07560ea41c591951c8608cc72d88431c4e08048d091cf064e0ca44b88e151cf6222435a8968a38b465472182331cb6210c713832104fa468249fc2331cb6210c713893f23420c7c1948e7b0ff20fd28d0d1951c86210c7139199043222247068971058a468249fd1951c8608cc72d88431c4e080413a82771c9e0ab41578e0d1cf21a943339131112a225c4b88973111224fc8e291c71cf619243ac821d000f001c31051c78ff20fda8e2c2331cb6210c713831f06520fcc3fc8e7aa32b08cc72d88431c4e0a8415d8e4f1cf2199c8ca889512e222248e282331cb6210c7139199063e0ca41908e7b1cca0e9c8e0c2930ff20fca8ccc8431c4e08045c78216a2d71fe432a86e48d6b210c7138c9b193a1ad28b3c0b30bc54586157919b1086389c10082ad04c602ac70651398caa1ff2739c29f0ede390a35ac64b1ce6013c8c486b4979f39e4706896b8d4a206210cc05d040225ac11b86130c36086443e881892d7080444a889712e225cc44488a30432185440c48e180ce16a2435c95711c1206605582628edf210c713827d0402442c8e0825e8467) (q (ReplayFast.packedGroup 6 0x498613783c2a4bf0eec2f1525d836a076a92dc02502d913fe35984ff098d49662368504a4af47f492ac7cf0ff9494e26084e2a4a311ac277524f80961182926c42303b5243e32a86de897f12fc2f1418b8322062a2b4c90f0ad1492e3f685e2a493108c8fb52478ad61a3c498860290af215c4b251c5831200ba8bfc7c51009457632d8462a26f12f4281512d8c8a3892714c189029529ce3e5881c924b213c4924877908221da4c1c0510cbe08b24bcc7cb102d25ce25c84ec92e345548ba816b08c525be027846292db12f4282496389b2178a4acc6eb09d9255e328845e92a322448a280d4929f11b42564943808e012c2bb490580ca16a222dc45b22a9062e0c5802e89a3144c26884ed1212241249ec43d226d15d62ac85749273191c8bf400b8416002a489c60d1225228641d88a09133198c44c492d85aa29ca495c6092389086e325821a8143183405048198406206217dc24b1c51081e10382fa91e3093c8964611840a4572181c20706050bfe10382fe8603081c1804237840608da11dc203047508d6101823484c70814131425f840a097a132c20504c90986102826084cf0814133444d887a1132227c43d089d114621e8450843f080410f44ef8c0a13ba2b6c5570ad915a62ab85688c07180c30848058c0e2012403c607100d200e30388029017181c40544f38c0a13ca276c60509d913c630284f0843b080410e42178402085a466c8f11199248e49c892290a724e4429488592722212423c96d108d21e64b6887890bb25b442e48f592e623d2445c973111522be4b188ae920725bc481489f92de227a464c96f1191247e4bc891e920f25e448348c792f2231a456c979115924864c1892091af260c46b48e391c62562494c8e3129d23f647188fc922324b44884875925a21d242fc92d10bd21ee4ab887a8c4325c4310484192e22102493c97112a121be4b8886e8c4324f43104925928618822e2c9290b89248e49585c4924324942e2491f924e17122c5c9210b15240e48f858a90a7248c2c544bb920612ea008c8530021212e4258010908f211c00851cb8c06472a922c3410ebe051c1b78318a2db16d42fd916ca44b060c0ea48098c0e20228fcc5fd23f1228e30588a2a44716f491251ff8a7a488a8f4c7cb23fd39ee1078e7aa31f010c8c7496b840a25aa1e9c60b07a508b6104822c84570824115445f8882117a232c44108c91d962ae87648297157c0a542278412089a114c2090451089610482248487082c121457d8ab215f22bbc5590aed15ee2ac857a898f1114263446188821182231c44108c51416304850488f3110c23c4273841a09ca283c6090a0d140e30485028a131824284450b8c12142a410c60b1041205e3058816903b182c40e4e279086389a18dc20f06350c76107831c8633083c18c4315841e0c5218bc20f062d4426107910883b318340ec41d38c1a074a0eac60d03a9206e305881a903f182c40f4413882647a28fbc7cb23ed466e3d2919aa277083489d51198c1a4462921c1810351076e30681daa4831124243523f88da14fc25a523d8b7620f491dc69d0f8148e60769237836a105c0ebc60d03ad48d62a284aea3f315643c791f891471ea445152338d7a474a918c60908da16a2706c60d1c19483e24c85a89203159c6c643e58ed60f923f2c731241e24021f2c5570bf20f943f249538ca61a7a3f2c7e502aa254a913c0e101ce00ba562c34b071105465628151181946de10491b6930326043e591f7084647d24c0c981240147c624b809e930347c491381f5180e22fc6098401079e303c171882d087623944c1898111b20e14602522f913610ea3e7c7cf0f9a18f2916c96f120148ae3c38388a45318f43c1879d0f81470636491c0a44f48040fa81f123ea29c44fd89fd242948960c180970351488e382911ca3eb077c8fa52218f96108c8ff521f86960fc290ec9830c0e260440248bd92da22f290dc2f720f1486617e85a891b31f24303840b0f36201245dc8bb11b1485e3e4840b077d48560c1860d05de03b40e981b10366478409852138306183417780ed0272074c0458091036212da8cac60d08da14fc8ca51cd8b7247321d5c60d08420eaa908c90911fd447630680fd223915ae2ab856a8aeb15d48b684570dc1122e235848aa41f25bc4af51b58b6e46d28f8c1df23e1213e008892d109d47363c991cc8af315642fe8578a41b025c2a4813888cf182c233520b8b4a06a248cc939123124264c18908a4131f441f592078f0e1ff2902c6690e2529ce17182e114e547c68f891f4a4071f048cd88a0a3ff182c8ff51f183ea47c48d0c60d234146d62ac91b4a2db15648b648458ab22112900c1f523e147fe41c8703103925864b18960a3fb1e8434887c0a3f71f4420d91f6a3f3115c2ba51f78c1620dc3cf881aa31715642fe87932315223620d860b111947d60fa8b9ca36b1e148da51f38c1a2232888c60d222147c60f68ac2a39b15642fe91cca3df14f489451ed8ab247328f5c16b02c600ba8f4c60d031e06d40ed51e7897a178a8f2c3d50fc9478e2e685cf078124fe306893e88cf105423351e18122022c01751df835e0d9c1d088d191a247764bc88d8a3b71f145c748cf9306233a8ecc70923a524764c1891d0b15474e3d287a90c7915e62dc857891df23c447751d1931224364b1890ca39f) (ReplayFast.packedGroup 6 0xd346818d991ba601043ac813f0c92087c44488b905fe0d6c14c8d8104a609141288dcf1a9a325c9d4c66f274f018c12153a58c1a2acc57a81e517094e8e12b8c86a74300f410f539f895604c29cec60b105220c44198c78a737139c88d4d499a4e35fc1228d48a73300ec0e1937e9a87350c9cc8d1704a635529ccc24d048a34d26a1cd1f1b1209246a15397820a032a9cac47b0a954e4e46f936ea71f18349c5938f272307d40f88a62a71f4e2c306938d95e207f451f538b83ce077c0f48a52a71310cc6d653878c1a4e1c5d1c407080a10045d153878c1618349c38c2907fe2e9a9c3c60b0c1a0ff42018baca70b3b1406553838baa174c305860d084a09a41e25381804618f29bfd14501954df63069379a6f22b7c9bdc1f517314de60ef81e916114dde0de80caa6d301649b45375906a20b44188c7aa6e71a9413153718e36198c344536f80ba4da2206c40d17214db633486090c161aac39a8712a6d7212411b53698cce08da9b3c71526994d96363863c956f0e0455b536380ba199411b5361870e2ade55b936326c22c2255bc60d156e2b7a9b1c1dd26c52ade3068b9903de2ada9b1c1e115814d860f28a9c8b1300f410b436590fa098a1b1c3650b120d8a9afc5bb0b7e027296ac19b25a94d7601f844d228603329adc0371c494c0e3319302a583029c96053038c8a4c0c9acc03d1c494d5e24f9150a5831a9417492c104c54d4e02e9352a6ab0ba48bc80cea6a719948afc2e922be08da9a8c0a704c531363af831898933134624851718b131162938c44a69f144c28c8c46988b146c2968c44989b14442908c4ca69b1aac36e534b8256154a9a4c06103363b9a9a3c5b70bfa1e148aa53458dfa11cc2815343894a19440258464a68309d47bc8f8d1f420a6c7b18ea3007a094c896533f8c9a19543e0533d8b5e145c301533b8b5e17ac30153398a361bac99b88030b02161c301927109d94cde4c4898b121a24dc276857f0c054cd637589590f3649a2999c5b90122059c0d453318b5e14b40bb532f809619442528462a09f1ac432c82910dc1409618e83589f5f258449a4e2f8bfa17fc8c04e1d9c3a094c12682571c31387670e8255049238ba70ecfaf1c393f067ec82891dc9397672e8fef1dea0a148434e5d9cba3b7c1418eb69cbb0a241438fd49c63397412a82491c61397681282471cb93b9e023809c9d8f3f04773904f05123b1a773c27d04fe3b9a7e0cfc11fb60a04756532da65a3fb413f8ef2a65b0a0413e8eb4a657416476682891f8d4ca600a802502dd4c9e124824d1f9d4c960249140a6470104022803d1d414c8677d827f20c14c7e32e822692373fb4779828521091e3e2fe878f0cae4552466c91b119a0ce298ec3291f553ebe1278faea63745540ba53198bee03240e353178bd2180a98ac5e90a42180a989c04d00a215da2e1c5c309d94c3e8aa930f22e94b5e07e92d6a62345d48aa8145261f013c0b6530d8b9a173c1e144c58b4a063428284c5005d21162da8844a44f4bd491384b7a5ea07640eb818d096d4c2e8e9881ea613038c074802ea60f46748ecc81b23b22072982c627062d4c0e34493019252224a97fc7c902ed4bf60da81d6a5f716542d284b281d711d40758504a5f3191471292f791be08da97ac1b103120752979c79b06cd4bc61928366a5df4a6c22652ed8a9204ea714c1b11c514bae344808325d3217c4a652e7a42e22ec46c52e58362178a971c4fd0a9d4b8613483bca5bf1f441e052dd836e0c628e2c18d2389256629184b908d6256296dc7c70fcd4b6631986e0a5af131c2f152c5924625fa19bc56d258a0cda7dfd101217e0ca48064ec5a27a219a754cea925ae3efc82182891d894b5e13b828505063b227dfc27d04fe3b5a754cea91f9e3aac1408fbe9d534b5c75482871f854b5e13d82791d5d4b560a08192a5a70134968c65d04594b3e0279180a59b17bc2b64495894e12542d452cb8cda19ac2d452c985ee29ea8d6c27d050641326d2cda5259246b485952c9864a0ca47fa4da5a02a4b24874417782ee180a6cac4490ad534ee055825e9a47348c6e08d2706523652691cd3b1b4a0cbc6914d3b864a0c8469d52c986424312963c26907854b1648c88caa5872364205817905ee46ae3cd91ab130d234617b840b0f36485c4688366a5834564459521d8e06207a0bbd21d125d05c60bb801702e14afe2dd869d09594af62a38134a57702bc01744bba26612ea95cc0fd0a154ade27e855087cb1f141f246218c4223ca8cbc6b1232d4ad638285390a0d4ace38183d2a5631c0428151e58ed64792957c44921a54ab6334919ca557467440b52a98caa4a9e355863ca3cb1f1c8f252a58fae0f02951d14308994a8613883c2a53f23dc226529d843e4a6e47e88928e17426c2b38f7c8e0f1c2c383863ca53345d48aa929782ce4a5632b846281eb06cc07a81d2a52711e42d452918cb6117a947c6cf0d92118a946c7d710414a2e2d184b4a51311b428152338d9248ca943c79d0ec94a162358972a48f179c2d585210892491a941c0eb005d4a0632b8464a4ff076c93ec0f301f200ba93dc8370f9649e63cf8816a4ef0c3c3b2517f8f3645fa93ac4bd0a1549ce32f9180a4e3243449a526f8e1a1c243c1526d8d561b82935c42103a949a648689891011499e20d92658fae206a931c5c31005)))) (q (q (ReplayFast.packedGroup 6 0x276629585270a262a2248fc98523ba0e822f7c5570bde247a4e4c9d913b600ba42bc9c9138e00ba044c8570e61021e043800101114ebe0c2808f03514eae20b9110a7471f2c211881aa4b314fc92c539d879a0b7421d538f88020ff45a2537d831e10740ec53538a261cba6cac5ef1b292e9e1fe8401174d4d3e0fb933983f6294a51aca3503ce07a451b4a35957607f451a532d849a4d4a96dc5f525b534d63588d34a65704bc9d752d584f64d42624cc4518914b4e28d934ea57f06240e94dcf8c16373a677c5e719dd335e3e28cd6a563018496a52af80920892935c18f24d5086e100821aa3f30d5c969515f8b6a47e280fc7d107d6473a7eac3092335170e37585c3100d3eee8e5852d126a1e964b0873289ff1ea43d2919d1c2a2072276c51708d613b2058c5e3016213fa71cc065092611e2268c4b90bea134270ec1b50c1a1f442ff85e29ba706d40e94dcf8ab6110c2df8dcb8f3e16a26e0c7c9267136e61e892da9aef151c271419b833616a217dce1d1aee0bec7dd82511c712856996932a942307844c943b5876a178a507c50d1ad21b3c50785110a422842507ca150a2e283a6d8c4410886025c2de84ae9b33143c9574d81888a110c9584d779c3a39447ea8247203d35a62208443257d346e41a8d1a9aab16dc2bb4d4d8b7e156c22187a3030e16a269ac28f0dc1346e31e882d14561e7c305855b0886346c2df85a90306325a695c1df13c5346e4d98d1783da278a64bcc9713c533fe41d927899f34d3436e86ad102d33be2d58602929f14f44a74cd790522be2658c41924c92f3e5e788068df31bfc37c863c97ab13748a8440d881a2f52655c27f19893286107820d0789325e0ef89f2991701748af48f1840623c211cc2390601321e6458d171a6a093c6434c8b992e322c1248ca0992f091c12a8d549923018c04c4ab7a74632420eec1df178d055e658834d06922adc2cf858f19fe325c69f815707d607720abccb10692325c55b8cff02ae34ac6dc93d307ed325e55b8cb119fe055c2e3834b069a163c8ba833b1b720c7c2ce859f0b42335c1fb87df19560a8414f8cc71a0636646e98d4d007a06f409f86490eb21dcc9be8567048e09246e58c972686373a655ccb11b720fdc0ab8cab27a616742cf85a10b1e331c13f8d6899af2adc6588cff02ae0d346558db90b3e163c1f58cd7074e33e40eec3870f8207743a3939c99af16742cf85a10b1e331c9e087c082af32c41a5834d06760d2455b8cab063e18342188d771a7e344c6d48df319ae33e40de803b027e1d6468d838b05460c0467788c10396214457881fb02ad35de6588cff156d346e1fd8cb1156e4e1c14f93b299ff1fd49d54cf99aee09fc66b4cb1996232ac6628cff1a4e09fc6b28ab719f20a846d64cf999622adc6558cff198a349c13f8d650546339c30681cb19f20e1c664c1ed03ea2aea658ccff156e32ac2148d1b1962332413e82a1196d346e14482811a560a8468d4cff995633fc66283df1b0133fe2e38db90c1a163c9c7834f06a245d467f8dc1227e06f46d8856715de07a45bd538f838236062ea8ab71b72174c19e8cf903d244541e082a1078933e63068af103f60e1c54d4ab799560c7c3068ab71b024f5419e834f06a24e3c6bf8cf91af6363c0e083cd007604fc3ac8301118221449df8156a71f32ac16a937c9b0332f42198cc4995736e46554d1f83c607a45614cab8c1a47d457081e916392ade3058349271e4f7c9ee8d1f04fe357c3588ab71b0210c46c887f5107e1eec3a4937d026e0ad46a14ab7869236e4305860d19560e9c06b842504e604dc09882b307022adc00e80151a8612ac04e53dd8692182c306842d050a0b5413d8d2b156e4f7468d53df8692182c3068cbd196210b416a827719922adc65b93dd874e1092670c6a504c133763ac8300995732ac6708cdd1a3e09ec15c8d1a99c30a1413f8ce10572357a655ccab197a32c413b82b9196d4f6e9ea8cbd198a0a0c65853d5a7aa347c1438d26a7b3094c9ebc285117d4ee601e93b8a7ab0a141448d7ea7a7182c30685c70706482421253c18b3e163c142827f1b0235a4358933f27814f4601e89812771305e608882f182d4f3e4fb89f523c14f3632993cb809208a29e4c927128d4f1e04193c590be22429e1c62d0dc14f063a386dea76b0d443fe52c184f64b029d7c75105e54eae305874b107d4e960e1856716354e863a382f29b7336e4175938e98fb19249d04c7798fa20bc63b53818baa174c9634d8984da09ac6c4938104854e8e9d18ca104a234d29d1c25327452af616386750e2507769d2860d03ba2f140f78abc83bb07740f08adaa71319d412151b9807646e26dcd3af1b724ed49d5860b0c1a0e0c2129388a75f36e49da860b0c1a4ebc6c053bf83f64ef60f18af0a77700f405293b9a70a087a6c4c631048200ba648cd1f192209546c453b78cde090a9b0c06300be0b2a6dcc5d50ba64eac13483c3078a0e2c9b08275063e0d0419e833f276e10e42198dc91a4e1eec1298db8a76f35fc68f8d8f19f2357c21b86490082364410f87bb1112350c8a582bf04be02ac67053b5a75617542e983fb258e4ed29d5c3e927564ed61c19386a767167c2d0833b06fd4ec61b2821ea7574eac1f4860d0c164ebe1c18424a75b21f410f53aba7560d2469553aba6c209d418f834b0676) (ReplayFast.packedGroup 6 0x17ec22988450a8a5214257816124a61f82a89c1f503e228daa88c1f103ea29d2a87d4a108a154362b387591271542e123825120454b2653e92c914e95426a84950b1ed20c8c7f3550b865a0c847c355099fea3e4c19390b2aa0f39b424190d6aa0b11bc25955038b76154aa80c4c30a1549a62899268a9ff0c5473d8147035153f637584f0a9f7179c2f485ed16cd2e4617e82430cde12ca0f0c1e1172149969e2821a87a7106c0da926507a6169c15e81da92ff25fc49b8ceea9f30124329822aa9ef157c2ac8174a4971fec92554f5a9ea429438c90a0a9eb1c8438d90fc975b16e40b38baca8531d7c18b4139830638340e98139036247821abc357285153ce02b80330206020aa78c64311e2113447a8896a3db16e48f654578b6a515aa77c1c302b553b635c8272a9d752fc6d354e981da104a278c909179a13c2a73c7010f9633fa6aacd550f29539601d81c30195538e1a89402a9c3094c9ac532380ba08da7b0c06301393a6e9918f611d36010c7594f61807600fc7b04c1f8ace0ccc60f48778f360da20acc87702b105de3cd882f02ed498e2ac855d0f2913c627984f10b0e498aa6fc5a503a553760c181d8a9b7005c00983190c5e090aa6cc48308994ebe1488224912b160444a4c758d361a548ce4c73906a31ca62ac82f106631d25d3c83318a9116e3c485b708b52e8e5d38ba2a69f07b49a74db9906236e293bc7a724ed36562d68d94a66316f49d752bf83624afa6c4c20b1b114a662fe9298927b00fc49e44c590564cc20c4c189098937064158dc09b7317d46dc5463a8c6138aa6bc6950f8153563c2916ca9a71d7c3ca4a99905e20d454c54d18d2a11bc25654cf8e1e142a62ac82f18a9533620c928ca9971c0c67f54c98d063eeaa63d4170539531632a8794a9871f143f354c19d26046479c54bf8abe157418c54bd9012161c2e154bb8f8a201aa5cc26f016d51461779450a96f11cc28254b5a2420ac4a4b54b38b6e464aa58c69d0961514698481348a731f6c37b8609097a14e4a289136a95f0bac16346998d321a4c31e54ad898202daa55c281209952a62f587e6a94f03c4a52c53b294712f428354a190f623e2470c7c711c1527e16d82e1117d527611f82c8a3cf18248f353f588ba15da95ac4bd256903de07b93f4a93723d44a45499871e411aa4bc4bd0a6e4a22a4ac41923b14d163049345239318f489191c8a92711cc4954e779cee401c1239038a9234c2409852698dd649a44b95261a3464984017548f803200ac0b6548da2ea15f42da915089ff13fc40d548b8cae4602a44c04d02e94ff62868136a2bb15dc8ae9174a7bb10449fe415f82be4f72a43c2eb04d20b1aa42c5bd02ce515aa41c1df16b952061758130a8ff04c409d80d70a1a13ba5d3c407174d3ebe0f48b5c8e633ebc398547d965e0f6458e547b84420a729efc24b26d10646046819127bd51e6107820d077951de2a2813aa8eb0ab4410547381e21c14495547181d6468a20ac7ab082a4a341bf82b7078d121e235850f090d51be20c83d2a8db0b24a35c2cd28d301a41215467a48600baa32c6570caa4552a31c6570dbd5186381881692db14ec4b6545f8c5a1b7aa2ec6370dbd23861eb87e680d701ac47053dd836e4f72940d28109c54fbe2a38136a7db191410f4a6996fa0b8c583492d925a4fbc9f68a68a8b70c0430b821ea8b3192c10f545788b2250c9898052a50b143c942545583d22e12a29c1e3155d51462cb85e2a89f078c0f481df155d51361ed8b52a89713e42d454499dca39540818f3ca88f1e9c2d454458f561054946539d85aa10ea3c8c89b27391dfe3c8877f0c79510e4248866a8830b7439746bb8d76131a959c41925651f8622187e0a87f195c32684aca87b219442d543b8f56107c90e543984ee3fd2a1bc2e3158117be25c85ee8edf23c402c876ea86b14fc894543387fe101c620543185e21d2409d542f8bae142aa09c00704854bb63119412a4e703c42a54da9812e4bb2689cd3f1a260c9c6d4490380a249ca2e2c9030b8950b632b845ea8570d3ca14c04d0455509e32a8d34a84b01341125423828a0c6a3d6c7ad0f4e444aa10c6090e25507e31586370dc1507623a85a8a837127c4a18462a5b3189c96c497d8d6209ca26bc209041a0a72269c4d30b82135a3d2c7a512f95066a0c86570bc61f6c36e54198cae1abc36e54178cb208aaa0ac6b10db9504e31686dca82301f40cc540f80be0262a06c2970dc5502e3d5881e8b1f163c2f154098c4e18cc36e54078a224c5a941c0f1225103960729282a80b03c409b54038cba08aaa00d061209a0a0c7e653ff88ea142a9fec26905994fee38293f981e2141a9fbc26905914fd607d802ea7e71b0431e52cf8cae4b3a2b4c521089215a430153f186da0b22614c5070a1611b42a945758b6a15d25d6c94303512e9e20183ff18512e8e5d18ba717594fbe49682db117d4fb617182dd117d4fae221855b0b514fa64c981fd13c54f9e4de81e913c5490e2dc816124854f96287852116e54f8e4ef81e913754e369c5938ca7c30aac1538820a7bf03a411e93bea7bb0c1c9ea52cd8b1a166c0d448cd919a4b329eac18102954f4e0c28070a783420c84585671ee9431e7c490c70ace433a905c59124154efe2388070974f0ffc5d353b3896a12bc328918095131f2c3818839102d)) (q (ReplayFast.packedGroup 6 0x286ca6ccdcf1ad307d44d34a0f93ae145c2868a0f1ad2284aa3fc1f71325501e3e486eb100d28263cb87a31412100440249eb8882006c0168029004627249a389ea9cf310848fb4d178f3e20ec73c4a1b83f6345a4ebc9d71435373e0c18dcea7e71e3488749d783ea275a2bbc5b90aed443e2dc910ea63f1e8c306818f27d54c162ec85d30b511bce1778f848de31bc430d86f298870ffc62152e58bfa455292bc6cd27e5484632a863ca3cb238c455497f8bd625fc8f24c03869e0a7248ed4e30f8113be23584490972121c90884ee91ff495c22093468b1718142358557089224742c588ff121a300a92bc5b724ad2516101866712894b6e982822aa5a338841258fb2962b17fc8f34b1196422c4420292d096232c74ac095ab035e2c4c91c8b15030603b40e981ab25b60e1c58852db8f920f2c48f52d1ab022c4a1b3c2f711b2262c49b898711a6102c3cd94070b060d9a962c1d30bbe4652956c71124f54aa63c287fca33f12d425884550fc1443e0b4857a9a3f108c60bc0ed29b9304617288be981f4b1496d4c098306301e07681d2980b03f491b4c03890e01cca3f4b9fa6264b425cec55f25c922ee255855290171e6c3e492171176202a544d2a90ea927f6467910e93f71f348cf92d88f8700e4a6c43f38f3e54cc956881a835f208c60b879f151232c46038c0f0e0650ec73c921d28c20fec3e187d3173e20cc1e88b9d035e347c4fe89fb1142301445f83872afa0fcc18b8c03263e0bdc7ed90af07420924ad34b9f8f3e39e45cf8c10980f305c3cf882319622a246038833181156b62ec9278973f07a45cf4a89982e2604ad6879f151156b658e8835163d56ae0fd8a9e982f305c4c095ab105e2c82ad5cc1713022c7292bd3470f0a17f432b9256ab5306940ce85a8ab4f236c4698362a3bf14f49444e3787fa38da60ac2f723bd303e6078c11106a3052607c831181d305e60b88331052304a6ccc47b285a3662ad2c64d0e6a1b7aad1c0570906020c974868cab430e9419d8316a2630174898830381b221d444e400f840a099c45288bd2266003c181559f8d561cec370559d8156139ca92d52504cd566e3318689128e45cc47855998b7245528ddc043237552868c780430ace5282acbc061033e0262acac13f19b9564e46f9368ab231d1c119558f8cca43e2ac6c04b2529562e2d187c0ab131f043d195878f3a0c62319c6330dc95286a50815c8ee7159c021813f0eb20cac3b949398ace010c3ac832b127156168a280cea5374a6c10d558383da2cbaac0c0ed26f955fe8e285a8a8ff11ac25c947ea4071e7c901557d8b7e1e7c41d8a8f0f8155ee2ac91b5268e013c8c49294a3a347444b95579836a178a92fc3b924bd55de22984aca8af05aca2b55758f1a52ca617d1eb22e92d066178b40a3db1e348f64c2f83ea30baa8bc1831c1a545c8f0526fa4de49eaab9c7790f12396aab8c449212555be32887c08f2b188c33487950f8155b62ef85cf0a8a1154271556b8b7612d21abc65d06ae0ef498683450ebe45a46aa55698cba0d5aa6cc64329b1559e0da87d708360f0aa8fc6670d4a547a40cd173229644c430d88188b3b16742c885a50b2e4b2c24c869ea26b44d47dc824f1ced44d610882551ced43e689a8236a0cb3a0c881848321f1390e83284831c8537fe01c8dfeaacb193436e5563884603f441085dd0bc2142c2d281daaac3209c52c555fa97e178aaaed27d05724bd28b3d13b0d62459c139555ba2a6098aaacc20f041a0f1aaabc55d063555560c181d2aaa7450c0695551821604146fc554f830a2412aa6c243033e001aa2fc62328bd552e24b806508f11ace70381171d1913de35984f7098d19ae33592cb092255262db8464aa8f06cc0e9529d808a4a7422646f78dee4a22aa2c08b012e067c94955438c7a448c3bd8309250d526ea4d868aaa83060c6e9553f92122f344b98587100554f60238174923f0bdc48f88d8aa7748cc39d897899ff06d467f55398bc249aa67fc417223d2a3e45087d319fd294654781f514a11e46200882d0f22236244dc89b11b154de365863c9287250c8ae5535831e0752a99c79f103d08e630a861d0472087a3bac6470ee954c63288464a2fb09d437047758ace46ec8be8774aa5f159c8dd917d0ee154b6273871d18d514d62738534aa5716541bc806ca8b7229489e88bd28b531ae634882f18d5543e316869e981f20cc6075393a9b608aa14ac2950692089a036c2fd048601b42d45391848a42c69c9821c9917199c1228c8a9fcb0a649d04f85a7164e449c64f7f803a005404d4f5b85224f32425cf5b10963dfc19783211f093d9e0de81bf1d5d3d6e7ad8f671fe60cac7ed4f6786460cc47f24f5b9eb63d741928f669eff212c7bf83291f21212e199832d064e42c205ec01d002a026205dd0831fd6091481440118666159c1008647087a02f410f80bb0022212c47e887b231e03240ad40bb817602fca87815a817b159c21e8889111e2244420887b11f6056c05e918eaa531d6417f55278c920ccc020821ca4cb00e49328082aa4b036c43a88a8aa4700541358228aa43191410e551f846e0024131551d8bc2076aa8dc829298552f6169843aa66b103c99a413981de150409c44f1979a242437584f1039652f2a8cc7c90802201aa8bc12b0362074aa8ac18501ce074a929c0970b7a) (q (ReplayFast.packedGroup 6 0x944a4d888922e64f7c2178d41057e359aa95c03704a2526c444917327be3504337950d8c9a1d1434f54ef84a21c9c242868ca8ff156423d84831ad61374a164a5b806e176c2cd949b111222448b9885f292a337c0e98057021651fc52d549b98d609d471286490c8a35cc3db8d6ea92b0ac41548d7126d235029e8c11719693f9633492a6885731ac1238d41054e359c14c842b1ac531ae9e88fe518d622fc65a82890fea358a9e8cfe518d654ac324950d293635bca4a82491ac63504197874b05e60aa40808cdf196a029414493d0a9371eec63554959fca1fd46354fe5aa1a31ac3dd8d6f2a5e54ac32494ef0e9620fc3718fe5099252546b5953b1ada11f4a4d844caa775434a97952b0c92558c47d8891129a549c3458cf508f6120ca9d8c8caac7463c3e1844d19ea323423d953b825e068404f549598d654343a58fe50dc653bca97952b0c9217642cc865709ba1b7c6b686ab1ae2208438c86871292222c10e9527065e0ca467a8d63292a3582a97c6650cc635041558d709fcb54342ec859904924f846a04c6baa561d9ca8685990b1a54eca7795632a5e358c6ba952b0ece54342cc858d0f824cfc7f2956f1ae231ac097812d191a337cabe952b0c9254342ae8dff054e35846a08329048e42c2635cd712a1a35d4ab185d70b2e35b4281871d18d6139c66f82ad2afb10c46b3556f8d5619a4acf869f23661c4aab1c5d90b32206c40b82af2a1954fe1c59184a4ef120c93b553b8e8e1f02a97c4371ae954ae6b987b51aea4f146b181af051232d29e2c34d278954366ae950d050a32d2a89c373059954366ae88bf04a609141288d6f1a8232349d48373085a359aa78c7bb1ae94a9e2ae855b0c9a4a9aa77c03d196953862b38d72a9b3015c0868082a78b1fe49e254958aba157c1d28343063511862eb85590b924a04230458f8b1a163aa3fc1e300fd4fd644e887501b54f1632a9262810b00dc10b93c50109456e352936922b6098a1dac3b707694d3e019811b01054cf69a79513155e07f451952a5836a4a92948c45f252255ba3a0c74125c51dd60218774a63f1f5ca4a52ef907254ea008c04100214a6601d94eea4ef00e4a785267865654320fcc04503f1303e0928c0e941309e450449b98bf226e247fc83d11fd1dce32387729017102c40551bb850a53822b4c5e90ad111463258450a32f0a448cb5185865656528b5c6ab2b4937fe1b595a08def01cc6ff44c389861bda887c64723753d860248f60a1d70124a7146bb816a1aea22dc5fb08b536066c08366882b1f5c20a50398b724a62228c04508a132c60c19333244d28e63ec927683f3192c977821a83e701341a7822483d707cc5488ad903d62e0a0f9c1f9147207cc55841f983f232c27dcc45908aa18026e7c327065640526d8c5fb27e91c2e38590a89ad335a46d88fd3049a401a6d8c249048a42726b4d039203a094c7dc4d4d8c8e54ba695c60d0bc6166c0ea4cc98d6245aa545c511151500a61068015005202bc25b44c58f361312658ca9103de295264bc5bd012a06a2607c123022e3b72518ca6d14ce209c53546139c4a184c9914a1b90de218a50cc0ed059d284e0de9184942311ec23c4a0fa89e332454d81fb15e12826352839104c126de3889562934f110422184ad025612ca4ccc3e312ed263e375882d101116162f883dd136d0d9e2c28c971412263c1b3899903e227324ccc98f234207c44d3498f86ce26648d0898f03da264a504c58506ce48e450649738b4e54aa2c3c5110bd216042c3860324e225ca503c0970965200e2f484b9266e54fc401892f0b02180a4ebc7390e6e3c3408390a0932b16ec259458583fa16122f6c79f106e32c22c2c5ed0b0a28444ca458593ae17b48d0858493ef346c4f349db8f3e20ec65845ed8bda275e1b381f51399170e20285c293a31a0c24545eda47217b24e4c79f196127164178833146126e61f1951a936b1e7c41d9266935320b44d449af8f8e181425c8c0e934f51fc4d345698b5615a24d5d31f140916164c781ef13250d9e1b385851a5626aa2c2c3671436275c4da89af1366373c51587c90c1a35345028a230c0a278c0d689b9143212e42fb83871402485c46e88d10b0a248a4dcc9e313720e1c50049b9a5ce20a43678a26936f1dac4bb49b5880228ac6e789b2935f0d9c50d89b30c1a0d9c31a86390c7618c43148dcf1a9a346c5158a0511b2263447789e3079e27dc4d6c2e3087526ae4f9836786ce17b24d4c401280d17b60f481f513790d9e50d94d92afa286c4eb85ed1ad21f1c30685bf03064fac1b3892f179a282446c95a686cf17ac99e836719de07d428689d11b624fa21b3c5eb267a18346a681f50bd60f44220801b005a00a401189ef13b6215c4e889770ece443c8b689c506ce27522f6d57d0c1a286c4d48a31136e353450388d9131624dc4d585ed0bce27aa4d5c9d7267a284c4d5850d0a3a146c5078db1152d26ae67781f513d526a6abe8a1b13ae11049a389c9137226bc3e484010b56179cad58cef02ee24bc4d48bcd263e501c2dd89b5135620f420e90eb08921b3c4d655ab93ae146c50789b49393275c3068d4d003600b40148023139207d442b49c988824d1c00d802d0052008cad581f5139156ae1fe85ab0bce07d49f489ef0f9205dc28685171b622742abec82f2afa569e0fa89eeaafb) (ReplayFast.packedGroup 6 0xa5614a889080b7199c11a400b84f6029c1eb805b073a1a949b988a51152451413d80a7040a0c7c2ac834906a233f46df803b027e002c6d789030992033c26e81211b65002e3ac88bd087a191c42791330cc2002a1cec239072a0d246d582c11b75016e1eb8239072a0e741cf838b063e3494678834d1a721d6402d41c58d4a4dcc38d86631156238c376405b9a520dcc09f803b18fe08bc13d80a70aaa0b0415f8d3719b61a949b98107114a22a445588bd228a21d447182ff237a071430e84250392036406e805500b613a49db89231a66235438d866310ee1bb230ec0a704f634dc9b988ab11c622a443a88a5117a041c35285d90b321ffc40b861d0dda077c330800b01b1187638d87bb1a650f5e11c827b014e0f5c68a8d2519e20d3401d8d390c3e187469b461f827e00ec1ca8d2904f6029c3f8803b014e081496a861f0c36284c44b8acf1a66193439a8669058a336c02e93231082092c479869f190a11ec252910f1a592b3e1269363058a336a509c03b04f6029c4328a129133093469943d784720e541c5834919fa0e0c1a48d47007609ec05383d70c3b1fc49b943d79b5608242ae855b1b760f5c11186ab1fca18f46db8661049a396c0538425058a0724672810722610f5e6dd8dab04f6176c2cd81af1b8a205421282c503a508e61eb827b014e0c7c30e803b027e08e412f8d25114a0d3445e91851a7108e611c945b04c9187613d80a7063e33f4678834d007a343c324821f085710ac44443d787ae0d2467e43d784f6029c01d83d7027e00ec13d80a7063e0c0430e82650fe30a5445447738692324a215d14b04bd0f5e4608295a28a284a0b9d153019d01060208d1902e6012414a8349282d05ce0208d19052a0d240b9829b236d05ce0208d19052a0a6c6b780411a320a541a485970b1a260c25993c5284a35cc67a8c8d0082346414a8349130635ac24181731aba095c2ac856717c10a560b98d5d0866358a103c47b229d05ce0208d19052e010468c91771ae605cc02081f31a3105ce0208d190bb617642ac8cf5227e35ac2b381731ade194c8db8295196a0cf46b18d61078a070c3b98b4d07ae2c6a0b9ccf50082346489f8d6b0ace05cc2cd858d0352165c2c681730cfa12cc6468d6b090615640cb8ace82e7010468c932500820a5c68c4041808233d4a3f842a818b15642af816e808331ac10880c51ae635b42ed859b2162074c0628d730bb2157c2cc8cdf1a820a9c9f08d67008244bc1e38ba28083359c1558d71018a35cc02081731ade191463582750bb617641ad836d1ac20f1c09f8327043e222445c8927040e0bfc1c6861d1ac622641a68d750fe20fd266fd0b119be01040b98d6f0492199402e92f7293542c61088c6b018a35cc2ed85d9196a06f485893c51ac60a741968afb055a0d046b383c71ac20e3457f50b182e635bc1298249254e35726b6d3c50539031602081731ade19142158c6b04ea1564199821f1122451447d80c5020242c40958cb51ada06f49e880d51ad613249bbc04b291542c666f80c5020231ac13a804102e635bc3228333043e22448a28cb5014a4dda062cc6b04ea01040b98d6f0c8a0ccc10f8891228a22248b9842b018a35ac0259391292a350412486652162265ca70842b18d609d42ad855f00be00bc65a80a3019d42c60b98d6f0cca092485894e1a646337a858c42b0096017c04d849f216235b2a4ac42b0096018c04d849f1ada42c42ad855f0856012c1058063005e028c635827502e635bc322821f112245140678cb4a72310ac02585590992522a60fc6450492199434440c598d609d402081731ade1914199821f112223ec447887b0856159c8c7910f08f60312428c33b053903162ac80c514a105ce2158c6b04ea15649a18d6b008a192c60f817319ea1edc6b9856714a20ccc10f889111f621448c7910f08f6031604f819502ba031465a4173983e10ac2ac93431ad6192c0228c6b04ea157c0d0804702e6027c18f847b0956087c6b6889111f611342668cb4983f10ac2ac93431ad6192c0228c6b04ea08440808cb528fe33d460f8d63053a0cb4094812f043e337c6b68891014a1334ac24c1f885651fc67a8559268635ac3258045183e35b409784ab025654346ae8cdf278a19bc3348d731a8235c41999390983f10aca3f8cf5196a15649a18d6b037a175c2e4850d099a138c60f8b67069a5382a3fc5590abe0684023816ea7a3159c8c7910f0a422dea60fc42b0ab24d0c6b587b7183e35ca858c11f1969296e23d809e91670ccc858442b991a22cc6ae93d10856296a9e8c8b31aba0bac635442b991a22cc6ae93d1085653c29e8cd6f28fe4f44646547f991a00dc4598d5d04aa526c448885f29de35b4444917328fe020c02b949519bd53be242808300ae016466f92a785523502459cc8d006e31ac13a82512936222c459952b1ada049c9538d710e420ba2953cc8d2a5635b401b82512936224c49492a729de35baa97c1fb010d4a9e646952b1ada049c01b82512936224442f85590cd24a9c10580191a820164041847b08fe54c46b5552b991a54bca3f8d6f2a5619a423d950caa573234a97947f1ade11eca958d70aa5f323401b82512936224442f82d329b2337c65a8119010601646a0953b058635bc6468d712a5e53c2a9dcd5d18d609d465a82c31ae21c6c981552f806e))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc1298251193d1ade64282571a651a162c4800b0bb6088c02a8001008217642cc859b056a0acc41081db0706090c03186b70cc21bb40e186851a4919862ae855f04d2198481246ed96262c842078ae08d6f34a41288c948d0b09446494661841a15742ad826d2421162600080410b12187e106855d0ab61ac432c863c8b13088c00080410ab219bc2c4825706a20d246f48db7050e070c148913f1636159c6eb45898446000402085890ee60a1c0e18351194a0a4430cc559227e2c6c2b38c988b13188c0008041041a156c2af8588852b252c342422380020104106855b0abe088c14a86230cde342c12b8c830b130124031822904d600ba14ac0010082088c106855d0ab60a5464182571a16194c358863c852b08342ad855f0092018c01786592a45088e106855d0ab633c41298d0b0cde081e358918680ab00040208055040e33c411182450b11088e000804100aa185c1038cf1050a0a5466c831f042e2224448886f228a088c2c4c2b719e5081e0008041057a081a1a0c24511310bfe3da8358852b000415e8040840f10cc1034219849a4d8a103c0550c2e0004020820704320a541498d24852b09d418f8245042e2224448886f117245141118ce506760d346718ced027e54a41ae82bb19d1088e052810700ba46f40ef80d88433081c00080410526088a103c0550c2e000402082070432088e15b8d4684330c7c19d834d056e35646a28d15027e0a14324821f111222e4a94918507fa0aec6a5420780aa185c0008041041a081c122824d0431081e106820727ae08667f28d32840f0c7c332820706760d3410c93d919b508661ce86652646225c44591bb1a4234e409f8219057634a2103cd2519ca0a1410b88df264501560008041057601520a8c083040e36ba02ac34906a20cf40008041041a1adc0a8831f057a0adc1118055084e352a02ac287084e33a46e68055049a510c9b142239b2636fc67e8db71b5633946a3813f04330d741269363229254a20a8c55d0ab619a4329863c80ab36ac68091b919d1002e14282871a490006000800b05fe09ec12e80550432054419d82d3067a349414e81c3035e2c7c39f8d3c82a3002c19d825d05a6088c005805504320bfc13d80a70aba157c19e8c111a4a539421388631a52452c1b582c5063a336c1c58d3a80ab002c17f827b014e0c7c01e805502a2162414a8cfd068230446878649043e2224448914b228a032c30c838f04bd0a561078fe5068209ec01e80a7063e0a5430ed3ed043e19246f445898676002a0a8c21100160974169885080ab002c19d82110002002c17f827b04ba0b4c18f85db0bb20a7439c8151114a44f42c482450c3a0e2c1e182c11a8e0154679461d8aba157c1c1831c82a3176c13d8b1f0016029c12e85d90aba15642af861907f60f0c12f831d071e33f41c081508c33002c13d80a70aba157c12f838b063a0f3c1b58daa8003002c19d80008c2f00f401d8cf087af15642cb858d0c2d0e7632286411a710006005820f05fe09ec05385d70aba156c2e4839d1a0e04843558fe51a161c9c1eb84c909c6195c31e86610cea33cc12682e926aa22d4000936a87af002c10782ff073a3f94683827b04ba15642cb858d07ae13346828617a91650b402584b487af341c1078fe51a161c9c1698223035e302c39b8d10873b002c10782ff04f6029c18f8fe5073a377419e803b1a5e0a549f6439d8016083c17f8fe504ba0b4c1ce81c31b6e0cf414e93d91a490e76090820f1fca00ec13d80a7063e032c433913d073a36dc9f6833d1a490e76053803b024209ec0658867227a0c7c213839d035e0f5c3938b1f0e6e4fb419e8d3c87af083c7f2831f1b9a0cf46998217048a0b046a9439d84ba0b4c111c33d0539002e17f800b04f6029c12e82d30aba156c67d839d1b26070c1eb8d9d024253948a288b70d56185c14e8223041218f47f286751b3e3514393824d05d1185e0d789c11b4e3f9439b8d9f0e4e2c7a1ebc00b19f60bfc1ce8d93084e365c0e1803b04f6029c08e94e510ce23dc89e8cfb04ba0c7c39c83d70c2e151426484dd1b36463c6d186191b3e190c10f83511a411866334950c8c2f097416986171b3e3f94104829d283d185e424913d063e185c9f68d208c2f1aac2ae855b0412196431e86751a8a09349b182c519c50f5e35582d30aba156c5218991053a088c7f2863d1482367c33a824d1a890e7601d827b014e0a541ce439f80761fc217fc2ff0866002c13d80a7063e00ec1cf833d06820cec6dd8d251b7e4dcc32493ac873f09ec0538da11b264dcc452913d073b0c7c1a4834d1a4208e46d142ff801609ec053831f19f634349b9833d068222946788d0f227a31f211cc649043d086619e8cf080ab09ec053825f11520b849cc400b886609ec053831f04720e54005803d00aa33f4680834d1a1e192410f888922964dcc68682c119e6091410c82c519b10156005803d04f6029c102831f027e0e749b988a5115244f445e8217043e094c12286170c32192417f884f06b601541eb834d073d0f5e6a393b71b6d0e7e6f493b71ab10e76005839f007a09ec053831f07ae00f413d80a704a609146a987b7073a35621cfc00b007a08e41ca827b014e0c7c1cf8dab069a0e746e8439f80160b041cf43d7852a16221cfc03d04f6029c18f8dbb069a37b41cec649043e) (ReplayFast.packedGroup 6 0xf743e987d7062e2e9471b82f7101e42cc41884391786155617790788a6b03b499e4435858640ca1ccc1d5141d0d7e1af8399086913ae8b4865d1aa910d63e5842783ea077c5e2439da8c61b8a1ccc35f07321f2c3eb81f5187d0e661af81f50fae1f4c2f0926b062e1f2c11183f507320bdc61843998bc249ac3e58c3107fa108c855435f8fae1f2c11183f50fa617845a9835f062e2d0c1fe82f72156203c859839915ea0e745c2440d91ae23921cec43903f6183c0fe9079156642b452b812d2aa90e663e5945486bf54e43e5945515e90d260a98f888677392c127908685ff09547d94235831e03b40ed4233a04e4204122824d04963fa486594f91cc1088e1e5944c842f0f8c1e88b2482a3157caab405b880a48bc8bf40558f4a36e2005c41724fd0006119834902a20004020800b06be0bfa005c00b086636aa005c0550b321764410805b0692088c0a8800b000201042ae855f042e0d6c11a831d05fd08d613488be842f22fc1c185db0b360ad45ed81db04d2103202dc39900aa165c2cc867b00b6109c6a3405b87320c7c11181510c2e002c19d8217111245cc02a839d00b608d43328de6873b088c0058151000201041ad8661117d0e663dd834886bf15742af83b306d60c721a4c233087210cc6e242338446002c000823300810cee00581510002010419d8d3d035e0a4c0a8833b086a349219dc15100aa34dc19d8d330e3633c4111800100820d241498d2503862c2c3a486d31a5e0f5c58184cd1a590d3624f924e8693002c11188be8677054400582230002010411984eb1a4908ce14988be8017054430b822300aa00040208275050a002c6788d3706920cec1198d2c8677081c3378d150ab24d0c642811927be016444b889d228e217c041847b2a620cec00a834d1a4225f4a9f8d388467081c32686b11a6e1564223823306be1b7c3fa87f91a7a34e438f856717e90d7e2eb85970b921d1434985031a5e138c5f48be50a2e2f7a1a4c001008205443588055050a33c40058275044608342ae855b0b2e16641af863d069219ea1afc28502a200040208055044609d4005835f1a5a34dc699871b19e2156432a8d390ace2fd43658be701922c1a1a4c35f1a5a34dc699871b0d6208342ec85d70aba156c2ac85970b320ad4159850b19b620846948107069218f432a8d390ace2fd45f68bf709ce200469787491a790d262cd82b50bb60acc0ed8d2919b61ac4311823f0692139c6978399073a1b7c3a48547146234f21cec3eb17450e6635885990b1a1b9466487f50f810d7e3588d37041a176c2ec85d70aba156c2ac85970b32166c32b863d0cf60ad42858cdb047e0acc4108d2903b60d242738d2f09ba4604372801507d625f21a4cbd717e2103c5ca415180aa088c0a88349000201041af8291117d0d7e2cb859904ea0a1c89f8cfd1b7636dc32c861f1b5e00ec38d82290cf6012415a8c9319ca0464ad14341a2f20ba20a8c65304460004020820d0bae15742ad85c90d620a447ad81510d321d1445f913f04520a1c27180150dca25f41f58c931b5e36cc23f84cd17bd05460a880010082465c1a485d90b924ed20a8c0010082413c26491970c3e19bc7ad822300aa15643fa87ef0682351c6498cfd1b7636fc08c803327be016444b889d11ea217c8c7815086830004020829104460a1c45f422380aa000402085970b32088c1af824b073a0d0430f82910cf606bc9e68361194e320c0e187b50c3232921a0c39d06be092c12280010082156430b8cf1068232149a18d2d0a6a349419d834d0526348469c81af0732159c69e82e50e86303229ac35f06820914275c7bb086b10d469e44e98f6e1ff21cec2d7050e09d41af824b048a0004020855906c2185c6788341190a002c19d834d1a4234e49a183998c9a1ac42eb85590b9234b411992670ace1f7c52886e51aee1b7a1b0d3250ee50d7e111835f06c20a1c1a48d46872f047406a436186be088c6798055000201042ac85970b321ac414886590c3e44fc0d782290cf6353c6ad80150e8609cc8cb83eb0fde351c9d28d5886bf088c00080410bb215642e48d15050a094c1288d5319124d0c6a786b10c9a0d7c26484cd1aa21d14ab286e10f761edc14987fc86bf0c7c68a8cf30076192c10f889111f6463c3db8d588447000402082230cde081e106855d0ab6081a119c4c9099a34bc3a286b1052608ca111c6850b12088c02a800100820c7c35b861d050a0b5c16c82b51a6e34cc66d833b069a348469c839d027e1d641af95291182230c4888855072e34b432b836086bf1d642cb85d70a16336c63f8d3700c6176c2ec85990b360d6c12182b30c46208469481db06be461446088c3122221541b08d2d072f159c3b843618ab2012c232948b08f6127c26485351a5d0d7e1af83610aaa156420483970732102c5e08bbd0ac6159427484eb0b8918762c486850446015400080410e7e18741c185db0bb216642cd82b50566208469481db0dda09a45d1461d80760c7c129834d0c3a22448a291bd056a33aa39fc1bd04451a162c4822300aa0004020831f00161a14311866f109e070c35b803b0bb2166439f82b310421fc42cd82b50bb60acc0ed855d0abe094c6758dcd237a1bb44338d89227a012c10f864b1bad213e69282531b6d1cfe39f83730fe3109c694473f84a60dcc2138dcc8d6f)) (q (ReplayFast.packedGroup 6 0x7ec4d24ca78bbe537a652c5cf0789069e0d3954499471b2436793472352013c91e9294993f016433292ea993716442c9867a99331f441e24c958072568a0d1c4450345324e2e585cf016d32368248edf0502421a644c27b050e416a642cc8520c20a1c7694c8584f609e477d4c838cde51a263fc605059131f6a008c7d2872423263ed1ad04f23f62281c443088a140c1b34c6b88d62ec2623c6ff0d261d52608c5912b1530369bb84ac98171df431e4bf7815e04da0f7d1e30ff907960f781e515bd1df62fe87cd0efa1ff25fac6a52b39068e22181a306cd2fc65f88fc105060a1c75d4bf19df63fd4142908c8c3f187c01280150bfa4c3c5ef85b52529181638283670df117be30285ee97db2fb46bf8cbd0502357a5f6cbed1aca0a1c65b4bed84f609e46624beb955a2bbc0f28b7a86230c441bf4be7809204c20d1c5410a09066e0d194f703352f9600f801302e92f8693e84b6973f16e45cf44d38a4611242694b9f8bfa260c5cf92e497bf17f42be427784ee0a147694bdb9fb2413413f8ee497af14a45f54bc19d763f6413d8fcc977b1a443c14b9585a6049c08694c08f531c343d494cc904b2c2c5868825161d2df63cf881a96371e7c1af881a9627188c316930a959f0c243b245fb8bf616dc8aa41e183c22bf255fc4630af528d62de923e9463177c2e7853b01de138c025813282ef10140bb45558aaa2f4a503cf851382283a267ca3503ee133a4e0c5a30b26281a488c1f503fa290a30bc5bb0f3e20ec91d44cf946a07ec0f18a6288c3106c95240c580961182042c5a927d6133c30b8085138232ba042c129190204b42ac855f122228c423080c508f609d414c82a9198632cc0b78059048e32b40cb832d010928c60948c81025a040400c804f195a065c55f8a3107ad2afe0948c81009e32b40cb8019025a333408084551462333c2428255157d28c601b82a91fca32cc6688059048e15ce03f857326d103160948c81006e04b4080846108f60aa41518cb300820164123808310b6222c0628cad032e549c66993c5198606fc13e8a9e922304a4640812d199a157c0d4804f08c212d41548cb3048e1eec66a860f13ea4c2230bc4cf05de16a42ac855f1222185c02780c5070e05d230bc129138206a430b49c1852e44fa30bc2a90c2d237e32282551c49185e30b82a30082029c26481290202237c642827f019e218c8a593730562328a46fc12d0546010409481010562185c05384c9226e237c4e080cf1462218c6ab914b26e5270613f89c119e2065c5578ab10a362aaa518c0590c2e029c067886710c621748a593731a6e3434123819700fd27064e081bd1906343446a8cf2922316a4267812d0252244402781a9142f03b45074a1396d207ec55449c1837a33c2488c5592766118247dc059048e020a46fcc9b1a5e377c46a8d50918709fc1408d249183188c9e148bd849e1dba267c129025a16a445e8c9b1baa0bbc46085d70b92138c25784cf1132120c6ee8129025a326c2eb85c909c612bc4618ddf05523544151804111aa34bc14b89530c5a564246ac0a7048e09fc8ad48c38cd24662267c129025a16a445e8c9b1baa0bbc46084af0ab24c1446184cf11aa0ac42eb85031bbe312c375947518a523562eb8559090611246ee8a1d1fca140c6ef8c670dd651d463844cf899e04a40968c9b05a6235424188351f75235607681e903ea2ba2461c8c311aa11240fa8b5e91ab07d45be48c3989e112463648bd8b520bbc460812d0bae17242718129095e22f446f8c99090a375c46a85210a1e148c6348a21118523560948c99090a375c09685d70b92138c46a88fa91bf04b409485d70b92138c266847f08fa327c46f88fb98ba07a462480ef176d237e09685d70b92138c46ac52d25a6285c62b88c39fca140a460c12d0bae17242718129095e33346408ccb08fe22f644c88bd189e4b4c62580ef29062ec245ecc490a4e03bc0f48bb29133311c0fa8b5690eb1ddc3b2476f80661dba185c30b0ec921562db85a890a30dd42d4484f8bfe138a407c385289d1fc61b393070e251f5615a81308f134c3c0b847739cc239041ca8e568ee31f4c3ea8e5b26151bb686886ed21651cfe3e987d51c2a4c2a376c39520c11ade0d081308d0b199432290f889d755a427542ff85fe38ca327c35b0711187e00a925a8acb16dc2b287890f811596328864f22a90d7e1af861f0bc215921afc35f0cbb198432e8b2e8cc307d40ef8ba08cbb07a4571461f86be187c55081f5158d187e1af861d83f6560a2e2c385141d162614e855b9d5206ba2aacbd905ee2f721afc35f07ba1f2c3eb83f50fa6156c2c485c5141e15541c283171c6e2cfc30cc1e915c915569c68a0f06be0f743e587d707ea1f4c4078385062e155441981e921660bdc572455587ba2cfc17b90b3106210e42aa8b828b8b1f5c57381e9169d16262ad87d70bc216245a781fb0aca2a922c4c7d70fa6178493583170ab60d7c1ee87cb07ea16240fd84231c6e489455145898fae1f4c2f0926b062e156c1af83dd0f960fd459f84231c6d156e2e281c90ab616222e2c7d703ea077c2ad8ba88b1307b42f087d703ea2b2c2b2c42324490bfe17f902c8ab70d7c1ee87cb0fae0fd43e985e10ab649ac18b81ed03ea108c71b92251591158e8f081a88ab70d7c3e587d707ea283c0fa8f85070a) (q (ReplayFast.packedGroup 6 0x2b622aad239267912ee0fa8c78815b07c41d087a5015a208c41688350aaa12ec0eec5f3152a30940aa83db0cc207746208c25145628a40c1958101da30cc0e985cf0bc20cdc3b387fd1aea0fc2330d1a103b912ee4168835097515561c384bb83da2b72056c9af07421e943308db703ea077c0568a7d14ea2a5421fd2e7070a29ea056c0ad17422ea45e392e71a9d02b66dd85bf0c1a060c60b958101da38341fd81d30b9e06ac2ed85df0362307461b8c13015a06a49e78acd140628148f040ad8f92181c1fd8dbb0be615842ab814d02ea0684009804d196e04c4a09850d05a60bac150843b13020fc489388e511ce23ac76388d7179a248444189610aaa1ccc1d189a9100a10fc35480ad26321a0433f87990975304e6128a29145630cc5fe815523c20bdc4d688e7118e04c419a82eb0426304a61bc3fb1b76306c6208a0b141a309c5ee815523c21e6c4d688e511ce2f344418131131e0bac1578c391302529c98c8c369b770f3c1ed8c1a94f310142008a788cc326bc6dd83db234236dc3304dbb935e0e144d791a11b6e3e143d281f503be2e845d28bc702aa1e6c2028b99135a23944738bcd0d1e263c4048bb90dd203c4a539435176a36545d84db7870e26ba6d9c7d10f3a0c2443a49af9b4626bc1e781ed03ea2b2a4d7ca0f1b461e940f689af1b57560499e49af83ea2b2c56e8ac907fa26bc46c4da78bfe45826d1cd452679366e0d581d2983303f4a5143a198320e1460c87a50742366c6d0c1f103ea2a4a6cfc1b5082e4b1a6cdc1f103ea2a541c38a750b0a29ea60cc3a126792b3644d89ac946b0ff44d643a1959a28d43d28c771b3e0e840fa8c3f070a0e1c61883e3a5ce308a1d0cd9f0f4a31dc5668a3503ea0f8c6d081ad08020f941c28d9b07420e1c60c43a188021f1466b8985131a477447783a1135a0e1c2aa4da1870e306c2c28385184d367e3d28d9f03ea31ea6cfc7a518ee2b3451a81f5188231e40d687c7070e30945fe82e3081a0e146194d778bae4a02566ca350f4a31dc0f681f5159a2b6c56c8add159610041f28ac71aee365e1c18ac89aef10040fa81ed19ae26be4d7898c95771074a9a4a358f4a2aec1c28d76912b025c3dd8a3487cb20a41f185f30ed622541f24d779576077c0fa8d772342109a6bbcd772342365a6cdc3871841365e5d28585070e2e826bbd1a1178d2aee0ef81f503da48e455d4c77a6ea31dc419882918f135d60c18e0d03a6173c0d887fd23c20a640984d738bfe1b6c1f887fc9ae31b649b24d6fa8d64fda6b6c657096135ae09492fc9acf108c6b192f506ce2f826b1c423136e03f42d381d89ac332148464d5f92f21b148e9481f88460b3a40ec81f103a169ca8e4d41883606d41e3418d831a4efa3d2c7a51a8235761c38d5b86be532a4f8c1f503be27c2450c38506ce16fc41d879f0c161a743db88a12406157418a8d59803e06049494d5782aa0cda6a0cd410f49354e0f68ada9a83345c5074d398e220d9c72d49fda33a49e23d2c1f513fa1e9469c8f852492108c6a0888d07ea0e140f8951125ea29f453d83151c6d34de17382e314cd27f60fa89fc9787025c09a49fd9a6e1e9468f88c583be2f0a2c0c3db042d0cde17b910d066e23142c1858113f9353e1c28ba49a730e1c3d24d378f4a34e46a781f503be347c1c3835f24f21c441b38b1b055e1c243868385139216fc3cf89f117522e945d0815505ee354c69b926f0f8239cc2df80970d3653fc43a863c9aa73df473d907e9a9f1e9468f88371a9e0f8c2134d4f83ea34e43d28385106e347c21381df10462e946a78ba9035a1f1c1c3840d1741353e0ef8d1f106e109c2df879f0c1653343d48711070e2e840aa876b0f6a1eec5cc8d4f05d647d41fc82131f2207cc7f94d4f9b1a428c0d3806d1ca6093c8104d3985c61e9468f81f503be2e623d2d33d141e1e940fa81ed249234e26a5c4491de1351e2dd87c08f4b07d450781ed2b022b646a287a524922b6a56ac0ef294926be47789ad15811e963ef8ac915960ff41e781ad0f3e17cc2ab8423136e2b544d78ad30f4a06f477783f705d650dc76c47a581da0ff44d889b303b2075c913956d15a214646a382eb24022b0434187a49a8f04c49a48ac105c63dda6a2d239141d25b6077896c93a314644e846018ce61ef42d440b18c0202c25e4cbc91a6d2b361e783e3159935061ed83e3184534e656c883115b52f2641a8833179134de5e28831178534ce38894cc9a5b024c09a4d2988364bf20c8c18f046a03b40c8956d1225346607e91209a2b55b48d148e1848a3fb23d2c8e105b21e92687c54127f534367728e99022a3c32685c79f1a0f4cfc67c4d0581e244ec1664d019852153a67ac5dd0bbe0f02679c50b19db172c2ee87fc8e7f1c6484344ff8e7e13fa206c3fd07960bdc206843a99d7025ca3b440d881a0e82674c5cd0bba138a31bc637005d338e04b869e99bf151c9094cdb898206e407194b899b31afca9b4c73905e31ca66ac50b06cd333e3cf882098b7169492e42d781860b5c76b4b6796ce07d462d4b8f812e28d23f1c7c50f3605f42078b8f130a261c4b388d30fc64bc43f349d18b6601f44e84ccda536114260ec60d06320c54a5f87632af11bf637e949284470f741114217842e2ccc1e78c1c999339b47fa825521c932f65c38829170932de0238132996b) (ReplayFast.packedGroup 6 0x5fc416879b173226b44728bcd19ae20244c784270dd22ee48da934701e250d4a539296831b07d40ef838702f62e845d286a909222f145e48b9905c606340d68ba8831b07d40ef817b070e12445e2835f0f3e182c4f989f11f0a1aa42ac85bf299a10643d4870900da06340e385a9042a521c9848501012e490a10ac6e308b61b7a0e3c181030a4c24017926104de52bc1fc418d8e222ee44f995730dd216fc0b382150af62ed4223845918d613420bdc385066a060c30683870ab216fc0fa83392666383491c8dbb02f606344d58b411406309c5ec882d0f920b8c21d8c0911ca06c45e6802f100a501c3cb941d185506360fa8335070e0ce491c817b03064ccc3308dbb1c1a1ffc0e38a231842288461e921705ee4b9c46d840d1046302407688d30f0a46d42f081b106c606846b9802f045e063481c41c783ea36ec0c18e0d038e302407685df0362202a0e3c82d038e4b9c5e9480b905a1e6c5058bdd141a00bc4d688e5179a263c4048c390dd24ffa19cc1f503e229ec5488a75105a4b9c8d08a7c866b0e140c183870b7e07d40f88339184a30cc63c8a2b14522a545fe83db19624ccc70682e307f648e46208661181203b417b85cf0bc206c48f081a9029a10343c283351046220a19ac43b11ca239c46788c706c60cd411782471c621eec72f440d907e31dc1fa90b286730e1c44683391a3e1032330c3870b7e0c5ca1494ff1cf6189c04b94b3157d10360fa81f114f62a4453a8a7d1b421e6469b81ad835a1f1c20640b598da2efc52880b517e630b468f8c71038e48e461d456583ea07b4507933d15ae5604507866103ea07b4564856515ba2b0440581c7880a20b40e3480b8aaa2b2a2b2c1ed03ea283c99e856507110ce68fd83388acb26cc4d880ed0846359c0eb8013002a173c25f40e581ca50d2248d347088246d43c285fd0b6e1564305879f23ee49ec3e588370aca1f043fe86ab11461e9443a863d291e06742488e728f4b0e9473d4799952620c4548478d86ce1504281476d84d235ba351c50f24a118de8f094908bf310945d190d08be70ef496e83c28b073f542bacd39299913be2778c55105231ba2b6c41701fa316c28243e387c630fa2abc5f9133112fe2db878d185d0eae0da84172ab2002a19cc33907550f7e41a8833152d0e868cd8d3882c71e848d49123097d02863c283df22da028205ac38515ad02868da9347009e17f42ac80a102c600ac05a948e82c746d43c285fd0ab218340da87d107be1ff41f69163194615d205ac1831c1a18340da87d1074254542f18637098d02863e881b507d6328430685fd036a15643e885e3236a4d1c02785b707d6058c94a916328ca46a4050802f016a0cfc64c44ef98aa31c21d5c8370f961e7c30685590b6e17f43c291b5268e1e3c3fe87c112de0d2c248818307550f96282836687bf18340da87d12af50eae1af83ab07110f3e105820d058d0ce68da87850bfe20dc3e586db243e1ff219bc54529a108c68b186de842b1174ab985fa838f0f3c56641558b5a143c27740ad86ce4c22054c231042a071c05480ad03be4dec19b85f3084e07d44f88f85174227cc0aa83db07be1d9c3d783e50672232c48c856d0b5a2ec404b854905de1e621f2c2130da247d21efc3db0da21b3c4c08bb505aa084c1ef8bb10d3a48f42d183be87bf03240aa8d95122e22bc14643bf812e1524ab54337870a07d45d0817f07c908c61c381c6842b077c3d280a903ea2f1a0eec7a10f3a495a0e3c0a9141d05fe2028407174902a605687a507be0efc0f880a882f710142008c2681530e1c0ee91a10b060e140fa8a790c0e17cc2ab92c9133629ec4cf8a751b7629f4533880b11a2055490b81ad0f9205ec0bf833711b623743b687691192234c4428923066a0d8c0e386a301520854118892491af181422292b906cd160e8d083870306383417786d107e226048b7858192fa3aa22b5c0c9150907761c3883d03ea07721dfc3df015a1e9446b89af03ea07c42c085f30aae26e463d8c3f144e308c5128a930c0e06b43e4840102aa0e1461883bf11a2236c46e8583122a2214491856b19be071c2658c5e937316044dc8a0508020f9450089ff242a29d2502ca7d183656042c28c26937317cc6128c41152a05543b59581066e30ca0edc5db03b526be1c383de91af46841ef48c58d1a4ba404344bba1b23fb4124902a87bf02b425d83df03ea36ac0f68acb079e17cc56488c503da1b3c569933d136226cc41e86d115862b0406482d505de235c37cc69d247a15243aa879d0d921be246bcad315a211242b082ef285a3b6a462c7670f0e355c56343df815a12ec0f681f5127e0e244d889b30ac21e1c36886cf07d62b0c56986c907be032435e91a9247a2b44a168d4a8f3320f434e85bb247a12d43aa87770ce62a2225dc7a50aaa1e6425d81ed03ea2b6c5638acb08020f923ccc7a50f3207b40fa8d96897707b425d479983da07d46a98add0d03335c4c28967137112ee0fa8adc874303bcaa040ad815a0e843d286810d521e6433085bf104617cc0c184bb105e288c5108c2102aa0f6c8d08c3d03e22a4407695811c1a074c5a085cf0bc206c419b91e10ece06a4441c7fd1aea487a3ccc3870cc11a060f887a5015a1a043548387097646840fa8a91187a3084ac092e716811aa60fa88c48d0302b4330c1ed03ea)))) (q (q (ReplayFast.packedGroup 6 0x44fc8b4938905820a4418240a1817e097c05c812f0252437c7a680a10e76439c89484e716e5028612f8efb16d202e409790df099a435c99790e5017e195c451809713c607fc5c1871921ce4d340508a0e84bf02fc77d8b69017204040ff82f104be152486f8135099a435c33f8b1d1ac22fc44c0890313061f448e7467f8cfe39b212fc2f11df639b401980b9020207fc12f88ca85e302fc05c81ff05e2152429f812d17062dcc7a6923715e2072c86889c9055e2e1c37590e685e33bec5b480b921be133486b876905e21d1c584913f19911da65b48efb21be133486b8657017e02e40ff8b830a262dcc4cc959f0f4902fe77d8b69017207fc5ae80bf1342437c0978769163a35845f8804922a24ebc86b86b10cb21124372901f16f51da605c8b691342437c09781010ed207fa4d0c4cd2b1a435a465cb1d1ac2413c5f840bf96ba39b405f88cb163a26845f8915121ae541c23f90e50e8a437a4d0ce6d16ba2c244d090df0ea2439466491512a0d2686242899f8e8e4392465c8cb1df502fe7368b5d1df62da405c81ff07162e0c29190df0a9613944cc8b1d017e266c37086a1133e1ac46b0499f820204b47a680571a6a5494830499b8cae193448b49999cda00cc080825e93030af43aa82710c9a1b924bbc6b1190925ce36e95651ad9232e73680330172040412f81fe81733bec05c908d023a294a451c4cd26ee435a3b4c26904be0a7401f935721ad19fe019825f84ea0e2c1349061014e097c8a980ca817302e446545f9854612a60828f4c81730bb405c40c18bf23bea05cc1ff071637145c189dd16d2278452988cb114614ac13a90df0aa611ec5848973093e12ac25490d721ca190c33f828f052e418477d8ff50172030412490330556439c3528265114a44f447b913327da113c18f87690ac243a43d79231033e49140b8950892e72c2473682971df63fd408182471e9a25661549032924b439c46a9032910f39b47fa8cc9048e21d632691c7206520768a281170195203e3d9806c8b5b029408180ca8b1716b42c5476785463d322fcc1171cd90e8e2118703103907fe2fc887501da2d3c43a85f91e9a203c177908d2b022cfc0bf8b8711b22624486898711a626148ee879b0f92247c0808b690e2a2c2416a8b1d03fe2abc1c481790da20da45c2932d049609142fa897721ca39b47fa8767265e1a743df834f21ae15ec5ae844916f507fe08089df13c607240ca8c09241a04e40ff81ab16ba2dcc44383a3250a452c4b5487594a6249443a908c924b232c176880e92470e1499e40438eb2010a48fd38f16aa101459b491984ea0bca48bd50721c9203e2fc880f169e2e0cac08b3f07fa43442118b87122b2b34584480f9706203c5a785f91612358c07e8b8726fa10045668b3e918f4b4c625852318ad228e2a790df101e3174548851518d1203e2a790df13b2228a2fccaf1118e203c2fc8d5b070e514a46fc1211df5237651b807b15a1231e4638a0e91b734e415784d691af4c847fa48d184fe3bea464c2ab2065231e4648b4f15e20ffc46348c991922e0c93d91f7055e4234467c2e31611232e58e8b6914a6031c77d48c995e2283c46485bf1a1523265079433118f43441c28424915f1e7ca818d0691472a142a78c570a3e437a442c5f52985220e44184071885220e5e58401175521d608e8efa908b454c9b946b98d721f72405c02912f920161258fbc8c67189c31948038a7612f4a3891e68f4b1b8435792888f2f3fc477b827f20b91dc617893ee8e831c4c27e82c68e1309147fa47019c96421423f90828df7059464b46f59c96040c799400b836a002a2b5d33328cd030e061856a8d5310144c744c189824a02351c5111005010e0218d4c87b71f241ed43ab8bae0eaa340c1ad2425088e11182168cd704b43a046618e324e6a327c59b12e518de4f893e2835b110c0d6434386861e922e1c7d71a81159601b88de8ac71f6456745578f3a21d211ac41d046914f614b91768a0319148dd44c38a7a130a27bc6fb0dea1c041b3863c89a349ec37a86fb29ce0d9c3c1434b8696300a22dc82d0b8510262048c1488b313246cc443f8c4619aa213d47924c1103639d89d687c7093cacd43db8816247a1d5c5cb09ed0d8e039913486ab0834aae43399f1e06f477a4335908a0d548b64215820e383a0fac423016907c68e283aa82d705ac6d840898dd602244ac41ed89721a8a0efc1831c1a158a0d6c6290c72235a0c6d2ef0e9a36020bfc4230e0603b440e417b8886111466a40b58ee24762054c0b503be07d4054817b02fe2efc0fa81df13e227cc0e38bc51a9e07d40ef83871ab61a045e3417f83ea07c40bf838703ea07c48d0818d035a29d453e843f03e207d40d689a1133a06344148da1038f1e148da86bd194506b60fa81832b02383499982ef01da30240d181b1035a280c31b41ada3420e1c0c1933301da0bbc90681c707ea560433081f103ea06346dd81ad07c630fc61184392435071e9479346835b30242e780ed05de16fc2ab87670d6e45d20c6cd1714522a54515921482ff287c50e921514a105ee0fa81ed136202a456b933d141e02d4ac08ac902f62b6c8da88ff0696193a0bdc1f503da283c05a8d1715ba4cf4ac08681159102d605481df03ea07c40f68565016a0e140fa81df070e05ec5d083db1f0a1aa45d2818d178e) (q (ReplayFast.packedGroup 6 0x3bec08d81e501723fd424280bf0696435c32b868887371d1c32691c71a6a40cc83088d5143907be7368ff5006e07943a68efb03de11ec26590d70c96207413a827f0d124b6483086550c9a0a8c87490e519923d34a79885b10c2222c49495212a4e0c7c6d28f930d1644241b68665206507be0f28efb01721d347368ff5006e154c4438101025a3d3402b81ef21ca0d2c13f90611a6a266c580434b806e4e142b241ef8e9a154c0968f4d0a9613940808efb0172193469a906104fe036c50d80ca83cb39b4050908d03ca3bec3b490df14f207bc87284b104ae110448185b512d212d4237834b073625dc178434b94f211ec08c8033014228a4433885d2a5d07be73681e51df61da486f8a790cb20824846834b026a128473e85030efa3214358904f015e1b94349869912fa1f3c8b782b906121dfc0f7477d8ed2437c84684a11cda079477d8a791356130e89f90d6894339b40f28efb0ed2437c53c908d023200cc32c820904ea0a4451489ab20c2218c86b80a722961104481937321ce1cd4334934d0efa444a1a5d0df14f2423408c8659041202845268993099a144429390d7149e295448180510942130c39a8699282e08a494487810522172c1a5917494f3454486b89b1899a11fc5ab47699cda423477d81190066079453c847b14fa439412b87690a92413c8308d61014e032c433885d1362021c3218641032e435c87491a71f251da6736908d03ca3bec019811914f229f4872825708f619643b48a43140a321487386b104be1b9486b890313060d3c8c54769823200cc13a829114521a9c83088631e9a029c8a589dd0ed129f623d850d1df6196410480a10cfa1d1424e904f21ae41846b080a70196219c43188f722964d449b986a10c2a439c227866919de24d44b0872b14aa279c29f871303ea29ee0f48af294f339b48468efb023200cc0f2865922a2435c50f90e52a0e190c4d8886714522814873825f8e36097a514c2750522032c0539060943f3bec3a2904f20c2358405380cb10c6452c9b98a1d9ce6439a1cdc6590412302c37242f1962e144458c41e5a11a39b47fa8251143a04040f2847b0736437c77d8bf105e2224428093590b5b16b487249999606144458245ad8c921edc874439b88f604048468ff504a200dc77d8bf11332435c24e90e50c8a14044d8889110ce0e6a0f2ce6d03ca437c8468ff504a22c0412880a10a422c0a0f2ca1d020239b48468ff504a200dc77d8bf103ca43942808891228a217c065800900fe020ca8381970cae25bc7c941e5943a2fc477d8e6d211a3fd412880370e8a152c0f293590436192486b90e9285a22fc14e86b10f0a55920f2c101014222448a2885f0b5a032c7a6800901de079403f4a1d9cda42347fa82511df604645204a0d84ea08a2505c1fd14811cf639e830491771d1445d4a058e7249b2501c0390c865364974937094030dec2d447518ea212ac0ff492195162a1a47dc0cb0a52034a178c033228a217c17880ca8d4f00cc2d6943d29b1132e7fa8efb1cda00cc32b847b0d12132c08d90df103a127432290e48d133fd4736827504fe567c83090e70d620a8c69a95911e9a1c548728cc90c8a198ca7992e90d11132e77d80b91fea00cc065886710c644f442e914b0aca43942658f4d055223ec81944cb8e8e34d48308ff51df653cc4b582471192439a1cdc85f019600240414295a0c2029c1cd8f4d02562774873871b0cc64dcc14a88a48737190c05389b3099617a401f8dc31b8e46f44338863109223dc8a58219089e098c9b98d3b206633bc35390e7125e0b04490839b21a127fe8468efb21be04844eb82751ac24f3482790e50eaa02fc15e80a51e99275e2668121007e275c06a86150c86218c872914b1eb64d4483049f98cb20a5c9e549f3814a26e24f8c50104a622444499145125246f49b88f4d21ce04ac4eec73925c5275e01f8121099a4a8c06a49b9821202fa1b2c365049225621b2c6a506ca086a40cc66b05563d3481982491032222410d49b3807e554c22649b184ae252c42e93710106536487389af80b210d621a8f4c935711ec73681190cb2082401f844721be12c426680d510ce218c47b914b089a185432390e926a24184358904f05221b9434989f90efe45c24cccefb211a046401f8ff517e2094410d9265112200249bf4925852e02e4736844708f6437c25889810e8e46dc323940d0f0e43a240ec0b9124a43942b2881d112124963a680b91b8a37243268d3520c224940658867227a4d6c12390330cde193c3d98494924b0404081854f1e9a13f415489249303046c266935c929b0aa47a648cf814a086402e93f48ecf00fc4d0876710ce218c47b914b119e4394321847d0899233e39a8f5b21ce232e83080a726e521d67fa864b007e086c280821f048a439481993a906da1edc6d247a5814e00fc0908767017e218c872914b060a1da69b990e68cff3bec01f908d1fea2fc433f8891228a46f47a687672696437a3b3c1211342035233fc21b0a02091443a90e4860b19a44a942f180124d3a12fc25702324b0483080330906190c9b88c9f129a40cc42f94f3056a3d3205fc47d017d07fe0978552817f1334321935c8173029c052876720c102865b480b903fe3bec05f825f011a2c24050908d119e2e0c2a490df099a435c99790e50eaa094c1268ff52066) (ReplayFast.packedGroup 6 0xf4090834101a9128687380a109920ad48308efb007a11021cbc037072e19640248a0d072e196401b80a11df6137486b803f211a132425090e70e721aac18490e50c8612a483080a701a626cc433847b1092130c81982191e9a04ac95b44c380920824031867501360b0429d87f0895300dc1cb84578cb2012422b44a1872e196401b804901423bec26e90d7007e1324220906108af0a441144441814e2114069439781422fc477d84dd21ae00fc01b908d099221d44489145072d10d68a280d0861312ac39e4295a1ca097e77d8121007a2544280423788f6026a060c1a11dcd00de84680a1099239b401b80c1046e437c0938efb190a097c8728257090a0a547a682b50ede40ca14ac033014a53cca1e80cc84bf39b4050908d006e030413a823721be3bec0198c85024e132412f903300b2092c14a90e70e6a0af47a68135014a0334433886310ba21bc9a780db0a32145c54842958496016477d93df113a217c9a7847f0985097e3588659041219bc21a91b72a4644fc281897d056618f41848cf523c6138a11bc2750cb2082405084c909ba435c77d8c8500720464358823721ce1ce415e8f4d00ae0294066886710c623dc43787c321ca19a406d84e505761fc211bc0a11df6137486b84df04be43943a286b122ae079632c91b72a4648244be40c1806e39b484680a10992030486f81271df600cc06a886710c6212442e914b03ca08dc8728257090a4d3c35389ae846f028401b908d1cda030477d80330992437c09380d510ce2124431914b03ca0a5483093510c3610d48198059049608da21ac7350cd21aac32c820906cb0b0c739912105e30b043f84295814200dc8468e6d01823bec01984c921be049c06a88671092218c8a581e510de0a4415e8f4d026a0adc02b80a52066092c53886a70a2e036a0f2cefb1cda423487393df2066232c873908d1cda437c0938291056a3d3409a94a309ce29ba060c0a10992137486b8efb0072046406a886710c6212447b885d22961f0c87281e52066016412593df21ce030483093510c3608da0f2cefb09ba435c10484c90cde543423d8537089a0d9c30a864726a243a483086b10f1645c2060c86f023200cc15e8f4d00ae029415b9033049601fc0f180d8806f39b484680a109923fd401b82511df62fc408c80d510ce44f428085ad26b5028606081e513f207940608efb017202847fa829521be0d9422084a121ca0bc413f906105463d3408489b921ae195cacf90e72252139c527809703dd0bc6220829521be0d9423d8ff503ca030477d80b901420bc458b843508da14a4451852721ae290c22b8b1f0252567c49544a1852a437c1b2847b1fea07940608efb01721d1c326932f1a6a435c830827f0869110614a90df06ca11ec7fa80c103ca3bec01e80b9014209d414788fb20c2219c431913d124e10d486b932f21ca19149ac824920660aac8738661129910d632584cd13650d9606081e51df60284ac689a121ae2d5c296847d133e2daa14acff50182079477d82d3014214343a6812f03fe153c24b82950dc60d9452a8a4304fe41841518d350caa457c5288cef126a258439786e919e50d960f28ff51df60d9413f85f920c10d9614a80c103ca1d340ff849f21ae125c3a890e5025e153c77d80b906ca19ac25443658dc6439c1b2850b2a02172c2ee91390dc10d96151836520c10a5606081e50e9a07fc24f90d70ea2439477d803d017209d414790611032439c1b28f4d12d622a48a2939683cb03040f28659009208a40f28295018210d423d89ff21ae240c2b08efb211a437c46f80490cb20a44a63831f28560cf47c990b3007604fc514918d02b510d677d829521be10d487281e5018245444d090d708fa2d5a14ac0c103ca012432c8229088211ec06081e526ae435c77d843521ca190c286908d014209d41488294888303040f280490cb208a406081e51df610d48728049211a0a44220854b0aa61394080812b1e9a233c8198f61070e531a220c0c103ca3bec1489061014e09d49ab90d7007e10d487287150e72439c9b988a9115645144718a2922360404272854c886b079484680c11eb64f34997906104ea435c77d843521be27fc23d87670f4910d60f280c11df64cbc86b803f117612ac0808a1e83cb42340608ff503ca437c77d8bf1007a110486b932f2b1a439423d87270a02094c98188911126439c8a28929237a307c21a44419fea00f446f80c1099a0354433913d10e907be0fd8aaa83cb3fd484680c11df62fc401e81e508f612ac872864513e107967fa80c11df600f45f8908d2b1a435c43a867f11221d148a290e5237a094c7a6812b023a2902060ce6d03ca07bc14b8efb0182437c53c8925098503060f281ef1df6196414b8e6d0e9a503446086e10d5a0e6c872844108f6128497d80c1020222f481982290026013464b82432b02283a250c903239e260a060c1e50e9a07bc32c82972b3e153c37086af1852110423d940d11820e6c8728efb1cda030445e8958888307940f78659052e1d34a0688c10736439437086af1df6567c7368dc51b9245442a585532a0e040409688bd0a1640cc2c885a300da0e0c8b7439b8fbe254c8db8229227e11ec18f8787009a435c87487751f2507be0f28e6d1fea07bc86f8efb01721104872839b08f6132c86b864b1301110673681ef21be))) (q (ReplayFast.packedGroup 6 0x253623e847f1ccd24ae45b89250212249e7a382491e41249675782491de9237e46f883310522ff247dc105022e3822471c5bf0711235633286450d0e4c049ac42ff91aa0bfa46ec613054e2c4c12148d591aa09241278e2090c32e9c430882918a51da646e876900fa2e9c53f48dd80f601e45d388dc91bf2fec4178c0091ab3fbc7338247205921562ac885491974354731824f2051232628589950a9922fe22484ee916f3afc0848f2891570aec05a48a3905e2e2a443c1fb156521d658488331619219664a8e4a90c32e9c628485d848e392a37ac6f51dad21160878f32903b2c244178b0e90330cf48cd43f38e220d9c10682bb07e510d621a8b88901f08248d4878b0f870cf43b247a5803a005404e46619a3619823cac795048a09347f747959f66094c81647818c5e1e523bfc3df15211df686c902b21a6190cac74617a9c6185a3b7ca75106629da3b3ca3b106628da34cc5bb0d3201443b34769947a28ec4138a368ecf16eca8280490d311cf677881071e851ad687587c08d4f1834abf4699a9c647f2349c9c5145620a4513468ba70e36b2344c68b020e1a22345cef5049a3afa344cf47049a3ca233fc12702323bca05cc0b91cca0454704466b905e20cc5c5927b17111986517882f1445192e0248c908c430d44275461b97f220cc5ff40d594a6558452b40d181a2000c06a4067815e03fc0339182881305f42044613883e502a2fcc5910b2619ec95545ad8002330a265ccbd106620bc5c644c3898631844148c5e898720cc4178c64895340c481485671ed512862508dfb020e3822250c10d02323a3a231c1191cd1114604d809f0b7e553a21ac83317050e6e12b824b2059019e03380fe872f16443e043719b7e36bc2b38cfc86cb452ca8f43418cde1efc407421f843e388412b8fee843f094c1288e66827b4b4412882451c65036e23d846281a7120c50140b9824e04347a240a1841a448ca764037806e034c39d86ab01b627e414b86591cda1b7c09e90e50142093c46440a1806e034c39d80db052e196435586df027a43944fc8e6d0142132477d80b900660aac8198059043e137486f811b090a0334a1e8082843f0284264803701a6036c14b89f91cda1cec32c86ab0dbe04f48728efb0172435ca838643022e4d7209ec6690735036e0698037014213247fa80db027a39b4155903304924394739847b094a435c10f80450c96113483088fd10da3bec12fc27f068104f67fa82471191036e7fa80d30142132406d8e6d043e418477d803d04fe0d04433913d1c4a086c32290d721ca129473940db9fea034c01b873b0142132406d903300b2097c86f821f20c23bec13f8341027a219c872885d0c9a19a49a7829588f61a7a12fcff50142132426e90d71df6192c10f906104fe0d04762935a843f00dc15280d281b7034c155803681a700dc05084c921ce034c4fc8e6d01b6439410f9033049e3bec05c803324ee4da486b889709ba219486f811b0199087e06d90e5006e034c4fc8e6d052e0284264913f1df6435ca8380b90c864d74081894c81b700dc0698659052e439c05084c9236e08a489f804d21ae3e4c21e80db20c20814352821f2066199c29e833d21d242cc3238294843f034c01b82970cb208a400991b704030e0c9db40db81a600dc14b8659045200543a380a1232e25f42ff87d10a7a1ff2069c0371fea034c06d8f4d05464c8206dcff501b6439410090330492439c01b80a109924dbc44b88651df602e401e86b484033fd4069825f2641036e0698ff52642028401b8ff501a60804819874721ce13241518f4d00ba3bec05c803d020a03344338863109221bc9b780db048e13942738e6d21be04bc255855084030a7c990414f80ae043c06d413d814213242b2813d1121034e7fa90e7006e028426480d306e104f68a2836481a700dc7fa90e7014213241518f4d072e0a7c819805d1df602e401e80d310ce218c437813d21ae137486f84e70212036a09ec8f7227a080421e864b08a2211c10f8561027a053c18f953d1f250e5e7fa8397006e39b445f8247053e40ca1cbd0e7006e02842648275051e0dc677d906101721a94aad834086cb3bec1a0c03d06e10a568c787590c41097e14f8037806e097c0248659141a42341cb90df06824394393825f052a00dc05084c91df6048422b9061014e03444319145229622dc30882e9049a40cc031938905820db4376434184be0a541cb90df006e42349e682751ce63bec23d84a513ae435a12fcbf11fea42341a090e5072e437c05084c904bd0d067fa8bf1211a028414a8365206609141cb90df09920d048308efb007a048406a886710c644f48a58e250c2a4b521b2c7350cd21934355820b06c90d0614a839721be423405084c91df600f409080d510ce44f442482bd1e9a0adc81982450c250a5601b829504ea4c945f84295872e437c84690e7014213241a0839721ce0a5421a875521be42343908291163d10d61cb90df006e423405084c91eb60d0683086a51df64d4409080a7086a22a214ac39721be423405084c91fea0a547fa839721be4234873872106823d3408a84a1191640ca250cff5068200dc9d4951321ce42347a6839721be139c08a87210142132415990d11df60294068886310de249c06e84070de10d061cb90df211a439c39080a10992128481982451df6) (q (ReplayFast.packedGroup 6 0x26c3588747051e193433586de86eb0dd437790850cfe3992377c11b0242392a228c11d146d0dd676b867f1bf50746392894e81370dd432c82090dde203c0e8804901360b2c63b93610f3e49e467c85cd0bba185ca7c84510256140c2718c75268647b404e46178f3e17e60248a7888a356b4305804908a1026e1ba81d100921964104809b0f3e185c3c68a8f0bf2247230bc79f2b5a185a04dc37503a2012440786ef0596017c04d812b0eaa1a74a7c83870139026e02f86930092026c254c0490cb20824114935f03ba24720e8c80f0dde0dd432c84a9059631dc16495ad0f3e49e467c870110ea31dc30587bf06be0e1ca3b869f03a24b2a380c80f095231dc93c86ef0e0121d619d861a8e030b2463b835f070e108c26744a9901e1bbc254833b10e912a640786ef06ea196410487450d3a1a4428189fd11be2184a1587b70f7e232c36984c322a21c042bd84ef117e12a41258e629197237c0d7913f05aa1c02407c6ef06ea203c46582cb26c225360248659041208a4a0b935f0d8a0e1c48e940f013a269c8d4492d8cb21b4411448cb901e49ec377839b938a0cee19d839b2035203e407927b11961b6c1ba86ef0cb250ac3db91b5120624b46398a1b105a31c2496c4392781232e4078375279a1bbc16583750cb208a489f916f009a4d1c3c38387142e24b451b93c114a1203e1ba865904121af436887450d2245bc28191c10f9e203a377c375129a232c37782ef18ed25ae054882d106a2e1a377c375129a232c4b5866b8cd602a441688350ddd25ae14b87470f1a25a48b7494d852e1964104860b2b5a49ec3cf92790b9a178411887470e9a140c2fc853d0f81232e1ba89f9052e196410882f3274208a489f916f0e9a006c258896910c2237c465894d1c4e120c86c49698cb2082435e878723520cf43e085910cf647044aac7cf0aad253e8448717210d16b62d68d7c8e4b1c7c39290e087370cec1cd446388c63bda4a5c27b1c810e6e1cd8e328e53048c6fd471d92961c7439490889297421438f90da924f1b0c36a911723520e5e1cb867a918701044618cc291c32a6454848b78eee27ea42ec0a914a520a654a882915251e6691989788f2b3fbc77a827f20b51dfe7f4905504fe3bba04dc69d01351a363488bbd24a9199e84288e12055156e3ca901b264e421a1bac375053a156a09ec85d027a406a2adc3750ab5183e36b8d5e86eb0dd4156860f1336183c1ba866705d604b40d78797142a1c743354667855a29cc05482f30db6199c53b854f01fa4e32333c6db0a1a140c3468667143620b42958c608d0f1e0c92a4667906a199a342c0fd1f09199e2948a288c1f0dd415687470e9a0bb417781af0c1e25dc8f4818d142a1926367864913ea2fa447f85250a2a2f8c5f7846d2ad616ec9bb894e8c9320bc5eb460f85de1d343a384bb01522494307811f14a516764938f2886eb0b4434289af0cce3ca47968f491e4225a435282491c123d1c3d9864d0b3a339467387bf0f6e16a47a5819f06ea1924747838904fe029c01e831f2761199e34286670d0e1bc617f8abf025e12ec38e8a1c8d0f199c342817b0c9a0bac054866b106a20b434386ef94062e1a343c9930d0e31da335ca1b015219aa333c68502f60bcc3338925020a1a363bf86d707bf0f7c3cc46678d0a0bcc13a817b0c9a1dfc4a586ef0d1a0424333871d1ded1bbe326859d0de1199e08488b71dee3b2433384e70d4a25ac8f286ee929705ec179864d02161dfe3bf8831106a20b4549899d1abe2a523bfc77f1522268c6af8a988de31d4425584d914591a360828ef28d0f1b7c31689fc8d0b1c543a3874d05de1a147948f491e423d147a386670c8a0924054818d161220bc28e86f127921a1a342c2ef0e9a1d1c38a8ac1031a1a3481790e10d0a3fc2346c71515861c54273868d17de4ad48f78be90a4a2f8a346c4e7105e14bc378895512962124346936f205906364cb8a67106620bc535818d14d92b0e8158fed21b21a1602e868495830bbc3a68747097602a4495860f14a52afe81790e104923fc254bc01317212a2e33b9468843f087c7e78e4b04aa421a422c385048502e605c88451c952a26ac085c494df0e0c641495994de2562543c01526bd29fe20985c494fb02a45264a79a6be247253bc43121911bd654780d581520352250c4a10de928de51b8e4a908b21148424a7583fa286a538c47b0aa529be5378ef302063d12537c11b021e3a3a521c0a914a928f6030890494770124a014a37822e3b5a228c7b30f7e565c907845086770cec126824b1ccd23ee47d8f74945f4f548f048fb837a3b5a42ec13d10ba3f3a085c8fb1d1e042c6fd4a2d8a161542492c9251d7d04960928dfa83a30744507481b8f3e49e4157881a945702a45584a2998c620bc62e4a27906220d45c24a259ece3d72511c12f05fd21d605488748c2f182c024861708a128860548b0a943f0e1c5074a1d8c1e286e0548b82933754cc63b49939336264a4d7c9c51406186e4d7861a940749ec15791f693ff17840eb49f187463e124ebc38726792716054881c806f02a401b49b98152132a4d7c831106a2fea4d5cc7713430aac4cfc2a72a65266e418883514491ebe0cf87af2461264e51688331441260651c838892ef54cc46f49699e42091c79449599cca37ec0848e0892a3253486a84851cc5) (ReplayFast.packedGroup 6 0x1cf44c980bb01361aac326866906ea1c4415787f086eb026c739873d06760f7c05d8375073b066c25584a086770fcc011873d0c3602ec04d86ab0e221c3440d82af05d617342ee839914460e72011c0bb0e7a1e7c30d899301361aac2ad833b0cb2465c2fc86df0d12008c02f870d058e236c3c5881887e71cf404d916b05d6026c73986ab0e7a55942a2916b017619341ba83f3058e236c09a858929f21edc40c473d8e7a280c05d47678152277a39ec0bb0f3e1cf49d18f848e7b026c05d83750e7a04da3a8c097141d1cf605d809b0ea20dd439e47518f9617fc36a86db0ffa1e1c8b787290b111cf604d80bb23ee1cf493686590576162239ec09b01761cf435586d709ae47dc38888db0eee1ad239ed39f1ce510d6513843486eb1c4438682c5057a0e642c4412586ea047c09247298e220d9c10688aa8a1f31246278c5d0a1e31a2392c1d9141d1b9e2c885a3267d0e6e3cf8d4687331aac10486590fe10dd677981171cc90c2686c8e6501f7120c86940bb86120e6405d809b18ee27141cd80fb0676017c4a640fb8d5619a438980f101f613f4335837529f201241c3809887370af42c44309938a0e6c18483990176026c2ad833b0cb21a2432c8049045208243558c770f0e0e1c36d833d19da04dc35a9259013a008c8d4870f0dc31f3c3b291128d6b0d9c2a591a91a8d13a662288c687370c2405d809b0d5619343348e730e2646cc92c84e90db90c261cc80bb01361aac63b89c50cd60c242ad833b041219640248689073608a436d8787070e540c3e08099004646a2184c0bb0cd60e6404d86b509420c240cd46b581361aac05d86690e2639cc890866b138a0e6409e88bb03350e6604d82b10731115e720827f1c410e6622b80bb013631dc1cc8659052e567c8b785ff055e1e1c1c387fd0bc2075c507439987320bac0d782a5055e10c6218877e8b3b416c13f8fee87332714179866b052e0e6222bc0bb01361aac32686691ce60ac438994b508da567c36e82eb0cd61edc085875119da14121ccc59d020a24920cdc3990336115a344c55b067619fe024822a87370e643448456831b09ec77940bb81361cd40c6839b0da21a4c33f805f095202ea33fc6d10cfd0e6e0c6809b0e760af41cd93250b110d263b78767085e0d2222cc2090f9e155c19e82268737026c39d87350735063604d87390e6a1cec35583e50176082432c818d0da21b4c26191a90c0a130448184590b761ad4258445990c2116445f8f42831b02ec32c93cb031a026c33fc7350e760cec46f418d8176196433f93cb01361ce41f287350e760cec0c6467f8176026c355873907ca1bfc10486590f9e181439a873b058e24b48d487830aae012409a87c1067a0dac37385bf0cfd11662778861117e11648418ef12052435439e88ce898316dc3bc87c087cb110c22283e487331b84747418d91be1b24355820d23521cd415d86ff0f061a1c3e085cf0b2a16fc1cc40bb81361cd439d84c0813702ec04d95330572063405d927906be207c50f471d8e8a04da378d2b312f9115e79981092109063604d80bb054254ca05dc0bb031a115c04d46e19dae0454779467f882e133a22bc9c50ab6115c19d418d831a31dc33f809b051e063405d88b70dc21bc44e246e1841a0a8c0bd904f0a7a249a33fc09b051e0634179466b91c22a644168a948ccf4eac5074451946e1144394418d8cce02ec0c6809b0522196411480490735199e177874d0a06026c151818d13f202ec8b8895912d203520c6c18d0d9e26e2324c0170629079684182851fd5063605d81e50ab6063446f41e5831a079446f418d81760634260c55b1389069e536882f14cd0636177809b0176083447f82a30e9a1c540d3937703ca0634324902b0efa01747a241e581360a8c56041a78e9a0bfc4ac818c8177026c05d81a70982465c2ff919705220792260c7450a060b5e148864d0d62083434891a922e208a431e878b002a158c4be41a78176026c82787450a061ac432682910dca0a4432686b1041a45c4114801512fa1a446d9863c833704840838f4481770b5c33581a718ee066c36d932f01360a3c32689c501761c9426084ab0a9604ac34f866d0a1613a62e585dd09d1130638e8667099a28a216bc66b034e31dc0cd86db01360a3c45d871d11c20b5c33389c485af28a42948a1a8337069c63b866b0c9a026c35881af0dc219fc2ff8695138a066c6a4878d0e020b5c2df819f25950b5e6a487a510ea25f426c812b076a0b3a103d1a11f09066e0d3809b0c9a19fc33687a10d2a31dc35886e10bfe19ac10682a326560bcca5182a1040e02441c384c103360b5c8da8d76898336f46da952d19cd0b5e2df80910cda1e8434a86310bfe066c96591b5030213048f042078f4a25f46b58a0e834f19ac04d820d0e8a1d1c4e28667034e0b5c10386d3265e130c05d84cd0e49081e0d387471a921ac4106864d0e8a140c8d48691040e1a7437288750b7e2fdc10691e1294e356216bc69d10c20b5c36984c30a4a148441442d78e8a140c3a381af09960b5c37a41a78e8e3524358820d0c9a1d1428191a90d22081c34e880f10ea50140d34875942e04da407c6d10f1b027c7bf819f12fa4eac7c247259dae3afc1228eae8e0334946be828519851bbe31c86608cff31dc358820d0dc222dc33091168cd719ac09e89c48cd7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50ac63b875502961a648b786d30d0a15320a5cc77056a162415f82c30a8e07942658275067223ec12b80d51cd1027e04d8023056a162432c820b057e51a431880b500d24edc161814b013e1d54368916f0d9e0e1c34c84cf01fa15320a5c09b00460ad4076814b0b121b4450f916e829704ec011809b00d24edc15a858928d203b40788a1f071245bc8b485bf0db654142a540fb88c6035408c82571de903567338dfb1c82398405388010389034e4a88308817312ec725409f88a219aa04dc0b900460aac10580d502f6018c46e809b18ee0bb40d789f9053e034c22b80bb2679026e05c80d513f2008c155817b053e026c069820b01f61d3417686c90d9e1af447f81af26ee115c461842f013e16ec2568679245103ee05c802301aa0aac0bd809b01a6082c17986db0dae1b148d480fb029616ec91487c10cf21e14606414b8046034c05c80d5054e052c04f40fb84160aac0bd91a903fe540c680854f24521f042eb87af047e48aa06ac02301720aac14f82a70136034c10580d50e9a0bb44ac81af1342069c114913f096207ac430895121da03ec42141eb91fe07ac528422992b21e5450a833b0efe1e5c12a848510023c8454084e723de2a320f5c6c922de08a489f83830f0e013419e90c7077a0746054891e81ab008c05c82ab054e034ca99810b0cd502f61bc8a008177018c1c285bf0486188c8fe838724c61ad205cc02301a6026c05c81eb1372008c069809b017202ec0bd81d10d7a1b440d7820b0d9246a43aa80d50b121c049ed82b3085e1b44031809f017a02648f885bb12fa005c2d492fd06f2064a0f5c0bb00c654cc3cf82b30bf216220e8c02301a6026c05c80d5017607442c482b303d6052e0cf81d91f0903563258049070e505a05dc063056e4e241c2864b0b1102e604d80b9017612840a580d313e2128406a414b8eaa05ec069802304161b3c3688799034e087c8b7913f07061e1c17e8ced119102ee05c80d3029649ec250866a8173026c069802304161aac33a80bb0e721c0c1f280b9034e087c32c863d01aa196436884588177008c15b86ab01a612842c48659017619aa11ac8bf10c1052e06984a107bd026e04d802301a61a740a5809f070a4ea20a5c0d301361d1c3a280b90e6a05ec011820b0dea026c39a817b0c9a008c069820b0d7a1a342e7814b070a2aec267414b8136008c105873502f6193435e868d0b8e19bc8e0855d0681026e32680230cde034c105869f0b7608d4155817b05e626ac362809b222646a4343855d06da052a178c921152108d6011866f0c9a1a7c069820b046a05ec4fe839d0cd508d6337864d0d3e16ec10586ab1fca4db405d82c10fe21bbc8d4864f2461068e3cd87c90811052e2e3806c81a708d41778235034605ec011820b01a61e64a1d814b05e213fc15985890452004c0248243257a18b437242f18c4619641218589003a1bc20a5c23501a6008c10581a302f61e6436686c109fe474c15988170b1217342ee85e10fa6467405b8241285618841af833d044200bc0a5859523f9034e11a81a3004610c41f987550a8e152406988df03ca162410f86b10566018c3728623108a0bc20f2c65922de08a437283830731034e21880230ab6162415983f3035e39749ed87010b1208d40d187550a92151c38a81010046082c47f942d03ca034c178842f870a1ad2178c7a512fa4bf450740d3843e0bc421780d28ab708d4364843117ce08a225dc94b1bf510c611a81a300461b4446f871d0eaa1524218821f00c60304265833911f6094c51244318046068c0bd82350e3a082c0ee813100c617e21f9c71d04690e66009862d048508d60d180230732267c1cc8023054e0a7c17581af046a10c429e916f22820e0c1c38013048619dc1f987c0846b31dc1cc82eb035e008c14f82a7034605ec105866f0c9a1a7c3db87cf09761ff446184570efe173c9868341046a25ac44144bb8b7627e48b78229227e0e0c54b44579a4e32ac6b243998346008c1cc95330566162432c86132b5a182c0bd820b13fa0d04120861702610e660d1817b0046082c63b89c508ae074425d86b10ab6087c34481af116e1c049ed8725047e1e8c3c1863d222e4cfc67686e70b76142c2a583988e4b018c1218677118217fc35a83890f0e48243e08a8712f91ad603185bf2a991a262ad82b30d6205ec22b820b0db61b5c13582690d1208fc1b6809a8d1305ec105821f05fa1a2c09b868907121e1c676850b0d691a26031820b0b7e067c8f0855f2825156e8279171052217fc3c391410ffa482400a94ec8977008c0d1817b18ee115c2c482cd06e604c403182430cee17e222bc20b0cde193434f87b30f6e1f3c3fe85c70b92193c24a813687e716543924399873214242874399a10a3fb412990d88347008c1cc873b03461cd439c813500c60adc25485888733008c1558023056e19d4355820b0b1219641cc80bb18ee1bbc2ff868687330adc2c486590cea1aac105934d24da0b0405d83990c12193c1f986ef2452026c2df836d067a0e221f9ce731fca1ecc3df923086eb3cb413f8f208677115c6fd42f190ca3cca069d0cd1e82034c73041e583ca3bc205dc67504161c44178409ba3521e0c37040238176026c38180bb01361cf44c9861b06760f7c1ba802305e60a5c388870d10360ac449583670fa612ec6b888ae86eb) (ReplayFast.packedGroup 6 0x105c16647258b9e46ba38ec7bb043d17e612488d4888309ec220450f905a17e21f2c0a928f90d36a0d834c83130f940c440d5821e0352274c4e90a1d1bf6080933c8df309d4a4f43378b760cda2e8c05b28f50eae2e883aa8deb02a49f346f181524e3a260c79d0981193e8e68b9e8b431684327435980b60d621fcc05b07f10fc602d83f087eb016c1fa45578f9a155a0b1c59902c51a1634888a08c031e8430040898a2602222fcc4011599064620e819087df093c64f436186c245ba02ac83100a906b60d68cde87d70f2c71b433581fa0d9c93e41eb8fb64a82007c00f21190796411800e80b70e1c05481eb155e4ef402d9249070e283c1c3933d070e02a402d81eb155e56041f48179170e1e6c19a82ef0de20fbc3b383f707d61e1c2fc81e516ba2dcc3428b7b0bfa16dc3c789708de31bc4367805a8de30e1c507805b24920cd602d81eb01520fbc58e8a1b05ba0fac5a783c9170e100441686f1066a0fa2378c0a903d62e1c378838126791bc61c3805b03d6286c05483eb169e0fbc58e8aaf03c62bc43c89581167d1bbe4e88b088dcf16ac2d88aac83cb0bbc076860d28e6343c38286fd03ca16442d1859722760b2c20e806c8d6b0bbc2a0940483d7287c1c3805b03d648840fd81fd01520fbc1f583c914662a9454f8ab52b0220bc20087c915462be44c688ef273a2a720f5c38703d51ace0548835114507ae0fd80a900b62ac40f59249156907ae02d81fb01520fac55281fd1466560455183fd106a0f240f546858b161b3c50945f985de20f437c4335a45e236202dc05b0bf20e1c054888700b70cd4342805b0c950fde05489e287d302a459f405b870e4cf4342805b07d209d46a283f680b7016c1c180a90d0a0cd41c583c909962cfc1fb8cd7141e261407689670ee222145b4469981522bda349c1e915c11a161c386848d1b02a40f48ae68d0b283c1c3933d24720e1c342868981521a1e0fd8aa48d0b0e1c3428335015217c2342c8270bd60f241c180a903f62a8c46c898512ce530a13bcbdb04ee2f02330c5470eaa1a4466c41e58e0a3414687405b83ca17e419a81e500b6192e0548b8680b70e1c02d462181522bc202dc05b141d0fa605483e880b70e1c0f28335079231dc50d80a90c422d3c1f482dd00b624fc59f462183ca02a419a8c770802286c1e4933d2b02245459f458981522e320f2c38703ca162230cc0a915e510d65548aa723662aaa0f2c383066a31dc21a81e50152188459b81fd148e48e430c46218f8a17ac1e48af9130a259ca8d41e5866a07922f8c1fb156910d621a83870c2d10d619a8c7703ca07ec0548435070e2a8a21ac401079207ec566838701522a720f2c0a903f607921e7c0a903d22bda19ac3cf0bf210d40ca8a0f066a17c405483cf169e223455745f1832a02a41e783350aaa2d3a1f4cb4f07d22c7219ac3cf01520e1c55793bd1a2e0cd421ac3cf01520e1c55743358f8e0f3c05483c9143610d45848383167e05e451a88e711d2259c4408db916d20cd45bd85f10fcd0cd6aba8335029a2d742d99410879f0e1c1e78a0e8c2f02a40fd8ab0879f0e1c1e7855507ed16260548886879f4cf413a80a9079e07ec30b43cf8152345c21a888701da0bac21183cf0f3e26dc68b80a9079207ecac08d67035e2ac45558aa30126146c1fe8a9d154e4cec64e89ac8b071e7c2ba877b0b05126624c858906cd185e54f83e9154917e60548b848b131c44309455b83ee2aaa27fcc810002323a10ac2151c0913be1248e3c899f1f143e48b52897702a45bb44a981522e22250c0a915e9126620f80b488f3041c0908f5288c720b496144598d062a7222bcabd05991146170843a88974b2c24c8478886302a44e9440981522bba1f9c0a915cd0f7e0548a48873b02a451f439981522ba21cac0a914950dde34187e513a10d261a495510d650d260918111023a37d2184cea3064e3ba217ec32721750bce97a8be085cf1ea420c876c857f1bac55542298152101c2028ae483ff02a417182e7148107ae5668a9c83cb0e1c55a41c5870e2ac20d7c0ed2901069e1bb885082f7303c727811f1bf1052e08a81211be903ee08d8e8c81ab015c5fa40b981723a5c08d8f508173043c0818f08813f027c766810f1d15027e081811b1e5d00de0078036813704ec7c24023852244fa007c02301360aa4011809b056a1624011809b001e0afc161809f133602e4a1d8a8b243902e6024941700d21a4c53784a8813f003c02494170046026c0348a6f1299003e04f838301aa027c011809b0586184c15a8589047e02e43d1869318ee0afc4bb835b041645bca0b916904ea1b4c92b804d09861d5c1b683850296130427780fb2086420476b9089210e41e484180a70d4a0e54331844b001d03ee07d8348829731dc34e87b70f7e21843b4857b117e398a06ac09f0706026c078809f00460b0c30982b50b1208fc05c87a30d2631dc15f897700d2082c8b7941724ae01341b6837901aa052c3aa40d58d3a1edc3df8479260a1d9205cc6590046082c05c86390c6a006c496866081731964011820b06da0e0c4aa911322dd027e04d8023056a162432c82bf058601a41059469276e18c405a809f12ee31dca1586990eaa052c0bd83870ed2392c73480b901a905ee011809b00d24edc15a85890cb2082c15f94690c6202d404f82c312ee)) (q (ReplayFast.packedGroup 6 0x1a4a176c2ed0d251b4e369869285d70bac34946e384ea1b8a372c2750dc909ce13a82728db31b6434946d78dae1a4a366c6cd0d250a7614e86928dbf09d436f43f984ea0fe21f8c27507e109a61348692908b1f343f5884492f325e434949fd81522e2a4fdc1e520c1211636b884493ef0f4401b49f5880a4bca4f8c5e322c6131a4f7ca1b03d227b605489ed17162bcc68f8a75148527b6054882315e629d452a8387070a18d4463cb41015246846048b51118e10824f5d547005d27a65a782f7167d27964f2828704f237da4f3ce6d1c8e0a0470249e59bf20a0471f49e3948e0bdc52443658152290210ed17306c907c69e3821c8037006c0f848458036211207bc01b01ed198600d866085e7006c17942d780360b5a370c01b0dc1277e00d92288143006c05048038036200a353c01b0d4d15ae00d856a83eb006c0fa41c78036071a0efc01b03bd276600d8d7483bb006c0ee49d5803635c225fc01b097d058e00d81628c1f006c30749d3803634520c8c01b0321274600d91a88017006c00540b5803602d24e6c01b24ad04e600d8138938f006c8e049c58036545a4e1c01b23890d5600d8354937f006c98f44278036109a4dec01b2a8526ee00d9450935f006c8e449ab80364d123d6c01b0f59062e00d818a934f006c8d144b7803612da4d2c01b24dd1c1e00d87068f9f006c3e7478b80361e2a4d1c01b23c1268600d91ea933f006c8e9499d803646724cdc01b2245244e00d8912932f006c89249938036445a4bcc01b222518f600d863c805f006c01745c38b86418476982891f9925de92180ac92e318aca2e496d830216a24b4c01b034228ba4acc16d02e2013c97249558fea20fa4a8c5a50b2a48d24a7c0a915d5253688c8413189924b60fd8a9c92571954a69442b814e10aa490c1e9081124066c1890119ed23462f191e70c161c4a467cf171e0a159c753489ba0ee3dcc2b390688c7702a45ae46379f960a2476845c38b8609f446845c39fea0a0475d43d5890622f21e3cd2f1a62178a178c3d5078e0bc428a851d18b90bc617883d593b20f5428d851f15090f564ec8a830a66315a1e3cc69124214a462c40218ece07ec0f48021078e02a41fa89bb23422692010c3c710ae18ec31b88cf0042170c0548767005600641ee89cb02da07a44dd83d5125a27b2210c1ab07b50f56054820f0842271c41d83d48c77233c2e18209041e18ea31bd479082e18da010c767004202a44e58cb5015207a48d089ba90af02a44f44021878e02a44f4863707160f1c054802b0032009c1078021119e226c21083f510ae108c1f5489b8b86233c1c583c7041e20fc44d83f507a9226e3b381fb01522694054802b0032009c010838510ad0f1e31b80a9041a083c44d89cb036a1f4420b83c69137233c49585c30ece226c0548cb50ecd226e44d83cb015224b61c289c707b607f40d58c09132124ae92486368b871d9c4178833106a02a4106820f119e27b44f289e91256079431b85c30da31b441f8492b87b224fa210c7ab0416083c210818f06fd1b6e36d8692913702a44f646f59b9e4c747b4463baa121ed442544d7841a082426b8ea90d2518e62dd943e8c6b02a45984631815218a60fd8aa0898b02a457144458036083495d4443879a226c9ce440b81522cba1fbc2891f910d9e5918b25164e1f2420584c4805b24b46b0401b92560d9c00d844312da1bd200dc36707ee18a405489d5255a253405489e70a4e18e431887df13d633bc49a8961125e2f3449589ef0a4e02a41b3801b088a00b431d8443015a142c37481e9288226f43498cff2a322732314c94d0c6a18a436e494d88860d9ca39892a929716bc98a493f8da21a4a496cc8529563b92495c0a927d1249e01f8440924b10dc0f24915815a04c2488c7cb106e4aa247fc52124811dee3bd87e48d2702a458e81fb0d262c8454f88ff03d2347c57046938ffe23fc588869291ff244458e48fb907e31dc7e648e991ba238428988e781522dca470c0a916d1237628d852711b702a45b248d581522d1c1e58b26919f02a44e148cb815226fa464ce81048e40fa463cb3107962d4245fd4f5214e440c39390fe91770d8c73b91d71c4d22de7028ebb04aa3c4a455d4a716ed228e84a8f7b0ace428a450c2812089221e2d885af154d140e5a885271691131659184c5166102b607880ac81cb03941b3853f0a0518c631486310c7618d44fb488381522cd243ac5b922d24c4ca01959890cb02a4523421581522a8a086d449042a043408c8e9890c337c46ec85671a212146a2282c30825211636291132352535a1eac2f707aa42ca3c7c5290f1d192632492da90870794872482b948e294c519882b258520a685c839120c5209e191907e904b177c2e784e2903f3da47be82531f51201602792948fcf0d3ca4647e58fce1f94a858804903352fc16682c70cea4e24036801f2b0d203e5f281a88fc72c3c56f8b0d15f62bf441287e290033a1473a85671c2d1f9e3f28e2b048a38f23f2ce552a163f623edc62706311ebe00f8318881f05f420791ab23b51ea628d8533149d1e9607181368f331aac389478f8a662eda3c6c1a102751e0e73c84908d0b16fc268879f29ce1a143e0477da1e20e3c837477b8f760bea398d1cb0a5a1a0c398476f81de4b123b4d56922d2013498d4757837e0704753473d81da) (q (ReplayFast.packedGroup 6 0x16c010883d038e0bbc35a84c516f62dcc5ae858b0d9e2382342c2cb074e0b3a262c2ef0b761a742a48c470d921af44ef440b80b61314205463185da016c0108293293a2732262c05b015218c4262888707e913b64d486eb131224342764631898a072402d80210d0a47ec441882f0e6246d49a3804f0c62060c0b0800a8c63016c318468580b602a43428883164a1b4431a86290152016c1e483851646143c57d4685898a072402d80a9004220dc3c18731106a18d43428628910f221c0da80a900b6302431444c583d21312398c4c50e6202a402d88ab070a18a2455c05b1156220c92483f49157016c0548b23164a0ff459685e70b5600841e487c903f623640bb81fd154226342868a451812060c4778e0d0362268ca5e813a8e631cc4262488783fa2912398c0a900b607ec8d08aa0898b016c26246ef81522a840fb8a448d6702a459243e781520f9a343cb952982040c76e464f81522d3a272c0e115a5116e186802e88b31ed41d0443581522e141e88b4e868b02a455141918152139456881c508b20d1463b81910dd22b5456e85eb086a151457791cb125e2f3422d86eb24720fd44fb8b5488b703b45bc8cd726fa2cf221ac4e515a2071422c81910dd22b5456e834518ee10d457188ab0d6510d656881c503221ba456a8add099211ec327845b03f610d2327c0ed041230249299223257e55b41a78174832303b42728ad1038a11641a28c770412193c3e2868705d606442098807130e48b409b853b0a8a2dcc5ae87310dde2aba398c9c5035d104e200840508262d3a0c8cad108b20d1463b84e50d0e0bac07693fd03211a1e1fc83e121ce16c632c8a968323139422c834503220fe41f080368323082422c834515a231dc0e284e50c9e06442f587c501da0bac09b81af138a221c91c95810c06247c5e741918bd61f140768545032222ac17590a1026a0b8c04b8a9d15fa16c40bb464f89ca2b440e28459068a31dc5c3868716f2146c3278b630a8a22ac1758731214122ae1fc83e121bd193e5c38ad1038a0d1463b84e50bd6193c398c2e3161d1ace1758ace8d0f2e1c29d84bd232a15b45b183f516aa14b41e890de8c9f1cc458745f1a32a2aaa272c34515a202a45c681c509ca1ba437588aa89cb17c417580ed08b20d145688c770152071408081c909921b1c27282e31619139677290a71e7a0344052886310de037406c84e500ba1c4c33a90228be311641a280a907f200dc91c8aa2868b1b6c51384590be21acc32c85ff00b60d1456881c505ba2b840548037079a1e1c3fe8ac1168e2ba42f38b4d0c9e1a1a574d4c915fd2b062a28ac114192b862f885ff08b22b8402d83450db6280401b4ae1944e1b6a1a2c7d1036a32641a287fc95b727443e046b395a21acc568894d038917c636d85f124720fc24a6c0a9105a2e1a2f8c6db0be21f444be801515b117c622c85ff01da1b6c9038225002a25f43e881b5082e1ff44a683c088b71bac2f8445981522ba45688adb15c201340e28209002e077c22d81fb08b22a9a0efc5bf03bd2bbe5b186eb16b1116e568883f15b601449a381c515de208c6d38ae108b62b9c56e872e95d3208c568883f15b601446d3934715c2071422d8ae715d22b440e28aef85ba1b6a574c1c510461cca22dcae712b624245e68ae9170e2dcc5ae89a908d653f422d8b4f01ae104e20983e895d3259449b895b121233bc5c08b7116b61bac8e585c109d92b9e5718b730a322d72571c52d0a362d62570cadb00a20124ab68951180d2b765c386eb16e52b6e568883f0db62b6632c8a0c88c72abc5c38b3f165e118c5a74ad793a22152568cad101da151c4fc813295a706cca564ad18a8e2b3e0768136959b012409a4acb8cf618f2564c659141a1b4a563c1fb154d2b0e8408eef04f6415255fc60d173a082455f802e958317742e68abf80a2138a55ec02f15630d3c19e8e2895470f841e68b52953f07946e243ef8c86120c1f74a9983d2253a4fec94f03d22382463c0a9105e2dba422c0a916f50b4616782d115160a3a0e2c0a9143621140fd81c4908b29d450d863513fa20bc52180a903f607a45588af3070a231a349c8450d2509d613a9176952f09d48d2463384ea18ca4b8c27512e1160613a8580952b4b843494a9384ea517a0d7c1af0d250b9e17386928dc31b843494a9184ea39f2547c2752849193e13a864e940b09d450240a184ea0282405c27510151dc63b886928edb1db434949d993b21a4a0eec1dd0d2527564ea8692846309d41184a8d9b3e1a4a307c60f0d2517462e88692918309d44604a8b84ea459a543c27522ad0d8613a836092fb09d44be41f384ea07ca4e6c9cd0d252a1613a9590950709d49364a8184ea567a53cc2752795260e13a898294ef09d48db4a7399fe1a4a537c27529d9243e13a890e94db4f7434943e584ea0f92535d4310d25299e13a92d8949709d4a0f47ad8f5a1a4a51fc275279928de9c18692946b36243494a2fa7021a4a516d3410d2528a613a92ae944f09d48b74a2584ea47e2511c275227d287613a913a942f447c34946c78d8e1a4a362c6c50d250a6e14d8692852f0a5c349422184421a4a116c27504590a6614c869287db0fb4349429385261a4a148c2910d250a3e147869284db09b43494a0184ea4452135c26b0d25089e13a8226844b09d411246c18d82) (ReplayFast.packedGroup 6 0xc360e6830c8627403488083331f490bde1998f86839b1b5c02d80210fea07d417886c5127e0fb43fd87ed0ff2073400d829b05320bdc18980ed13b20e22189c0a908160f2418980fd03fa29643358a4910ca20ac1ed81831b350c4e02d84630152247c205854f09220c4c28e81fd13c50c4e30680f3039e131c1894491a1de3fe419490b488c718340a88315004a06c496b92be85ef1b5c02d80210fea07d4362893f07da1fe41498299083a063c9be853525ea03f434241cd8c1a006c149829b0532016c01084910ff20fb449f86d70fea1b140fa846301da03f4079854f098e13140e781b1039a0bdc29a8685863618bc38993f08a6b1eb436b897b0dc10bde327840b00b60fa418a82f720f642fc774811d0cd5118e24886d700b600843fa81f5127e286c1f6864f0d8a1fb43fc801b0532102c9be92bf07d20c5417b8463030627640e9851d0bb6154c2a785bd13a248c2231c0a900b6118a28ecf3f1dd241ec85f81070cd513163fd87ed0ff2102c02d924b02a20c4a248c1d50a6a0c321e3c32906663e0a189c5e3078e36741948de0861b48dc1fa41d5a3420fd200dc30d0626238426283130346075400d850d0da6286c298851f0a3a1244a4b8bb08a3b02a460c8b72898b0c4c05481d514a50c4e0fe830d03aa29f418980a903aa1ea40ea86d314850c4e00d850d062603f42838ca70a110c4e18681a303aa006c189851d292e1e3c52f4313861a068c0ea86d303fa297a186c1a303aa006c286830d062614a4262911d0739131618985110a5202a40ea8a4e862702a40ea8a53061a068c054852b0a2a286c5b991ff15e10c3605481d5061a0c4c2928b5c8627075442e830d8a5214841ca41d583aa1314189801b05260a640d1830c898b075400d84c90152068c3428a1b0a26148c26280ed16e650d45ae44c58a1a13149418bb08d0b068c0ea801b05260a6449f830d87ea1cf431041d5803607541fa8685061a1392342c2990526006c0ea83f50e7a14343428511280a02a40d18aec8d0b1b4c4fe456d933e5332272c72d03890c360ea83f50036143414c805b061a529c38384e501da1c1c28687510275139609a8a6d10610c360ea871507ea006c286829911ba4bb407881350d0a29b49d341d58036143402d80210db61fd430782f10a4e14b446e80a901e244a45ab401b89ca0c340ea87050036143414c81c50a6614b4a0283950ada068c1ce456d9a3229f228ec51d0a6614bc5d9451d94ba14b453244e5861a0754286831307ea238425e81a30ada1882189c6db11c10c360ea87050a1a0c3450d852b053202a4a028a52861b0754382801b0a4e07120eac01b03aa23a417886e9079207144dc830d11c202a45c38b8516e622143e281a30a2a25d43108a53179a03b42098806861b143418685110a3a0fd402d80210152068c5268aeb0d0253a41c4430d87ea236c29480a90346293c91c8aec85e324fc0e241d580361b4c0e2801b01522b9c35586d30e2619cc33486710db620fc286805b0b7655dc3c0401b8d561434149829900b6008430587110e061e0c3fa8811102a20341788d39269a0c340ea801b06261cc2265c1a317310c4e2dd87f500b600841fa87b50f7628e466d8765062620c48cf401b8a1a016c01084e501da4bd41fa87071a5a006a0eac55d0fea14341fa87b50f7a1eec3b283af23121c1c25685a503aa2062248c4cb0a3e124240cc0a903461ea4578470781522b9a274c171033a06842d4916510310c363fa805b07ea27bc3da898085e31fd4286805b0db21c1c27482f10c72025c049808d0b4a0e2418683f4898b131428984ca861b0a6402d8021134e105409b830d01591e0e38187110f061b6432a864d073613a23c1c7110e06016c01081f50e6202d416284990a1a0a640d187831036132c28f8491026a20c604b838890371434299851b14c204d404b81fb15711e0e2868a1b177614740fd8a65178628aa398c1a30e62286c5d9851717751cc639884cb0a322ec2398c52d0a362eba383c6d90dae25cc27444cb83462ee2262c1a3176912460d18a62881f18bc6aa41a383d2068c1f480a903c60e1455742f5a2c6195c37241a383d21244262840b02fa100c054805b00420f245c381a3169e0fb42658b8503c6476c2078585155e261c4c682f527162dec46988ef0b7e21dc21d822f05a62c24383829b0ef51c1e13480970122022c0d089a727aa25a40568cdb1926250a368c161005d124626280a900b600841af81e9289e4e2c3cf849107ea1b4439889db14361e0c5b98b8f112a1a6c5be8707074a1edc3b24783815207a420184c5289e4e2c24886d10e622c243748b85079220c417189ad11d625841758ceb26a62382398c1e9098a513c9c5849107ea1cb63cf94cc8da307a4262944f271612441fa879f08061b44a66883b13de208c05486e9161202a45ae83c905c626b434188eb12c21cb2368c49113920fd2248c5bf0f3e016c1af835b015200841f6927b106e1244a308b7b14364ab44d2881b16e61b6c3e088e11612144c17186d116ba4a442a595708da316fc01080970d3653fc1d044c583d213143ef83f8898b0fe426280a907e217b45c344c58f361ffc0be840301520f245c2938b098a07144a682dd087623944758bcd12c2263c4048b730dd2529c078943511c22d742918b090b171a0c39944c58152)))) (q (q (ReplayFast.packedGroup 6 0x3fe204dc1cd1f0a021c49f83f5071602ec178809b0e921d1439c871505260a6c14c840b020215240f081d500624a5474d41e180b6008436686c1127e0fd42b689b883ab0bf40f0830905d222d4458913d229607541938e250c8a3ea20eac1d51f990c2640f83272022095c71541e19dda414c72f90c32182095c96040bb85e2021c04d87490e7224fc0e6829305360a64205830903c23e14689812b01760b2a184c2f1010e026c39c86cd0d8224fc0e6829305360a6402d802107ea15b40ee8a0f0e921d1439c805b0b7e0e143e088df278a0c242e38d43069a103c9d34309833e16fc05d85a9059613ecaa5846f02561532178c08701361ce436686c1127e073402d802105e20fd42b6830903420782184c93f07ea0e2c3a4874505260a6c14c805b00420bf40ee8a0f0e921d1446f8ab705f606940ce83850f824f1490c42fda14a3f64772904d1caa10ac2b242f1839a3e1404d82f100b6008404387390d9a1b0449f83f50ada0e2c3a487450e2a0734149829b053204042a4896f141e0bf4095830905f60ba446f88b5116244f48a5821b20d21844782430985fa03a4071893f070a016c01082430c5e19dc0d2819d0ad653143e042fd85321ada178c05b0042021c39c86cd0d8224fc1fa856d039a0bc43668f850a9225bc49f87490e8a0a6c2a481a313720e648029011090638aa0eac61104c21a9475c409b83aa073417881cd0532026a0eac01b05360a6420581d506f63f4a0eac29b0036021c49f83f50716075414982fd1d6a3f1c7b180a7073e184217ec01b08160e2c149830906fe0c9c8288611114a44f43db82fc86ff0e2c00d829305320f247b78611114a44f43db8a2c86f741ec1938f7885fb0a6420583c90a020bf451641d5810e24fc02d802103aa077434889cd0eca1f641fa42f18342283a0eac0870d9a24fc02d802103aa27341fa805b0042266c94341d5810e006c0e682990dfe1d54205829b03aa283c7c281a114d5021e00d829b05e20eac043837b0c9a55943dd87b7269a1ab493c82c286f7021c1d582f100360a6c14c837b18ee25541618f0d214243f4806865504a61404322934d112643fc494919086f7021c1d582f1039a006c14d829908160dec0ea8a0f0342026a1bdc7b50f72342a161c40b18ee25547df41b985f60b0a060c05b02e1021e0f081cd1f0a021c1d592ed2a1a021c3dd864d07564bb467182f1039a0a6c14c805b0042129c24e80c106f60fd44df837f12ee1edc0dc437f82ce014a1bdc7bb0c9a4bb4671813101d20fd402d864d25da338c01089bf070a4edc3f284cb29f602a43f141e1839a283a058c40b00b605c417b4087810e0a4c14c805b01620b3416581e106e60e220f0c08705320a4c05882cb059a0eac17881cd06f607842df80c086f716fc1bf41e1a5da0a640f086550dba0e1435793a706f50dfe97689551026182c20f806d274e175c1bdc1311a01078614d829908160bdc0d08131115e06e2058c1cd141e0e141d580b1053207340438a0f25da0a4ca3482c903c2255420c83f48587102c26581a317362e5c4bf8b9283c30eac23185bd0182502417881cd0536016c010840b05ee342ca62842507524f549988f8501c604ac2b580ad25f63ee4a4240c19046342c63b40b1839a283c2318087075607347c281a1033a0fd42de940900b6008407180e90ad6531496789c1299a25543e0408787564bb417881cd00360a6c14c805b0042102c37486ab269a559431f86570caa0dec06080d705860b1423184fd13ba124407180e9025611ec389810125f6182c1bf839b132a20341c484690b2e482c0ca856b029a0fd405889a700620f1c0f083291c4a2244449885f1252021c73f91c31c75078626584151c4638641ae81e0882b021c42d88f5082a3edc80188bd1d65105620583c9089a113c67785ab125e2334484876b09e612ea1e3c3c71c4a3ab47d88fe31c3e0f547ef43c79122217c0438e59085a39221bfc7ab06fd0dee4118c770e220e6c2a540c187564d3432a86ab2aca4bb417881cd05260a6406081b90e22152c2a7839b102a0b1c9d3813083730a6c14c895508160bdc7c286b7141d03061d5934d0caa1aac97682f1039a0a4c14d829908160fd420882c7047a16840dc89550e260bdc7c281310a7e030217bc6f505ed06e61bd823d00b600843058d33082a119c2a5854f03721ef4098954b012602f42af802e85ef3f9c17b90c48757016c01082f10ff21fd41e381cd0b8a0eaa231d2730aa50f1e36b83a10c1d0eae36287f50dae0fb43fc829305360a6402d802108162e8c212855713a225e41e383ab07b61f042db84398b7e05c21edc6690cde0b221e3c3c71ffa0cac7ee43c786660c9c85b43ab9f023d7c1948f9885e3073400d829b0532016c010840b078e05442629429062a39ec18b8025002e0524a0487630ff61fd423182f1174610948da948b07b610e47bb8d031f2a1c7c92583ab1f2d10e6205843906663ac47fb8567037a31cc5bd443988724242262c1cd0b8912466b4812b05f5118e305860f0e2227c21edd0f31ffe0ccc7cd43c7839a17141f6940907620e941d781cd05260a6402d94bf22120c6400f8a0f25da16fc3b682430d564d3416386570caa15ec058860b28410c368d0855483ab07548058fe106563d8a0eac3c7217a0c9c7d141cd861a03b40e681d52679) (ReplayFast.packedGroup 6 0x1a0c7c1fd161105b684d847d2141049e054834a822b3b9c9a48904817f02a405f40ff815226ca07dc121099a086c44880a9228a0342060cb6714a214a428a8c66817704540848df8816b043c34340b1a982049c07d409ba70a3892043c5bf0351006e205805b003653aa034cfd921520ca483f401b9a7a0ca46f8400b80d2002c0d08047010e1b6c02d83f502da0504333400b810e006c26f80690db60a6402d8021016a067404d8bad02c20fd400589151f09026e05d8069016a0694058809b010e1b1c36c86db0da60a6402d802107ea0b9c4aa80c10c5e531456d40c1813602c404386d30db60fd427280bb05320b9c63b895505360a4c1c582fd0182006c26c84df0d8e1b6402d8021135e0ea43b640c19bde1c6c6f540bb870a02d6034805b02e201a456280b1010e006c26e86db05260a6402d80210bf61de44ea823f016902c604d801b00d2021c36386d90db61b4c14d829900b600840dc895501fe31dc56280c105f60b0433a836d06f21fc44ea80bb09821ee405840c180d203fc56280870da61b6c36c801b037231dc26e80c10bf615c40f0818f141d03fe04d80870db61b4c14d829901fe0bec30d82990536026c07f82fb00d206740d281e1810e1b4c36d86d90d8e006c0dc895501361374264829b00b600844e887c1278a073438986730f0216a42b08d3f199a376a0e6c609289506e602d80210c1634e4386899d0aba07541fa83af08b226fa07fc069033a069400d80870d8e1b64369805b004219d44ea855d01761c4c305899f070a01b205dc55d0c1213e43ce85a88137021c00d84dd00d21b1c36c86db0da6016c01087bb013627443db87bf0bf602ec3c08fe50e264db427c85a9033a05c205dc01b00d20a4c14c80bb26c206842558ee68177016c01082990536021c00d86d30f761b6c36c86c7013631dc4e880bb09ba132414980a901fe23ec7ec8ebb2026249c80240ff8fca03fc7418e551c8e381401e844081ff1bdc0dc80ff1e0a3c54761821b043a22220dcd06920ea4064ac9821a81ff029c12f886710c644f48a58e250c2a098a05dc4dd0db21b4c264866f13aa1a7c2d0855d08f612ac24a8d91195234fc6ed825103f102d6164841107e9026e02d80210135006e05a80870d8e1b6436d86d300360a4c14d829900b600841fa838b017603fc4cf89bf06be15d43da9286817702d404386d90db61b4c00d829b00b600843dd89bf0f6e0b0a05ac069010e1b1c36c86db0da6132400d829305360a6402d802107ea0e2c1d783a5076202ec3dd83db016a275463b81c50aba37948068f0d20de42848c4803d014e184487b88a5115244f48a2821b05ca033a05dc3f50716016c01080ff137e1ed405d40ff98ee25548068f0d20de428487e850110fa184205dc3f507620e941d7805b0042182c4cf89bf0ada15d43de855d061e46242fd84e880d301a43dd805b0042021c36c86d300d2255436d829305321ed405d80ff06da08fc8cd89d481ff107c02d8021059234e41d0830f07e902ee04386d300d21ef43da805b00421b643638955133e182c264801b05260a6c14c840b01fe203469c870d074215740e6918903aa01b40dc838b0175075626f896281773a6c6b481d5017619147128889229607841998f0b213e184483641e19ede3a8c7bc80a717a1075675a8fc71fa63d8c803900b2002029c3088641229624f20dcc0870db60fd207fc0870da601a44aa86db05320b9c1fa40bba1f60ccc7d04069810e1b6402d80210da61b6c0348c77013726fc1fa4069810e1b1c36c86db0da60a4c14d829900b6008404d84df09b201a405d80ff0c5e15743b181b911a2073602d83af02920c520dcc36d09320dac3a040ff810e026c26f84dd00b61b6c36c829905360a4c00d86d30d8e01a405d80ff0afa00844ea8dff0cea0b1c38786690cea19c402d80210f0216fc2dd855101da038c074812b00a606e422d838881ff1d7c6aa40bb89b2137c26e805b08160bdc68993c51aaa1d742f1840b05ee1d6c3178d1300b600843dc80ff0fe213f427c82c70b4216a2034c0870136136426f84dd0db21b6c149829b0532016c20580bb05ee344c9e28d550c5e1d6c3ae85e30f7203fc16482cd00da01a402d8021017a13ecaa58053134e0fd207fc3a907e902ee04386db05260a6405d862f039a0754a3640bb810e026c26c84df09ba1b6436d82930532016c01089d51aaa07546ff831707b60b241d783b10cee163c3e0409b810e1b1c36c86db00360a4c14d829900b60084205900d1bca3e941998327220242fca6992450ebe2b5c4ea8dff0ce619e4164408780360a6c02d80210816021c49f86cd013602ec39a87030e6e181439c875f0ec203fc189840b098613043e085bb285a08d47ce9001066643d207fc09b010e1b3402d8021017618143af87370e6a0514ac484c1087102ee14c82930136075407f862f00b602ec73d83430ed907561b6836b059107361d283f48177026c07f875f010e02ec3a287610e921f0402d88e28177021c04d80ff0ec6532c3af862f039a006c14d8299081602ec1d2876c81ff026c04386cd127e073400d829305360a6402d8021081627346ff83db18fe0b3431882410cf219dca5f838922120c64a6d85bf004a051c00385c70c1203fc1df915d12561f043a48d311a120ccc6f140bb974610948778f950666)) (q (ReplayFast.packedGroup 6 0x91c738429384aa0a4a222c4451ff51166177818e888b3ed41278e22880b0bb4113844508b207f417682ef043603ac113844503ca02a46ad83e9170e2c24202830904263fa47c284170c9d1166075845905de217410d82ef05da079422d8ff504260d9222dc0a910760d8652b836114b1116610d82ef05da20f40f28ff50426063e054818f1481111607583d905d9110e14f867a88830bbc99e442d882e4c3210dc6f305da0fc410d805b157646841c4441fa0223ef41278e2a837300844e881b8883307ec1ce418f8152063a208c38b1cf50fde7c6902b1e8a43747f688b321b50c9e19383f719f60cb469043f786460c8467843c987ba0f2c61a43c187921c0414382891a390c9e6c98d25064e33f21cec0a914650d863e280a906c24cf41c28a4719ae26144b3838701d60f74a54437d90ba02a41be81fb14650df642e837103d246841ce437187e2002a1b0c0a9105e294a18ec0a91f5e0e6203ac07502b3289c14b407580b60d3c19e8351052e056402080a900e9056632c8297141a00542ed85d912fa0a841e040758cb2283401885db0ab200048a785d9040a09741e2831d1b5e0dc46618d9319fa0d8421e8b5b160e029c09f807500fa056218ec5590502332c6568cd3197e159c1c88b4c800300048b483870ab20004208890280030fdc1a783f706a20002130c745209d00061fb805b083211ec104855d0abe165c2cc859b0b1a111425984af088210b427f844308b600046568ccb1976443c7f28745209e23cc668804122e6452c35293df1412107c1308cb3197e442c1c5831d06fa331a000c45b08860c7c2ac8001006633dc6c1910f038623e447e845910f621b45a6929902ba0f3400694e500f22c1a22dccd300023632216c445085911061fb8445088210b4480444185a61102222c3f713f202a42228901088311040008cd2888b27e4221855908b62d341e683d105222dfc020893f072229a4222445b8bb6016c32c80490bb20cf45068291078911661c58d8d19ee360c88788f311724614222c33d1af1110e02d85ac888324040008cad0ace332a21cc0b7005d0fde1fb8049282d0fde222800b0b1a165c25986530412157422183f7259a16342cb84b30872176c2ec85590b9211041c4869d0f761ff40548a6910c2283c9358c76888b16342cb8a770965110e931869512f111062ac8cf71afa32ec4808d8d0662070c59644398ab2157ca4489f9085b17242ed85d90bae166c9668a0f1a560ab40e9442b8082107e20f8cc304f232ea20fc28104f635f220cc41907ee10642cd8411192e505a20cc387082110562eb85c909c510462ed85d90bae166c2e4933d141e151470681d301ce2afa207c0a915590fde02694f684fb09f465743d387ee3f1414483d287930f2438043f78efe0a041e943f587ea09fc1408f5c87eb3db41448f568187030c5b480c714a50dfe1bf88a0844b3b3c1128ef487df0fbc13c8ef50e363bda1f7ced10e363b3a1edcac306fe3b621e9c77f1d9609f475843a387a625f405783a2879332ec1418cae878f42141448fd2877f079487443b185063aca0c6d059031a42121d7c33d144d0eae3cb8637050209f475c43a18bee17d45c242bf857e2ad21cfc33f28450e6e1ac884b01d50e5e7ae81971c410dfe14382791d9505a60b4857686f7121423f8f028053444401489c286ef0a8c97e880a86eb29bc2f1436786ea0dda118c7e90461085e3ca821705020d9a1bbce8b1d0e09f4747436784fa3ada1a6c6e30d5e33b432a917c86871d3414e42638d621964372422584f23b7a10bc3f71d9d077e1128227002e1f6a0d8c7d12abe4b7a0bfc53904c503d6358917c81d719740548b2f0c5203ac0da8c0901e903ae05480f501d618d430e8aa105de02a40bf80f501d618d4010840b0306302470685cf0362268c41e85bf03be085c57d87690e3905fe0548b2f0c5205fc05480eb0c6a00842df8afb059246840548b3502fe0d34075863506862c8c3598309127d05fe0548b2f069a03d4075863506862c8c0108b330bd607ec550868102fe03b460b95410a1a152459a83fb0d662c9c3cd85af25fd0d360548b2f01d618d420580a9106620bc0f28b33166a26d40f0893e81eb02a41a640eb815203ac07a8aa086971e6c35440eb81520d0c59191a10d660ddc59a882d11b2262c49b834b16560d340c180a90ede2cbc0758b2686974684054834306ee2cd41a58a45165e1bac35980a9164620b446c898b126e1f2438a80210a361a8c6778b29165a494c1b38b270b8213b21a5c0a906950dde0548d1f069b29141a5c1fd165d0d0eac083850ddd03d60fd8b2e81d703d401080a903fa252c5228b2901de14ec25e81d3257e03ac518802e86272dec8da8b8481f70a1407d43118f420e5a184c3fd08850bf6a0b829c85e300e41f740b58ec602d2022c04528b10ba62fe8910853b3aa414e42e7870e0082164c7cb1072134493c879f0e6a1f02163c51906ed058e2cf8162858702a42ad42c18e960a7214dc5cd19490a660b783588527092471a414b8e963aa205dc0a916c102d61dd86b8816302c400280bb0296381a058c0b50161098e25e86cb1355097e057820d088a062c1884251863a0d6211ac97d0521087635280ab04cd052e5ca814a843706d41f841e187b20f3435941b9870a238c3e0409d88f602720d2c19d034a) (q (ReplayFast.packedGroup 6 0x20dc0e287e90d8606140ab87bb070e0e0c2628217003202b40b585452366285438c83ab055e1c4c33983c7066e55ac0e89189011a274a0b5c00b030a1b3c41b81c5070e1b6c14e84c5070605ac6d38707142a04b4507923703a20f1c15783ab033b02a415f81fb15b905ae00586cf106e071436a86db09ba119450a804b0e0e03c409940ad801606143678837038a0e1c36d87bb042e006414e84c50f7a1fa43c386d50d8655d4a6a934702d60cfc26e80ad250e285431e819d0e0d00663c380191196535434180a9139d09463e687eb04a10c3e00581b5082e0f0a0cec4bd296d06162a983ad0ab6002c2a9854d01d60eb436d829d00821fbc1878a150a8a04bc26e93470f761ef410b819d1096014c5448021071253fc0d48cdb030a0c5e0c0802e833b05c45f28385033a0c5c341831d001618348d0941303c20bfa18bd379234202a42768b0f0f222bf2187c00b0aa61c5407586db0f76085c38c83d900161b6c1d585530f7a1eec01087e90fde010414e8317061e264c15783bd078617cc2ea836f0c010c3e00586db0756154c28687e90d86010414e854d075a00842ff862f0aae0c3c38982b1097a0dc440183890a0a0244905431780161b6c10b86d50d86010414e854d01d60eb42ff83170c5e155c38982af05560ac425e92591b4e0f1c0e8838526221194025833b05fe02a42428b00862f002c36180210daa27442ff89930ce60c5c691884b0b5256a40a08788862f0c6c18b838506d613ca2a9c0eb0db60f6401b454d84fa131436d427d80160a72020c00b0082230c140827c875b1b6c501883700160eb463e4037801600da276c0a915fd139e95f82ad25e90dce005834107060dcc1b68a95044513060058bf0892b002c5f886d288cf3c141409068888341cc1408f128607002c0f28709001d09160059327210e09147f7413d801604f210cc0a500ba0c0c10c414f89ce053a04dc0a90135102e329942a87f30cf427643f188f60c12125c24b00b215ca1f6c56d04e50ed650d81e903f627b4515428380160a0c48d4347868e24aa1a9c00b144a0d4c3da8bf086a7002c0f283d906a603aa1b0c00b03ca0d1441184d7137e26e2141c00b06c20a0c1438eb4875b118c0f243758b3215c20ffc00b03fe07943e587d706ea10d21d4c38507d10e9e0058924874b39fc2ba900e86fb49c44a543718bfe1f440108da7009e53dc40142f78e16200408c88ce81870af415d81d8813700f404d405b9c56046475d400b80b6002c1c4855501850b56842873f21110b262c9928a84ef1eec80641df8caa03520d1c4670b85035635886de81970a2420f40c38016283a034c385225d002e1fc87f900160fe200dc0a90195002e8bd800b0aca0e14205837107160fb4164801b00d2084c69f80c3074a0e9c17b819d0342077c13b840b042615947158fcd1a7e0a9c15682af08823c9480987b301aa403424a91988187102c1b883ed00d2084c1648565070a016c58d8fff23e6068c114869880d30b241b8800b0a9a159420583a9074a0bdc0ce80c326f2130403442c986e2002c2b282c9139225aa164c565139207120ffc96b0389077e2df856500b6188c31692cb0371030e9bc8a2103a603b40ff400b86e2030c005805b004216fc2b291fd07da1b3c35e86c9138e06e42ab8a85075a09da061c05b06e2289c1f6400b8152002c1f886cf00b600842df82c9070a20741da82d5031e48e4205881d04260df40ef80c3018e231a0efc40b00b63aac0ef8a8f0aa50ed62bb81a3105e1a621bac0a9106620d45c440df876a0dd206ec0dd0012037a2c7ccf5143915f682382811db90fbe16f817a844b08946448c8c87b70fbc13d871b050e41721bfcac306fe0f6a2bdc5e10baa176c2e783b9151515de0d186208aeb091c81e45718b2e1574565456b9e36040c75145658fea0fe22adc83d03891556ac089228843108460445539daa3b8c1958e9c8a9b47cc9bc45398f6201b229ac29f0fa914a67c2851da3e64cf228ac3cb128108560fd821489ff059c36844fd8ca246c227dc99f104113e63108527129d00d601a80391d4113ce97a8a0e89db0db40ef44e9945607ec50d44e5816644aa103c20726790fe61fc800a89a302a458444c5831e246214cc6930ff90066107801900560a62233c3ab0e2e085a22cc6ad0fb9111682f827f1df10f4e0049264864b0f4c7fe83251fb90f4e1978321216d0f1e1e9877e834b06942334293852611121b0c3c71db90bbe576851f15e503de07b93ff005d0bb60fe8360831f0bb40c782ef1f0a131499e44418426107a202c7d114dd063e3a5818e84371784545418f84360bb439d844103ca10140c783d9070603aa202c40505d911063a6874704360bbc17685c305420a8c14f844108b2134414484291ffd13467898ebb04923b0a263d00d05123c32220c8431df63fd486f8f4d206604241248364880b184ca3784050689063e22084c7080a086c17782ed137213440c7838701d6084c3a58ff489a3129c17644cb870e03aa263c2ef267a0bb437984c58306130e2df838703e628a40d444c18306074c1569224895f06cc07981d2894f0e1c2314405880a188c313862b138d09c610682710ad912661278fac8923267c40b446788ee4f4a231c3d901d5101620283870881116e22d9017048e391222dc255049238b2149c293206a) (ReplayFast.packedGroup 6 0x11dc120867a80d301a413482c1000502ee05493e480d3000c41e818f017603ec05d8069000620f4111818f1ab61ed41c281a107364de42128ba30d160544217823281f7088c3dd821f26f102ee0348d5b000620f405480210e921a04176827480d3000c507933d01da063c3a481368007063c03480030da6125423181e48007000c34b80210d22063c034827d0d6218f43a2869d01d6046400781e501760c7418d86b701f61cb44ab88050ef218ac19983be823301a40c7827d01d602a41ec83cb07ba24fc1348b52817707943f683030c5a0a743db834106da1e3a001c069031e03ac00184c107b20792001c069031e24fc001822304d209f2001c6d300d2063c38a800f0ff2079435b825309a202ec23280030da21c1439c831b01522662067c2690445000e3229191128e25248a5888b26e6000c89640bb8c8a0c7428085f911260a7449482b723221b42056c36d0f5e090a034ca27127e356c4dc8a27282e013408c8069127e1bf411180eb0eae35141ee8a5680d3289c08c9417009a012400b818f01d6033c0348123017501a67be80ad066201a485440cf9c2e0c8c19880691d0902ee2df8195144e24fc369802103ba1b34148811904460e2ca0b804d009200c400b91690d8203ac06787450e720e140dc9263189a0d5c14d87a909d618bc036920b132a02ec832824b207e120c81b40cfa962033c7868f0508fe02ee1ee80ba819f033c7b9906920de070c4d840cf814e1844454914529ca033c7cf84cd1f490466a0b8049006245a4148818f0e2a003c18e87eb0e5a07fc0538119059a065412b87350e8a1b4418d9373099a05ca12bc1ff0ff21f8c12b88c4859b505c0c78389267a283c20e80ed059a1ce456643239cbe385c19181fe815b02b400747fd8e5a07fc23f831a8ee31eec3fe445181522bf21f5c5270a5a2262184c70701522d7c5ba8517143509d626883eb08462e1c1d3830d169e10741f488d9131a23bc1fd933d14a60724400845104ea0c221f5d33d061a2d3c97a892307d20e861c3831581d60c541f54309874e18841c587c91006294c076958107d20c2457c8771130a2da44b3893f170a10d41d094c2900f30241c381ab0a2a03aa401c38b031e0b840078435140224fa400cb4f14360e1c07583cb0a1e0ea213ac83d0869077e1d38275098209f43f781de8ffb19343db86950ff71f3c39f458f8c4a543a062c0c52311002e005858e85ab002c16a40d38016034a1edc00b07b5068e00581a28687002c1a1436780160d9a215c00b08550eae00583aa877f002c1df47f98016210a112c00b04490c9e005832685ff002c17f43f580160fd21e0c00b07811fd600588d6831b002c0c6442d801610b21fbc00b07ed0e5e00583968533002c14c4445801611123f8c00b17d90e6e005839a842f002c10b45c38016170a0d8c00b03610cee005833a869b002c1a6429b80160a6a0a5c00b02950b0600582c08fdb002c54f47eb801627ea3f1c00b122d0dfe005837e8fbb002c96f47db80162a323ecc00b13cd1dce005877285d3002c17444d78016135a2c0c00b0b01003e005800e8faf002c54a472580161c920f5c00b03d5079600581e48337002c0cd43c780160f1a3eac00b11851676005859c8e03002c380421f8016087a19cc00b0671049600581248217002c08547cd80164f02345c00b0d1500b6005802c85fb002c17e43eb80160faa119c00b04651bb600586ec88c3002c230435780160d5a3e2c00b2acd109e00584268f73002c42547b3801651e23d5c00b27b51ea60058a368f3b002c5174797801639723cac00b14291e46005930c8f1f002c6d247898016348a3c1c00b1ec91e0600589968eff002c660476f80163afa3b6c00b1f651da60058d268ec7002c662475f80163bd23aec00b20591d6e0058fee8e83002c818473f80161ff239ec00b219d1cee0058ef08e63002c7a1472d8016435a38fc00b1cc51c7600590568e2f002c841471380164352387c00b20511c2600590d28deb002c7a246f38016436a377c00b1cd11b8600590e08da3002c87346c580163f6a35cc00b1eb91ade0058ff48d53002c7f846a380163f0a349c00b1d5d1a1e0058fea8d0b002c7f4467780163a7a33ac00b1f1519c600590ae8cd7002c6b2465380163dd2320c00b1af918de0058d7e8c6b002c6da463180164322316c00b1b9118ae0058f928c53002c709461d801642aa30dc00b1cad0f0e00583c28c2b002c83c461380163982307c00b21b118160058e668c03002c84345fb8016438a2fbc00b211517d60058e6a8be7002c7f945c98016406a2e3c00b1f9d171600590848b83002c77945b7801637ea2d6c00b1fd9167e0058e648b27002c7c7457780163ca22bac00b1c6515ce0058f6a8ae3002c76b45658016392a2adc00b1e8d154e0058f208a9b002c74743c580160f121dec00b077913ce0059058897f002c7964465801641821d6c00b20bd0dc6005904286df002c720436b8016382219fc00b1e650c760058efa8637002c86f430b8016439214ec00b206507fe0058e6c830b002c874416b80164232056c8271ef9010683782811e19006600585ff030a1e1c00c87fd0d9e1b6c0ff85c2803306143c386d50d8617fc3f48019003e009401580170abe12fc4e887bd070e05ac1858a0f0c7a11bc353401980161b6c020829d0d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x37c13e82d902462f5409181b901be0454112824502e6120c13d41238262037c16c81230a9209f432c85451182281423d8115044a04040a883db0aca1034076827d141e51a41c08a2685b304ec091427b8b6e09ec1b741738e7609ec38e41418fe600da06fc1230d62045406f814101a604d432b82b5015e03a48be80d512fa101416c81730052055c4c142d9872a1c020b9c4d7231200a402889a68283037c08a812302e613742a281b9048a050416c8194845b19643588273151600540ab822c82e7048c06f8115209e14d401440df822a048c06f83b90a920d940dc81e5098245440b943b9826a0af43aa40df822a048c3a480d3026a009415a80de859319343a2854522f9048e0ee83b902460b240ee43b985b615921b2c4dd0e8a1d242a18365037109162b282450c010bc609182c9822e15c2113c73b05e21d7a06fc1350cae0f5c39b80af0d621b9407884050fde1fcc35d80df22a200a206fc135015e25f435884d70592037c31e85630eca089c1dc84198f56178a206c6010b9222f42b8440186a21f9a092c12503b90fb632a825685730ae413e43df8e9220fa1e4cccf107d04c609883c887b314d415a83c9869207721dfc66504924be207ac7430c9a03d21ddc18306f50ede1c380688747164c38985670bf50e8612785c8873b16f4507424589061c5a05ac245016a1d72173c7b1147905263f782e7134605241c381430f721972163c5c50c0211f438b417382e60b1a1cdc5750e1e120c3ae40d38962034c0dc43918a9206e21bdd2bf13d508e61978238837f05340df856716da2f7c5b34035806a3b3c14b8a231e06196451381f31d4a063c06a904f0fbe13241a8833d1e2224e47754035806a22944398297098a288c1bd8e950ebe27e47018057144e02ac08080d903963bfc1578f0f0722087201ac297098a288c1bd8e9513f2380c02b81f3006a3a9451380ab040a3c0c21e8847027e0e6a1bdc12d02523c1c2588e0306f606e21c8c39107370cf477542ed890606e212bd41504f9092e23681b883bb095c0548a5305da081c1ef89d703ba0d84075839b04960e721cdc0a92671092e12b83cb015229641c2824a84af3e141cd825707bd0e6e99e839b002e108c1c2838b01520e84523439b815226446b3439987ba03aa125c24b148d0d860a88a42836f0af4158827c82ff02a457641519436185c0a886191a3e07120b1c1c5015205440b18b5102fe12a41e884e913da00da0bfc8370db60f3401b4163943602a40a88af3038a223430b415183d2286a0a0ca1b038a09440548a7a824302a455441199a1a046408481211e7904662068f5281f702a45bc402985f60652012c0250b9e176c2ea85e101f6063c26e86570d9e288c13e80b3005215ec54581b71f0a283c4d189bb009e0e6c1b087b5098103ee07d8209041a135c367874b1372170a07dc18f09ae288c01286570d7e09f4059870307d9037e64d91d4804b13745118025031e1eac1e091888143055c2314025831e0092033c5bb2a9100961cc8a23074609f426b86570bba174c2ec85cd004a160406f80a102fe0eec0b186ff023203ec0a8804f0f7a00bc0a08007059e4bd4033402584fa02bc7c2955500490e665118399074709f43a1811887331e94511827d09ae195c2ee85d30bb217342c080df01420eec0b186ff023203ec0a8804f0f7a1e340178141000e286450743958ab200048a7436583ca1f8a1abc09703710d4e25881b8864702a45a54303897a4a240dc42c78fc61d240694215842a0fa212bc41b0a39094668b825704a2347c27442519ac60e9c12b8251015206e42118d1f01da08cc1818b73155e0c8c37482c6864727fc66743038bd653240ca42c7858e065217ac27d059b196436e425792464cf41288257053b0f7426542578f3e02a412b8a47053a09d41ef429d83ca09440548a530bd606e414e8d5d14aa472c49d88ef07fa26b40ca429d8152106452942578f3e095c13ac41b0f8a34a415e928c84af02a40fe8b3f0372193c0fb83fd155e357450d85310f3e108c4db85510c61094612880a924922e12128c0a903f607f49248ab31a3e295a0ffc2b1057a52642e241b983720e540fe863a837302a40dc8b630c7607ec0f48aa71a3e0e620dcc63b03f607fc0dc80a9154e2d7c41e8387000507fe0ff80a9168e2a9c1c388d5070a2ce4125c50f032906e61d381ff015206e4075824b154e02a45a383c90ffe18ec0f482ed07320e142108b38849707ec31d423385c606520ffc63b03d20c341cc41b98c7602a40dc41dd907a000a0dcc387158d06560ca8451015213449bc81fd2b0229020cac0a909a224b405484d1037213b40ca8b0f103a23640f48adf130a477420087c903fa201c52041b9861a4de20cac0a909a224b426880a903d22b7c68f8a0a82e71d0c3a287fc822b1eec01b40b5848a1724129876c8053173c0da8a8a804b17841e087ab04fa135c01484c1074626e40e384050fa2000c55d802526520942014c83d10761d240148ce90c66368c22c4029907a09f441d80b502a21ec43de87430e9217842e683c10f560bd4027802906a60f043d5827d09ae00940b7833522da066c08a92bd043e0d92012c5e10bba173401280df25e905463da839a80530d141db820d009e00a208cc1190d9e26e426041198d9608343e984f7107619841d18f8481f7) (ReplayFast.packedGroup 6 0x12c4176419780060e9c0cb81a30fe60c741868a008347065c1d38a0f0fe60c741c383e4832f05442fe81a3032e24820d1c1510b9e302405483a70bfa17fc2f285cb0dce180c498890703f6284c20784d309aa06e425c85f0832f283c1d38cef126a2584498890705ba17fc2f281e913fa134c26a8733037212e433e8b8f02fd04e60548b85027207a425081fd03ba07ec55981831c1a215c68f91a101da4afc4d181f1068a06ba09cc1fd03ba07a425081fb1566215c0d681e90942215c0fd8ab303fa07740c7813909762db42f48511032e06e412885af0b1256048d08b43099e05da0cbc1fb156607f40ee818f1b5105ce192873d0d0a0ca430e415b84da09f20a7c28705123f420a1c3a704c6130202dc05b1fb1000e41e81430f0e000a0a1c143107a275c0014143907a1b2449f83a7031e130401682d714f20ee439c800301ca20f435e86c904120b5c39289bd067a0c4415987dc827f04047c241258b7a06e208ac27d067a0f12072d5230469037e1c38da281b3094c0ca40d381522b92065c0a91535030e4e180c2819300c406588b6810702a40f7407f88c600c203ac3a70b8500e68498483213900ce0548b3680630324019803900ea01fc2a9810303ba04cc03f803301061a8c1028039019201d42a9810303ba029402b80310d0e10f40b980df022a085c1ea864309061db40dc82ab054e15141d583c70dc6299c01b86a50cc6072c3f780d90be621cc43888f7226645648878759043a1ae436280cd87160e7a041c1730072032403a803300fe154c08181dd01be020c0a882d304ba0a2c456895d0d620a7c0ca82ff019a2a12041c6b10072032403a803300fe154c05280310d0e05cc37b80df01a616b4543847f099a0a9401b86a90fde053c2f988730c8e4a7a03fc19500fe00cc06f829f034501fe01c80330192065412a81150b3901d606f83650066037c151803101a607943dd87f4807300cc34980c9006e065412a87bb0ebd00ce01880df00661d343a380d2806700c401981250072034c0f287bb063900e628680df05a60844019828d115a257406480750ede0164018873b00720404096854d022a1d7c1138483049e020c42c81e522e64dbc3974033819201d401981150062037c06984c5020204b4398855b07aa15da019c0df0192040c0188115006601d407281b9073601fc0f9853d144e0ce48a683a3070e042c556407f80ae120c1279363113a217c03f819703e619d2072c0c902060774018811501a6196403a847b25f6151429f8037140a1b8c3f788370fbe07cc51384c3063e0544072813f07aa15cc3ba8740827f067437040e58e1e22f438940cd8a1a15140dc81e50b1501d61fc8659141a004c513803100ea0804069407581be0a7c15383bd0cb2283400b80150026289c0ab82a9031e01d410880e50dc623048be8141048603348b140e5898a06540a8850d045e0b4c2a281b903ca1a0c399895f113e0962066d37d0375032606f85b701ca0cec1b780a7019215d40f9862905561bbc35282a707f20dbc30d877304ce229c42691850a7a17d2064c12501ca0dbc19d85b70286186c0de80c903e618a2064c5f50eb200c438f86470cb210f401f80df027e0cac0668567099203240ad8a8110fe1bbc3528944837b039419d853d01bd050e07283af06750336018871f0bea0404053803f231e23f443681bd0199039606f84c501be03943a386b1150e0a9454294a70542184c37782a306d60ddc0e5815102fe280c375869881cb16dc06f82a306d6029430284c5053e040415085750c26017433281cb01b221cc42480e504760bfc1ae8a27067a186a072c2a326c60daa040c59f05b21bd2018c27f0062020402791b4810305cc09281510cae0ccc8be80310ab209fc0a08081144609ec8b180df1502292c94a85b5006e1fbc8ba814301ca0e044ac88e90f2a123c3d895a8870316d42ac91cd141e06cc3f087b10d4d0d9e1bd8a0e866709fc04080310cae1174506801884ff020401881730cae1b8c36f84dd08a6117413f8a0d067509fe0dc8a230b1e1e54242821683e320fc01b4125898a037a040c03102e6195c06f82a301aa34d426e8453037202040ee812514060712040c65701be05cc69a84dd054604ca018c1730cae037c018914f08be1374040829f032a068e08a82fe824b14c42cf82d90a621bd2085c07d032902060dc879500320cec2428a930d3e085a018c1730cae037c23d812509ba281424e86e31182292c8be8d3529164b3c48181410f9e1abc3ea833b002a005c018827b0bc6042c3498081022f045c0ee40818d261a8c053833b0756037c080812d06ce0e5c02b808110b2452c437821d01b20e2c0e481ba82171b8c06f8d350676085c23d864504aa09fc33b810b020204b401b83670fde015c222833303e1042e06f8d35042e0cec12a86450dc628141d5810b05521dbc47883e3112e068c44587ef2a4e111213fc21706761b8c23d80df07ea09fc1c083ad0fde00da1c0c27f04aa549c448885f29e612fc1b2c12d098909ee3b1866b04fe1da2092c12506ca195c0b9827b09c200dc06f813304620a8c00c8a97107e0ab466743658cae09ec22a8a0c85b3043c08185c08217042c0ee42318bb2174c2f0823084f705cc32b80df150245f469a89030d5e1e5494488e9076a00da0b9c18f01bd048e25981b881bf)) (q (ReplayFast.packedGroup 6 0xc827803113ca00d460781dc812f025c001803503ba002c02083a703be043439f80af0809025e00583a7005901360578348807312c40dc804d012e00e4727409788fa1214726404d896201340dc4085810a053c1d88eda810b1cec34382850e2d013684e8e5108fe425201ac04d006a287c513404d806a196400580ed14f204c201ac00b07821eac13e8035061a002c1d384c1141e01346d486b50d9e1d240dc89fd01760a0a026c00b141e054402680850372025c0ca91990d061e5a04bc00b04fa0f043d58035141e01341d384c104de1f4446081d5032a05241ec877a810b09f435880970592014e1ec8028809b054409d8283280a025c38340358016010454587e900330e9c260400b831e030400580190daa27e40268035098a288c50689512ada287c076924d032100d6262805302a206e4026831f0182002c00c89f9006213240ca81f314461a0c01a828103820e9c8338e451ee241cc08594a10fde41c2029c04d0182002c00c830524f6064450f404d8182002c0ac8018801703240ac80c9118227e4060800b010a0394028804d037246642a58052809b0324072804d00a201044fc945702264bec64b84c502a200c4005808505a6280c6d183a7140202a4a7d86e70c0624d44b0819d0e5d044e52580410ee1039656c80c9810a002c06080c90f2a04bc01884a7018205440058a0f1b4656040548a03123e0f1c157819d075503262a787948183030415182a100823e1430692fd03ae086c2cd81da81830324060819502a20a8414f808501ca22ec07a868306ee1d440dc40e581920e9c060819502a20a8414f808505a619f4399895f113e037c1bb8a0f04b6084c1c3865c81bf09dc12387bb207503261d3812f006203040ca86b1053e002c02080e51a6a2a142a586570192321c3f489950b2e2a2c06f846281cb0a841bb812f01820a7c26c80e5074e00c40ca80410192283c3db8387070a1cfc39281e10ba606c2072c195054204bc01880c1053e1eec0b140c18cb2289c06f80e481431f2c41b873e80a700c402981a30502390a029c12d0c1d002e26280a1118203048cc84c502a2065402982d3010a0e9c05080c103721a0c3998965126e03c400587df042e00d48a88049009a1964018917d1502110414095010fde419c7228f71241641c4240810b038606fc98b8aae80a7028482780a1098a03c41529435022605440ca81b90d06021402980f5025e01fa029c4c501e20a94a1a800b0142021402981138b1e2a12029c151032a03c4152943503721a0c00a8d3512fa195c029812f01eb045c307405380a605946028a0e801703d4050800b02261312096cf07050241aa089c1b902a2065434188c123322b6410b40f581421314060c0f10a7e044a005c0a1054a0a7c15082a301820d3450e904f01ea002c284812d098a04bc0ca816388520a4a096c031025e14a2005c0a11a6a195c31f80c1069a03d4a13904f0bba0a840058a1d05460a9414f80850b4611d427a846d1042109c0dc81c5028a3a6c096860f0d060fda096c085022e04663418194822f401c1448f0681830a8c150829f054a083405086090082142c2c885a30b2e11d4a138d350c9a03043f487c08183178c4d382d08143028429d84c4814312f40508019098a288c6d340a1854a0a8c2834085818206e404281dd0a6214bc0c78a1a810b02140c780c1022e0542042c0a1010903161e680308143010436a818f04621f4406081b902a214b45008036810b04640628031031e030428680a106122c5425e858d0b3616642cb80850a0903160c780c10a1a0c2430480c51b4d04662ef818f0182143408c8019054a4fe418441198bbe1434511884e818313140608119025a11bc19b86950f42288c00c82a50885046606094b5098a063c0b181190062025c4fc801905420ddc5074119823236cc231412d8182264c104820d00310466500851b079a0c8a089c46d225218e454140c1898a063c0a888e90a1a030492c91290bbe0abc0eb8751026503060c7815101e223a2020c5fd0bfe044c02085cb0fe61fdc09681dd032e06e426281dd120614341d3802d209e04643aa91df147e07cc17b80c0823300b415e8118832f14bc29288e0825b044c32c87f30bfe01041d385cb025a00b4001904e825b14340c78a8102a223a494481168227044c1d387f30981044e020850d074e17fc2e587f30226063c0a888e9022e4a2492c8a81152204a46b6411383ba170c1518113023e3a6208bc1b907d6148c4704041808217fc2e587f3025a045c0cb81ad8cb229e20cbc3a70982170c3a6812f035904b63f98041074e17f42ff89030cae13042e1874d1a69045e0cb803105121fdc3f983a70bfe173c08b84c10b8638ac80286b105462a14808848303724bec0e98a07073a1f0208bc19700620a0414387f70fe601041d385ff0fbe04b408b874504c2230483b895314ee11ec0f9831f0eea3dca096c46721361d348274117832e00c414387f300820e9c2ff812d005a3954852904f090606e42a48116825b19640cb803105021fdc3f98041074e17f42ff85cf0e9a34d43ec9073090606e497d8a27098a07cc506812d0eae226c37d81d317d501060cb83a70bfe1fcc18d8287098e0104850818f209d065e1d3819703ba0b6c0d787f31dc906be0cb84c4835b153c15182a51851068e7808e011e0e) (q (ReplayFast.packedGroup 6 0xc1c1c7838d20a50c1e107820d0f6600cc41486ec860b1a0c29890fc85ef03aca7b832685e3049437e42ed8d06000e001827685d71e0c2fd8fa7065a403a16bc09505ad0b6613380ed026d01c62738183095e0bcc0178335054e023c0dd807085af023c01742d184d200ca164c0fd038d02de2af85d70bb602dc01742c18e8a19bc14a42a18306493211dc23b006507ae071802e8193105c3eb830704d206d40f5829704420cd422b40c18192030214cc67314210a360d881b88517196406a8290850f137406d421b8b2a169410d42858cd20a52132c26507ce1a843ef86dc84ff06ec51e81b882f705ec09d425f947a0272056c33d06da4e4c31386230159076612f827683a70f4401941d18436002c0dc40e5874e52ec07241cf8126023448941c7897a08da019c64f03f600ca0cbc0ed26f904060318100806700cc0cb41b3947a16a408081e081ef09bc13b40b784d602da018c235006100ce07b8385006506963698276833b022c048818301da0dea0a7c0e106f505262f594c881ef193c0fe828b032e03dc0a48387044505263278689029e02a40a48b4d01ee193c1d381e907e6060c113819d02e6491c2b48331050d05ce092826d0351053e32781fb032e089c327868d015205245a6819d01ee05341d3864f248e09b411a826701da04c20a4c0f702920d6c327814f03f607a4214819707e6473435981678bfa060c5d6860d239a15648da878503a6058473d88750366155c0b9802f025a073c0d2414f8c9e03dc11181fb070e065a07bc35b0c9e0e9c0ec8285051a052407b81c71aba04e40e8814f19ae263447781fd03a60e1c2e7819510ea4e7403440f7851a0a1432781d903fa09fc13b81490b72060c3068559074e06544d688e511da2f3449b80f7027217ac66b91cb029e09b43cf81a90b52059c0dd83bb01c213fa07bc183029217f417491b5175a053c0e981610f36263c40485df03660c8c37480f6851b065c145c1fb0c9d0a266ae8276850b1a3432741d98c9e1a3432781fd0c9e0a140fd819703060762142c0a9169a193c0a781fb032e0a1409c8585050f0e1c35942858c9e06540548b4d04fe179c2d583a7000609dc4d688ed126e180c113850283a7060c07681d283b3108c0ec428184da010213fc3fb0c9e07ec0cb818303fa076607681d884f706c410d42798496142213bca7506c108de12585048203040411b4275820229c210ec10104390266080809884e704042a742718202296a0eec101098904ee09d81dc826704cc0ee4137826e07720f9c1f303b907be0f781dc8127024c0ee426f87220772046c08d03b909b61ab81dc84cf0bac0ee42638a8e0772130c53b03b9097e2a081dc825704ac0ee412f825e0772078c0f103b903b607681dc81cf039c0ee40e981d20772077c0ef03b9038607081dc8117022c0ee409181220772071c0e303b904a609481dc81bf037c1b141438002050a0d2c1a10349030e10680c284bb0ff428a4219853e0f62083c1070431096e131829081ab000406a414b82960b0212cc0010b61094e0008a9684a30004487424f8002285a11dc00114e508d6000834484630004371422d800225c2113c0010db5087623d8550837312d40dc421b895a06e2108c5370371081e24e81b8840b127c0dc420388a606e2100c455037107ce2a281b883df14fc0dc4093812606e20f2c4970371078624981b883bf123c0dc41db8d3a06e20eac6950371072e34d81b8838b12940dc41c3895606e20e0c49b037106fe25181b8811b02340dc408f811e06e204ac095037106f62da81b8837711c40dc41b188de06e20d7c5bb0371068e0548b3a833b02a45a4419781522a920c8c0a9155506360548b3c82c702a45b7415981522ad20a8c0a91689053e0548b54829302a44e541358f4e097a096c00112f1045e1f08030822711cca67405d80ba080c052884110c6006a086c41f11920954277410b8b2e50ba072c003027103260648dfd0212382a064c10f02363a42060cf4f1dfa040c73740b380a2197c4818e2f080245a2020c13503b900d617885648017012c00591a70cb646d48c0400b80164ddc0d085788017002c997804b00021b5c9bb958d1c5e127c01a933d000224fc0a881950166082c21882eb008102ce046918b0f26055c2da85590002268414c87e909ca0bac13e40419ad2149c3b34035ab1a124c02593770f0a00842da855900020e243d6861f0d4e283a005c04b0cbe38bc48184010cfd0006000800b074e00d40d684c0806b030401a86b104e602cc00a8a1d001601043f48ad907821062060c00b04fa196453c8000812f06342be828704f23b32026c743003100d601a82068003002c000827d0d62000c026917d0c9a014a026c001001609f401a81dd012e01342c040978016000404b84d9078200d470e8f84812f002c00086d504fa00d40ee80b1015e160415e82710006042a000c001000600d40ee800b038a0b7c0bd80c9012e002c07287e9006210ac3f880c103aa04c40e7842906fd042e1f781c481cb00d40ee800b06920324057830d12f900060608003006a002c02087cb03be1b0c7c282090cb2267c128800101ca09d411640e584a200041048659133e182c01887c503c24cf40c185bd0b5211bc3e1863c81830304001865922fa1abc54180350192153c07e8d00819300d47c240c18016) (ReplayFast.packedGroup 6 0x3812002c00700560a3c1d38267004e008c00280b9013e01e406f80988103001c015818f04ce009c011828f0102001445d80b9013e01e404cd15b0156029c749408184ee01ee298851f0a6609e447340799e56040c760407780ee3774173407784923544173406f947a132c04c40078056063c13b8267004e0aa415380070a6209e403b94dd00dd01de01582a9004e063c13b8267000e14c413c82770a3e0b0a037c1e705dd001e01582a900c2099c0138657000e036ca51810100f1001e015829f0cae0a9c154820b00c2063c1338027000e01dc8c085590ade01bc040803300f60d1400e84fe80f701ec0604081821a033a037c29f054e0aa4133806300de08f406081b900f600cc3ce834080ef195c10580270406089c26d86c700ee030403d8033077a0d1c0a28081048218f43b0856302e902064d3843880ef06841a2400780560aa401382790cae082c030826700ee1b1c03c8063037e078405b80070c1a04fa003c34500c6082c00382430c7a061ca23400780c6082c0038181003a00ba03cc6c7044e0a7c15382a90416063c13b826701820014040807b017200cc2b68195027201e41ee84cb057d01de01580270cae01848c081bd026a01dc0ca413580c200ac14f8657230206f42ac8027054e082c0c7800b00c6078497682430272033c01983d10c6a02f2067c657230215643ce8791134e506203bc561053e0a9c154826701820014040807b00ee02e42b5809f00f200cc6708791114a45d443c878502ba019e1ee813880c3009c015826700ce018203dc005063a0202033c29f00960aa415380c10026063c13b819500ce0014040807900f602e404f8279071e00cc06793b7070a511415f40cf835e0a3453f824280c3012c015818f04ee099c0138023074e065403080678a6214ac299820111c1018606f80048057009c011819503b600ac02581d705f500ae01381db00460864005802b0c16055c1d3820500d220fa015c1db0cae008c0ad814f0056135c1ba402b8046056c10c80610cae019c51e802a80c3195c26b89d0805700ac0ca81db0046053c05a80270432002c32b8067036616a40d8809d04fa0e1c067402b8046076c0a78219004e195c033815b0b4a169c030819f0cf6026416c802b03be069c13e8135059d00ae0cf806107124ac40c9802b028e1e2c1ac414f804e086432b80670046056c10589d1049e053c317823f04fa019c10380632826008c0ad820b13a209ac51a86a70302283a0a7c0270cae019c10c802302b6082c4e8824f00c618f4121855d0b52053c0c5424f8b4a165c33c81b28433009c0ed81950046070417d42078046157c51a827c8017089c0054205917e1d5413b41b38b5206cc0f08e3901b603c4a5141df89ae18f20edc3a70046065432b81df03b608143bd80270cae077c0ed802302b6135c4e8827d04d6019c1d381c526861564103863d0d22014412f8a3d062e10fa028c2770f760142103c62f0da60a52102c02302b6135c13e826b00ce009c33782b50c7a02c403181c5268600bc04e81610ef2464a0edc1df004e195c1d3802302b6460406d855903aa076c102820b13a209dc3dd85a100a213f2102d32f074e0654011877a83bf0e9c0ca80270046012c3bd81d78096070613e82b5016302c4020414f84d609f2085c2fb05fe0a4c152838f021504364d3824e804f009c0ca410b88b6386c24c8fc8804f09d40138207040a008c0eb82fb029e0e9c0868753190e077c0e082190536137413987b1021616a40c186fc85370abc143d4dd0df9086607e84dd04e5075e0a78027041608640c782a905560a9c13a81df03ae0bcc2ef82010a1609ca13ac13f029d08660118027040a014a0c4c1fd0ecd053e0138207040a008c0a782670051053e01382050046099c029c21904f9013e7aa81051e25009e0278023068609f426e8026809f008c0a7804b009e1d140c78052809f053c025804f0312099c13a821d05460a9493a920b0df9062602584dd026209d40789394804f09d4133401d804e005400e86fd077604fa027c04f029f195c14340e787a20b42070c9a70f0102ce18482d50e4e1c8437040519bca36443908dee804745a41c386fd141e039c05981390cbe014448180db029e06240ef802303e20f4412d8401085a00ca011c0e71206197c02880db037a0e54104879f0d4e10040708023192509be20d803283130c9c0a78277032a0b8c1338277074e06243ff883f2142003c12d84010a4e10b421a4189827209dc0c4852703f617140ac833d07a21184019418982ae0824325879f04de23a412580ef03122152137c5c5067a100421a825b0535053e507826f05b1039e14b8387141e0d8c0ab80510cbe0e54104806706ca053c07089c301cd053e09b813104be07ca073c39502ae014432f806701ce08240a78abc81cf28f4073813086cb1b1c4e84363870e1bf21b0c4890afe12321aed4e30f850d6e02f809c86af14cc28f88e6869b063c13b4349804204b21a2c063013102a605493b8867702a49dd42bf81520afa177c0a905dd0c4e0548312867302a456e4337815227a219ac0a908250cce0548a68866302a44f943278152284a0aec0a902b9034605480d0864b02a455743238152278218ec38f013d0c4683d838d211d0c2616a860f0e361bca183c3ab042e1c643ca420f841e08343d980330dda)))) (q (q (ReplayFast.packedGroup 6 0x39413b41478bda00ca09ec715052904d638a9394825f1c5413241298e2a0f2208ec38b02cd046e1db8276822b045401941198e2a0fb208bc71504ad044e38a82f482230e2c18a4025804a09da034c06904ed043e1868032821b1c541664109861e00ca082cda30065040e56482768203052c13b40ff87160cda07ec71504b103d63ed803281e70e2c11a40e78e2a08c206fc38b0869036e38a833281ab214401940cf8716088a064cd1704ed03061c58648817f1f1401940b98e2a559205bc71525d902ae38a9408813f48dc019409da75600ca042cdd30065020638a904e80e31d2413b406f836a00ca027c3b30065013638a883e806b0e2c212401d8c16372a00ac0150db2089c1d38031006a063c00e82ad0562013409f86fd013a48942f083c8809b00d400e82ad031e0e9c018883f041e013410e813f0dfa01ec07984e705e6060c040404d803a0134018401d806a06540c78277074e00c4037883f003a084425e81130d060a54027401d806a063c0378031043a04fc0c79237257e1bf40c4801d030601c4040c12505ae06a40f88165044501be018805b08460a1a02dc13f006100d61d38031013e00d4098806f03861d3c0428080806b00c401a804d81fa04fa01ac0ab013e005401383a70062132409f80350e8a09f4040821d056a01340e187e503f2016a055c0150d8e135c018813f0dfa00d42119225036e178427d409f806204fc26b8015074e00c401a805304fa1b4c055821d0092359c1aa809e8157358c07e809f907e01ba024c0950df900d600a8031013e1b4c13b81950dfa0b9411591a10092088c01a409f86c600c204ec1f50846083a040c227107d01fe135802e80df01bc79e81051dc901be08e81111d31013684d811d1e09005604081ad00fe136426f83a7009a00c413e84c107821ac43a4825100de0f040ab8015008e160492f835880df055c18f87b10f7a01ba03fc3a7009a00c403f8463145203ac260874904ee0b7c2e382130329021610e8d63027d01ee186813e809b0774018c22700620134097808104cd013603d84d7006207cc1318277032a1a0c09c804d074e0b8c30083dd214a0f44075883f00661b642c1407b806207cc1318277032a1a0c026807b0f2d014e029802880f70a2c112404d844e013413386c700620984131813900f64814042827d0c9a1eec3944085844e04e403d803104c60fc40f9407b8fbe0134133803104c601ec1ef808503a60e640268267006209a413e864d09ae098413181f30ba203241608a0f0596057c07481ea810b0e9c0ca827705c605aa03dc7bb0c9a013413384d70d8e12440fa8a1f06bd01360268a3f010101360268031025e020203ac3d1027101860488a0e80a30f8405940318062063c03a805100f600c40ca818f04ee01d4028822d010204a44fc808500c2023410d826d06cd02161d382d3000204e4341814901ea085c28c82a52946239a040c001022e04e2018c075000204e408b8031010201d40128051035a1e5c141808508fa086c1368666806301d401880e3026d00c601881ad0b0101ee32b825300f5020603a800102720f8413b807500a202cc12982590cae02043cb81b7010a1c9c2b88331067d020603a82dd0b8901d602884c904ce1b4c13b80750102008c148809d0e12183c27985c10c86029c08c80fe813b02741198600813b1c9c38b857106e2029c05f409982d60c2c393831a8103099c04080b280eb089c09c82670132001467480750522209404e83dd022a03aa04ec099000a01d4674822704ce135c36c86c70446027c27d8423143d01d604c8267000a33a4369822700a20e9c102807507910266113813904ce0264073827c8133089c011809d04460884674826709ae1b6436389d10132027e110826709ae1b6436389d1044e1b4c028883f123a0e1c0d7813b06b604da04ec29100462094674826707860b1409b409986ba34e2040c1b7026d01d615c813680d70ac40e34019835a0062028c07504ce020413e826b09ae193436389d1074e1b4c0ca809900d616fc02881c10f761f92028c26d01160a54142802f0cda01442af896c80d7026403a8267010209f413584d70da6193409d8a0f138601ac07682bb050a073a035c07504ce020413e826b09ae026450789c30c1a04ec32686c713a2001460c84150f7e01ac22586a6813306540408075044e026416c8a0e8133099c13e8269012207041c382230279020603a82670102012409d408180ea0a44011882501321b4c133864d010206bc2df828502764d8404e409981c652b2040c4d70c9a1b1c4e8829105fa055c011841500d600bc1c38ab1141d01d63268081031e035404c87bb00e90266113813913f2045a040c2270272013451f8116809b193402680d504f901ee13b865714460354183407982da4292035ca3d00d60102030c09304020d4a015cd851b0e1c646c5400580560014156806104ce04fc0c482f2800b00ac1338005027d001e806903b049243f2002c02b031e09dc133802700f600ac1338061000a063c03c8007004e008c03bc60d074e063c13b81950dfa06241dd80710d060c1480387bd00ed01e63068651038a4d0c14a82710ab2060c21f40058102001c015818f04ee099c0138023000a14c428f853304f22fbc03c809902363a1c1238e8881330e9c3dd8e0e80f30e9c084810f0f76) (q (ReplayFast.packedGroup 6 0x22244478033009221ac43783e7057a0ffc06e8e8c81ef047c266803f01ed03e67728fd9007a047c26680f7889a450c06840e3802a0a3c15e80f701c6031207bc05d00763b941988f3c81c71c4400c407b902a01ec0d780e280f706c4125807a80a3002c32b8050800703dc00181cb03aa1fea07bc0f3024503d6012819481e730440d887870eee0d22077c22902a1005e0fe86fd09960e141c383e9032a1d9c09f810f0796025c3258d670846005c088400182ae000203dc07b000100ae015800081d304f400040078002001c09a40b381660002073c007025e0002072c00702c5038e00381d081bf001c0d140db8002001c08c40d38002001c08b40c9800e044c00040c7800e27f2062c001000e23a2061c001000e0432060c001000e13e205dc34b000102e619c8000816f036c00040b1800e2382055c00729f5027ea6480008133001c21840898112000204bc50f0001025699a800080ab0154000408f800e02e4000408789e20002041d269000102060008007016d01e600380ab000101de6e0800080e70004003936680e30004003808080d7472c00040698e360002032c2e500010186171800080bb1c8c000405b8dd60002028c007237e0002026c00716cd012e00381208093144c00040418a46000201dc727000100d638c8000806714ac00040318e560002012c683000100660268000802b001c073800080071ddc0ea812c800300041a680150dfa00cc001813901be00641a6801500020e141c384cb01fe065403482e10182185200cc007002a000416d83e10ae2031c470401583fa000600a80010512283a00ac0c9000300945078007000200d401880190ece238400a80d701e2038c07488e7005e07b40c09243121621143478d95029a021a000c007006a00c400c876711c2005406b834d00e604ac02f803b01e2038c47380bb005e0e1c0aa8001023621140118a3b02c2453201dc025141d00d60128061000e00c400c864b004a1884470801501ae00d40ec88e703da24344c481e3064a000c09c8cd7075100d61a6813a806303dc012834d0092283a012c0ed002b0064325800700320d3430383a711c20c8c3b38015066a012c47384b926fa027c1f488d90f36261c4c4898b131a48b444088d3121a23bc018850d01ee49442358025006a01cc0ce832502f216cc43b843b13ea214c0cc80f305f232e401d805c806b0d34098402581ee4df402588e7066a0d34098846b0a1a0fa43cd81c90ece181c039819d064a05e42d9887710a6122c08384330efd0056003834d074e0064310944f0096239c47080250176101c23580410dd204dc00a800302720e1431083e902fa476c4c388d310ee08bc16582cf006a0b42020d1d101c90066003801913fa001c00c8327032e001c00c816300b6060c04287c92aaa06ac2e780250b5e014446d851708620e9c1a681a3033a23640bb8041018a2614a7d802723ba05a412e80ea80b703b40038019153101460038019009603bc4fe4031869a04da016c29d0271006601683cf005a00640ec83a7069a07a45078049129624bc5e68030803300b400c81e902fd00b600c85e901da4df404f805101f600b40c687c90a4216bc0bb405181da012e1a681d9026d00b60128082803300b400c80d7013e0e9c06b834d026e03dc4a5893112ce000c09c87c707a252a2016c02d141d00660168511074e0d3400c80f7141e03b479c84330de900b61d3834d005a035c00c80f7009309b409d403180060e1409c8cd701a500b61d38025129624cc916893112ce11ac2d785110bd20d3426b813100e60244045848b090e23fc0ca83bb088e0bb40f481390d321024a8d93f3073100961a680f705010056038801480330df40f64015800e0e9c0a1802c8003001c000809704b60a0a003c05b009200640b28227002a00c40038025004600140db8051054a0aac1578195009a358c05f83570216012c03b4051803200940028023036e005413e80b104d6012c061404980320692012c007044e006400a81a5009a33a421181290e1a358c3cf84150c1a00c437e85bf030616a40128049142203e403280b080930054018800700320694113804d1ac60d5c37e802509ae060c2df8ce9084604a43cf80f5082a18340b2835304fe02540ca82e5211e07fc4894025844e00546748019034a001c026842302520ac402482a0800f0e9c00c8007052200540118ce902120a5c012801502ca00640d28099040a00c429880791e1a1df4162815a804b00540b28019000e0a5c102820900461b640fa81a500620b2403d82f104f5001e00c8165044e005401883a70272001c0d2800518320814674828f02120d5c1e8831a800f0e9c0b28015006206dc028834d055606541828007004a0d5a028c3a70032005401881a51a1a09f40ad815d05a101262e7814e804b00540358302803300c40ee80fd002a0144012816506a6052400c808f006201240c4813f0776040c1aa810081fb03f4028802502ca00540b383e1058d059e37c803081fb089c09c4051844e04e400a803100a203f413e82bd07c2066a028c2270272059400a805082cb052411381390f76132c0afc3dd006d057611383a7002a00c4850816b0a66037a0adc01508f200c20abc60b0099053e00a85df09c5052e0dd812282931bf4018407b8e2a1e62019c07b00650386070803281cb) (ReplayFast.packedGroup 6 0x4c1d38387032a03ac03082ed0796000c18d88370c95009e00a80170042099c00a8011004e00049a38387032a21140758061003e0f2c38b40258c4200861d3801b032a018404f4005870e000400b80eb079600dc0118837000a00943104005802a0004010826d024a060c1c287bb02e610440028557036204b2012c699001a05fa011c1ef0021003e012944f03d20ea400a85bf11ce1d9c0628017074e100c017864b017200ac3cd808704da008c4ad8469001e0012017c001070e26940a380eb01420f2c0a04025800200540088027002e07bc9a383a703d2099c422801f032a018401290950f76426a004c0090625000e0448002805b17bc001402b812a000a014c5870005008e0418002803f1124001401d8972000a00dc5e90005004e02080028023005c078801f026d003e33e8030801b000c2f484b900ed00160dc80270245000e00b80c701da031c00280df001a012c0c18099002a002409c83a72aaa02142e785db0bbe1784008800f125e2f3446c80e500260eec0488133004e16fc3cf883724f200740e682990005004e04585bf070e203a008c0c7000a037c006804b030602141fe8099001204e48e6811d01d500160068004801f02c41d3804d015633bc035850d009100360fd80b080131f7c0004005870a012a000c3a70272003400a8081000a003c004865900e20a5c06186ad00021434008942b00464534009401983f62112009c195016e004c19e80ad01d619fc1ee856507421802009c0b7002603ac1ee865306561852009c0b7032a013418f8387081e004c1e880550e2e194c30a80250085004e08a806f03c61022008c017004608243b580eb069e088419e819500c2228c38587cd004a1ef41e880e1011a052a000c0090cb201cc00a8023052e01c4104800f01020e9c09c80b3040a000403380eb04420cf40ca87bd0f6202cc03083d1007200ac51e80e08013004400a827d05a20024007800500f204e400c878307ba0334009875a803300440ca800f010203ac03a80b5043e0e0c9d34009802e0054004826704f9004e1948670801f00540078081011e1ac432687bb01d206540028015074e034c2058023002e0184772816b209a3df484d80a7221e450ca724005832a04e40068005002e01840098011002a17dc77190a307a20f74068800910c621a4064904b229621ac31280a701cd004e0308017002a0e9c00687bb04ce42a2002c081002a0e9c0068005011e193407486b10d561eec6f98f171be20614883907706e6029c820937311524514009901508160a5c7d590a900ca5392009c03d048e006c742803303864402002c061002a0e9c0068013000a006488290a920820a5c1249014800b0034009802f005200b401a86fd000900a60068013005e00548518297051e00d401484ca806b04e450783d1017d00be00a85f70bf61d0414b82490be500a617581a10749007e00a8266802701e404083a7001a004c37e8028802716fc1c283870996090c009801f282e0c643c4878f05ee14e2014c081002a099c1d3800d215217dc6c78d8d141e00643d887bd00da03541c180ce801b00341a880db00230054007c01704cd00363da80eb02be04e2004c00501b206540068009000a01a40388015051e00d433e824d001e04ac80482b71ad1003e79182b71e39003600480f5011a09b40498015041a035c50792bf00fd002633e801500e20a3c0294005802a01c4147867d00a60054147800500e200d47e980271fa2190c07a80151d56009c7e8803f02563c7c052801b10ce23dc049826d089e0e9c50785611fb24afc0b7805d1eb2159c7eb4005802a0a3c01a820d000a3b740048df9025606540128249012609b475e8a0f056612da004c015051e001401a8edd004e3b6c241825524ca016402b8ebd056a3a32002c015051e19f4004800d007200a4002400d801219140388015051e19f4013800d001e191433e8127013602a417d832d06420cbc7088e491ca605141b6912e801f0024052819500e20054147867d04aa0bec15a8e06801b087c2b282450e2e0f4c04d4009802a01c4147800d00ba003c0388015051e003402e803d006a004400480a5077e00bc09584371e7900be79c82b52039004600a828f00e2003402e80db0c8a026c054802504920c7c190826d00220e9c81140118cfa0e243d1836d06f206bc0798d791af616a2006c64500e2005414780350cfa0034052833b01360c7c012824904da0e240d78011065e0c84810836d20f9004631b86410b8a02d40f280bc801b00541478035001a0cfc09585c4801b00d400a828f0d62014401d803d0c8a011479d832f047202a444480a30012003445c80111e3200bc2148f35009e3374798402f808e0054147820d077e3c9c03182b3005e3cd40a2838d1e61011601e801500e20a3c106812b015e427c197823901522224004800d1172011202ec7ef01b5011602f80111ef2011c017814520f61d6418082b9062100ee849812b1e6d00d601a803b00ba011400a828f0d6201c403d80512136425c76d8fd1023e191406e833b057a3cda06ec717065e1ed484c407b802a0a3c01d850d02f500a60388015051e0adc0144049846e0312022c47d0c8600ec01a8015051e03dc7708015007601c4147864308fa03dc755857100ba03e4286867d01c61f7c03d87ef1db23b8c1978045253a))) (q (ReplayFast.packedGroup 3 0x1dea00bc003000200141d380110026003c10a88d9130e48b44c287c903f600b4473802305da01f400f8360802700140fd80070c9500460018104801f1554007400d8a1a00440624007801a001a007c003141d0036000879f106e4e8c50f40078002000c00282e902e203ac41b83a7000e18ac0a98018800f000400180eb23ee0f2c1378a0e800b00040018017000a008c0c88325001e032c11d800d24920562002c00300420c92001c00f000e000c0028024800f000c0028621003603041d38017004605fc00e80070d32016c99b8029101202ec1c280ee800f051c000400583060272001c0050042009c00388e70002) (q (ReplayFast.packedGroup 1 0x99c0068003000a00040ca8013001e001c00886f103f60e9c10a817925861e6c46c809701d6261c46989f506d20e4c1178017001221141a793470016) (ReplayFast.packedGroup 0 0x281f7002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36248 : (runProg 6 (evenMask 217) (s36248,get4 s36248 0) p36248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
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
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h84 h87 h92 h96 h112 h118 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36248 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3220,Z7468,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4452 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1576 32),(R Z5417 u84 84),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6725 u70 70),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z163,Z3434,Z7652,Z163⟩,⟨Z1103,Z4875,Z1103,Z1103⟩,⟨Z1852,(R Z5954 u70 70),Z1852,Z1852⟩,⟨Z2641,Z6877,Z2641,Z2641⟩⟩,⟨⟨Z353,Z3654,Z7842,Z353⟩,⟨Z1279,(R (R Z5079 u78 78) u84 84),Z1279,Z1279⟩,⟨Z2041,Z6202,Z2041,Z2041⟩,⟨Z2821,(R Z7016 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z542 107),Z3880,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1442 92),(R Z5182 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2213 43),Z6464,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2982,Z7240,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3263,Z7510,(R u65 Z26 65)⟩,⟨Z926,(R Z4694 u112 112),Z926,Z926⟩,⟨Z1617,(R Z5643 u112 112),Z1617,Z1617⟩,⟨(R u49 Z2505 49),Z6784,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3517,Z7677,(R Z193 u84 84)⟩,⟨(R u87 Z1176 87),(R Z4908 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1877,Z6012,Z1877,Z1877⟩,⟨Z2681,(R Z6910 u70 70),Z2681,Z2681⟩⟩,⟨⟨Z369,Z3721,Z369,Z369⟩,⟨Z1312,(R Z5101 u78 78),Z1312,Z1312⟩,⟨Z2060,Z6306,Z2060,Z2060⟩,⟨Z2850,Z7073,Z2850,Z2850⟩⟩,⟨⟨(R u92 Z605 92),(R Z4032 u112 112),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1489,(R Z5242 u112 112),Z1489,Z1489⟩,⟨(R u107 Z2237 107),Z6522,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7278,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,Z7566,(R u1 Z43 1)⟩,⟨(R u87 Z981 87),(R (R Z4752 u78 78) u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5746 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),Z6809,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z260,Z3560,Z7726,Z260⟩,⟨(R u87 Z1192 87),(R (R Z4947 u84 84) u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z1925 109),(R Z6065 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u118 Z2764 118),(R Z6953 u70 70),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3769,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1337 92),(R Z5134 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2085,Z6350,Z2085,Z2085⟩,⟨Z2876,Z7137,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z685 16),(R Z4130 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1515,Z5302,Z1515,Z1515⟩,⟨(R u45 Z2299 45),Z6596,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3099 124),Z7412,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,Z7604,(R u65 Z116 65)⟩,⟨(R Z1064 u23 23),Z4777,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1779,(R Z5831 u112 112),Z1779,Z1779⟩,⟨Z2575,Z6848,Z2575,Z2575⟩⟩,⟨⟨Z328,Z3602,Z7788,Z328⟩,⟨(R u32 Z1218 32),(R Z5058 u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u118 Z1986 118),Z6124,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u118 Z2783 118),(R Z6979 u70 70),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z489,Z3829,Z489,Z489⟩,⟨Z1373,(R Z5163 u78 78),Z1373,Z1373⟩,⟨Z2155,Z6406,Z2155,Z2155⟩,⟨(R u113 Z2934 113),Z7195,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4171 u78 78) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u32 Z1534 32),(R Z5384 u84 84),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 Z2327 109),Z6666,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3171,Z7438,Z3171,Z3171⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3236,Z7476,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4512,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1584,Z5462,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6739,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z167,Z3488,Z7657,Z167⟩,⟨Z1112,(R Z4884 u112 112),Z1112,Z1112⟩,⟨Z1860,Z5974,Z1860,Z1860⟩,⟨Z2651,(R Z6887 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z357,Z3680,Z357,Z357⟩,⟨Z1287,(R (R (R Z5083 u78 78) u84 84) u112 112),Z1287,Z1287⟩,⟨Z2047,Z6212,Z2047,Z2047⟩,⟨(R u87 Z2828 87),(R Z7024 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z551 107),Z3884,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R Z5188 u78 78),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u43 Z2224 43),Z6476,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2986 124),Z7257,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u32 Z3268 32),Z7532,(R u65 Z30 65)⟩,⟨(R Z932 u84 84),(R Z4706 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u32 (R u16 Z1628 16) 32),Z5662,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u113 Z2509 113),Z6788,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3524,Z7687,(R u1 Z201 1)⟩,⟨(R u87 Z1180 87),(R Z4913 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1881,Z6028,Z1881,Z1881⟩,⟨(R u49 Z2700 49),(R Z6933 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z385,Z3737,Z385,Z385⟩,⟨Z1316,(R Z5119 u78 78),Z1316,Z1316⟩,⟨Z2064,Z6318,Z2064,Z2064⟩,⟨Z2860,Z7086,Z2860,Z2860⟩⟩,⟨⟨(R Z613 u80 80),Z4076,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1495,(R Z5263 u112 112),Z1495,Z1495⟩,⟨(R u107 Z2241 107),Z6532,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3042 107),Z7286,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3322,Z7573,(R u65 Z64 65)⟩,⟨Z993,(R Z4757 u78 78),Z993,Z993⟩,⟨Z1742,Z5792,Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z6818,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,Z3566,Z7770,Z267⟩,⟨(R u87 Z1196 87),(R Z4997 u112 112),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1943,(R Z6072 u70 70),Z1943,Z1943⟩,⟨(R u118 Z2771 118),(R Z6962 u70 70),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3794,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1344 92),(R Z5140 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2094,Z6368,Z2094,Z2094⟩,⟨(R u118 Z2880 118),Z7142,(R u118 Z2880 118),(R u118 Z2880 118)⟩⟩,⟨⟨Z724,(R Z4144 u78 78),Z724,Z724⟩,⟨Z1519,Z5308,Z1519,Z1519⟩,⟨(R u109 Z2314 109),Z6600,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3121 45),Z7418,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3376,Z7617,(R u65 Z126 65)⟩,⟨(R u87 Z1070 87),(R Z4795 u84 84),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1784,(R Z5843 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z6853,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3616,Z7796,(R u87 Z332 87)⟩,⟨(R Z1224 u23 23),(R Z5064 u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2012,Z6138,Z2012,Z2012⟩,⟨Z2787,(R Z6986 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z501,Z3848,Z501,Z501⟩,⟨(R Z1385 u28 28),(R (R Z5167 u78 78) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2176,Z6420,Z2176,Z2176⟩,⟨Z2956,Z7201,Z2956,Z2956⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z4182 u78 78),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1550,(R (R Z5392 u84 84) u112 112),Z1550,Z1550⟩,⟨(R u45 Z2331 45),Z6682,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u118 Z3186 118),Z7453,(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3242,Z7482,(R u1 Z18 1)⟩,⟨Z883,Z4596,Z883,Z883⟩,⟨(R u87 Z1609 87),(R Z5501 u112 112),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2456,Z6752,Z2456,Z2456⟩⟩,⟨⟨Z178,Z3495,Z7665,Z178⟩,⟨(R u118 Z1128 118),(R Z4894 u112 112),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1866,Z5984,Z1866,Z1866⟩,⟨(R u124 Z2659 124),(R Z6893 u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u16 Z361 16),Z3694,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1296,(R Z5089 u78 78),Z1296,Z1296⟩,⟨Z2051,Z6230,Z2051,Z2051⟩,⟨(R u87 Z2833 87),(R Z7029 u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z558 107),(R Z3978 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1471,(R Z5196 u84 84),Z1471,Z1471⟩,⟨(R u107 Z2228 107),Z6492,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2990,Z7263,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z3279 32),Z7537,Z35⟩,⟨Z945,Z4732,Z945,Z945⟩,⟨(R u32 (R u16 Z1635 16) 32),(R Z5700 u112 112),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u113 Z2513 113),Z6795,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3545,Z7703,(R u65 Z233 65)⟩,⟨(R u87 Z1184 87),(R Z4917 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1886,(R Z6044 u70 70),Z1886,Z1886⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6938 u70 70),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3759,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1326,(R Z5123 u78 78),Z1326,Z1326⟩,⟨Z2068,Z6328,Z2068,Z2068⟩,⟨Z2865,Z7107,Z2865,Z2865⟩⟩,⟨⟨(R u109 Z657 109),(R Z4102 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1499,(R Z5280 u112 112),Z1499,Z1499⟩,⟨(R u43 Z2249 43),Z6576,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7400,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,Z7582,(R u65 Z71 65)⟩,⟨Z1001,(R Z4762 u78 78),Z1001,Z1001⟩,⟨Z1756,(R Z5809 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6824,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z271,Z3574,Z7775,Z271⟩,⟨(R u87 Z1200 87),(R Z5024 u112 112),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z1964 u54 54),(R Z6090 u70 70),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 Z2775 118),(R Z6968 u70 70),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,⟨(R u92 Z1348 92),(R Z5144 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2100 u112 112),Z6378,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2885,Z7160,Z2885,Z2885⟩⟩,⟨⟨Z767,(R Z4156 u78 78),Z767,Z767⟩,⟨(R u32 Z1523 32),(R Z5341 u84 84),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u109 Z2319 109),Z6622,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3141 109),Z7427,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z139,Z3384,Z7625,Z139⟩,⟨(R u87 Z1083 87),(R Z4808 u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1819 107),(R Z5856 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),Z6858,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3620,Z7807,(R u87 Z336 87)⟩,⟨Z1243,(R (R Z5068 u78 78) u112 112),Z1243,Z1243⟩,⟨Z2020,Z6174,Z2020,Z2020⟩,⟨(R Z2811 u23 23),(R Z7002 u70 70),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z508 u78 78),Z3866,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1390 92),(R Z5172 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2197,Z6438,Z2197,Z2197⟩,⟨(R Z2970 u60 60),Z7222,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R Z4234 u112 112),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5402 u84 84),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 Z2335 45),Z6710,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3197,Z7458,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3259,Z7500,(R u65 Z22 65)⟩,⟨Z905,(R Z4632 u112 112),Z905,Z905⟩,⟨(R u87 Z1613 87),(R Z5593 u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2493 49),Z6779,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3501,Z7671,(R Z188 u84 84)⟩,⟨(R u118 Z1136 118),Z4900,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1873,Z6002,Z1873,Z1873⟩,⟨Z2666,(R Z6900 u70 70),Z2666,Z2666⟩⟩,⟨⟨Z365,Z3713,Z365,Z365⟩,⟨Z1304,(R Z5095 u78 78),Z1304,Z1304⟩,⟨Z2055,Z6298,Z2055,Z2055⟩,⟨Z2846,Z7041,Z2846,Z2846⟩⟩,⟨⟨(R Z589 u28 28),Z4008,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1479,(R (R Z5203 u84 84) u112 112),Z1479,Z1479⟩,⟨(R u107 Z2233 107),Z6504,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3011 43),Z7270,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3292,Z7552,(R u1 Z39 1)⟩,⟨Z960,Z4747,Z960,Z960⟩,⟨(R u32 (R u16 Z1645 16) 32),(R Z5733 u112 112),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u113 Z2518 113),Z6801,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z251,Z3553,Z7711,Z251⟩,⟨(R u87 Z1188 87),Z4930,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z1892 45),(R Z6053 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),(R Z6943 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3763,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1333 u28 28),(R Z5129 u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2078,Z6342,Z2078,Z2078⟩,⟨(R u118 Z2869 118),Z7112,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u109 Z664 109),Z4120,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1509,(R Z5293 u112 112),Z1509,Z1509⟩,⟨(R u107 Z2272 107),Z6584,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7405,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,Z7599,(R u1 Z91 1)⟩,⟨(R Z1011 u28 28),(R Z4767 u78 78),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1772,Z5819,Z1772,Z1772⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6831,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z321 u23 23),Z3591,Z7782,(R Z321 u23 23)⟩,⟨Z1214,(R Z5047 u112 112),Z1214,Z1214⟩,⟨(R u118 Z1972 118),Z6102,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 Z2779 118),(R Z6974 u70 70),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,⟨Z1358,(R Z5158 u78 78),Z1358,Z1358⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6394,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),Z7190,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4166 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1530 32),(R (R Z5358 u84 84) u112 112),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u109 Z2323 109),Z6650,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3150 109),Z7433,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z158,Z3415,Z7634,Z158⟩,⟨Z1097,Z4838,Z1097,Z1097⟩,⟨Z1833,(R Z5865 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z6871,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3637,Z7831,(R u87 Z343 87)⟩,⟨Z1266,(R (R Z5073 u78 78) u84 84),Z1266,Z1266⟩,⟨Z2028,Z6188,Z2028,Z2028⟩,⟨(R u87 Z2817 87),(R Z7007 u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 Z522 43),Z3875,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1394 92),(R Z5177 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2204,Z6450,Z2204,Z2204⟩,⟨(R u124 Z2975 124),Z7232,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z795 16),Z4340,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z5408 u84 84) u112 112),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2339 45),(R Z6719 u70 70),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u118 Z3202 118),Z7462,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3232,Z7469,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4494 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1578 32),(R Z5438 u112 112),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6726 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z164,Z3452,Z7653,Z164⟩,⟨Z1106,Z4876,Z1106,Z1106⟩,⟨Z1853,Z5962,Z1853,Z1853⟩,⟨Z2647,Z6882,Z2647,Z2647⟩⟩,⟨⟨Z354,Z3665,Z7847,Z354⟩,⟨Z1280,(R (R Z5080 u78 78) u84 84),Z1280,Z1280⟩,⟨Z2043,Z6204,Z2043,Z2043⟩,⟨(R u87 Z2822 87),(R Z7017 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z545 107),Z3881,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5183 u78 78) u112 112),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u43 Z2214 43),Z6466,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2983 124),Z7242,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3264,Z7511,(R u65 Z27 65)⟩,⟨Z927,(R Z4696 u112 112),Z927,Z927⟩,⟨(R u87 Z1618 87),(R Z5645 u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2506 113),Z6785,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3519,Z7680,Z194⟩,⟨(R u87 Z1177 87),(R Z4909 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1878,Z6018,Z1878,Z1878⟩,⟨(R u49 Z2693 49),(R Z6911 u70 70),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3722,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1313,(R Z5115 u78 78),Z1313,Z1313⟩,⟨Z2061,Z6308,Z2061,Z2061⟩,⟨Z2857,Z7079,Z2857,Z2857⟩⟩,⟨⟨Z606,Z4034,Z606,Z606⟩,⟨Z1490,Z5247,Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z6526,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7281,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,Z7569,(R u1 Z44 1)⟩,⟨(R Z986 u84 84),(R Z4753 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5749,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),Z6812,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3561,Z7731,Z261⟩,⟨(R u87 Z1193 87),(R Z4961 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z1930 109),(R Z6066 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u118 Z2768 118),(R Z6958 u70 70),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3773,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1339,(R Z5136 u78 78),Z1339,Z1339⟩,⟨Z2087,Z6356,Z2087,Z2087⟩,⟨(R u118 Z2877 118),Z7138,(R u118 Z2877 118),(R u118 Z2877 118)⟩⟩,⟨⟨Z688,(R Z4138 u78 78),Z688,Z688⟩,⟨Z1516,(R Z5303 u112 112),Z1516,Z1516⟩,⟨(R u45 Z2309 45),Z6597,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,Z7414,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3372,Z7611,(R u65 Z117 65)⟩,⟨(R Z1065 u23 23),(R Z4779 u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1780,Z5834,Z1780,Z1780⟩,⟨(R u49 Z2576 49),Z6849,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3613,Z7789,(R u87 Z329 87)⟩,⟨(R u32 Z1219 32),(R Z5060 u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1991 u70 70),Z6126,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u118 Z2784 118),(R Z6980 u70 70),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z495,Z3830,Z495,Z495⟩,⟨(R Z1381 u28 28),(R Z5164 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2171,Z6414,Z2171,Z2171⟩,⟨(R u113 Z2937 113),Z7196,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R (R Z4172 u78 78) u112 112),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u32 Z1535 32),(R (R Z5385 u84 84) u112 112),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 Z2328 109),Z6668,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3179 u54 54),Z7439,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3237,Z7477,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4534 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1585,Z5484,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6740,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z172,Z3489,Z7658,Z172⟩,⟨(R Z1117 u54 54),Z4885,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1862,Z5976,Z1862,Z1862⟩,⟨(R Z2652 u60 60),(R Z6888 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u16 Z358 16),Z3682,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1290,(R (R Z5084 u78 78) u84 84),Z1290,Z1290⟩,⟨Z2048,Z6214,Z2048,Z2048⟩,⟨Z2830,(R Z7025 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z554 107),Z3885,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,(R Z5189 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2225 43),Z6482,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2987 124),Z7258,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3272,Z7533,(R u65 Z31 65)⟩,⟨(R Z933 u84 84),(R Z4708 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u32 Z1629 32),(R Z5688 u112 112),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2510 113),Z6792,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3525,Z7697,(R u1 Z206 1)⟩,⟨(R u87 Z1181 87),(R Z4914 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1882,(R Z6032 u70 70),Z1882,Z1882⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6934 u70 70),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z386,Z3739,Z386,Z386⟩,⟨Z1317,(R Z5120 u78 78),Z1317,Z1317⟩,⟨Z2065,Z6320,Z2065,Z2065⟩,⟨(R Z2861 u54 54),Z7089,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,⟨Z1496,Z5264,Z1496,Z1496⟩,⟨(R u43 Z2243 43),Z6570,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3044 107),Z7292,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3323,Z7576,(R u65 Z65 65)⟩,⟨Z995,(R Z4759 u78 78),Z995,Z995⟩,⟨Z1748,(R Z5797 u112 112),Z1748,Z1748⟩,⟨(R u49 Z2532 49),Z6820,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z268,Z3569,Z7771,Z268⟩,⟨(R u87 Z1197 87),(R Z5007 u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1950,(R Z6074 u70 70),Z1950,Z1950⟩,⟨(R u118 Z2772 118),(R Z6963 u70 70),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z455,Z3795,Z455,Z455⟩,⟨(R u92 Z1345 92),(R Z5141 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2096 u112 112),Z6370,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u118 Z2881 118),Z7143,(R u118 Z2881 118),(R u118 Z2881 118)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4146 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u32 Z1520 32),Z5309,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u109 Z2315 109),Z6604,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3134 109),Z7420,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3378,Z7618,(R u65 Z127 65)⟩,⟨(R u87 Z1071 87),(R Z4797 u84 84),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z1789 43),Z5849,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z6854,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,Z3617,Z7802,Z333⟩,⟨(R u87 Z1230 87),(R Z5065 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2015,Z6150,Z2015,Z2015⟩,⟨Z2795,(R Z6987 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z505,Z3849,Z505,Z505⟩,⟨(R u92 Z1387 92),(R Z5168 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2177,Z6422,Z2177,Z2177⟩,⟨Z2965,Z7206,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z788 16),(R Z4184 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1552,(R Z5396 u84 84),Z1552,Z1552⟩,⟨(R u45 Z2332 45),Z6688,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u118 Z3189 118),Z7454,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3244,Z7487,(R u65 Z19 65)⟩,⟨Z894,Z4616,Z894,Z894⟩,⟨Z1610,(R Z5502 u112 112),Z1610,Z1610⟩,⟨(R u49 Z2490 49),Z6755,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z180,Z3496,Z7667,Z180⟩,⟨(R u118 Z1130 118),(R Z4896 u112 112),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1867,Z5994,Z1867,Z1867⟩,⟨Z2660,(R Z6895 u70 70),Z2660,Z2660⟩⟩,⟨⟨(R u16 Z362 16),Z3708,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1299,(R Z5090 u78 78),Z1299,Z1299⟩,⟨Z2052,Z6232,Z2052,Z2052⟩,⟨Z2834,(R Z7030 u70 70),Z2834,Z2834⟩⟩,⟨⟨Z559,(R Z3980 u78 78),Z559,Z559⟩,⟨Z1472,(R Z5197 u84 84),Z1472,Z1472⟩,⟨(R u107 Z2229 107),Z6498,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2991,Z7264,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z3280 32),Z7538,(R u1 Z36 1)⟩,⟨(R Z957 u23 23),(R Z4733 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z5701 u112 112),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u113 Z2515 113),Z6797,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3546,Z7704,(R u65 Z237 65)⟩,⟨(R u87 Z1185 87),(R Z4919 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1887,(R Z6046 u70 70),Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R Z6939 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3760,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1327,(R Z5125 u78 78),Z1327,Z1327⟩,⟨Z2069,Z6330,Z2069,Z2069⟩,⟨(R Z2866 u54 54),Z7109,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4104 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1503,Z5281,Z1503,Z1503⟩,⟨(R u43 Z2251 43),Z6578,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7402,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3327,Z7587,(R Z87 u70 70)⟩,⟨Z1002,(R (R Z4763 u78 78) u112 112),Z1002,Z1002⟩,⟨Z1768,(R Z5810 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2552 113),Z6827,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z272,Z3575,Z7776,Z272⟩,⟨Z1201,(R Z5031 u112 112),Z1201,Z1201⟩,⟨(R Z1966 u54 54),(R Z6094 u70 70),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u118 Z2776 118),(R Z6970 u70 70),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,⟨(R u92 Z1349 92),(R Z5146 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2101 u112 112),Z6382,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2886,Z7162,Z2886,Z2886⟩⟩,⟨⟨(R Z772 u80 80),(R Z4158 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1525,(R (R Z5347 u84 84) u112 112),Z1525,Z1525⟩,⟨(R u109 Z2320 109),Z6624,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),Z7428,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z141,Z3385,Z7626,Z141⟩,⟨Z1093,Z4809,Z1093,Z1093⟩,⟨(R u107 Z1827 107),Z5859,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),Z6863,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3632,Z7817,(R u87 Z340 87)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5069 u78 78),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2021,Z6178,Z2021,Z2021⟩,⟨(R Z2812 u23 23),(R Z7003 u70 70),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,⟨(R u92 Z1391 92),(R (R Z5173 u78 78) u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2201,Z6442,Z2201,Z2201⟩,⟨Z2971,Z7226,Z2971,Z2971⟩⟩,⟨⟨(R u16 Z792 16),(R Z4236 u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1567 u96 96),(R (R Z5403 u84 84) u112 112),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u45 Z2336 45),Z6712,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u118 Z3198 118),Z7459,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3260,Z7503,(R u65 Z23 65)⟩,⟨Z906,(R Z4656 u112 112),Z906,Z906⟩,⟨Z1614,(R Z5603 u112 112),Z1614,Z1614⟩,⟨(R u49 Z2495 49),Z6780,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3503,Z7672,(R Z190 u84 84)⟩,⟨(R u118 Z1139 118),(R Z4904 u78 78),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1874,Z6006,Z1874,Z1874⟩,⟨(R u124 Z2668 124),(R Z6902 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z366,Z3715,Z366,Z366⟩,⟨Z1305,(R Z5096 u78 78),Z1305,Z1305⟩,⟨Z2057,Z6300,Z2057,Z2057⟩,⟨Z2847,Z7047,Z2847,Z2847⟩⟩,⟨⟨Z593,(R Z4029 u112 112),Z593,Z593⟩,⟨Z1480,(R Z5206 u84 84),Z1480,Z1480⟩,⟨(R u107 Z2234 107),Z6506,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3018 43),Z7271,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3295 124),Z7556,(R u1 Z40 1)⟩,⟨(R Z962 u23 23),Z4749,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u32 (R Z1647 u28 28) 32),(R Z5738 u112 112),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨(R u113 Z2520 113),Z6804,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z255,Z3555,Z7718,Z255⟩,⟨(R u87 Z1189 87),(R Z4932 u112 112),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1913,(R Z6054 u70 70),Z1913,Z1913⟩,⟨(R u113 Z2726 113),(R Z6945 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3764,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u92 Z1334 92),(R Z5130 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2079,Z6344,Z2079,Z2079⟩,⟨(R u118 Z2870 118),Z7116,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4122 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1510,Z5294,Z1510,Z1510⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6590,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7406,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3352,Z7600,(R u1 Z99 1)⟩,⟨(R Z1015 u28 28),(R Z4768 u84 84),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1774,(R Z5823 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z6833,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3593,Z7784,(R Z323 u23 23)⟩,⟨(R u32 Z1215 32),(R Z5049 u112 112),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1975 118),Z6110,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u118 Z2780 118),(R Z6975 u70 70),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z484,Z3826,Z484,Z484⟩,⟨Z1360,(R Z5159 u78 78),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6398,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),Z7191,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z776,(R Z4168 u78 78),Z776,Z776⟩,⟨(R u32 Z1531 32),(R Z5362 u84 84),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u109 Z2324 109),Z6652,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3151 109),Z7435,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z160,Z3417,Z7637,Z160⟩,⟨Z1098,(R Z4844 u112 112),Z1098,Z1098⟩,⟨Z1837,(R Z5868 u112 112),Z1837,Z1837⟩,⟨Z2626,Z6872,Z2626,Z2626⟩⟩,⟨⟨(R u87 Z345 87),Z3639,Z7835,(R u87 Z345 87)⟩,⟨Z1275,(R (R Z5075 u78 78) u84 84),Z1275,Z1275⟩,⟨Z2029,Z6190,Z2029,Z2029⟩,⟨Z2818,(R Z7008 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z528 43),Z3876,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u92 Z1395 92),(R (R Z5178 u78 78) u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2205,Z6452,Z2205,Z2205⟩,⟨(R u124 Z2976 124),Z7233,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R Z4350 u112 112),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1572,(R (R Z5410 u84 84) u112 112),Z1572,Z1572⟩,⟨(R u109 Z2360 109),(R Z6722 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u118 Z3204 118),Z7463,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3234,Z7473,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4496 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u32 Z1579 32),(R Z5449 u112 112),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6730 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z165,Z3456,Z7654,Z165⟩,⟨Z1107,(R Z4878 u112 112),Z1107,Z1107⟩,⟨Z1856,Z5970,Z1856,Z1856⟩,⟨(R Z2649 u60 60),Z6883,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u16 Z355 16),Z3671,Z7848,(R u16 Z355 16)⟩,⟨Z1281,(R (R Z5081 u78 78) u84 84),Z1281,Z1281⟩,⟨Z2044,Z6206,Z2044,Z2044⟩,⟨(R u87 Z2823 87),(R Z7021 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z547 107),Z3882,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5185 u78 78) u112 112),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u43 Z2218 43),Z6470,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2984 124),Z7246,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3266,Z7517,(R u65 Z28 65)⟩,⟨(R Z930 u84 84),(R Z4702 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1621 u96 96),(R Z5646 u112 112),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2507 113),Z6786,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3521,Z7681,(R u1 Z195 1)⟩,⟨(R u87 Z1178 87),(R Z4910 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1879,Z6022,Z1879,Z1879⟩,⟨(R u49 Z2694 49),(R Z6912 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3733,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1314,(R Z5116 u78 78),Z1314,Z1314⟩,⟨Z2062,Z6314,Z2062,Z2062⟩,⟨Z2858,Z7081,Z2858,Z2858⟩⟩,⟨⟨(R u92 Z607 92),(R Z4050 u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1493,(R Z5253 u112 112),Z1493,Z1493⟩,⟨(R u107 Z2239 107),Z6528,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),Z7282,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,Z7570,(R u1 Z45 1)⟩,⟨Z990,(R Z4755 u78 78),Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5789,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),Z6813,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3563,Z7732,Z262⟩,⟨(R u87 Z1194 87),Z4962,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 Z1931 109),(R Z6068 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u118 Z2769 118),(R Z6959 u70 70),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3774,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R Z5137 u78 78),Z1342,Z1342⟩,⟨Z2088,Z6358,Z2088,Z2088⟩,⟨(R u118 Z2878 118),Z7139,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z689,(R Z4140 u78 78),Z689,Z689⟩,⟨Z1517,(R Z5305 u112 112),Z1517,Z1517⟩,⟨(R u45 Z2312 45),Z6598,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3108 45),Z7415,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3373,Z7612,(R u65 Z118 65)⟩,⟨Z1067,Z4780,Z1067,Z1067⟩,⟨Z1781,Z5837,Z1781,Z1781⟩,⟨(R u49 Z2579 49),Z6850,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z330,Z3614,Z7790,Z330⟩,⟨Z1220,(R Z5061 u78 78),Z1220,Z1220⟩,⟨Z1996,Z6134,Z1996,Z1996⟩,⟨(R u118 Z2785 118),(R Z6981 u70 70),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z499,Z3831,Z499,Z499⟩,⟨(R Z1382 u28 28),(R Z5165 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2174,Z6416,Z2174,Z2174⟩,⟨Z2942,Z7197,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z784 16),(R Z4174 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1538,(R Z5390 u84 84),Z1538,Z1538⟩,⟨Z2329,Z6672,Z2329,Z2329⟩,⟨Z3181,Z7442,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3239,Z7478,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4536 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1588,Z5495,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6742,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z174,Z3491,Z7659,Z174⟩,⟨(R Z1121 u54 54),Z4888,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1863,Z5978,Z1863,Z1863⟩,⟨(R Z2653 u60 60),(R Z6889 u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z359,Z3684,Z359,Z359⟩,⟨Z1292,(R (R Z5086 u78 78) u84 84),Z1292,Z1292⟩,⟨Z2049,Z6222,Z2049,Z2049⟩,⟨(R u87 Z2831 87),(R Z7026 u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z556 107),Z3886,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1467,(R Z5192 u78 78),Z1467,Z1467⟩,⟨(R u107 Z2226 107),Z6486,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2988 124),Z7259,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z3273 32),Z7534,(R u65 Z32 65)⟩,⟨Z934,Z4714,Z934,Z934⟩,⟨(R u32 (R u16 Z1633 16) 32),(R Z5693 u112 112),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 Z2511 113),Z6793,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3528,Z7699,(R u1 Z213 1)⟩,⟨(R u87 Z1182 87),(R Z4915 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1884,(R Z6034 u70 70),Z1884,Z1884⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6935 u70 70),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z389,Z3756,Z389,Z389⟩,⟨Z1324,(R Z5121 u78 78),Z1324,Z1324⟩,⟨Z2066,Z6322,Z2066,Z2066⟩,⟨(R Z2862 u54 54),Z7098,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R u45 Z628 45),Z4092,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1497,Z5267,Z1497,Z1497⟩,⟨(R u43 Z2244 43),Z6572,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3045 107),Z7398,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,Z7577,(R u65 Z69 65)⟩,⟨Z996,(R Z4760 u78 78),Z996,Z996⟩,⟨Z1754,Z5798,Z1754,Z1754⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6822,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z269,Z3570,Z7773,Z269⟩,⟨(R u87 Z1198 87),Z5010,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1956,(R Z6078 u70 70),Z1956,Z1956⟩,⟨(R u118 Z2773 118),(R Z6965 u70 70),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z459,Z3799,Z459,Z459⟩,⟨(R u92 Z1346 92),(R Z5142 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R Z2097 u112 112),Z6372,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u118 Z2882 118),Z7144,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z761,(R Z4148 u78 78),Z761,Z761⟩,⟨(R u32 Z1521 32),(R (R Z5322 u84 84) u112 112),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u109 Z2316 109),Z6610,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3137 109),Z7422,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3380,Z7621,(R u65 Z128 65)⟩,⟨(R u87 Z1072 87),(R Z4798 u84 84),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1815 107),(R Z5853 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),Z6855,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3618,Z7803,(R u87 Z334 87)⟩,⟨(R u87 Z1231 87),(R Z5066 u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2017,Z6162,Z2017,Z2017⟩,⟨(R Z2809 u23 23),(R Z6991 u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z506 u78 78),Z3854,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1388 92),(R Z5170 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2178,Z6426,Z2178,Z2178⟩,⟨Z2966,Z7218,Z2966,Z2966⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R Z4186 u78 78),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1554,(R Z5397 u84 84),Z1554,Z1554⟩,⟨(R u45 Z2333 45),Z6702,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u118 Z3193 118),Z7455,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3246,Z7488,(R u65 Z20 65)⟩,⟨Z897,Z4624,Z897,Z897⟩,⟨Z1611,Z5504,Z1611,Z1611⟩,⟨(R u49 Z2491 49),Z6758,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z182,Z3498,Z7668,Z182⟩,⟨Z1132,(R Z4897 u112 112),Z1132,Z1132⟩,⟨Z1869,Z5998,Z1869,Z1869⟩,⟨(R u124 Z2662 124),(R Z6896 u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z363,Z3710,Z363,Z363⟩,⟨Z1301,(R Z5091 u78 78),Z1301,Z1301⟩,⟨Z2053,Z6294,Z2053,Z2053⟩,⟨Z2840,(R Z7035 u70 70),Z2840,Z2840⟩⟩,⟨⟨Z565,Z3984,Z565,Z565⟩,⟨Z1477,(R Z5201 u84 84),Z1477,Z1477⟩,⟨(R u107 Z2230 107),Z6500,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2997,Z7266,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z3284 32),Z7541,(R u1 Z37 1)⟩,⟨(R Z958 u23 23),Z4734,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u32 Z1640 32),Z5723,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2516 113),Z6798,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3547,Z7706,(R u65 Z239 65)⟩,⟨(R u87 Z1186 87),(R Z4920 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1888,(R Z6050 u70 70),Z1888,Z1888⟩,⟨(R u113 Z2719 113),(R Z6940 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3761,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R Z1328 u28 28),(R Z5126 u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2072,Z6332,Z2072,Z2072⟩,⟨(R u118 Z2867 118),Z7110,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u109 Z660 109),Z4108,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1506,(R Z5287 u112 112),Z1506,Z1506⟩,⟨(R u107 Z2270 107),Z6580,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7403,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3328,Z7597,Z88⟩,⟨Z1005,(R Z4764 u78 78),Z1005,Z1005⟩,⟨Z1770,Z5816,Z1770,Z1770⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6828,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z273,Z3578,Z7777,Z273⟩,⟨(R u32 Z1212 32),(R Z5037 u112 112),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1967 u54 54),(R Z6098 u70 70),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u118 Z2777 118),(R Z6971 u70 70),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z478,Z3821,Z478,Z478⟩,⟨Z1352,(R Z5147 u78 78),Z1352,Z1352⟩,⟨Z2102,Z6384,Z2102,Z2102⟩,⟨Z2891,Z7166,Z2891,Z2891⟩⟩,⟨⟨(R Z773 u80 80),(R Z4160 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1526,(R Z5352 u84 84),Z1526,Z1526⟩,⟨(R u109 Z2321 109),Z6630,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3145 109),Z7429,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z151,Z3388,Z7631,Z151⟩,⟨Z1095,(R Z4833 u112 112),Z1095,Z1095⟩,⟨(R u107 Z1828 107),Z5862,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z6868,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3633,Z7821,Z341⟩,⟨Z1254,(R Z5071 u78 78),Z1254,Z1254⟩,⟨Z2023,Z6182,Z2023,Z2023⟩,⟨Z2815,(R Z7004 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R Z510 u78 78),Z3873,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1392 92),(R Z5174 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2202,Z6446,Z2202,Z2202⟩,⟨(R Z2972 u60 60),Z7229,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R (R Z4294 u84 84) u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5404 u84 84),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2337 45),(R Z6713 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u118 Z3199 118),Z7460,(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3261,Z7506,(R u65 Z24 65)⟩,⟨Z907,(R Z4674 u112 112),Z907,Z907⟩,⟨(R u87 Z1615 87),Z5606,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2499 49),Z6781,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3505,Z7673,(R Z191 u84 84)⟩,⟨(R Z1142 u70 70),(R (R Z4905 u78 78) u84 84),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1875,Z6008,Z1875,Z1875⟩,⟨(R u124 Z2671 124),(R Z6905 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z367 16),Z3716,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1306,(R (R Z5097 u78 78) u112 112),Z1306,Z1306⟩,⟨Z2058,Z6302,Z2058,Z2058⟩,⟨Z2848,Z7068,Z2848,Z2848⟩⟩,⟨⟨(R u92 Z594 92),(R Z4030 u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1483,(R Z5217 u112 112),Z1483,Z1483⟩,⟨(R u107 Z2235 107),Z6510,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7272,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3301 124),Z7559,(R u1 Z41 1)⟩,⟨(R u87 Z979 87),Z4750,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5743 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z6805,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z256,Z3557,Z7721,Z256⟩,⟨(R u87 Z1190 87),Z4935,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z1918 109),(R Z6056 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u118 Z2762 118),(R Z6947 u70 70),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z406,Z3765,Z406,Z406⟩,⟨(R u92 Z1335 92),(R Z5131 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2081,Z6346,Z2081,Z2081⟩,⟨Z2872,Z7117,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z682 16),(R Z4124 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1513,Z5297,Z1513,Z1513⟩,⟨(R u107 Z2277 107),Z6592,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7410,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3353,Z7602,(R u1 Z100 1)⟩,⟨Z1042,Z4775,Z1042,Z1042⟩,⟨Z1775,(R Z5828 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2557 113),Z6834,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3595,Z7785,(R Z324 u23 23)⟩,⟨(R u32 Z1216 32),(R Z5050 u112 112),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u118 Z1981 118),Z6112,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u118 Z2781 118),(R Z6976 u70 70),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z485,Z3827,Z485,Z485⟩,⟨Z1371,(R (R Z5160 u78 78) u112 112),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6402,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),Z7193,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4169 u78 78) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u32 Z1532 32),(R (R Z5368 u84 84) u112 112),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 Z2325 109),Z6654,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3153,Z7436,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z161,Z3418,Z7641,Z161⟩,⟨Z1100,(R Z4854 u112 112),Z1100,Z1100⟩,⟨Z1849,Z5871,Z1849,Z1849⟩,⟨Z2628,Z6873,Z2628,Z2628⟩⟩,⟨⟨(R u87 Z346 87),Z3641,Z7836,(R u87 Z346 87)⟩,⟨Z1276,(R (R Z5076 u78 78) u84 84),Z1276,Z1276⟩,⟨Z2032,Z6198,Z2032,Z2032⟩,⟨Z2819,(R Z7010 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z531 43),Z3877,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R Z5179 u78 78),Z1397,Z1397⟩,⟨Z2206,Z6458,Z2206,Z2206⟩,⟨Z2978,Z7237,Z2978,Z2978⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R Z4352 u112 112),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1573 32),(R (R Z5411 u84 84) u112 112),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u109 Z2361 109),(R Z6723 u70 70),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3207,Z7466,Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3235,Z7474,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4508,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1582 32),(R Z5459 u112 112),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6736,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z166,Z3469,Z7655,Z166⟩,⟨Z1109,Z4879,Z1109,Z1109⟩,⟨Z1859,Z5972,Z1859,Z1859⟩,⟨(R Z2650 u60 60),(R Z6886 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z356,Z3672,Z7852,Z356⟩,⟨Z1286,(R (R Z5082 u78 78) u84 84),Z1286,Z1286⟩,⟨Z2046,Z6210,Z2046,Z2046⟩,⟨Z2827,(R Z7022 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z548 107),Z3883,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5186 u78 78) u112 112),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u43 Z2222 43),Z6474,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2985 124),Z7247,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3267,Z7531,(R u65 Z29 65)⟩,⟨(R Z931 u84 84),(R Z4704 u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u32 Z1627 32),(R Z5658 u112 112),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2508 113),Z6787,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3522,Z7686,(R u1 Z200 1)⟩,⟨(R u87 Z1179 87),(R Z4912 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1880,Z6026,Z1880,Z1880⟩,⟨(R u49 Z2699 49),(R Z6916 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z372,Z3735,Z372,Z372⟩,⟨Z1315,(R Z5118 u78 78),Z1315,Z1315⟩,⟨Z2063,Z6316,Z2063,Z2063⟩,⟨Z2859,Z7083,Z2859,Z2859⟩⟩,⟨⟨(R u92 Z611 92),(R Z4052 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1494,Z5257,Z1494,Z1494⟩,⟨(R u107 Z2240 107),Z6530,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),Z7285,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3321,Z7572,(R u65 Z63 65)⟩,⟨Z992,(R Z4756 u78 78),Z992,Z992⟩,⟨Z1731,(R Z5791 u112 112),Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z6817,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z3564,Z7769,Z263⟩,⟨(R u87 Z1195 87),(R Z4986 u112 112),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1939,(R Z6070 u70 70),Z1939,Z1939⟩,⟨(R u118 Z2770 118),(R Z6960 u70 70),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3793,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z5139 u78 78),Z1343,Z1343⟩,⟨Z2091,Z6366,Z2091,Z2091⟩,⟨(R u118 Z2879 118),Z7140,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z696,(R Z4142 u78 78),Z696,Z696⟩,⟨Z1518,(R Z5306 u112 112),Z1518,Z1518⟩,⟨(R u109 Z2313 109),Z6599,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3115 45),Z7417,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3375,Z7613,(R u65 Z125 65)⟩,⟨(R Z1068 u23 23),(R (R Z4794 u84 84) u112 112),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1782,(R Z5838 u112 112),Z1782,Z1782⟩,⟨(R u49 Z2588 49),Z6851,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z3615,Z7795,Z331⟩,⟨(R u32 Z1221 32),(R Z5062 u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2006,Z6136,Z2006,Z2006⟩,⟨(R u118 Z2786 118),(R Z6983 u70 70),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z500,Z3847,Z500,Z500⟩,⟨(R Z1383 u28 28),(R Z5166 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2175,Z6418,Z2175,Z2175⟩,⟨Z2946,Z7200,Z2946,Z2946⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R Z4176 u78 78),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1544,(R Z5391 u84 84),Z1544,Z1544⟩,⟨(R u45 Z2330 45),Z6678,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3182 u54 54),Z7443,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3241,Z7481,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4592,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,(R Z5499 u112 112),Z1591,Z1591⟩,⟨(R u16 Z2455 16),Z6747,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z176,Z3493,Z7661,Z176⟩,⟨(R u118 Z1125 118),(R Z4889 u112 112),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1864,Z5982,Z1864,Z1864⟩,⟨(R Z2654 u60 60),(R Z6892 u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z360,Z3686,Z360,Z360⟩,⟨Z1293,(R (R Z5087 u78 78) u84 84),Z1293,Z1293⟩,⟨Z2050,Z6226,Z2050,Z2050⟩,⟨(R u87 Z2832 87),(R Z7028 u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z557 107),Z3976,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1468,(R Z5195 u84 84),Z1468,Z1468⟩,⟨(R u107 Z2227 107),Z6488,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2989,Z7260,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u32 Z3274 32),Z7536,(R u65 Z34 65)⟩,⟨Z936,Z4720,Z936,Z936⟩,⟨(R u32 Z1634 32),(R Z5698 u112 112),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2512 113),Z6794,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3531,Z7700,(R u65 Z232 65)⟩,⟨(R u87 Z1183 87),(R (R Z4916 u78 78) u112 112),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1885,(R Z6042 u70 70),Z1885,Z1885⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6937 u70 70),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z398,Z3758,Z398,Z398⟩,⟨Z1325,(R (R Z5122 u78 78) u112 112),Z1325,Z1325⟩,⟨Z2067,Z6326,Z2067,Z2067⟩,⟨(R Z2864 u54 54),Z7101,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u45 Z634 45),Z4100,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1498,Z5278,Z1498,Z1498⟩,⟨(R u43 Z2247 43),Z6574,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7399,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,Z7579,(R u65 Z70 65)⟩,⟨Z999,(R Z4761 u78 78),Z999,Z999⟩,⟨Z1755,(R Z5807 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z6823,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z270,Z3572,Z7774,Z270⟩,⟨(R u87 Z1199 87),Z5023,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1961,(R Z6082 u70 70),Z1961,Z1961⟩,⟨(R u118 Z2774 118),(R Z6966 u70 70),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z469,Z3800,Z469,Z469⟩,⟨(R u92 Z1347 92),(R (R Z5143 u78 78) u112 112),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2099 u112 112),Z6374,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2883,Z7146,Z2883,Z2883⟩⟩,⟨⟨Z764,(R Z4154 u78 78),Z764,Z764⟩,⟨(R u32 Z1522 32),(R Z5326 u84 84),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u109 Z2317 109),Z6612,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3139 109),Z7425,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3382,Z7622,(R u65 Z130 65)⟩,⟨(R u87 Z1082 87),Z4806,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1818 107),(R Z5855 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),Z6857,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z3619,Z7806,Z335⟩,⟨(R u87 Z1237 87),(R Z5067 u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2018,Z6168,Z2018,Z2018⟩,⟨(R Z2810 u23 23),(R Z7001 u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z507 u78 78),Z3861,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1389 92),(R Z5171 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2196,Z6430,Z2196,Z2196⟩,⟨(R Z2968 u60 60),Z7221,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4188 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1563,(R (R Z5398 u84 84) u112 112),Z1563,Z1563⟩,⟨(R u45 Z2334 45),Z6708,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u118 Z3195 118),Z7456,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3258,Z7496,(R u65 Z21 65)⟩,⟨Z904,(R Z4630 u112 112),Z904,Z904⟩,⟨(R u87 Z1612 87),Z5508,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2492 49),Z6763,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z185,Z3500,Z7670,Z185⟩,⟨(R u118 Z1134 118),Z4899,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1870,Z6000,Z1870,Z1870⟩,⟨(R u124 Z2665 124),(R Z6898 u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u16 Z364 16),Z3712,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1302,(R Z5094 u78 78),Z1302,Z1302⟩,⟨Z2054,Z6296,Z2054,Z2054⟩,⟨Z2845,(R Z7036 u70 70),Z2845,Z2845⟩⟩,⟨⟨(R u16 Z576 16),(R Z3986 u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1478,(R Z5202 u84 84),Z1478,Z1478⟩,⟨(R u107 Z2232 107),Z6502,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,Z7269,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3291 124),Z7551,(R u1 Z38 1)⟩,⟨(R Z959 u23 23),(R Z4746 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5727 u112 112),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2517 113),Z6800,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3550,Z7710,(R Z244 u70 70)⟩,⟨(R u87 Z1187 87),(R Z4921 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1889,(R Z6052 u70 70),Z1889,Z1889⟩,⟨(R u113 Z2720 113),(R Z6941 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3762,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1330 u28 28),(R Z5127 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2076,Z6338,Z2076,Z2076⟩,⟨(R u118 Z2868 118),Z7111,(R u118 Z2868 118),(R u118 Z2868 118)⟩⟩,⟨⟨(R u109 Z663 109),Z4116,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1507,Z5288,Z1507,Z1507⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6582,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7404,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3337,Z7598,(R u1 Z89 1)⟩,⟨Z1008,(R Z4766 u78 78),Z1008,Z1008⟩,⟨Z1771,(R Z5818 u112 112),Z1771,Z1771⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6830,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z300,Z3589,Z7781,Z300⟩,⟨Z1213,(R Z5042 u112 112),Z1213,Z1213⟩,⟨(R Z1969 u54 54),(R Z6100 u70 70),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 Z2778 118),(R Z6973 u70 70),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z480,Z3823,Z480,Z480⟩,⟨Z1353,(R Z5157 u78 78),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6390,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2893,Z7189,Z2893,Z2893⟩⟩,⟨⟨(R Z774 u80 80),(R Z4164 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1528,(R Z5356 u84 84),Z1528,Z1528⟩,⟨(R u109 Z2322 109),Z6634,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3147 109),Z7432,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z153,Z3412,Z7632,Z153⟩,⟨Z1096,Z4836,Z1096,Z1096⟩,⟨(R u107 Z1830 107),(R Z5864 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),Z6869,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3635,Z7822,(R u87 Z342 87)⟩,⟨Z1255,(R Z5072 u78 78),Z1255,Z1255⟩,⟨Z2025,Z6186,Z2025,Z2025⟩,⟨Z2816,(R Z7006 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R Z511 u78 78),Z3874,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1393 92),(R Z5176 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2203,Z6448,Z2203,Z2203⟩,⟨(R u124 Z2973 124),Z7230,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R (R Z4296 u84 84) u112 112),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5407 u84 84),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u45 Z2338 45),(R Z6718 u70 70),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u118 Z3201 118),Z7461,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3262,Z7507,(R u65 Z25 65)⟩,⟨Z908,(R Z4676 u112 112),Z908,Z908⟩,⟨(R u87 Z1616 87),Z5626,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2500 49),Z6782,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3510,Z7676,(R Z192 u84 84)⟩,⟨(R u87 Z1175 87),(R Z4906 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1876,Z6010,Z1876,Z1876⟩,⟨(R Z2677 u84 84),(R Z6908 u70 70),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 Z368 16),Z3719,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1307,(R Z5098 u78 78),Z1307,Z1307⟩,⟨Z2059,Z6304,Z2059,Z2059⟩,⟨Z2849,Z7070,Z2849,Z2849⟩⟩,⟨⟨(R u92 Z599 92),(R Z4031 u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1484,Z5220,Z1484,Z1484⟩,⟨(R u107 Z2236 107),Z6514,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7277,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3314 u96 96) u112 112),Z7560,(R u1 Z42 1)⟩,⟨(R u87 Z980 87),(R Z4751 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5745 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2522,Z6806,Z2522,Z2522⟩⟩,⟨⟨Z257,Z3559,Z7722,Z257⟩,⟨(R u87 Z1191 87),(R Z4943 u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 Z1924 109),(R Z6058 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u118 Z2763 118),(R Z6950 u70 70),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3767,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1336 92),(R (R Z5133 u78 78) u112 112),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2082,Z6348,Z2082,Z2082⟩,⟨Z2874,Z7122,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4126 u78 78) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1514,(R Z5298 u112 112),Z1514,Z1514⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6594,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7411,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,Z7603,(R u65 Z115 65)⟩,⟨(R Z1063 u23 23),Z4776,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1778,(R Z5830 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2558 113),Z6838,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3601,Z7786,(R Z325 u23 23)⟩,⟨Z1217,(R (R Z5057 u78 78) u84 84),Z1217,Z1217⟩,⟨(R u118 Z1983 118),Z6118,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R u118 Z2782 118),(R Z6977 u70 70),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z488,Z3828,Z488,Z488⟩,⟨Z1372,(R Z5161 u78 78),Z1372,Z1372⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6404,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),Z7194,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R (R Z4170 u78 78) u112 112),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u32 Z1533 32),(R Z5382 u84 84),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u109 Z2326 109),Z6662,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z7437,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z162,Z3420,Z7642,Z162⟩,⟨Z1101,(R Z4871 u112 112),Z1101,Z1101⟩,⟨Z1850,Z5895,Z1850,Z1850⟩,⟨Z2635,Z6876,Z2635,Z2635⟩⟩,⟨⟨Z348,Z3652,Z7841,Z348⟩,⟨Z1278,(R (R Z5077 u78 78) u84 84),Z1278,Z1278⟩,⟨Z2038,Z6200,Z2038,Z2038⟩,⟨(R u87 Z2820 87),(R Z7011 u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u43 Z532 43),Z3878,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1412,(R Z5181 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2212 43),Z6460,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2979,Z7239,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z799 16),(R Z4450 u112 112),(R u16 Z799 16),(R u16 Z799 16)⟩,⟨(R u32 Z1575 32),(R Z5413 u84 84),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2363 109),(R Z6724 u70 70),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,Z7467,Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36248 ok36248)
