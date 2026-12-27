import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s36363 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3219847) (lf 1155209) (lf 1155209)) (node (lf 942133) (lf 9150548940839411433544) (lf 942133) (lf 942133)) (node (lf 1744981) (lf 747678911131074568) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 11141333030) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114908697059469) (lf 8855220874082240544808) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107741) (lf 1157502079175065608) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 84672328597516) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084829) (lf 16510500982) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 160531650773029) (lf 7527172396562072010796) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468220762757857351) (lf 1319066) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 891794099609845774) (lf 1827033) (lf 1827033)) (node (lf 3490065) (lf 1126035157108605046) (lf 3490065) (lf 3490065))) (node (node (lf 59926403964941) (lf 9371846808334429126708) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 1157562554328760358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 16509993078) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195211) (lf 9224434994127162933316) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188989886728896521) (lf 7527046280379342618640) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1098981675319459988) (lf 9371900864724097204300) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134705007206597) (lf 111059801817096) (lf 134705007206597) (lf 134705007206597)) (node (lf 139654554370230) (lf 14094204964) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 954862087519273109) (lf 7527172394363048755240) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8523341879) (lf 1157503178955145228) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 93467883945996) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131196) (lf 909817295017689124) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 161631296618535) (lf 9298140892434703007788) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259970569) (lf 17248911468) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 135249460641806) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 9224263839749136498724) (lf 3178789) (lf 3178789))) (node (node (lf 8707655931444491223180) (lf 9371783759039157452854) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 1157560357318737988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 201219084238894) (lf 1044925283436396580) (lf 201219084238894) (lf 201219084238894)) (node (lf 3375457) (lf 9224480033421971603530) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1207006484530167821) (lf 9371765728147973521432) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8120639529) (lf 9371909873022863589454) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 9224110701968642834440) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238713) (lf 107763548586026) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1279055281669775372) (lf 9298140890235679752232) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1564861) (lf 1157552656979132428) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1125984578634203148) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 115460130684970) (lf 1056895) (lf 1056895))) (node (node (lf 97318121824421) (lf 9150485876150976970798) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 135250265948193) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361843598065704) (lf 7231889366900686536718) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3309867) (lf 7305793452179133595690) (lf 3309867) (lf 3309867))) (node (node (lf 96218744414351) (lf 9372080996614564446262) (lf 96218744414351) (lf 96218744414351)) (node (lf 999913480378728646) (lf 1157562556744679498) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 958579) (lf 909834886801080388) (lf 958579) (lf 958579)) (lf 3342697))) (node (node (node (lf 1216014783430656015) (lf 9372080982320913285148) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 138001394393259) (lf 9150666044325327929434) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384969) (lf 9224479997138087886856) (lf 14564384969) (lf 14564384969)) (node (lf 13946306041455445950554) (lf 137452107808836) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 105014032031887) (lf 7379508371979579588652) (lf 105014032031887) (lf 105014032031887)) (node (lf 1459212463857270853) (lf 1157559254183215118) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 9002893890470824935436) (lf 14967070879) (lf 14967070879)) (node (lf 3514795) (lf 1098987171065266246) (lf 3514795) (lf 3514795))) (node (node (lf 1342104577880981547) (lf 9371900848231422787630) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 129207314800843) (lf 1098968476816801825) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 1098993767329726478) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 1098993769208774698) (lf 3547567) (lf 3547567))) (node (node (lf 7583703057) (lf 8855419042361449857082) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 5239505895649074839560) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250681396) (lf 1062960572666839114) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3178869)))) (node (node (node (node (lf 1220749) (lf 3391869) (lf 1220749) (lf 1220749)) (node (lf 942139) (lf 9371927884122838220872) (lf 942139) (lf 942139)) (node (lf 1531287651155116117) (lf 115458654142472) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 69826975031351) (lf 13557252170) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674638256168252850312) (lf 9150395800859894513704) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091067) (lf 1157515273314795528) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356819) (lf 882786900220870668) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727329366077) (lf 135255500439656) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11611218085) (lf 8043699245025388494892) (lf 11611218085) (lf 11611218085)) (node (lf 118211393167559) (lf 17248337958) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 1107966881724022798) (lf 1810641) (lf 1810641)) (node (lf 3473689) (lf 8560036937906308562980) (lf 3473689) (lf 3473689))) (node (node (lf 97318390292645) (lf 9371864822732938641460) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 141301338423338) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368016167084) (lf 93468824338474) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391821) (lf 1044950575559278662) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11342651529) (lf 8855355968876922372112) (lf 11342651529) (lf 11342651529)) (node (lf 135802102669479) (lf 9298140910026889052236) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 134149546344456) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528440393785) (lf 135250937036836) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 972878685320454292) (lf 9298059825442386935848) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325103) (lf 738667307118895116) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 14094008332) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 1098968479367594020) (lf 2089087) (lf 2089087))) (node (node (lf 11678318759) (lf 9372026947921477763116) (lf 11678318759) (lf 11678318759)) (node (lf 99135754527527676485877768) (lf 17249026170) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 115459056844814) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 1062964971787092004) (lf 3326245) (lf 3326245))) (node (node (lf 1433647) (lf 9298077847537477845046) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1157552660871446598) (lf 5302214727) (lf 5302214727)) (node (lf 7584194609) (lf 891803995617148966) (lf 7584194609) (lf 7584194609)) (node (lf 3490145) (lf 1108019662845558900) (lf 3490145) (lf 3490145)))) (node (node (node (lf 95118293082253) (lf 9372026936926361485336) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639129) (lf 9298239990318203011150) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 7453250292487068925960) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 127554758180906) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86322065875085) (lf 9372026945722454507560) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548473) (lf 1157562552583929868) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 945846091096817676) (lf 6376087639) (lf 6376087639)) (node (lf 2105599) (lf 1107978977157234730) (lf 2105599) (lf 2105599))) (node (node (lf 97318121824393) (lf 8855355985369596788782) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 137449289293946) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803241) (lf 8707628892800135020558) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506477) (lf 9076680883258471776298) (lf 3506477) (lf 3506477))) (node (node (lf 855780697969082534) (lf 9150485882748046737466) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 999913480378695822) (lf 141303754670198) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2007157) (lf 1098986071150985284) (lf 2007157) (lf 2007157)) (lf 3162479))) (node (node (node (lf 113811198713999) (lf 8855274911780210950174) (lf 113811198713999) (lf 113811198713999)) (node (lf 138001528610971) (lf 9298276037806919712880) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 6051171644292049518604) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140459) (lf 129755660517446) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1318945) (lf 7896017206044386557996) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 2105492) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 945866981818056716) (lf 17114587343) (lf 17114587343)) (node (lf 3293449) (lf 129756466200684) (lf 3293449) (lf 3293449))) (node (node (lf 102816082665643) (lf 8855419035764380090414) (lf 102816082665643) (lf 102816082665643)) (node (lf 128657491853515) (lf 1125990077601628196) (lf 128657491853515) (lf 128657491853515)) (node (lf 68727060930605) (lf 9224480000436622770190) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260741) (lf 945864786552864836) (lf 3260741) (lf 3260741))) (node (node (lf 16174686383) (lf 9298239979323086733370) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 6124949611188743929864) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461525) (lf 129756466151532) (lf 139104664461525) (lf 139104664461525)) (lf 3342709)))) (node (node (node (node (lf 1613973) (lf 3383707) (lf 1613973) (lf 1613973)) (node (lf 7852171301) (lf 9298276015816687157320) (lf 7852171301) (lf 7852171301)) (node (lf 119311307530389) (lf 1107966881321369608) (lf 119311307530389) (lf 119311307530389)) (node (lf 13798732086116386258998) (lf 16375824500) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 117108525703317) (lf 9371765736944066543656) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992669) (lf 1157533965012746248) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 1044916486806503436) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 137454792163436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15369314469) (lf 9371864818334892130348) (lf 15369314469) (lf 15369314469)) (node (lf 14362935495) (lf 17248600134) (lf 14362935495) (lf 14362935495)) (node (lf 2105553) (lf 93468018163726) (lf 2105553) (lf 2105553)) (node (lf 3440925) (lf 7305793448880598712356) (lf 3440925) (lf 3440925))) (node (node (lf 95119232770189) (lf 9371873829932193398836) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629963) (lf 1157560355573907498) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298240007367613317292) (lf 14094123156) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3424597) (lf 9224416980828165046342) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110512261243017) (lf 9298239956233342550032) (lf 110512261243017) (lf 110512261243017)) (node (lf 135252682408119) (lf 9298276018015710412876) (lf 135252682408119) (lf 135252682408119)) (node (lf 12618104422856315822150) (lf 765696608175472648) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528306077753) (lf 108862791794726) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 120407194837147) (lf 9371864816135868874792) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 1157518572118163468) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 135249326424076) (lf 6241755165) (lf 6241755165)) (node (lf 8523833407) (lf 115459862249510) (lf 8523833407) (lf 8523833407))) (node (node (lf 22542605918217) (lf 7896026214343152943150) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 108861986971718) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1125984578768420878) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 9224480012531250675748) (lf 3309863) (lf 3309863))) (node (node (lf 34637770743823) (lf 9150512902146787754038) (lf 34637770743823) (lf 34637770743823)) (node (lf 5302181903) (lf 1126008766681628705) (lf 5302181903) (lf 5302181903)) (node (lf 132507057856721) (lf 909820593149919274) (lf 132507057856721) (lf 132507057856721)) (node (lf 3195235) (lf 9224480056511715786868) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13758603405) (lf 8855211860285916020764) (lf 13758603405) (lf 13758603405)) (node (lf 12416524441) (lf 9150666041026793046100) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 945864782526332936) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 137450362978346) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 121506572230797) (lf 6641611587432091074604) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515697) (lf 1157516373229092878) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 7305676342096147333132) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 1044942876025094212) (lf 3187075) (lf 3187075))) (node (node (lf 128104447402121) (lf 7822347324439237607470) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033081294923) (lf 1157518573728776228) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117020815994978472) (lf 8707745986390446866446) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3326259) (lf 8560181056392919564330) (lf 3326259) (lf 3326259))) (node (node (lf 3288719401) (lf 8855355991966666555450) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 1157560359734657128) (lf 5436465225) (lf 5436465225)) (node (lf 68727329415253) (lf 115462009684038) (lf 68727329415253) (lf 68727329415253)) (lf 3309935))) (node (node (node (lf 113261375783055) (lf 6420241649148895789096) (lf 113261375783055) (lf 113261375783055)) (node (lf 1126004373065261210) (lf 141296371245064) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711884953) (lf 7453124193896525578252) (lf 16711884953) (lf 16711884953)) (node (lf 140204578791643) (lf 127556905664586) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 270353) (lf 9297969755648862617644) (lf 270353) (lf 270353)) (node (lf 14295834821) (lf 141300532936774) (lf 14295834821) (lf 14295834821)) (node (lf 1056863) (lf 1126015364959780876) (lf 1056863) (lf 1056863)) (node (lf 3326221) (lf 1062977065743908968) (lf 3326221) (lf 3326221))) (node (node (lf 128654538801323) (lf 9298276001523035996206) (lf 128654538801323) (lf 128654538801323)) (node (lf 51132458688581) (lf 1157532867514368038) (lf 51132458688581) (lf 51132458688581)) (node (lf 1639378441600868396) (lf 11409719338) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3211591) (lf 8707773037675025088580) (lf 3211591) (lf 3211591))) (node (node (lf 11879653521) (lf 9150503904843137646664) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 693632417067548680) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982617780) (lf 1062977065341255784) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3375481)))) (node (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (node (lf 846777897163456660) (lf 8855365009061525962828) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 134704470319301) (lf 91268592222216) (lf 134704470319301) (lf 134704470319301)) (node (lf 139654621749462) (lf 93469494558756) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 12147990677) (lf 8855274917277769089064) (lf 12147990677) (lf 12147990677)) (node (lf 4228341807) (lf 1157554855733985288) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675210) (lf 1125981280099319820) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 747687708432056356) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1368103) (lf 9371873825534146887724) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1720449) (lf 40136939708425) (lf 40136939708425)) (node (lf 1917156) (lf 14094024718) (lf 1917156) (lf 1917156)) (node (lf 3359007) (lf 945864784405381156) (lf 3359007) (lf 3359007))) (node (node (lf 130303739125901) (lf 9298239976024551850036) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 141301338636356) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523472943) (lf 747687708029403172) (lf 8523472943) (lf 8523472943)) (node (lf 3391835) (lf 1098993771356258378) (lf 3391835) (lf 3391835)))) (node (node (node (lf 42333143965709) (lf 8855193843688383250456) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 8043744299713359953998) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 1044919785072951304) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955257345633878072) (lf 129753513033766) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 119857371906203) (lf 9371873823335123632168) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325151) (lf 1157533965281181708) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 891797398010511372) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099733975230) (lf 1107976778133979174) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112224777) (lf 9297996778346138517550) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 14094123137) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 8707601871202370748430) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522857) (lf 1044950573411794982) (lf 3522857) (lf 3522857))) (node (node (lf 97318524510375) (lf 9150666024534118629430) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439695047) (lf 1157552661139882058) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011328954544) (lf 1098971777499824170) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3342691))) (node (node (node (lf 1171471) (lf 8855401011470265925660) (lf 1171471) (lf 1171471)) (node (lf 4228341803) (lf 9372081013107238862932) (lf 4228341803) (lf 4228341803)) (node (lf 8120901705) (lf 1062964969908043784) (lf 8120901705) (lf 8120901705)) (node (lf 69827243696219) (lf 127556503011396) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 8117414157133615890572) (lf 9297942734051098345516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105505) (lf 1157533965415399438) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 9224137725765430362124) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 1126007669317910596) (lf 3350935) (lf 3350935))) (node (node (lf 8560118009301034123400) (lf 9298086850338686091310) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 181425459019851) (lf 1157536165915082788) (lf 181425459019851) (lf 181425459019851)) (node (lf 15906726091) (lf 9002902898769591320590) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 9002920928561263624234) (lf 3440961) (lf 3440961))) (node (node (lf 3288702993) (lf 9150512904345811009594) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 1157562559026380908) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 1107994369917370438) (lf 68727597867061) (lf 68727597867061)) (lf 3457393))) (node (node (node (lf 82209907429036952849072140) (lf 7379481348182792060968) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 141302814277665) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844770185290) (lf 9002650696090946486284) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1135045110511911098) (lf 137452510462026) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1319057) (lf 7600896322462261133356) (lf 1319057) (lf 1319057)) (node (lf 15369609413) (lf 141303083073644) (lf 15369609413) (lf 15369609413)) (node (lf 729169) (lf 9933275150) (lf 729169) (lf 729169)) (node (lf 3326223) (lf 1108015261040951404) (lf 3326223) (lf 3326223))) (node (node (lf 59926672416811) (lf 9371765743541136310324) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710733) (lf 1157552658723962918) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873101) (lf 1720468) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457353) (lf 1044950575425060932) (lf 3457353) (lf 3457353))) (node (node (lf 450613) (lf 9150512912042392404040) (lf 450613) (lf 450613)) (node (lf 119861130461395) (lf 9002650693891923230728) (lf 119861130461395) (lf 119861130461395)) (node (lf 2023543) (lf 1126029659147812972) (lf 2023543) (lf 2023543)) (lf 3473785))))) (node (node (node (node (node (lf 1220745) (lf 3244411) (lf 1220745) (lf 1220745)) (node (lf 483383) (lf 8855419050058031251528) (lf 483383) (lf 483383)) (node (lf 64327403610181) (lf 765693309640589320) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440148023) (lf 11409768490) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697059465) (lf 9150368779262130241576) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685107381) (lf 81372988317704) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 738671712144752652) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084797) (lf 16778936442) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 160532187643941) (lf 8855337969871575646252) (lf 160532187643941) (lf 160532187643941)) (node (lf 179225630408775) (lf 2105498) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827025) (lf 909808498119360526) (lf 1827025) (lf 1827025)) (node (lf 3522833) (lf 7231871364596804927524) (lf 3522833) (lf 3522833))) (node (node (lf 59927477723173) (lf 7600977391653600460852) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114897932) (lf 1157532867782803498) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 16778428538) (lf 130307497500845) (lf 130307497500845)) (node (lf 3244363) (lf 9224480030123436720196) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989886728962057) (lf 8855211853688846254096) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 9002857885867424645268) (lf 8855401037858544992332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 14093975560) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 127554355527716) (lf 2039929) (lf 2039929))) (node (node (lf 1261056277933719577) (lf 7600959370658021179432) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341871) (lf 141297177427980) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 107761535320076) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345000124) (lf 115459728031780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 161631833489447) (lf 9371927868729675431980) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729796874249) (lf 17248977012) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 137448483930126) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 945866983428669476) (lf 3195173) (lf 3195173))) (node (node (lf 8707709976289488486540) (lf 8855337975369133785142) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 1157562556342026308) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1062939681945911332) (lf 1974385) (lf 1974385)) (node (lf 3408225) (lf 1126027464285306984) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10537279629) (lf 9371864807339775852568) (lf 10537279629) (lf 10537279629)) (node (lf 8120639513) (lf 8855419053356566134862) (lf 8120639513) (lf 8120639513)) (node (lf 999917878962176198) (lf 7231871349203642138632) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445854497302812360920) (lf 108863060230186) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1279072875734892573) (lf 9371927866530652176424) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1564857) (lf 1157554856002420748) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 6125057699778824273932) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 1044928582373933098) (lf 1056893) (lf 1056893))) (node (node (lf 101716168335525) (lf 9371846805035894243374) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 135250266038390) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 7305676343195658960910) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326251) (lf 7453367404769078444074) (lf 3326251) (lf 3326251))) (node (node (lf 105015105904783) (lf 7600959380553625829434) (lf 105015105904783) (lf 105015105904783)) (node (lf 8191291231262545068174) (lf 141302815146088) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255365235) (lf 115461875466308) (lf 8255365235) (lf 8255365235)) (lf 3178861))) (node (node (node (lf 1216014783430770703) (lf 6641602572536254922782) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 138001394393243) (lf 9298239996915272777818) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 666610819571761164) (lf 16711885015) (lf 16711885015)) (node (lf 13946306041455445950522) (lf 111063962566726) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 122606218076303) (lf 7527082324569524437036) (lf 122606218076303) (lf 122606218076303)) (node (lf 178125984563269) (lf 1157560353694859278) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967038159) (lf 9076680866765797359628) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 1107994370320023622) (lf 3547567) (lf 3547567))) (node (node (lf 163830319906859) (lf 8855401021365870575662) (lf 163830319906859) (lf 163830319906859)) (node (lf 1053962173398221003) (lf 1098968477689872420) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1126029664986939562) (lf 1108000966584483854) (lf 1126029664986939562) (lf 1126029664986939562)) (node (lf 3178821) (lf 1108000968463532074) (lf 3178821) (lf 3178821))) (node (node (lf 11879702701) (lf 9150566947541339553850) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 666609719791681544) (lf 14027448525) (lf 14027448525)) (node (lf 13724918087124272185396) (lf 1098989369685868618) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3228021)))) (node (node (node (node (lf 1351821) (lf 3416479) (lf 1351821) (lf 1351821)) (node (lf 1378164162030911540) (lf 9150666034429723279432) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 12544308438262711230532) (lf 1044916486538067976) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13798732086666477846614) (lf 1720474) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 7674638256168252833928) (lf 7379517376979811090472) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058221) (lf 1157516372826439688) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 891794099475628044) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672658288700) (lf 137454523727976) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125905692598437) (lf 8855355984270085161004) (lf 125905692598437) (lf 125905692598437)) (node (lf 117661570236615) (lf 17248370730) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105565) (lf 10335928334) (lf 2105565) (lf 2105565)) (node (lf 3490073) (lf 7231889378995314442276) (lf 3490073) (lf 3490073))) (node (node (lf 97318390292621) (lf 8855364995867386429492) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 1157552658992398378) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855504637150434525356) (lf 107762475499588) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457357) (lf 1062964974068793414) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13490266249) (lf 9298077826646756917264) (lf 13490266249) (lf 13490266249)) (node (lf 135802505322663) (lf 9150666036628746534988) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834291348) (lf 135249057988616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66528440295513) (lf 137449960325156) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 972878685320454280) (lf 9371846801737359360040) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325087) (lf 738678858970333196) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 127552744914956) (lf 8389369941) (lf 8389369941)) (node (lf 8523833463) (lf 1107975678622351396) (lf 8523833463) (lf 8523833463))) (node (node (lf 12215189671) (lf 9372062976718496792620) (lf 12215189671) (lf 12215189671)) (node (lf 99135754527527676485861384) (lf 141298251284516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 1044919785475604494) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 1098993768806121508) (lf 3162407) (lf 3162407))) (node (node (lf 3288719403) (lf 9371864823832450269238) (lf 3288719403) (lf 3288719403)) (node (lf 43435743043599) (lf 1157554859894734918) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584161873) (lf 115459862200358) (lf 7584161873) (lf 7584161873)) (node (lf 3514795) (lf 1126034061355073652) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112710479126669) (lf 9372062965723380514840) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622839) (lf 9298276019115222040654) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 945849389363314696) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 129753781469226) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 9298275998224501112872) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548465) (lf 141297177444366) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 8560027917512914272268) (lf 6376087631) (lf 6376087631)) (node (lf 2105597) (lf 1125993375666749482) (lf 2105597) (lf 2105597))) (node (node (lf 128104984289447) (lf 9150503890549486485550) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 141304022646906) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621449416) (lf 9076563774274997141518) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162419) (lf 9224254835848416624682) (lf 3162419) (lf 3162419))) (node (node (lf 855780697969082510) (lf 9298059835337991585850) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 999912930287337614) (lf 141304023105658) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867123) (lf 1107993270405742660) (lf 68727597867123) (lf 68727597867123)) (lf 3211631))) (node (node (node (lf 113811198828687) (lf 9298077834343338311710) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001260044443) (lf 9372063014101892137072) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564368537) (lf 6272532573176966791180) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140443) (lf 134153707094086) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270367) (lf 8043591158634331406380) (lf 270367) (lf 270367)) (node (lf 125907840344261) (lf 141298251235364) (lf 125907840344261) (lf 125907840344261)) (node (lf 14966972575) (lf 1044950571666964492) (lf 14966972575) (lf 14966972575)) (node (lf 3326217) (lf 134154512711796) (lf 3326217) (lf 3326217))) (node (node (lf 129204361732267) (lf 9371927869829187059758) (lf 129204361732267) (lf 129204361732267)) (node (lf 128657491869899) (lf 1157562554194542628) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129722466349) (lf 1261716) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293509) (lf 9224263857341322543172) (lf 3293509) (lf 3293509))) (node (node (lf 11879686313) (lf 9298276008120105762874) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 945832896688652296) (lf 14027432137) (lf 14027432137)) (node (lf 134705544077493) (lf 134154512662644) (lf 134705544077493) (lf 134705544077493)) (lf 3211639)))) (node (node (node (node (lf 1613989) (lf 3408255) (lf 1613989) (lf 1613989)) (node (lf 11363716799950966136868) (lf 9372062992111659581512) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 121510330785989) (lf 1125981279830884360) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672215) (lf 16510042230) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12147957909) (lf 7379535391378320605224) (lf 12147957909) (lf 12147957909)) (node (lf 16980091053) (lf 1157536164036034568) (lf 16980091053) (lf 16980091053)) (node (lf 120410684874907) (lf 1062930885316018188) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 135256305746036) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12148121765) (lf 8855364991469339918380) (lf 12148121765) (lf 12148121765)) (node (lf 14362984647) (lf 13557309514) (lf 14362984647) (lf 14362984647)) (node (lf 9445732885817342951584) (lf 107761669537806) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473693) (lf 945863684893736996) (lf 3473693) (lf 3473693))) (node (node (lf 130303739125925) (lf 8855392017465150701620) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849485) (lf 1157562554597195818) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751503) (lf 129752708055148) (lf 8523751503) (lf 8523751503)) (node (lf 3539285) (lf 9224480031222948347974) (lf 3539285) (lf 3539285)))) (node (node (node (lf 900812294652559497) (lf 9372026932528314974224) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1107989974287311014) (lf 9372062994310682837068) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748167) (lf 891797397742075912) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950943320) (lf 111061815083046) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 120409073885339) (lf 8855364989270316662824) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 882794047046451212) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 137448349712396) (lf 8389369885) (lf 8389369885)) (node (lf 8523800671) (lf 1044926383350677542) (lf 8523800671) (lf 8523800671))) (node (node (lf 57727112241189) (lf 9150404811357684154414) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 111061010227274) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 6125057700878335901710) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 7305793449980110340134) (lf 3326247) (lf 3326247))) (node (node (lf 4228243499) (lf 9371873831031705026614) (lf 4228243499) (lf 4228243499)) (node (lf 114912858300615) (lf 1126008767151816774) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789224625) (lf 115460130635818) (lf 132506789224625) (lf 132506789224625)) (lf 3228003))) (node (node (node (lf 13758734477) (lf 9371765730346996776988) (lf 13758734477) (lf 13758734477)) (node (lf 16711622825) (lf 9298239993616737894484) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 8560181037701221892104) (lf 5973385289) (lf 5973385289)) (node (lf 68727732068443) (lf 108864805060676) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 121508719730837) (lf 7527055302971760164908) (lf 121508719730837) (lf 121508719730837)) (node (lf 2105529) (lf 1157518572252381198) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 7453250294686092181516) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 1062957274534608964) (lf 3219847) (lf 3219847))) (node (node (lf 128104447385737) (lf 7896134300734210031662) (lf 128104447385737) (lf 128104447385737)) (node (lf 1486237360290627659) (lf 882795697723179044) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1117024664621220008) (lf 9002893891570336563214) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3391797) (lf 945866983831322666) (lf 3391797) (lf 3391797))) (node (node (lf 3288719377) (lf 9298077849736501100602) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 1157562558757945448) (lf 7583965263) (lf 7583965263)) (node (lf 68727329415221) (lf 1044943975134068806) (lf 68727329415221) (lf 68727329415221)) (lf 3342703))) (node (node (node (lf 113261375897743) (lf 6641602578033813061672) (lf 113261375897743) (lf 113261375897743)) (node (lf 9224227824150619963546) (lf 141298653020193) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 945833996468731916) (lf 1794139) (lf 1794139)) (node (lf 1144052860663447770) (lf 129755928952906) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1319071) (lf 9371756731943835041836) (lf 1319071) (lf 1319071)) (node (lf 15369576645) (lf 141300801372234) (lf 15369576645) (lf 15369576645)) (node (lf 761945) (lf 9224434963340837355532) (lf 761945) (lf 761945)) (node (lf 3211535) (lf 1099005862762938472) (lf 3211535) (lf 3211535))) (node (node (lf 128655344107691) (lf 9372062977818008420398) (lf 128655344107691) (lf 128655344107691)) (node (lf 59928551710789) (lf 1157533967026012198) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639371844329504812) (lf 13154549828) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3227975) (lf 9002920942854914785348) (lf 3227975) (lf 3227975))) (node (node (lf 16174686377) (lf 9298077857433082495048) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 6272532570977943535624) (lf 14027399313) (lf 14027399313)) (node (lf 1117027413064843444) (lf 1099005862360285288) (lf 1117027413064843444) (lf 1117027413064843444)) (lf 3408249)))) (node (node (node (node (lf 40133852274697) (lf 7379454313390888255504) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098981675520925860) (lf 9150512914241415659596) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 117112149942421) (lf 93467615510536) (lf 117112149942421) (lf 117112149942421)) (node (lf 139654621749430) (lf 107763145932836) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 14295474325) (lf 9150422822457658785832) (lf 14295474325) (lf 14295474325)) (node (lf 4228341791) (lf 1157559253780561928) (lf 4228341791) (lf 4228341791)) (node (lf 8191345281055680184474) (lf 10335911948) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527037) (lf 765702106941571108) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 30239724216359) (lf 8855392013067104190508) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 2105554) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 127552879132686) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 8707755005684329529380) (lf 3408159) (lf 3408159))) (node (node (lf 130303739076749) (lf 9372026952319524274228) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1157552660737228868) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 201219084517454) (lf 765702106538917924) (lf 201219084517454) (lf 201219084517454)) (node (lf 3490139) (lf 1126015369120530506) (lf 3490139) (lf 3490139)))) (node (node (node (lf 42334217707533) (lf 6641602569237720039448) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639449) (lf 8855401038958056620110) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068499) (lf 1062934183582466056) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554793) (lf 134151559610406) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 981886983952629915) (lf 8855392010868080934952) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1056831) (lf 1157536164304470028) (lf 1056831) (lf 1056831)) (node (lf 14832804045) (lf 1044919785341386764) (lf 14832804045) (lf 14832804045)) (node (lf 1153061709118423230) (lf 1125991176643493926) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 57728185999369) (lf 9371783754641110941742) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502125705) (lf 17248698522) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098120) (lf 9076536752677232869390) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3162411) (lf 1098993768940339238) (lf 3162411) (lf 3162411))) (node (node (lf 97318524510351) (lf 9298239977124063477814) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 1157554860163170378) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818463007429755056) (lf 1107978976754581546) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3178857))) (node (node (node (lf 25840603766799) (lf 8855419025868775440412) (lf 25840603766799) (lf 25840603766799)) (node (lf 67624193450027) (lf 8855419057754612645974) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973286937) (lf 1098993766927073288) (lf 5973286937) (lf 5973286937)) (node (lf 69827243696187) (lf 129755526299716) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 1302559) (lf 9371729710346070769708) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 1157536164438687758) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 7305793435686459179020) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 115462009733190) (lf 3416479) (lf 3416479))) (node (node (lf 8560118009301034107016) (lf 9371873826633658515502) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410416455883) (lf 141301338374180) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726059) (lf 9224281842053018107918) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 9224281857446180896810) (lf 3473729) (lf 3473729))) (node (node (lf 7583703085) (lf 9371873833230728282170) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 1157560360539963508) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 1126008768426885190) (lf 66528305913909) (lf 66528305913909)) (lf 3482023))) (node (node (node (lf 82209907429036952849072136) (lf 7527055300772736909352) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107765) (lf 141303082745889) (lf 8389107765) (lf 8389107765)) (node (lf 1558312547588472923) (lf 9076437672385918910476) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 1144052309766652090) (lf 15570976872) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1351717) (lf 8855274919476792344620) (lf 1351717) (lf 1351717)) (node (lf 1026937276964864197) (lf 141303619944564) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1056857) (lf 84672328613902) (lf 1056857) (lf 1056857)) (node (lf 3408145) (lf 1126029659550466156) (lf 3408145) (lf 3408145))) (node (node (lf 24741897609229) (lf 8855274923874838855732) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 1157554857747251238) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 15570468968) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490121) (lf 1108000970208362564) (lf 3490121) (lf 3490121))) (node (node (lf 7717969973) (lf 9298086864632337252424) (lf 7717969973) (lf 7717969973)) (node (lf 14363033811) (lf 9224011622776840503304) (lf 14363033811) (lf 14363033811)) (node (lf 69827109511283) (lf 1126034057194324084) (lf 69827109511283) (lf 69827109511283)) (lf 3506553))))) (node (node (node (node (node (lf 1351817) (lf 3277179) (lf 1351817) (lf 1351817)) (node (lf 7718002743) (lf 9150566955237920948296) (lf 7718002743) (lf 7718002743)) (node (lf 64327672045637) (lf 891794099207192584) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826975260759) (lf 13154598980) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6493974569610265067656) (lf 9371729708147047514152) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107373) (lf 141297177395208) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 747678911399510028) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019293) (lf 129757942218856) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 160532187676709) (lf 9371846803936382615596) (lf 160532187676709) (lf 160532187676709)) (node (lf 179226167279687) (lf 11140382753) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105567) (lf 115458654191630) (lf 2105567) (lf 2105567)) (node (lf 3408153) (lf 7305658340891777351716) (lf 3408153) (lf 3408153))) (node (node (lf 59926403915789) (lf 8855355988668131672116) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 1157533967294447658) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 90170289455140) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293515) (lf 945866985710370886) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11342585993) (lf 7600869285471334072336) (lf 11342585993) (lf 11342585993)) (node (lf 1499191) (lf 9298122895628379537484) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 127552476479496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440393833) (lf 129753378816036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330573028833030774792) (lf 8043681228427855724584) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341855) (lf 10805673996) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 108861046964236) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513899808129212) (lf 1044925283839049764) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 161631833538599) (lf 9150666019036560490540) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877828) (lf 17248993398) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 765696608578125838) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 9224281854147646013476) (lf 3227941) (lf 3227941))) (node (node (lf 8707709974640019669132) (lf 9150485880549023481910) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139655) (lf 1157536168196784198) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194665) (lf 1098968478964940836) (lf 7584194665) (lf 7584194665)) (node (lf 3440993) (lf 1108015264799047788) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11611021453) (lf 9371873814539030609944) (lf 11611021453) (lf 11611021453)) (node (lf 12416639157) (lf 9371927887421373104206) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101266) (lf 945847190340026376) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302812229816) (lf 111062083518506) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164998020239958028) (lf 9150666016837537234984) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564849) (lf 1157559254048997388) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 6272631652368769122316) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 1062942980883447850) (lf 1056889) (lf 1056889))) (node (node (lf 92919941079177) (lf 7600977388355065577518) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 141303754211446) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 7453250295785603809294) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391789) (lf 945863685296390186) (lf 3391789) (lf 3391789))) (node (node (lf 105015105872015) (lf 8043681238323460374586) (lf 105015105872015) (lf 105015105872015)) (node (lf 936862535504150670) (lf 141303083581548) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974963) (lf 1044942875622441028) (lf 974963) (lf 974963)) (lf 3195245))) (node (node (node (lf 96217938927759) (lf 9297933719155262193694) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015911211163) (lf 9298276025712291807322) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384921) (lf 78074720927756) (lf 14564384921) (lf 14564384921)) (node (lf 13946297033705831219258) (lf 14094483526) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 999903581619609754) (lf 7600869300864496861228) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 178126521434181) (lf 1157562552718147598) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587351) (lf 945864782794768396) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 1126008768829538374) (lf 3178761) (lf 3178761))) (node (node (lf 163831125213227) (lf 9150548926545760272430) (lf 163831125213227) (lf 163831125213227)) (node (lf 119860593524939) (lf 1157559255659610148) (lf 119860593524939) (lf 119860593524939)) (node (lf 1941613) (lf 1126015365093998606) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 9224434979833511772202) (lf 3195205) (lf 3195205))) (node (node (lf 11879702697) (lf 9371927876426256826426) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 76974940848136) (lf 14027448521) (lf 14027448521)) (node (lf 13724936101522781667380) (lf 1107996568940625994) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3277173)))) (node (node (node (node (lf 1613965) (lf 3473789) (lf 1613965) (lf 1613965)) (node (lf 1482805) (lf 9298239987019668127816) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 1062930885047582728) (lf 119311307530437) (lf 119311307530437)) (node (lf 13798732086666477846582) (lf 15570518120) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 10537345173) (lf 8855256902879259574312) (lf 10537345173) (lf 10537345173)) (node (lf 12685058205) (lf 1157518571849728008) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 909808497985142796) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792886373586534460) (lf 134156257230956) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12148088997) (lf 9150503889449974857772) (lf 12148088997) (lf 12148088997)) (node (lf 117661570236615) (lf 13154656324) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777873) (lf 90169483231246) (lf 1777873) (lf 1777873)) (node (lf 3375389) (lf 7305676355290286866468) (lf 3375389) (lf 3375389))) (node (node (lf 130304007577771) (lf 9150512901047276126260) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 1157554858015686698) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 108861987127366) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3490125) (lf 1098993771087822918) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110511187435657) (lf 9371864802941729341456) (lf 110511187435657) (lf 110511187435657)) (node (lf 104465954168998) (lf 9298239989218691383372) (lf 104465954168998) (lf 104465954168998)) (node (lf 1761367) (lf 137448081276936) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 93469628776486) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7969822190145161560200) (lf 8855355982071061905448) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325179) (lf 1157515273583230988) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 129751768203276) (lf 6241820701) (lf 6241820701)) (node (lf 69827243728991) (lf 1125990077131866148) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 12215238823) (lf 9372080991117006307372) (lf 12215238823) (lf 12215238823)) (node (lf 114912455614661) (lf 141298653937706) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 1062934183985119246) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 9003056033251550101540) (lf 3211559) (lf 3211559))) (node (node (lf 25841409253391) (lf 7896134305132256542774) (lf 25841409253391) (lf 25841409253391)) (node (lf 6375989323) (lf 1157559257941311558) (lf 6375989323) (lf 6375989323)) (node (lf 7584161841) (lf 882798995385647146) (lf 7584161841) (lf 7584161841)) (node (lf 3539297) (lf 1126035160866701430) (lf 3539297) (lf 3539297)))) (node (node (node (lf 112711552868493) (lf 9372080980121890029592) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622761) (lf 9372062995410194464846) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 945863683014688776) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979507) (lf 134151828045866) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 121506572230805) (lf 9372062974519473537064) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548449) (lf 17248141326) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 7305658327697637818380) (lf 8523604059) (lf 8523604059)) (node (lf 2105593) (lf 891820488694218820) (lf 2105593) (lf 2105593))) (node (node (lf 101716168335497) (lf 9298077843139431333934) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 747687708901818404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621449384) (lf 9224137726864941989902) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3227955) (lf 7453376411968333201450) (lf 3227955) (lf 3227955))) (node (node (lf 855780697969049742) (lf 9371846811632964010042) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 1157554862176436328) (lf 1712209) (lf 1712209)) (node (lf 66528306159701) (lf 1126007668915257412) (lf 66528306159701) (lf 66528306159701)) (lf 3244399))) (node (node (node (lf 95668115996815) (lf 9298239963929923944478) (lf 95668115996815) (lf 95668115996815)) (node (lf 855787295844155546) (lf 9372081028500401651824) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711885001) (lf 7231763265011608305676) (lf 16711885001) (lf 16711885001)) (node (lf 139105067163867) (lf 137452242026566) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 270365) (lf 8855247897879028072492) (lf 270365) (lf 270365)) (node (lf 13758963909) (lf 93469294100522) (lf 13758963909) (lf 13758963909)) (node (lf 17114587295) (lf 1062964970176479244) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 135254024339574) (lf 3178765) (lf 3178765))) (node (node (lf 129205167038635) (lf 9150666020136072118318) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 765703206922960934) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 11007066148) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342661) (lf 945866985576153156) (lf 3342661) (lf 3342661))) (node (node (lf 11879686289) (lf 9372062984415078187066) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 666610819303325704) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982748884) (lf 135254024290422) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3252619)))) (node (node (node (node (lf 882795696851353736) (lf 3441023) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 134702591025301) (lf 9372081006510169096264) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206611) (lf 10335879176) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775308983) (lf 16778477690) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295441557) (lf 7600896320263237877800) (lf 14295441557) (lf 14295441557)) (node (lf 16980091037) (lf 141301338144776) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855771) (lf 1098959682335047692) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180221) (lf 137455329034356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125906229502117) (lf 9150512896649229615148) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 17248632906) (lf 1646665) (lf 1646665)) (node (lf 2900082) (lf 108861181181966) (lf 2900082) (lf 2900082)) (node (lf 3490077) (lf 9224254832549881741348) (lf 3490077) (lf 3490077))) (node (node (lf 103915460059277) (lf 8855419039062914973748) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871693) (lf 1157533969039278148) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523751471) (lf 134150754566260) (lf 8523751471) (lf 8523751471)) (node (lf 3424599) (lf 1044950575827714122) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155085) (lf 9372062961325334003728) (lf 1155085) (lf 1155085)) (node (lf 3825655849) (lf 9372081008709192351820) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415315) (lf 909811796251590664) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 14094221350) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120409073901723) (lf 9150512894450206359592) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 882782501436162060) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 747682209934393356) (lf 14832853205) (lf 14832853205)) (node (lf 8523800639) (lf 1062940781860192294) (lf 8523800639) (lf 8523800639))) (node (node (lf 57727112241161) (lf 7600896323561772761134) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 141300801421386) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 6272631653468280750094) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457321) (lf 945863685027954726) (lf 3457321) (lf 3457321))) (node (node (lf 3154468879) (lf 9371900852629469298742) (lf 3154468879) (lf 3154468879)) (node (lf 114912858300559) (lf 1157562556476244038) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011597586640) (lf 1044928581971279914) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3260771))) (node (node (node (lf 112711552966797) (lf 8855355975473992138780) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622809) (lf 9372026969911710318676) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 945866981549621256) (lf 8120901717) (lf 8120901717)) (node (lf 68727732068411) (lf 111063828348996) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 8117414157133615939732) (lf 7600842279266732589100) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1450145) (lf 882794047180668942) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 945849389631750156) (lf 8523604047) (lf 8523604047)) (node (lf 3252619) (lf 1098986071553638468) (lf 3252619) (lf 3252619))) (node (node (lf 6789194545579406164104) (lf 8855364992568851546158) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181424653697099) (lf 1157532867380150308) (lf 181424653697099) (lf 181424653697099)) (node (lf 9150666052578913616040) (lf 9224254820455253835790) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3350935) (lf 8560199070791429079082) (lf 3350935) (lf 3350935))) (node (node (lf 7583703087) (lf 9371864826031473524794) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 1157559260491448428) (lf 5436465169) (lf 5436465169)) (node (lf 64329148440629) (lf 1062958373643583558) (lf 64329148440629) (lf 64329148440629)) (lf 3408241))) (node (node (node (lf 1187857) (lf 7527046293573482151976) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 141300398063649) (lf 1548349) (lf 1548349)) (node (lf 67626206978123) (lf 8559928838321111941132) (lf 67626206978123) (lf 67626206978123)) (node (lf 1144052860663447738) (lf 134153975529546) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1319069) (lf 8855256905078282829868) (lf 1319069) (lf 1319069)) (node (lf 125908377247941) (lf 17248698516) (lf 125908377247941) (lf 125908377247941)) (node (lf 761937) (lf 9224470992137856385036) (lf 761937) (lf 761937)) (node (lf 3244303) (lf 1108013062017695848) (lf 3244303) (lf 3244303))) (node (node (lf 128655344124075) (lf 9372080992216517935150) (lf 128655344124075) (lf 128655344124075)) (node (lf 42336231399437) (lf 1157536166049300518) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441399271468) (lf 13288767558) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3293511) (lf 9076707919149887209540) (lf 3293511) (lf 3293511))) (node (node (lf 16174686353) (lf 9371864833728054919240) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 7453124191697502322696) (lf 16174948497) (lf 16174948497)) (node (lf 1135041811574325428) (lf 1126027460124557416) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 3424633)))) (node (node (node (node (lf 40134926016521) (lf 8855193839290336739344) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098981675520925844) (lf 9298086866831360507980) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704470319253) (lf 107761266884616) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144050661371592886) (lf 108862657576996) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 117110136348821) (lf 9297996775047603634216) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341883) (lf 1157560353292206088) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 90169349013516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104127525053) (lf 882795697253416996) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1324087980348211239) (lf 9371900847131911159852) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729796874309) (lf 17248878696) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 129751902421006) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 9002902910864219226148) (lf 3440927) (lf 3440927))) (node (node (lf 6936768500368374268044) (lf 9372062981116543303732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 1157554859760517188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 201219084517422) (lf 891802896105521188) (lf 201219084517422) (lf 201219084517422)) (node (lf 3539291) (lf 9224416983027188301898) (lf 3539291) (lf 3539291)))) (node (node (node (lf 42334217805837) (lf 7527046284777389129752) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639541) (lf 9150548944137946316878) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 6125057697579801018376) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456473) (lf 135251071254566) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119859250954395) (lf 8855419032465845207080) (lf 119859250954395) (lf 119859250954395)) (node (lf 1056817) (lf 115459526590476) (lf 1056817) (lf 1056817)) (node (lf 16980353237) (lf 1062934183850901516) (lf 16980353237) (lf 16980353237)) (node (lf 1153061708849987774) (lf 882798995788300330) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 89464347826477860678582280) (lf 7600959373956556062766) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147913) (lf 141302814687336) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361844068098088) (lf 9224110705267177717774) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3195179) (lf 1126015366704611366) (lf 3195179) (lf 3195179))) (node (node (lf 97318524477583) (lf 9372026953419035902006) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 1157559258209747018) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986913395) (lf 1125993375264096298) (lf 7986913395) (lf 7986913395)) (lf 3211625))) (node (node (node (lf 43432789811215) (lf 9298239962830412316700) (lf 43432789811215) (lf 43432789811215)) (node (lf 8254873643) (lf 9298239994716249522262) (lf 8254873643) (lf 8254873643)) (node (lf 8120901657) (lf 1108000966181830664) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 134153572876356) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1288081174635479071) (lf 6715425585324827770924) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1613893) (lf 1157552657113350158) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 945863683283124236) (lf 14967070927) (lf 14967070927)) (node (lf 3449251) (lf 1044943975536721990) (lf 3449251) (lf 3449251))) (node (node (lf 1400875) (lf 8855392014166615818286) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 1157552658589745188) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 1044950571801182222) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 1044950573680230442) (lf 3506497) (lf 3506497))) (node (node (lf 3288670225) (lf 8855392020763685584954) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 1157562559563251828) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 115462278119498) (lf 68727329169461) (lf 68727329169461)) (lf 3506545))) (node (node (node (lf 82209907429036952849055752) (lf 7600842277067709333544) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094009373) (lf 141303619682337) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185290) (lf 9224011624975863758860) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2072701) (lf 15839412332) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 9297996777246626889772) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 141303754162294) (lf 1630279) (lf 1630279)) (node (lf 106390194915959185433296928) (lf 765693310043242510) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440913) (lf 1108019659087462516) (lf 3440913) (lf 3440913))) (node (node (lf 59926403964965) (lf 7527172400960118521908) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625468997) (lf 1157559255793827878) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307900154029) (lf 15838904428) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539273) (lf 1126015368717877316) (lf 3539273) (lf 3539273))) (node (node (lf 483381) (lf 9371873840927309676616) (lf 483381) (lf 483381)) (node (lf 14631469267) (lf 9933225992) (lf 14631469267) (lf 14631469267)) (node (lf 66528440377431) (lf 1126035156705951862) (lf 66528440377431) (lf 66528440377431)) (lf 3539321))))) (node (node (node (node (node (lf 1613961) (lf 3309947) (lf 1613961) (lf 1613961)) (node (lf 942135) (lf 9298140907827865796680) (lf 942135) (lf 942135)) (node (lf 1531274456747122756) (lf 909808497716707336) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 69826975260727) (lf 13288816710) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7674638256168252850316) (lf 8855247895680004816936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107357) (lf 17248092168) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 765693309909024780) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732019261) (lf 134155988795496) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 99517413531813) (lf 7600977387255553949740) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167328839) (lf 11141128230) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810649) (lf 1044916486940721166) (lf 1810649) (lf 1810649)) (node (lf 3424537) (lf 945847192219074596) (lf 3424537) (lf 3424537))) (node (node (lf 90673421238059478307602444) (lf 9298077846437966217268) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323595) (lf 1157536166317735978) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167116) (lf 91269801082918) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342667) (lf 9002920943954426413126) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13490069641) (lf 9371765723749927010320) (lf 13490069641) (lf 13490069641)) (node (lf 7986405415) (lf 8855419052257054507084) (lf 7986405415) (lf 7986405415)) (node (lf 8117540287063797563540) (lf 129751499767816) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528440393817) (lf 134151425392676) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10330573028833030774792) (lf 8855337967672552390696) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325111) (lf 17248124940) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 111060070252556) (lf 6241869853) (lf 6241869853)) (node (lf 9445872510601273245884) (lf 1062939682348564516) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 100617059377319) (lf 9298239971626505338924) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135164195684672269221896) (lf 16778535034) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 882790198889971726) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 1044950573277577252) (lf 3309861) (lf 3309861))) (node (node (lf 8707709976289488437388) (lf 9371846809433940754486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 141301338652742) (lf 5436465227) (lf 5436465227)) (node (lf 7584194641) (lf 1125990076729212964) (lf 7584194641) (lf 7584194641)) (node (lf 3473761) (lf 1126029663308562540) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13758505101) (lf 8855419023669752184856) (lf 13758505101) (lf 13758505101)) (node (lf 12416639145) (lf 9150666037728258162766) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568621101254) (lf 7305676339897124077576) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854497302006923448) (lf 14094254122) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10478164998020239958028) (lf 9298239969427482083368) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105535) (lf 1157560353560641548) (lf 2105535) (lf 2105535)) (node (lf 1826911) (lf 7305649320498383061004) (lf 1826911) (lf 1826911)) (node (lf 1056881) (lf 1098971777902477354) (lf 1056881) (lf 1056881))) (node (node (lf 128104447402149) (lf 8043699246124900122670) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 137449289236513) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 945849389765967886) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457325) (lf 9002893906963499352106) (lf 3457325) (lf 3457325))) (node (node (lf 7010555477762724118670) (lf 8855337977568157040698) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 999913480378728590) (lf 141303620452468) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1007731) (lf 1062957274131955780) (lf 1007731) (lf 1007731)) (lf 3244397))) (node (node (node (lf 113810124972175) (lf 9371720695450234617886) (lf 113810124972175) (lf 113810124972175)) (node (lf 138001528610987) (lf 9372063002007264231514) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 693632417335984140) (lf 14564368585) (lf 14564368585)) (node (lf 13946306040905085960250) (lf 127556637229126) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 999903581619609742) (lf 7822230229749414133804) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 178126521466949) (lf 1319060) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038111) (lf 9224263826554996965388) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 127557442945128) (lf 3211529) (lf 3211529))) (node (node (lf 163831125229611) (lf 9371909855430677545006) (lf 163831125229611) (lf 163831125229611)) (node (lf 128656686547147) (lf 1157560355171254308) (lf 128656686547147) (lf 128656686547147)) (node (lf 68727060930637) (lf 9224470993237368012814) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227973) (lf 9224480015829785559082) (lf 3227973) (lf 3227973))) (node (node (lf 11879702673) (lf 9150666026733141884986) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 6051162634893771505672) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028053) (lf 1126010967450140746) (lf 139104933028053) (lf 139104933028053)) (lf 3309941)))) (node (node (node (node (lf 1351829) (lf 3359103) (lf 1351829) (lf 1351829)) (node (lf 4094074917) (lf 9372026963314640552008) (lf 4094074917) (lf 4094074917)) (node (lf 134704738771155) (lf 1098959682066612232) (lf 134704738771155) (lf 134704738771155)) (node (lf 13798705064518622036022) (lf 15838953580) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 99516339658901) (lf 9150404808059149271080) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091061) (lf 1157532865501102088) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356763) (lf 115458654175244) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067245805) (lf 135255768875116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 125906229469349) (lf 9298077842039919706156) (lf 125906229469349) (lf 125906229469349)) (node (lf 13826064583) (lf 17248583748) (lf 13826064583) (lf 13826064583)) (node (lf 2105561) (lf 91268994875406) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 9224137738959569895460) (lf 3391773) (lf 3391773))) (node (node (lf 103915460059301) (lf 9298086853637220974644) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1157559256062263338) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 111061010382922) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391829) (lf 1108000970342580294) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110512261177481) (lf 9371873810140984098832) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107989974287311014) (lf 9372026965513663807564) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12618104422856315822150) (lf 747682209665957896) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528306077785) (lf 107763280150566) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 102815008792731) (lf 9298077839840896450600) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 1157516373094875148) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 134149814779916) (lf 8389369933) (lf 8389369933)) (node (lf 8523833439) (lf 882796796765044774) (lf 8523833439) (lf 8523833439))) (node (node (lf 1384489) (lf 7600869301964008489006) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 141300398768196) (lf 119310502125765) (lf 119310502125765)) (node (lf 9003074085041038983332) (lf 1098962981004148750) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227943) (lf 9224434976534976888868) (lf 3227943) (lf 3227943))) (node (node (lf 3154468903) (lf 8855364996966898057270) (lf 3154468903) (lf 3154468903)) (node (lf 5302214671) (lf 1157560357452955718) (lf 5302214671) (lf 5302214671)) (node (lf 111225898279994892218925104) (lf 891806194640404522) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3162467) (lf 9224480049914646020200) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11611119757) (lf 6641602571436743295004) (lf 11611119757) (lf 11611119757)) (node (lf 16711622837) (lf 9372081009808703979598) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 9224254817156718952456) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 135251339690026) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 103914386186381) (lf 9372080988917983051816) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105533) (lf 1157515273717448718) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 945847190608461836) (lf 6376087583) (lf 6376087583)) (node (lf 2105585) (lf 115461875515460) (lf 2105585) (lf 2105585))) (node (node (lf 128105521160359) (lf 9371864819434403758126) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 1157516374705487908) (lf 1663051) (lf 1663051)) (node (lf 1080992018976014504) (lf 7453367389375915655182) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3277107) (lf 945864784808034346) (lf 3277107) (lf 3277107))) (node (node (lf 3288719405) (lf 8043699252721969889338) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 1157559260223012968) (lf 5436465229) (lf 5436465229)) (node (lf 66528306159669) (lf 909835986312708166) (lf 66528306159669) (lf 66528306159669)) (lf 3285391))) (node (node (node (lf 113260302041231) (lf 9372080983420424912926) (lf 113260302041231) (lf 113260302041231)) (node (lf 1126004373065261226) (lf 9372081032898448162936) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564270233) (lf 7305550241306580729868) (lf 14564270233) (lf 14564270233)) (node (lf 139105067032763) (lf 14094516298) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270361) (lf 9150395803058917769260) (lf 270361) (lf 270361)) (node (lf 125908377215173) (lf 141298653888554) (lf 125908377215173) (lf 125908377215173)) (node (lf 778333) (lf 1108000966450266124) (lf 778333) (lf 778333)) (node (lf 3293453) (lf 137453047595130) (lf 3293453) (lf 3293453))) (node (node (lf 102266259734699) (lf 9298239972726016966702) (lf 102266259734699) (lf 102266259734699)) (node (lf 59928820162635) (lf 1157518573862993958) (lf 59928820162635) (lf 59928820162635)) (node (lf 1639378441600868428) (lf 11141283878) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3162439) (lf 8560199085085080240196) (lf 3162439) (lf 3162439))) (node (node (lf 16174686381) (lf 8855355999663247949896) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 78074452492296) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982748852) (lf 137453047545978) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3277175)))) (node (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 7822347340931912024140) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785941) (lf 90169080578056) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204310192311) (lf 91270471270436) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136316053) (lf 8043618178033072422952) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341815) (lf 1157552656710696968) (lf 4228341815) (lf 4228341815)) (node (lf 138003407790235) (lf 1107966881589805068) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067049149) (lf 137455463252086) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1026919682631073957) (lf 9298086849239174463532) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259987013) (lf 1720481) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 111060204470286) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 7453376408669798318116) (lf 3522845) (lf 3522845))) (node (node (lf 130304812884139) (lf 9150666023434607001652) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960629957) (lf 1157536168062566468) (lf 130306960629957) (lf 130306960629957)) (node (lf 7583948847) (lf 137449289449594) (lf 7583948847) (lf 7583948847)) (node (lf 3359067) (lf 1062964974337228874) (lf 3359067) (lf 3359067)))) (node (node (node (lf 24740957921293) (lf 9372080975723843518480) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 8855392031758801862734) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 115459056795656) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 127554489745446) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102265185861787) (lf 9298086847040151207976) (lf 102265185861787) (lf 102265185861787)) (node (lf 17114325167) (lf 1157532865769537548) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 765696608443908108) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634616894) (lf 1098969578879221798) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727649128485) (lf 8855274920576303972398) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 14094123041) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 7305649321597894688782) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506473) (lf 945864784539598886) (lf 3506473) (lf 3506473))) (node (node (lf 3154436111) (lf 8855401025763917086774) (lf 3154436111) (lf 3154436111)) (node (lf 114912858267791) (lf 141301338685514) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011597390000) (lf 1062942980480794666) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3309923))) (node (node (node (lf 918828892453732493) (lf 9371864809538799108124) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1531963) (lf 9372062998708729348180) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 1044950571398529032) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 14094467140) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8117414157133615939724) (lf 8855220876281263800364) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105521) (lf 1157532865903755278) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 9076563773175485513740) (lf 6375989279) (lf 6375989279)) (node (lf 3318163) (lf 1107993270808395844) (lf 3318163) (lf 3318163))) (node (node (lf 8560118009301034123428) (lf 9150512897748741242926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 181425459003467) (lf 1157533966891794468) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846266603) (lf 945864782928986126) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 8707773023381373927466) (lf 3408193) (lf 3408193))) (node (node (lf 3288703017) (lf 8855364999165921312826) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 1157560360003092588) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 1098987170662613062) (lf 68727597867093) (lf 68727597867093)) (lf 3441009))) (node (node (node (lf 9346855575561) (lf 8855211866882985787432) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124061) (lf 141300800765985) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195851) (lf 8707502790911056789516) (lf 67626341195851) (lf 67626341195851)) (node (lf 1144052860663316666) (lf 135253487173706) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319065) (lf 9371765739143089799212) (lf 1319065) (lf 1319065)) (node (lf 14295867589) (lf 141302814638184) (lf 14295867589) (lf 14295867589)) (node (lf 1056861) (lf 9224479999337111142412) (lf 1056861) (lf 1056861)) (node (lf 3293455) (lf 1126027460527210600) (lf 3293455) (lf 3293455))) (node (node (lf 1417261) (lf 8855256909476329340980) (lf 1417261) (lf 1417261)) (node (lf 59929625469003) (lf 141301338390566) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091627) (lf 13557203018) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342663) (lf 9224281871739832057924) (lf 3342663) (lf 3342663))) (node (node (lf 3959873589) (lf 8855365006862502707272) (lf 3959873589) (lf 3959873589)) (node (lf 120410953392339) (lf 8707502788712033533960) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040562678857908) (lf 1099008061383540844) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3449251)))) (node (node (node (node (lf 40134926082057) (lf 6641602564839673528336) (lf 40134926082057) (lf 40134926082057)) (node (lf 1098979476296204436) (lf 8855392030659290234956) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704738771141) (lf 108860778528776) (lf 134704738771141) (lf 134704738771141)) (node (lf 136356019486902) (lf 111061680865316) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 14295670933) (lf 9371783751342576058408) (lf 14295670933) (lf 14295670933)) (node (lf 4228309039) (lf 1157562552315494408) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 91268860657676) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 891802896508174372) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1324087980348211239) (lf 8855419034664868462636) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57730333745221) (lf 15839010924) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 134149948997646) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 9076689887159191650340) (lf 3522847) (lf 3522847))) (node (node (lf 8707709976289488486564) (lf 9372080995515052818484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 1157559257807093828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 201218144714798) (lf 115459727982628) (lf 201218144714798) (lf 201218144714798)) (node (lf 3318163) (lf 9224471026222716846154) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1207006484530069517) (lf 8855211858086892765208) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3825541145) (lf 9298122896727891165262) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 7453223270889304653832) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641238745) (lf 137450094542886) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119859250970779) (lf 9150566937645734903848) (lf 119859250970779) (lf 119859250970779)) (node (lf 96718788214909369626001440) (lf 141301338177548) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 1098962980869931020) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 891806195043057706) (lf 2105473) (lf 2105473))) (node (node (lf 89464347826477860678565896) (lf 8855337970971087274030) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035269) (lf 141303619993716) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551554600) (lf 945847190742679566) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3244331) (lf 9224480013630762303526) (lf 3244331) (lf 3244331))) (node (node (lf 105015105904807) (lf 9372062982216054931510) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439662223) (lf 1157560357721391178) (lf 122609439662223) (lf 122609439662223)) (node (lf 8255348851) (lf 891820488291565636) (lf 8255348851) (lf 8255348851)) (lf 3309929))) (node (node (node (lf 1216014782356914191) (lf 9372026939125384740892) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 103916399583387) (lf 9372081014206750490710) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384981) (lf 1126015364691345416) (lf 14564384981) (lf 14564384981)) (node (lf 67627683373115) (lf 135253084520516) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 10551960982613844549646) (lf 6862999537914772619308) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 46734412161093) (lf 1157554856136638478) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 8707745985290935238668) (lf 17114587355) (lf 17114587355)) (node (lf 3482023) (lf 1062958374046236742) (lf 3482023) (lf 3482023))) (node (node (lf 32438747504683) (lf 9150539919346505515054) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 1157554857613033508) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250155) (lf 1062964970310696974) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 1062964972189745194) (lf 3522881) (lf 3522881))) (node (node (lf 7583703081) (lf 8855401027962940342330) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 1157562559697469558) (lf 5436416017) (lf 5436416017)) (node (lf 13724936103172250681428) (lf 1044946174157324362) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3539313))) (node (node (node (lf 79724190736521) (lf 7895990182247599030312) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107757) (lf 141303753916449) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439179) (lf 9933258764) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 16376283252) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1315079681447624741) (lf 9371783753541599313964) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 47834058006599) (lf 141304022597754) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 882786900355088398) (lf 1827037) (lf 1827037)) (node (lf 3457297) (lf 1126034057596977268) (lf 3457297) (lf 3457297))) (node (node (lf 59927477723179) (lf 9150485879449511854132) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 1157560355305472038) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 16375775348) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162443) (lf 9076861041537218084932) (lf 3162443) (lf 3162443))) (node (node (lf 7718002741) (lf 9371900862525073948744) (lf 7718002741) (lf 7718002741)) (node (lf 14631485651) (lf 84672328564744) (lf 14631485651) (lf 14631485651)) (node (lf 69827109511255) (lf 11007115300) (lf 69827109511255) (lf 69827109511255)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p36363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210253dc74715322f3419e83430d921b3c4de90d313661f5c36e87f50e0e29ec36689bf0d96270435f850f0a1618e42e485d9085625e40528097108126ce3a386c90d9e26f435f85110a1614142d783d907a60f844d589b3104e0e8403f83c8a1a7077c0f08891005e209a868c50f05a641aa857c7470d921b3c4de86cb13820ba44d5856715320d0c5e649a187c201f23a3c6c90d9a26fc36589c105a60b3c4d087470a4e146c29190af179d433e0f083e10b5d1a3613d868ca19b0a0425986390d1a432e3f9880990162022864cfcb02c9431e28882d905ae013404550c58bae1154255863908121e343f950c3a1720b9a860c6cd0d9e153285fc2e121731db4852d0390209426e0838218a1231d0c091504f8e4e1ca63cf876a81ff2d745cd80ff0e52413c17347478e8e14624d0c7470a321b2436789bd0d9a26fc29989a70a6a224429885110a1e1494406c02b06991d1e167874705a6429428b86cd0d9642e410c85ee8e8f429416982cf217e1d1c2e4821c8e8f424407d85570ab6145c2b286c90d9e26f436589c10d7e14442878035033623dc2c889a103b609fc0c383990e8a1d1c36d86df0faa203434684f50b5e14c484d5091a17e42942ab85590ab6145c2b286c90d9a26fc36789bd0d96270435f85110a160b6416780d910a612cc140868d10121b6c3ea8afb0bda268484885911356041c1ec889103be14d42d750bfa14a145c36486cd137e1b2c4e089790bde42da852c00f2149268636482c7059e09bc4d086cd137e1b3c4de89a70a9614cc5c5825d17a5429600485590ab6145c36786cd0d96144428582d7059e06742c8839d214a42f621185eca14b156c85286c90d9a26fc36589c105a60b3c85750bb97ba09745c750b98d921b344df86cb13820b4c167822312f242de2ec8afaa16b0b8c859c5150ec642c63ff87aea15f176410d8978a15b2e34561817b16bd42ae36786cb0a22142c29380130b1216442ac839ca153143c16c82d3015142965c78ac50d920b5c16790a516c9429e00781a6a14b06740bd88f6a1472e340d78b7aa1430ea45da509f84de02fa84ec5110a1e003484dc00106991b963ff86e4a1331b2c3648673092a2c0a84bc6cf0d96156c2c350958d9213a428950938a92192214fc44f0d8a08e414f86030f530afc31b90810eb11d4e3d480c684271d4c1094ab395662adc16d509185d212ec1ce45bb8d9e16ea3abc757057d3f2628a8fc902c5423e2d2859ea11b0d6c1cf508b820e056a844c5630a31421e22787a8a10b1b8c3d65083824e08b2840c6dd0fe91ea627e870f10161e8a060c71501811e36405878e8dc31b843d484fc8e9309fc257856d030e0e0c3a487ab0f19203e408880e96a72d545a982daa0ff155c2c7507d8846086a555caad15560b6a83dc1eb0516041c0ce4b6996d22dac16d507981ee41ac28782daa0ef157c28c50758a361462839c5270a5a0e6a838c46707d60ba41a6475d8aae146238ac715057e1b843ae4b6d89821a9a577cb6d16de0b6a576caed15de0b6a800d00102c941be2928518a0db03dc23780aaa0d703dc05546f38de620043c050278a2a409c090506980c61cbc37ac7ed0de9419e2968518a0cb15841b547d990161c3a3adc2bf0fb21f6c3ad506388360ff2830c80b0fa9417e3f68802a0bb13f43cb88110f41416e2958518a0b31cec3e1c7ff0f85236636786cb0d92293c2ca8a4891371b2c46c894c913306bc0db8ad291270b5c1678013001a069a3bac6cf0d9a226c449853311311cfe3cf87748dab1b5439f50578352059a82ac1ad02cd414e29c83048e87404c39546d98db21d0a828c74305c6413e36c876ca09b00140ce504b86b241268008166a08f3fcc18147338db21cca822c733060e1b643bb504390021bca820c3ab200940fe36786cd0a96153418a812f060604843ba879f0e6140f618b831b1742001c54e503b8d9e1b3429b85391371401680285148f071fb43c150398db21ca2812c6cf0d96409281bc17d206b0414819d0130e7540be36786cb205d26be2cc8595135d40c601d8ac2a05f064c2c4502d8662152a815c1af02c540a628a90278e5a20043d85025871a161a811c133020540860db8124a03f0ea45d7501d862e0c0a80dc6cd0d920b4c1639019845a186a80bc50f0a16003c009842aa02b10642f650138ffe1c82808c6cd0d960b4c16785ef20160862376c7ff0dd9403e7fe8356a01b3f1c3c1500b8d9a1b2c20e85ec8e9f1f3c3a750098c1225ca803c603149940163db8fe58f0a0d6246cc6cf0d963f9446c50039fda0b8a800c7410f0b1e7c3c24fff96b204cc5dc4ffd8f0a145436b87b69ff706bc7decfc51f793fe636786cd0d922334462859511053fde1ac8ff5860e3fce7ed87809fe30dcc7f7c35705ce3fb63bf8feb8ffe1d8a7f4c6cd0d9210f430c4fe780fe01c27f2c6cf0d9615ac2b6896e91b323642b388d69fc70dcc1734fe182fa04127efc515060e3f763d88fdb90021dc239fc73f02c93f6628a8fc902cd3f5e3f6873e9fab1b547e9c7b30a2924be36686cb125e255c2ec89589fa3110c30c4fcf8ad615b45314fcd9f7a3f2e28a8fc98e7e3f1e3f687b29f8b04947e1c73d1f8320043964fbf8b822f1a7dec1af02cd3eee0d781249f732e2c0998b509f6f06bc5c54fb585ae0b4c09381569f6714442878309068d) (ReplayFast.packedGroup 6 0x1c122aac6cb0d9e16342b286cd0d9228cc51a86bf0a1e0b6416982cf0aaa013c00488570b22000405687471086262422e8243219a172400582228b231b343648a330d9e28bc2988533213a27d22c6c5910a2e16323a3c6cd0d9228cc11e86cb146a17642b286bf0a1e0b641698555009e002442b80ad219a117442145558aca1b343648a330d9628d43678a2f0d7e143c28582d905a60b3c2aa8005022604240078989116202b406c85d9047a14d4421885708ba43322aac5650d9a1b2451986cb146a1b3c51785110a1e0b5c167819d212e146c29185250aaa26242ec8bcf0a6614d44fa880d1161155636686c914661b2c51a86cf145e1afc288850f05a60b3c1118093013e000c04c884314420d3442b845d0486175c2aa89f48e7300040d3473595222a3c18b8a968bef1f6c3bc45558a66433209fc19b0b1103fe009800702b5031616b82d302ae0246002815880931b2436789bd0bee269c1ee86cd137e14cc36589c1009223dc2b486bf03b616bc3eb86dd0e0e0244420824301de116405140498d9203fc39a86cf137a1b344df85f7134e14cc3a386cb13820b4c16780490bb225e406289ab0ace2f3409f8213813e088a09fc6cf0d9a04540838554818b1b2436689bf0122210412180ef0bee269c22c86cf137a031409f804d104e07844d086fd0dba1c1c052413f818a1b2436689bf0d96270402485d912f2024442082430d9e26f42fb89a70a6611641ee87470a22142c16b82cf0742069c16e80fb020e0cac448877d03be04fc371873880931b2436689bf0122210412180ff0d9e26f42fb89a70a6611641ee87470d96270435f85110a162f5431c85670ff226ac36f8779018a0cac02482dd074103163648091108217dc4d380170036431c41340918e6a1b2436789bd0d9a26fc2fb89a70a6611643a386cb13821afc16b82cf136a1e3c8548097012225e4429827b047a18e406287f3034e1b6c07d82128f1f1cd436486cd137e1b2c4e085d90f1e25e24dac0ff0e6a1b2436789bd0d9a26fc3a386cb1382143c28582d905a623dc2b48bd50bb225e404b842b000e02b207fc0ff0a3a1b3436785f70a951e3e04b90a8809300d436486cf137a1b344df85f7134e14cc22c83dd0d7e090c31c87f50dba031407786fd10a6012441381e100f9031601a86c90d9e26f436689bf0bee269c29984590d96270435f90cd018a159c413804d135503fe2e4873508021b2436789bd0d9a26fc2fb89a70a6611643a386cb138214442858bcd0ad2159c47b89ab0f1e0e8401a804d00aa209c42980c5048208f44488979020e03fa3c7c73508461b2436789bd0d9a26fc2fb89a70a662bda39ac6c90d9e26f436689bf0bee269c29987470d9627044da85d70e6a00444498afb11ee1e3c2b48bcc8e6b1b2c36489c10d9a26fc4da85d70d9e26f42fb89a70e8e1444285873513560e84857878f14f62f52857c50b0a221d1c36486cb13821b3c4de85f7134e1cd44d583a10d9a26fc2998bcd14f715a402988f68e6b159c16f8b9c8bef1d1c36486cd137e1b3c4de86cb138214442878735002e17dc4d58567215e26d42eb8bd521aa29ec1a650d58d9a1b2c29485eca15f1b2436789bd0d9627042fb89ab0ace1cd400b87470a220b6416b90af21aa022c56188270072026c42950d5801242be36486cf137a1b2c4e085f71356159c3a38af88bef1cd400b87470d9e1b34288850f0a1617dc85782e907420d342a6851d21a7002421550af8d921b3c4de85f711221cd400b86cb1382143c16990af0ad223dc86388270032434a857c6cb0d92270436689bf136a175c36789bd0bee224429a8747179a2f543c7c51d21a917de39a80170a22143c2fb853105da0d322fbc5f70e8e1e3c5ea85110a162f342a390d505d242bc1d050d58d9a1b2c2f650af8e8e17dc4d9c00915f11e3e3a386c90d9a26fc36589c10a22143c28585c90bae26d4174842b00120e822fbc7470d921b3c4de86cb13821444285856911ee17dc02983a0818b1b2c36489c1050212cc07886cd137e1afc31c80c50fe517de36486cb1382435436689bf0d7e0b7417489b50bae115425585f70a6218e43f986db0f1e102a2fbc6cb0d92270417489b50d9a26fc2eb82eb0d9e26f439a80170ad223dc16b82d302b6041c2fb85a5179d1cd63a386c90d9a26fc36789bd0d962704288850f05ae0b4c39a85310a6a22444d98a99069a056c2b485670a5a23dc4d5810705d225e42fb85d9153526ce36486cf137a1b344df87350a6a00ac44847358e8e1b2436789bd0d962704288850b136615a42b388f71356435439a90af074200d40268055104e214c07881e109660a044d086fb018b1b6c38780c4a1ab1b2436689bf0a1e0b4c12190d521a741ac42047358d921b344df89b50d9627042eb8735152e2a6c53dc51d0bd91cd636486cd137e26d422a86cb1382175c35f86390ff21b7c39a87f50dba1bf436789bd1366159c4d5856911ee1d1c288850b05ae0b3c86989a10742069c175834301f62f3c09f85f7020e22424d0c035009a209c07889a093671d1c36486cd137e1b3c4de86cb13821afc54c8bcd067a0d0c86989b30fae1b743fa90d514f626d42eb84550c7129ee36486cd137e1d1c54c90d5179a0cf41a18b9d17560c542008a7b089e436e18290d985ca435e7f5876ea1ab090412188910062)) (q (ReplayFast.packedGroup 6 0x152a4ffc1af151926065c181af16e1085e54d8319173d024e287851100220d2410b80930d9a1b2437f8a1313fe28cc5e785d9013e2602519c0110a1e1b2428883490dfe1b3450982d705a628cc4df49bd8a6e26f24fac31b07522a4a455cba907522ee2421c5d9047a1a3427986388d1b17643464735847a18e210bc6cd0d96148c85e86cd0d921444287834913ea1bfc10b8a128dff210c39a8b9506362e6a10bc9f501260b5c16986ff042e056a37fc6c90a1e14441a489ff083a27d44df8bc281271b3436584010022024c2eb800320fa143c28883490d9e1b2416b82d315362e7c5d68319141e003c83088ab0dfe056a830c6cf0d9a04bc29a8553179d297e36686cb20f926fe36786c9137e14cc52f49bf8d9e1b244df8a0e936b0b5c169908a909714d44da40938022024c00186c90d9a212c288850f05b20b5c1a48a130012022c41a801b0e6a1bfe28d874481271b3436490610bba024c4ce46df8dbe1bfa3cec6e30f39418600884010126418283ec5230bd9418636686cb0d92144428785f1173e2eb4001834915360c64509471990221c62488c0010691108e21180031221413e0538591018d1fae40087eaa01b1b34364861a842f1b3436582170a5617ba421c7350642210a4fac51d0e89244680689f48eb31b3c36586c90eb22444536500d8a3a1b3436585ef013e17b253dc2d7059e069c3ac88b094e3040c510c20d0bdd1b4e5eb82d3058e1b4a4fac097144243444fa4a5f8a7223224fac2d705a627d4519c00f02b527d6288850f069a1b3436586c9105a27d42b38a6f142a213400fc8cf0a66007a510c6cf0d960b5c167858d0a461d1c84b8217001206724fac5110a1e0d3436686c9179a2e7454c8321137e284a4eacba106e62efa4dfc535115526f600e8a9693431b2c36486cd14de1b3c53685110a1e0d3450a853300362a5a4c4c6cd0d961b24537860314bd253e27e863921021e92488c56b125922c636586c90d9e29b428882d905ae0b3c04581a7106e24b401d856b1585215e36786cb05ae0b3c2c68523212e06723acc6cf0d921d62421c319175120b636786cd0aa61b2453588491192283c29c801f803e2a5a3acc5670ada24a23a2c6cf0d9a144428783490a95108e21190d48dbb09ec17146d785a60b3c83e82188aab0b9c13dd04f020505ae36786cd02a2153204bc74504f6155436486cb146a1b3c51786cd0a160b6416b82cf02d6025c0d389110ad22b0c54c800301b2215c01b882d004a009c2a9409782d61d14298827b0aaa1b343648a330d9628d43678a2f0d7e143c16c82d3006a00040048097153229c405685691086244422e8243008a18e441687fd03c20f8403e81878dc61c0a0b5c5550d921b2c51a86cf145e26f4004816b105a0114488856915f105ae36686c914660b6416980170a1e26f400480ad1086090c22e80ef001a00d43a289a1116214c42aa86cb146a1b3c51781e107c2006c4fa8547030e24440278857050205ac4c481db216d05ae167855505ae09ec0cf87450a621b243668a330d7e0b4c11185c90c7214643fa816b02da1b744a789d50eb20a6415f41878d7e15a40c385af173a1f5c17186dd0ed61fd436b86390e4e176408149bd802e0b4c16b827b0d92268445881550aaa1b2c51a86cf145e144428582d9059e069c0458911105a15a48568ac3006e01dc42b8adf01ae07040b780af00d9268600b827b0aaa1b243658a350d9e28bc288850f05b20b5c16982cf1342069c0458911105a15a400c8b5f1586210c07e8037015a262404c885693431b343648a33048204bc00b87450a6209ec3658a350d9e28bc35f850f05b20b4c1678009015a210c2a6845d003214744168223008a010c4c4891110ae17642b490cc8e8b1d1413d855513420b3c16b8009034d26d600c8a968e8b1b343648a330d9e28bc3a2827b0aaa268416782d7034e26ae16989a78002056a4d0c27b0aaa1b243668a330d9628d43678a2f05ae0b4c4888569179a14cc29a89f5116225e6015815a84f7002c13d48f79fba14523a2c8b10a6a2bda0edc6cd0d9617ba0c3c1db0ad209fc0c385af20c21d1213dc6cd0d9228cc3678a2f04f614d445881090d921b3451986cf145e09ec29989f50a6a22c4413882d0aaa1b2c51a850b05b20b3c4888569158600dc42b800f01b1209e28882d905ae00bc045427b84f6209a448c6cb0d92089c5ef88538cea21061358b02904f209c36785210d9a153213dc6c904f604344c447638a421b3c36681470a991b4e3688b7a84f71b34365820d104e14842f788270d9a1b2451986cb146a176436785210a9a09ec0a385150b8a406c5ed46d1845e0a7e113804884f71ec436987710e5a1ebc36887630d9a1b2451986cb146a176453e827b104e14843678a2f0a220b6416b854d0a9604bc0a98147062a022c5be882d0242048c0f082e3053e2e7c18283311759209e2aa86cd0d9228cc3658a350d9e28bc5e685691222209c2958115179e17644c44827859e155416b86c90d9e28bc3658a35179a15a448881a3104e2f3c33f8bd30abe1b2c364867504d62cf2413c6cb0d9a17bc10b8af6901b145480683548f1f0b8c82781008e8f1b3436585230bdd025e36686c914661b2c51a82d3059e17242ec85d713122884111809d012e215c42180ed09660a04063845d0486029c2c8c70f1016) (ReplayFast.packedGroup 6 0x78407882f1009601643668a6f0d7e143c163834910c2285429986ff219e1d8c3ee81c90f5625d4380898120c20c6403d42f1803e1b2c36486cd14de0b64288850f05ae0b4c1678007001a004c008808b044602b441b899f109a2bec54285db00360bc452c461d80560d2a178c2f1142916be0e08174842f1b3c366813d8662431a025c04b1599016e0ce839d0b19012e10b82d90a1e0b4c384804b067a02ac36586c9109a1b24365851105ae0b6410b870900960cf404488370a0a0b4c16380e710de016c02e8975149e0c248548989150e270400c8233024e233a026c01f21c22bea025c703009a1c2438182170d961b243668a6f011a0b6428282d705a60b1c0258535119e056c017883701ce21bc02d805d12ea293c7da83090c39012e38486cb0d920b6428782d30096213400180aa80971b2c36486cd14de11742d78017009604f22d7c7030d961b243668a6f011a0b6428882d705a602240ad9014827b1b2c36486cd14de090c00f8bcf0e062d7453c8315042e023435f8a97014e438c199870b17361eac3fd87370fba18dc2d785bd0efa145408c87b70f5e04f43cf87ff0ed61c84171856b02011c26551808d0d961b243668a6f142a14cc3848a9700062bda384c08d0d961b2450a83dd0d9a29bc22c821705fa14cc194877b0f561fec381801f0d9e1afc16982cf0a96147c384822321c21cd44cf47098d9a085c36586c90622023450a83dd14de116417e853306521de43ed8709003e0b64287850505a60b1c073886f01d62b2c21e8003153602ac54e884d0c52029a565c00315292a8e36586c9142a0b64288850f05ae0b4c00b8089106e006c055884c937b156c458c527205d1df656e86cb0d920b5c163877c8e07003c381477d96f206dc85b47038d961b2416c851105ae1c0c41b800501111c0e002800b0e05085e10b86c90d96144416b82d9217a022441b877d0022003c430c5110d961b2428589bd0e8a146c1d088b114691df610b86c90d96144416b82d9217a022441b870395462a1403b8aca842f002410b44f987522b6210bd0bd042d13d638187610ef9085e00f86cb0d921444287800d00160d2487082171429013600f86cb0d920b4c1678afb04462bac108899e8097005c36586c90d9a29bc04682d90a220b5c27c84f507c20f6441b8a35010e00bc016804d009600d4467884d125a2184120827d209d438e04686cb0d92077c0f088cf005e20da870c01f0d961b243668a6f0a1e142c16982cf044610ac86fc99f0bb6296285ec00315d142de0e68974a15f2a4403b8ab8933707841f08078803f0b4c3ac801f059e044c005899aa1531b343648618a02b20dc42588ce90bf0034045401f8a56147400f85290eb21b2c36482d90a160b3c42f901501b224b451a9031007a218200fc6cb0d921b34537808d05ae0b4c84e90b700022854426815b003d18764e0861d1311429e28e8518937b023436586c90a22143c16b82d302b60d2c46789bd14291d660048112884705f45ae41138d9a1b2c08987590846405429490bca0631b3c36590a9012d1d660898759202a1b3429486cb05ee17b23acc6cf0d96025c2c6875915f14056288850b073a0e842ac883294db14a480a498993122c92535c4010bd9044e42f82d7059e044c211800f034e15f428c411390be29ac08981da94d7217c507c2d3059e266a494c2f70741232642f816d0a31227e2d28b3c90bf0b5c167852b0a46069a371c6e30e3d2126596825d169520ce36786cb105b148c2c4475b8d9e1b2c291855b0b1112ce29a82410eb616ba06bc08d0d9a1b244f68535113d0276294851881332de41138bd0811b1b3c364850b05b20b3c41684b310be0364001809d105a02640468ac4813320b436486cf0966217c167850b05b2036436686cb0132026c2f8408d811a1b24367851105ae0b64416808b1066027428582cf0966217c06b80d90a1e2a6c03b8ae121a2212400d8a0f00220e741d083490ab20eec1b580b100dd023636486cf0a220b5c16c882d011620cc04e850b059e12cc42f80d90a1e0b4c2118a9b011a232400c90ae811b0b3c416850b05b21b2436784b310be0364211809d12520234507409d859e20b428582d90d921b3c259885f01b21b2c53686cd14d6175c2ec809c811b1b24367851105ae0b64416808b1066142c16784b310be036454d801b011a2122494c6c90d9e144416b82d9105a022c4198929059e142c259885f01b2143c8188011001e0d340ce8547212d40c6285882d059e0b6436486cf0966217c06c82d7214d24a604b882d0d9e1b2c36489290b1a1d6481850a98b1a1d64561459188aa03b412180a70b22030a387c50f0a0a0c3c22146db833a1622259d0a90db61c3c36486cf0d9629b414084b321bb03b406150a98d921b3c07686cd14d61c14854884908ba090c05150a9a1520b5c16982cf058e41e60019078a09f03bc82750158d9a1b2c80a50d58fee1c1a866c51105b20b5c0348088933708640ed482da16e1b3c36486cb14da1b3453582d705a60b3c0058009000208644cd85d915f6076c28e909d02b620b210bc2171759431e28f854a94ab1c1c3fb86fc813b295404e899aa16f0b5c16982cf058e000483c50afa0d62122845c1d50b5d3ede4c09061062e3edc5bc506196e606bc5c240938d9e1b34288850f00220d240498a338a36))) (q (q (ReplayFast.packedGroup 6 0x182636686c90c12401c02446098bfe18244d8511f909a228a88ec2cf058e19d4339849504d924de36786c9126d446e36686cb1422193c502511984d619d288bc5a5175544268848acaa22b189430748a38d9e228c88a85390a6a27da88ac6cf0d9a291c29b89f8a2271ec4888c5c10a29443e09a8122a21b124c1b5510b90022962884c5ff1361441e288850b116206441d050bd8d961b244edc4910ce51fbe3e787ee900b1f3c40249d98d9e1b3443e89570a6a255245cc6cd0d9221340db8b7916fe2e04355808d149a14d445c4895948a23342c98894935b26b452049418a22143c176834690f31b3443c48a38d9e1b3445148bf892e19ca45bc6cd217a1dd244aca450d9a1b2c45b8651112a14d44ec48838d9a22fa43cc9db1282220c2998878917f22f4452c8bf0a662292882c6cf0d9625542b4895896df06dc0da8b6ea2070c1c880cfdb0e7943fe0be8164a1fb19fc00c50fb875e0ec45d250f98cfe2eb287bc373201d43d616c850f05a6000c0548032a1e71b3c04b859513dd43c602281a6a1630414390c51521621c82827c2c705a608bc584904ea1df1aac5e550ed96120122533c7250201230e36686c9011a299c29a88c292cb259457250eb8d9e1b2c0468a630ca2278245bc8b70a6e27ea3cdc5d7117511e623c86b70f361eac40b4a3f8b7e19fc28a866520be1eca3b5c6cf0d921daa51cc6cb0d9228fc520864f147143a63f687cca1cf1ffc3908100a1cb170c3558802925314442858928a1c73f043b250e18d5601227eac567012d298685982e69007199c7ea8802917b1b3c3668a0314c214e445e49db8d9e1b344ed50df800a1bfa3dcc7b9219f171c28a50c78266040285ec535139142de16382d3045e2d1458490b700910a7e16382d3045e2ed45d7829f16e542de3558b4aa09f222c58e4a3d949a255c4a9c595148d1c2636786c90e12254a4d6c9ad0c0228f281dcbb91156412a817d01f177d2c268178b08948b233436786cd137e19443ba89e70a72271a4dfc6cf0d9a1b2c52248cd8d9a1b2404689bf119a14dc50950318a1e1414223487f8d9e1b3443f49418a6a14dc4a049db92da220429c893e934b124c1ff4965858e0b4c1178ad115c60a7e355829e92c71aac5a2487f92ca21fc29a89629347213436786c913ae16544ed49358d9e1b2449a89379276164c49b47b58f6a1452445c6cf0d9a222c81d89a30a6a2692817c2271649222e36786cd111a223c299888aa02b40a4091500980260672368cb9105ae0b1c16982cf0da22bba7eec9370ca225ba4adc6cb0d92256c4ac88b58ca2193c82548a3916622d429988a2919b1b3436489bf1199259e0d78b80927b1aac2d046038d9a1b2430149318d9e1b344ab89550a6624f2384ca410b2a28ea301c7090c0618042ff89308c071b2436687090092180c4b34aeb8f0216843e5c8010f95026616982c7045e02640244acba08a0492551c50f0a0a111c1ff4a8797b62f245368ba0950b089c2e28a7ba0520492537c7b90a2929663d88514949f1b3c36686cb0ada15ac522ca69118e14e45064a358a22143c1a38a15800e0d2a4e9c65d0cae006232ac65b0caa00624e7c3a9175527061b683569343213436488d90ca229124cfc6cb012e274c32789ce93130dcc59748d591ae164c46a49338d92246436789130b2a2352496c1b502c5241e0da8166919f0c5c171486f8b2a2862430cac906f22f62426c5990b2e023241bca6d17b91fd61bc877c8fa328a4513856912111e7628a8fdd06051df604b86cf0d9628643bcc593120e15a450e476b927a27f42ca89f6847f18945c740a781da08fc05345e98bd2146239bc09b0522036239ac59f06aa1c7e3c287d08e17137c35e4709926640244b247078b3a14d430646db852a1a921f0c3eb096e144a1c1c0f701cd036607a80d8803f092400f42f188c2138c1f2851284ef0b7c1eb8382818703b413b80c28157037423d879d0e3d01ee22880a2809b03c401c84b1018d012e20e83fc803f119405440198032000c00c82f1003e2bec00290e080331b2436582d905a6143c055884d00f61fdc383851105ae013404588370d9a29bc22e824301e2012c4678019014d012e36486cb0a220b5c16c804d011620dc17882d30a1e02ac42689a100961b3453786bf08ba090c298807b0fee1fd431b85f90c721b6c1f082d705a60b1c0aa870383821bf6118812c87c3007c36586c90d9a29bc086901721bd01ee36486cb0a220b5c16c804d011620dc17889a10a6202341f081e101e2012c02c86bf0a161bf43eb807b219e00642b288cf074228d4381810914f51b6e36d804d85e2002c004804c8db70bc400f86cb0d920b5c16786db000a000c0ce90e1125a2d94562817b171d1c060d78b788db70bc436586c90d9a29bc04686cf05b2144428782d7059e022c41b86db146a1c0c0d1819d0e02149c1a68587142a15642998bb917360dd456047038d921b2c51a892d007640c2380c5310d921b2c36d8a350a220b5c16c808b106e03c4178804b00b2023436786bf059e0b1c2b2858d0a36433c0ce85870fba1d8c2ac87ab03921c044ba899b13020dd45c381af16e91b6e28882d705b2022c178804b0d961b3c287850b059e0b1c1ce83a10ab21c0c1dd807103920c3c1a6851b0ec61b6a381c565011a1b24365851105ae0b64045883707c2) (ReplayFast.packedGroup 6 0x3f7a396c0190d9a1b2430d82250a2a1ec43d988010fda1cb43e38125035216540b881770ae105ae3818bb516360a7c04c86cd0d92186c36786cb0a22141416982cf078220bc3b18b57130e145c2ad854d02d61d148088bab024e2eb410d885f042219fc56c90fb131d261e381882f01321d8c5ab8ba5176a1b2c288850b05a60b3c8538519175a086c28d851f216e08445d5839b172a0dcc4c34aa386e60b8a381cb1b013214442858505059e0b1c3818561214e1464290851b0a3e20bc4c183c9221a0d9c13883a100a605ca4c1c5610a1e142c16b82cf058e07042d7817104e2069c249800908560ff2381c6cd053e1b2458d861b013242a421686cf0a2214141e0882f0ec61c0c28b854d02d61d14808812710be44c4183877110021ec4867911117b9217e16c851105ae217c0384703853e20bc04c87630a2214141e090a9085a429c28c851b0a3e1c0c898830713061dc440087b1219d20de20082e4905f406c14f470385ae0b3c0e0817121e201c214fcb1b053e157c84c429f9636026436786cb0d920b64288850505ae0a7c38183c9106e2b645da8baf0d56006485b816b0e8a02245368bad0cfe2eac2ad8587204a0e6487d90af105d20de41b8561154520de04c829f15462c6c28285110e060f241b382d70ec620dc16782c7221a09c40b990f980a6069a3a2c16b0e892a8e16982c704622a8a4c1c2cf05a6086c285851107360b5c1638bc116d22e8c5ee8bd904220dcc4c14aa38a0a144438183c91636143c22391310c122f7c5df85c7226d1c0e381829f95460a7a85bc51b0a3a43e45d54aa3a2162c6c5518493216d442e28285110782143c8854aa395462c6a885c447058e0b4c1178b251612182402483a920cf1aac5e050078d961b243394ff38abe44a27efc9990b26263a4a9c373172920de36786cd0a22143c28d838d0a9605ac1a4409981322c423d7c72102011c263d7851481331b3436485110a0a02643848619085a254c2af855b0ac20f0480d8fdf22620c1c3b888010f021ec48678bd917820d5428a83730b8220dc5d14fdf85b2144416b82d3038204a4038802502b6002c04549538e12026436686c90c3210b436582d90a221414163895313ae19cc80d826b08e6124407283c1135a44c48334acd86b22ef24d6c1c100e5254e04c87090d9a1b2430c842d203623244a98bd315ba258e2e3889092a7141428887090132406c46483c90a321b343648619085a186c16782c712a644341b38271200e05d4093889512c6228a4a9d131060e1dc440087810f6244e45e083550a2a17045ee8a6d0a462e8c1b98bd891931464287850b05ae0b4c16782c7038216bc0b8812904e2042c0ad8025000e0004001806d119210ac05a83fc91230ec47ef47099fa2026636586c90e1215844a989db12a61c2444880991702442c5a549538e1215844a9836b11222f2c24b8b3a92c70ec457249538a0a14441e487031fe51c2644880990d961b2428885050782258c4d6870322622b342af85190ce611cc24a89530e1210b423990679fee2cd24a9cbd1177e0d643c08ffd100217043b8901d150d1c261fd9121167a182436786cd114644bc0938709126217fc4a94acd97be2f042e28a399ffa0d642398a3907fd26b644886cb0d922f2c2af9119112214145e5855f0d961b24285849b0ce5258e36586c916fe2dd45c083a90abe1714458c67308e64012304c6090d9a1b244d648918a22141416782c70c962c6c44885611162442c138817502e607041e4836712c60b5c167838d071e419c0d349638a1e14441a38b1d12c60ec4566496392c644be36686c9011a293429989fc9163158404c85110a1e0b5c1698b7916fe1aac04685a516f622c40ab88cd068e1494812489181322c6c2888505078244bc3819131112210b489cc5c71fbd224604c8b1b0a2214141e0912f0e0644c444885c705a60b1c1188609177e44de7fe913586b2290623983fe91231b2452086ab11222efa899c55b033205ca898d0fb07522b6a897c6cd0d9214442878b7916fe2dd435583a9011a2934312853316fa27f45368346a21715842888505221a1c0c1e44a39885a3f7a448ca39060e11cc44850e185b2141416b82d3058e07040b8810b01ca056c012806c8e070b4c16387029fe702645bb48919fe60d62429c1c10259026636586c90132145c870889110a62ed2448c11920362242884c5cb0ba6265a4d7c50f0a0a110a448d0e10132145c08c82d3058e08bc58d909917be22442e289af221210b4885912ea2130ffc2498b02935f012436786cd0a2214141e08bc1135e4284884512f8ee21cb4183884d0249436686c8302a25b435c17150e18232406c870512b8a6e1dd2870c119058e0b4c1178b0921c22c9204cc11920360262894cb03224f09ac4ebc6cb0d9219d2369c08d0d9e1b2c4eb409982321b3c36685110a0a0b4c16385190abe156c2b09127078208bc3698bc117be428404c8227135e4422369c5190ab6046404c86ab1649026604680990b4a1b4a4ebc9d70ca229224d0c9d31341449e5d78ba9176a445c892c6ab011922fe36586c9117d3f4636686c90a1e14147e851238ce62e02565c6cd0d92186c30c8225085a2b2a37cc7550df141a683481248def1e7c37b51218a22143c1778346a00f144428782eb068d24d64d1893493632e145c583171705)) (q (ReplayFast.packedGroup 6 0x3abe1bc800d19852d8e6428b631d5e3c62789c1631e0f1b643e94eaf875245047898fd30f060d541bc8eae96c7321428a8729234a3f4c7eb8c85228629643dd8c85229a3c1c0d48129025e3c9c216913516c53c9e8a383111e4e0c548af514d990a1454394914d234b3c4c867d0cf2281453664281af1f96450e0b1913583023abe0068cc8990b4694642919b226a3f4c3c1817d0f7a3f5c0b1859706e606bc28a873f1e663abc1d483ff085a450a89acfd30f0605f43de8fd702c6165c1b981af226a38ba642d1a5190a3f4c3c187bd0a2a1cfc0be8fd702c62db40be859706f206bc8a691a987520d6423983ff234f10b48a84c85a34a3f4c3c1817d0f7a3f5c0b1859706f206bc642913596c610b489a8312990b00340088c84a34b3f4c0be8fd702c606bc8cd8e34a34710047f149b186e626c28d0c3fd07f610cc8b8519fa2e2144c21c83fea33b0abc0e5519b82fa2db28ccc4e50d79465e33d867305121a9a8cac127131d464e1258644a3230d648c7c47307f9463620a83fca31745c41fe46d58daa1c928c4c2250c1945e61b99178a30f06a4092518587fa0bec23989c097cf04d40038be6a3070dcc8c0cfd30a2a1e0c394917f86ae45f62399178a2f710b4182517987fa10041735177866a0ce48b883ff07fa10e420a85128157133c05549b1a28214541d18729136145d624a83fca2e7105c1fe47ff862a1ffa520c42d14813abe24a8eaea2e312042448512a2df19e435382c10d7945b620983fca2d710641fd5135874644d28b4c315061d459e5518e1aa2cb0ea440651618a96400e1f385b49e5b18948014b639fa629647eb87830f7a1fac0b181650352095c09682250c221aa42cc859522c20d625b0cf2d16c22d8c09d516388c611128b0c4730cee19f42b8515f8b4a14fa8aec14b02511bde37b8740a2b7188c2a64b6d9fa62db438451598b4a296428a8fd30f961e147eb87bd0b3a0d5c0b3856f0d5211cc12b867d0ced04ee52c8fd30f761f2c7eb87bd0275455e36c8162a2ab090c15f5153865a0c3a316c331061d0c9e2b7859d0cfa1aa433b42999fa63f5c8154279826204020bfc8f722a104ee2d28279053205e40bf837702750a660d986b50b3909e62d2816502c615c42b98299035612bc13c813b86de0afc3d3862d0bee14ec29e813b064d45461d48306a29f0ea4180459786aa165c2b9514d801a33328a5cfc302c545260d68124a28f0cc4188514591ee0c128a1d141060e3cca8a0c373101944fe2a7854b04a644f62318644a277084408251398a3e146289bcfed06a903360668014a22304c4813510b835a058a867c3a3218b0c3c18a8aa2a15f0894097812aa1570c8461950a98c4a178a7fac3ab1fea0d52849c247046109a61318268a1170de4406426984d20b6a842c4c5052a0362841c37920c301dc01f502582fa3f7a801c60f044a04ac09785410a7a0c542b587ff8ffe0c3a7efc13902013f1e112812c9f6f04bc0804fad885a2e161d1831296db3f5c8098842959b04bc09449b1861e0c54171498f825a04ac0d4812f131d26b618a899b87460c3a4c7c163130f40cc08049838e4e1d0442148d9a0060d5245fc7670f7a15d242fc6d9108704040b1882f825e06a409448118c4a202e52c87eb0c1d200633e85a30add1ffe1d183548fef032405e47ed86f20d52259c3ab060d02ae07580aa83bf077c25947e581da1d4a060c0ed01811f8604c8fb68b2312b42c847db8d8a210a361c6c321891f3e04c89b08f9b02645c440a788ae029a03dc0ef00f509de25482768d1b1b1434647ab813241823cfc6c72115024e04980188ef71b348494761848e420a31cc6c50c7118de36286368c671b1431940c781da031a35bc6c10d6d18d6362863480fb03c403e407981e201e2051c0ef0145029607780a48d171b0c34547178ec21c5a3aac7ab0ef51d463aa87508de31d5437846eb8eaa1baa377c79f0ddd1ba63cf86e88f171f6c3c547958fee1e523c8c7f70f211e6640587988f13202c3c4479790221e5a3e3c7cf0fc91ef63f687c68f7720043de46e790021b9a3dbc7ff0fc11eb63ff87ba8a2b1edc28a44fd8f5a13f23d3c7a709f91e963d284fc8f471e8c27e47a18f4213f223cc6c3099a193c252847881bb03ac06e40df81d6037a39bc55d117d0e0e2738382809f013c39b470b8d921c2a36dc6cb0db51ece078899a8187129c06147b1801642aa3b8c6cb16d916e642688d8811703e4045408581f20212044c0f90111035607a80d4810f03e404340e781e6039a072c0f301c916de36785b88b6b1b3c2db40f78d9e16d2056c0f7015902a607b80a88ebf156481246a78d961a9a324c6cd0c911af636486bc8c8f1b3432346458d9a1912321c6cd0c851aee36486ba8d731b2435c46a58d961a92351c6cb0d451a8636586a08d3f1b2c34f401f81ee007a396c09917090afe15f84fd210a1d7a381c2bf0ec21d7a1e5c13302450f1603f806c85b317142e38fac853f14547e387cc82d70f2c28183c481332c4458d816b0d920a7c2af86cb0ce6124404c85110a0a0f0480d82c721520b644eb826b01ca26b423990a7085a44c4183877110021e043d885150b822b320b5cb1b053e026436786cb0a22141416982cf0e062ed40b58561214e14645d685210a36147c85b85bf16ae2eac00c872d16e6086c4c182110792) (q (ReplayFast.packedGroup 6 0x1dac426893f0b26250a32bc0991fa614547eb872902c62e0c3e782e28bfb1d7c2ac80990d9e1b3436585110a1e0b5c167851b0a9616242c3854d06920e540a9819c87030e8c3af855901321b3c36586c905ae0b3c1c08657025e21ec2938523095e06742c6835b0ce617f455c8b570e5a2eb457d8bb48bfb17f45e98b8b15822d7457d8bce8bfb0b5c16982cf058e26ac5bc85fd15652de62fe8b83173e2e8c57dc17b0b7e1eba4d5c2d705a60b3c1638b530bfb0c5c36686c905c61d947ed87bb060215042168619135617f485a49ab85c61db481c8b6717b642d42e7810290f71d7c32b855901321b3c36582d7059e16242c38395021206723e9d14b02411d7e292875e8caf0e0404c81290fa62bec4d58b8b17521c0432b887a9357143c28883470d9e21e446687e1135525d618b8b7892d7435c18147d381321564288850f068e1f4c1c0812907462bec8798b8b17521c0432b47d38d9e1b2c16b82cf0b1a161c29387890339195e5c583a30ab21b2c364835b0ce62b2c5e98bd10d5624f44ba896b0fa6195c36c8166a1e7143c2888347013221e43f089810f562de6896830295f704a42878511068e0e042ac86cf0d961b245b88b7916e621e4466831721e616541ad8a03137e193c8914a978a4e14624ffc879026a27fa4d5c595114d0e0628285110792156404c86cf0d96143c16b82cf06da16342c385270a4a06741a38381095e1e26094881b00021e2240dcb4f16ba2d440d788788f131e2454b813315151e26098813916f10e0604c86cf0d960db42c6856505ae0b3c1a785590b0e149c0ce84af008a00d42878511068e01641c086fb80021bfa257c2d713550e0636786cb114e22a440d83d9095e1ecc1c087890df52a6e5e781391536000c57d51438ab20d9a862c51b21813de636786cb06da163416b82cf006a0dd40ce8b9f0a4a425a79cc4b509393cde0f485b49e6b119c22f830a9a7f455c040800b001e34fc0d78fd31fae058c0c08c889a7f455c7174c518b4a15cc56bc7bd1fa52b561d781b5199d166656a8ad70a25165e312853c864f02048ab85970a4216640a38b61035231441b98fd30a2a3f5c3c187bd21d21ca40b3835704ae11cc19385a305c633ae18a854e98a32d840d48ccf075231447b44ccf9fa63f5c3c190e9228531460a3812b044a2d840d485210aca3f4c52c8fd70f0643a48a687eb02c6060431583a300160c3c1898c6d066a10b40de860f0b6a456a622c07300de2afe0f3808a8b3302047e985151fae1ca42cc914107460ea455f81af02c60604862800b19c92afe8628f368b333f4c7eb808122ae3cd40d781630302002c66e4597a2ae2afc622837322820ea42cb9159199d165e8a083a907460dcc52c87eb0a2a1ca47e9914d0f7a1e0c0d485970302333c5a685991aae31446724ccf99d63e22622d1571cad2afe8ab85150e523f4c8a687bd0f063f5c0408f7922820e8c622816303022afa622c373035206bc2cb8d3f1e7206045a68c45199d3de628a872901023de479a81af22b20de455f45998b3206a47e3517f87520d528bcc4e90781459e3c28354a2c31bc43c35157802602023abc68b10121d5a8a6d0e90f063f5c1d781b5228718ac0b151358802463a867c40107f53cb6216840107f13c9e24a83fe9e130e8c1834f0386e645fa757c0e500e533ae28a8729219e3de255fc00b000a33ac5f58b4d19b92af655f8abd05b534ce31285408bc318942f0415986660562665d05d08f5330e0bb816498a33f9c6284c8587560d52622cfe718892f9e18c8c3896c70f9c1874b61828e04a25a6c32115452aa67f58fe28d6700341cf413b862a10b418840e9a2ae1e1a040c0e90a2a1ca47e9878301022d8c642813b06aa0d5c1d4847322f23c4209dcb4d01d33f4c87487831fae020464280e902c6060409d862b86aa15ac2cf40e99fa61ef43c18081190a18ac1aa859707520604074462b86f2145439f8fd30f0602045b18c85001a46a4663413b875203a60068cc6810302046428fd30a2a1e0c3948aa906aa0e8c187831522cd02066428fd31fae1e0c3598163030202041aa9159074618b45f340819fa63f5c3598163030229643f587bb21d21e0c16e808105fa2d8c642856b0b3e16741d183ad0d8218b41878313062a0cbc196842d17ce14ec796862b16c204ec536841901d2462a359ca590fd63f4c3c18081035204b411286b306aa16661d18599062610b430846b38bf22d8c0408fd30f0606a4094812d025e29643dd90e905ba0bf4642856506f2330c29885a522be14f418a84590c4a0c3c1d183590b3611cc35983fd08322d82661cbe70a3e0cc48a3862d230a103420c830923262f9c28f814b22c12f9e0068cca81032d8c6428fd30a2a29647eb87830f7a43a439487eb01022f9c1aa8357074611cc661816704ae0c9c2c98d3307fe10b411386109a6743147814cc39fa61e0c1ab84730a2a1ca40d791791e052f9e0408b4d990a2aa61b98e1a810329647e08fd30f0632140408aa906aa45641d1862d1e12089c0924aa99fa63f5c0408163030243a42b5859f0b3a0e8c1d686c1169a18b4642800d199632140068aa905ba29643dd82fd027618ac5f3853c969b321475740819fa61ef43c18b63190a06a40d781b51a662d3c5a68eaf06aa0d5c2cb83a308e606041fe8cc3082610340388081233d) (ReplayFast.packedGroup 6 0x14862834c908b2bfc3558afc8fb72f4c3558bd08dd72e445c586ab0ec61b42369ca590f7615021c0c09921f62112195c32b0a361b3c366854b062a0e0428885050782026436582d7059e1bac3ed86d30ec606742c687dd06da23543f0c3a90fc123563968b5702f62ae23f0d04706a91f7e5c98b8f0b7e1e72369c32b0a361b3c366854b07021f6c3ef83430dd6153409783150a2214141e0809911aa1f843698911035e2c2a488c6cf0d960b5c16982cf058e2bbc5578a8b06061dbc3b986e51fae1e0c010835506b20db401d84730b0e05942ab89a117011b4e3f0832b0a361b3c366854b062a153409786eb0fb60e043ef834311aa0264288850507820b5c16982cf058e40fc577895b0da62e023f0c32b0a361b3c366854b062a153409786eb0fb60e043ef834311aa144428283c10f561b4c3f048d58d9e1b2c42683a90e5a2dcc5488ab902421cc439786e90f0a3f5c010816302ce05dc01d858906ae155c4e990a089f30ebc27c484596de40fa404c1b5035e2b423f0c72d0f56256c5da47df8d9a1b3c28d854d0a960264288850f0692054c02d47db8dd61b34367832b0a361534097854b062a0e0428885050782026436587db0fbe054c7f383431012226409087e10e621cac3968b9515b22d5c394901321f60b94538912d12b625644ab85d717b92026195851b0d9e1b342a5854d0fb61f7c288850507020f047f386eb01320b5c16982cf058e2dcc57783a915a206d44ad912d17011f7e36786cb0a22143c16b82d3069205541cc819b0b191f6e195851b10111bae36686cf0656146c2a6812f0a960c54288850507020f0404c82d7059e2e945c387db0fbe0674422884d036a2b6c7f38071152601d401083030dd61dda422c2cf01320e0419587db05ae1f7c0ce8ba50a36144428283c10fc22dd4404c00d0e891f8636686cf0a9a0b5c1698119207e05547f391308fbf0e0419587db16b202645c386cd0d9e146c2a585110a0a0f04365850f0b1a1f740bd8abb073224423eec6cf0d9223523edc099170e2e9436686cf0a361534097854b062a1b2c288850f0ec6054c5ba8349035e0484398872f0e7e3f5c182842d0c3a163417483fb176d18760bb816286571f84292851901320cac1c08b870a2214141e082cf058e155c3ed857d0c3a2de40af826f134518761c080990656155c5e08b871772144428283c10d9e1b2c30e876b126226ac299808d22ae25ba30ec3810a2214141e0832b0fb61f74287861c8fbb2ee44a0887a8fb702643f087db0d9e1b2c16b82cf201216323edc00d0fc11f5e1b6858c8fab11cc12b867686571f841c085110a0a0f04287832b142a1daa3cfc14502511b4e288850507020f0429280990d9e1b2c2ab912d0b0e162404e8b8f073241ec497432b8fc214941c085110a0a0f0404c831523160ea419589311716256c8968bd28657462c1d487e105ba14442828381078202648d58b8b0e0204a419591a90da50cae04c8b8b035606cc53c85b90aca1b3436486bf0a1e0b4c1ee85950f3e29343ee87df0faa1f5c22c87551012420419587db002e264404989b5015a2464422827f04861c0a369cbd3059e0b1c36951ab8a2214141c083c10b72462c1d483150fc2026443d831b225e16548d491ab235b19343279004a3571b3c16b82cf17262a7c0da81af15ca2e047f38145159206745b5817b122546a6292875ca33f17642ff8bdaa3170c543f085250a2214141c083c11752462c498912f0b2a1d7404c82cf058e2ed4369c26f0da5462e39686cf0d9621344d58533011a25bc8968bb522af19343288fd8a25b1b3c36585570b0e16241b68177233e058a4d5c84d0d9e1b34364896d0b2625ca3f0c5110a0a0e041e0850f068e1dac3f088db97722e9418b8b968fc3143c28883470a0a0e041e0876b0f9e1bfc36786cd0d96236c1b6858d02ee44b41d487e1173626ac1ba8bd321e6155c7f385872316148c0b1895912ae2f3c8a6cfd70b963f4a3f0c50f0a220d1c282838107821dac37f809910f624c43f0914d231544b62878511068e14141c083c10ed61bfc5d48b9522ae24c41ba83af21e63f9c56c48db8a1e14441a3850507020f043b587cf0dfe1b2c364912d22b6155c46d8fe72316467c8d2c16704ae19d28cfc6cb0d921d043c2918f86ae11cc339518b8a1e14441a3850507020f043b587cf0a1606d48ab8599062e2b7246dc5110a0a0e041e086cf0d96142c1ce88db230b149c2c3515b976a2e8c18b8bd2a25b143c28883470a0a0e041e0876b0f9e1bfc367850b225a26ac8ab895b075e2b647f3839d012e164c4a451578a1e14441a3850507020f045d4887b0ed61f3c37f8099036a1f8456c914d828a45324d5c50f0a220d1c282838107821dac3e786ff01320ea418b895b0e0226ac0da814515ba45367f3805aa25b143c2888347172a2e6c1d48931225e0d542dc91238f0619347e946538ca6196400c4a6b94d60b92538c6cd0d9629c202dc6cf0d96144428582d7059e016a1c0c75f0bfa0e0449f852715f6236e167809905ae06742878511068e1b3c364876b0f9e43cc88f817b11ab2de446a88daa23f0b5c16982cf058e2d745a9831716ad43ce16b82d3059e0b1c5608ab9062e2aca5bcc84d0d9e1b24489859512312bee2ac839506cd26ae09487e0927f156428c487ba23e21e23b5c6cf0d92))))) (q (q (q (ReplayFast.packedGroup 6 0x18944d5825b07762b3c0da8167127a095c33a8b68917324fc0224885865601142ac8a97117105660228559065626f428c81710b060da40ac888511932d9c45ccfe916b52216239817504ae22148728b6a910b255c2488b3a90f72e8443ccfe917311ee62de911484e3143c28583f70849056602285590a3205c42c1836902ea0b3c16381590922124c1384159808a156428c851b178605c40bb8159020204bc099812916ed056681c81590f722f2a0acc9571675011619580450ab614640d5851b137a056416982d70252056c2888505110a255c43c83c710f521e616982d702b6232443c488582521464288850510f643841e3487f9fd208c243dc02b061d06ae2ad819902e105660ac8045137a0cac2ad85190a360b5c16981570a461494288850503560f1c58182d3058e255c43d822d201921ee45c896483571b3c36686cb0d920b4c16782c70356186410d822f161201242ca89b7137625dc8cf89b88f932a445ee41ab85ae144428282c7035621ec045806d01ca0b5c288808b00da05d416981570a1e142c16780af04361f2483584250142005243dc1ab05ae0b4c0ab87c910f3000c57a47c99fd2413a0d5c5110a1e0d34184802700e1056619580450ab6146429185250a3626f428882d702b205c40bb8583033206ac1d1807112760c3a0d5c2d705a6055c36686cb03562ee45cd8bcf15820dd4406894d0b96252a0d5c6cd0d9221e44ec83150612186443f81ab0f922efc5ba8bbd0c4a04cc7fc47c98f92404c43d90c716e11f263e487090b42181443ec5c117b521ee8098feb02020b8c0998375155d06ae16b82d3059e0b1c5a98b5916ca2aac5b383750b7a20320acc2d705a6055c2888505078e0c3c18a815916b22b3c5ae83af13b105660ac825b0d9606ac4ec895917362f3c2eb85cb0c4d06ae0d5813316ea0ebc56841ab97720ebc56e41598d9e1b2444288810b2621f2022c5110a1e141416b82d302b228f44ae89a715160554862834d008a0f1c43d8bc2808b056436486cb0356155c33a86730a1614144d3849b016a011403649a78d921b2c0d58557223925760d5855702b228f402d82d705a604a428c851b134d06ae0ac8a3d03560cac36786cd05ae0b4c5d18bc117262dac56c851b2182152c19e815512ba29fc2de8bdd1796402c57f4ad9947a06ac5b58b9306561b3c36686c905ae0b4c5e98ad91702055c0d7813310f222047fc88850b262764184861910fe17fc5ef4ad9947a0b5c16981291516056a548c5bd12b92a2e0ac8a3d0002016a53fc129025e1b3c36585150e122db4394901302ee040c538858d17ba0db440682e70bb626aa51ec1ab02b20cac36786cb0a4e14642ab8ba317822e4c4da851514de1ca43998a7f17a628f40948145153e0c84171836d06ea16340cd8ac8947b06ac29385190aae2e4c51e8fd7170206bc0b181770f6129fe8608763025e2e04526c1af024128f60d5832b0a4e14642ab8fd3136b17144ae49a19fae1e0c0b38991909a0d624c3c98702c9259e3eb816292b71b3c3658fdc8faf05dc3eb40458a220b5c022805b000a022a022c6cf0d96011246ac6cf0d961444287850b073a016c46a858c9277009c0454045808a011c2c64937816e010c03646d18a962e2a314c4010c4f42cc17241ab8c960b4c16381ab0c4e244437e86d08c4f06ac19586039fd22e220d5c64b059e0b1c13781ab12762efc2e3825d0c0624da2d5cfe50e8106ae2fc82d3058e08c42fc86ab025a43b20acc2c705a6256c2fc8231025a256c0d585c30c5217e419585250a321aac3688159109a06bc31341ab92b617e431485250a32155c0d5812d0b5625445ee804914da24c20d5c5250a32155c11281ab12c32f745368bca8357256c2fc81aa92b70cac29285190aae256c4aecbdf1fd22f2a4adc5250a32155c16782c704de24ec2e38bbf172209744ad8225025a2dfc0d78937926e11da4adc93b05ba06ac543493b86563fa458d46298656149428c8557059e0b1c1378217171618a4341cbd10d033fa45e146298656085c5e9825d0b8e2ee436486ab1276180e42684768b571b34364861b065604b429285190aae18942de89ab0356189c52c825b025a085c16b82d30b56180c18488790026055a2d5c7eb0f7616ac08d860b02761502313c55705ae0b4c16782c717022dd423b8aee8b572444355896684b726ac36786cd0d9228f20d5c32b0a4a14642ab82170356096c5df83d91781096e29285190aae1b3c36582d705a60b3c163825b17be16f43128a6f135640e4406836d0b1a001c0bb8a9f1fbe004c5b4425b8d9e1b2c2df83d914fe2e4453786d908ee21344d583ad02ce18c4317825b0b5619442d6c59312dd16ae35f808d003216b42d586810d060afa23bc5150f0a29bc36c86cf0d9620341ac836d13a6330c2c643d98b7e1894355860d03671fbc3da41ab8d7e29e45dc8b8b17a22f4c2e186ab0f6a023400c87ef0d021a0c30686110c52189c2168b850b863f4c87485150f0a20341ac893d07b211dc0d981ab057d250e108820a81ff0b5c16980fe82b3085c36686c912e6023416b82d30a6a14cc44281591285255e135817492a32e041138bde92831b3c364896112ba164c4a84827877601c4413830e926343bc5e4489985ae0b4c16782c711322024577492f971e06d4570491197261aac5c848d58212) (ReplayFast.packedGroup 6 0xb8c1b683750b1a06645634a0795b21f3209fc6cf0d96149c09f49cb804e1b3c36585110a160e748c2805a935711dc314c02715e60024007805a88ef009c3e685250c5225dc188830f074626ac2df86cd0d9211dc56849c18d9e1b2c16b82cf0b1a004c006819c935716fc32586cd0d961b242858505170e2e443128fd31422284c3c1911b0c9e0d4c24c83f706da0bea4bbc525165d1f362988027140e2ef45ed85c30fbe272c5c78a6f1fa61c2481c87831fd61f344bb8b9f0a4a270484b49778d9e1b2c171836d153625dc2c647cd8ab6011436786cb08e61f340b48bc70b1a16241b6852507fa26ac5cf4a078c960b3c1638b45140e09bc3e64a078c522db42918b4506221b3436585ed07ee29b432586c91412281c3268a7f12212db631483110a1e141422247cd93a61b2c36487cc968b148c597c55b0a31271636586c9138a28243288a0695b7156c54b49cb96ca26f45c747cd939a193c4e54629813218a436686c90f9a2b6c32b8b9095b718a43e68ad98b7e009c36686c90fbe2b4632b8bbe8f9b0b7401387cd15161f7c567cbbd14da2eda545c5c3150d1f7e28a8a6f0f0a1b6441347cd81322e3c3afca6d0f9918a604c875f0fbe170c53f8b83171e148c36686cb0c5217b253fc027008a06a4384851514de3fac3c286d9104e2e5c5de861d0d9e1b2c2c68a5f06da26ae20082e0904f01140d486cf0d96058c0b3817713a627042c647df8132009c02281a9177e2e443ef84770caa194c82547df804e40ba3afc099004e16fc3af8bbf1722407c23b475f8d9a1b2432bc6250d56284a2fec2d7058e0722013c65714fe156441380270bfa1d7c4d587df0132143c288834722b617043848feb151618945ef85150e7e2ed455bc6cd0d9245ec30c4a8b859e0b1c13786cd139221245e5849306560da253fc559104e009c85e8a8b14fd1cde16782c70e6d2a2e2de8fd1179129fe2ac90bd004e026402281a90d961b2433a82571fb22e223efcbd3217a2f0a39bc9d70e6e09b232bc8270b7e1d7c01385fd0ab201140d486cf0d961f7c29385870b120db40bb86568fbf209c2df89ab0ebe009c2fe804503521b3c36587df0b1a0db41ca8a7f0e123fac17190f3223e05ec32b4a7f8f9e42d23efc8270b7e192c3af80270bfa02642e4804505ae0b3c0ce8afb074629fc39687cf0fbd29fe0bb8a3d83523f224ecc3170f3926ae3af80270132209c02281a90d9e1b2c5c189ab0b1a05dc51e8ba30b7e3f224d5c9ab0ebe2d5401385fd01322e0c4138559008a06a41b68395156e05ec53f89d9174529fe2df8656804f1d7c0138b990ebe009c53f8ba3104e16fc02281a91fd22e84355893f0a362e6c3128a590f961fac49e8fad0c1528f63af8a3c94ff1d7c0138a3d8ab227668038497165d009e2ac88270b82009c1878367062a0db485a4027904e276449f85270b82009c0bb8709202644ec5ad40278ab2011441389d9127e149c01385c10d9e1b2c2c6817306b6095c80383a303521b343648a3d0c3608944a1c7b50e9e250c5ad4a3d9fa643a45e5893d179127660138a7f008a156441381a9147a276253fc6cf0d9606641ca858c947b170414f83bb074642f47f48505058e039c51e8b45127a2d2a51ec50b059e124c05c83fd013603624edcb67127a2daa4ecc559217a209c1878367221a0c541b682e30e522d2c4ddc5bf0a29009e49f85270a3601142ac875f03521444287850505ae0b1c0e583bb15f60c3c1b38315069a0db417187671fae26ec88680e5004e01ba4ddc2d705a60b3c1638b5b157a2e244dcc17b02c526de85c82e29357156454b49738f1e2d9a413c827117201144b989ab0b8e0e8c0d48fd321d224f444249ab92e60e8c3af882711722e7c2fe8bad179e0c5c2e3879c934f1cfc181497782ee04024b9c827117215643af8b9f06ce0db44b9830f062a0b8c39485150b8622164428bda92e7209c45c875f173e01140d480990bfa2eb45c78bcf062e0b8c3b387291fae145432a816692cb08c4095495f8d562b1a413c8271173156444cc5230a31209e2ac8bdd217a2f1a195c36d05c5056602286cf0d961b242c681690ce9011636586c9065601142ac81591172209c2918b8f110a2f6c44c8fd31fae43a44af83bb12ca24bc8d28bdc92bf209c0ac88b90a462e3c0228559152e2d9416b82cf15f606744af8ac492cb0e8c1dd892f1279226636586c90b862f744ed8bc6910b3fa45e348278656209c2e08159110a180c5c84885910a22644aec211216124ee0948b7e913322141958045104e1b3c36582d705a60b3c163817702f616341ca8ac71fd22af2413c5bd02b2011419587090f6a1eb43f7893b104e189412d83bb113204b40948225025e18342ca8596904f22e428d8159008a0cac5c581b50e022b7409483bb15f6209a49dc8b90b7a22147e990e914de1b6428d80450ab22a5c0ac82d7059e24ec5c5895d15f60674560895f82f61f724aec6cb0d920e8c49e91a517a524ee2de88851fa643a453786d90bf2056402286cf0d9a1b2c36486251356096c4b9893d127624440b1817702f616341ca8ac892771b2c3668971110a1724022875f0ab21b3c364850f0a1619cc248835b084a16344af81770bba42c2442c8b90a360cac0228559152e056436586c905ae0b4c16782c716a222145b385bd14de3f4c36c90e916ba)) (q (ReplayFast.packedGroup 6 0x3483d402b805601240088af68093035c3d787c10fae0e8c024830e8faf1f5c013802b0f5e2ee406b8b8b0f822f3c34180e88faf009c01587af1772035c5c587d70ece2e6c36686cb0a4629aa3ebc04503521b3c3658fd70f06058c3eb83548d0716f434147c1804e144428283c10f8122562de80e88f8300ac3d788950f82148c5e78ba90a1e14441a386cd0d9627e44fd85cb0f39225601388aa8f8300ac06b87af1716009c5dc804503521b3c36587c1104f162446185868f83143c28887af068e00ac06b8b8b004e2ee402281a90d961b24282855707822f4c4fe88b513f5066e0138bb9008a06a40bb819b02c62b043a0837522cd1ebe06b804505ae0b1c28d87af0e8a07223d7c7af06da1b34367851b0a9a011406b82ed024e1d8c01386cb0d921f045cb8b8316aa263c0bb85890aae186c5d188a915161f7a3e0c6cd0d9e146c2a6804505da049c3b1812f004e1b2c36487c102ee16242ab861b112a0b8c3b3876d0e523f5c3c1903914e2227446a882713762e3a46acbbf177a22de2de8514913b2f745488514912b009c16b82d3059e0b1c5a88b5916d22d9c2e187de8f8301140d487c120a2058a3e0c78f16a11ebe36686cf0a36153402280d705da049c3b1812f0d961b242c6858702ee155c30d88950f8222745c887af16a12276013889d177e2d643d7c5bd0f5d227602281a905ae0b4c16782c702c61cec809810116d222745b348a9804e2e5c5c18ba1174622762de87de912b035c28d86cb0d9a0bb43b187470bda027c50747c1971e263c5b240d7804e1b3c36585110a16156c06b851b0f82162206bc75b0056035c5e7475b8ab6009c36786cb0a22142c291875b0f83161c0cc839c81af00ac5cd849b05c63fac06b8bd10b7a1c2224dc02717721b3c365836d06ea16340cc8ac081af00ac34080988057009c02286cd0d9214c401580d70132156c4de8fe904da401c24d861b1f6a1f02444c9bd0132009c02285110a0a0b5c169815702b6070419986568937009c01580d701323fa402286c90d9a186430d851105a60b1c11685310a0a07041e3889d0e1d09b604c8fe90a16141424c91270935035e015888904da275c0228895201a2ca406b812720352256015888904da275c2988027008a1b3436586c90a22143c285850509323fa454b861b1f6a146429289cb068e002400088cd112a22dc5c98b51151a194409c88a8916f097457f48958d9e22dc4e3426d8d961b2416782c704de09b433984951635223e093861a911300ac2988027008a1b3436485110a16141416b82cf058e155c30d81c9024e09bc59480d709323fa41e08a35112921f62988027008a1b3436586c90a22143c28282d7059e0b1c291900d0c3217b444c85570392049c137883301ae2f045e58fe914da0d1c1e090a1114520ce285850507ee12623e0c0d71795195e1e3830e8c3b42cc17045fd8e86048223bc7330f8103a602281a90d9e1b2c537880d0db2259a015c02b0d9a1b2c0748bdf179611dc5ee852314da2e8c2f6840105ca1ca42e2851488ef00ac0748bdf0c3a01140d486cf0d9616f431285fd17263f4c52c8fd70f761fac0b185410a7605dc097858d06da203423b8593231117f601580e9137a2dac5ef86250b9214c436682d705a60b3c163821b042217f45c0895102ae08bc099888e8bfb1b3436789970d92267401380450a2214140e083c70b262632074c61d0a621b3416b82d3059e195c43e8bc901d22f1c3128833171202644de85fd16b6086c108897f06662a540ad8139111120ce2ab804503521b2c3648fd31fae4692074c557008a06a436786cb0d92148c41985870cea19cc0bb816906da11cc5c480e906ad21f62ab90988caf155c2e2889910f91876013802b1782155c84c8bb68bfb155c01385110a1614140ac9007073a126c195c26b226500ae195802b0bfa187412b82dd13563f2c82b80448c3b0b744d580270c3a1f7c5df86250d56195a461c36d02ee230607483548c3b0b744d58027008a06a453787df0db22ef430e8856912f18945de48578d9e1b2c2c682e914bd195e36686c904ba27b22fec02b0bfa0caa06bc89701ad17f60ae853100910bb62fe80448093009c84e88d480570cac29880270a22143c28582d3058e195c4de889d22660bb41a6839d000600ac024885715e6225c23985c71fa61e0c118895f02562c241ab83751ef20f645d0404985a60b1c02442ed8a4a0bb484b40d781ae274c461489d8ab6009c02286cf0d961444287850b02d216342c482eb069a00041ce4049846201240958b08912f1b3c36686cb112e274c32789e913d614d444e48978d9643ac4e485351182194444b49c98d9a1b2c532865113c526ae2df8a8a8caf0cac32585311722195c5c78911213a044a3e6c75f068d195e2e186ab0c4a01143da8a590fde1eec3068541044a04bc23bc2d7058e04ac0e4432b8c961b3436487cd0b7e0cac2ad89ab0fbe2e44488862514250cae23b87cd0b7e009c02286cf0d9a1b2c3648a070cae2e5c5df8b870c4a28445098651139214540b487290656163232bc4770f9a1b343648a090cae2e82504ca0708ee0b5c16982cf058e28244e5800915d928263e685bf0b92011436786cd0d961b2416982cf137a28243128a11142614543288729139205a42c6821b06da25fc2ee82e094131b3c36585150e52) (q (ReplayFast.packedGroup 6 0x1b2c01e84d5015e0dcc0248a21177902be04691ad172d012637d85310c0600ec2b68539011e023401e86ad13aa19fc32686cd0d96143c285837311b62ef48588fe916b217b40078426807b1bec2988603007615b429c808f015e09f422c83d70d0a1afc3d1803d0fb2012213eca7506e629da057c9891669023e01386cf112603fc43b40498c960c5430186fb011a00ec32786850d0e14e4024867f0a621b34365808f06e6236c5de85ed10660c42047c08d0d9e1b3436586c9172e2e7c1bc85ed018e20cc30c88590bfe2752024c5310d9e220c42d80ff018e0dfc1bc8b96807b1bec01d868508b21afc1eb86e10a7215b433f8603011a193c32583150a621b3c287850b0a0a00f40248499110603fc4ea85ff088a296a024c03b0df615b4301808d0c9e1b3c28580490166247c02783fc809314e437d803b0cfe180c046864f0ca2192c18a85310d9e1b34365877521d603fc4ea85ff13be20cc2f689dd05be2e7a01ec7fb0c96009c28585050bf218d4121823d007a012424c403d8d9e0b4c1678883123e211c4ca808f213500ee37d8603011a192c18a85310d9e1b3436586c90d7e142c28289bf14d2116401d849914c6194c4e984cd16761c244f487c30ade15c41eb84a301fe1d6c01e885d015e21b43878618807b03b413e803d0ea51c3e35f85110a0a03ac15287a10e32037c02c83c70e1d1d6e36786cb0a0a02343668a690a1e27542ff844514b9016e37184fc8077180c2988315137e016c36586cf011a009c288850b05ae0b4c3ad815b001604241cf895f011600ea3adc6cb0d9e023401385110a160b5c1678001004a00140d3839f12be00ee4188927007628b237dc6030c96009c5e2912500922f5a314c6ab01d118264d08fd28c070c5429986030c11182e013831706362e740038a988c13009c32590888c07169404c8027062210b41ce8a590fd615f407445899fd22f122bec6ab0c150e7601385c301d32f147f48bd680b7192c01380499fd2026484440458f6e1c22015c107033d009e36786cb0a22142c022802700560c54024805b177203a42ad857d1782180c2c38589033205a41ce8889119a04fc52286512255180e015802700b601245dc8525172e0c84549800315e515f6074855b225103a602d802701d22f042ab906f00b618a224dc321073103a607480270092016c5dc85c30b7e2efc43e8bbc81d33f4c7eb80e88733000454940e9804e016c5c380450352035e12e816681271b2c364857c80b7024c06b83a3008a06a402d82dd0a4a03a44e0836d073214642ab849b0c12180c46083550f0e1b640b3865516d605ec56446039726180c4d5460980b603a44e0836d0126035c1d1880c8937004c02d4159a0920d52074c97700b7024c02d89bd0a22035c0138505078e01140e080e909360564581449b80560b5c16982cf058e2d4c190849a82b3024c02d855b0eb600ac18a89bd00920b5c169851101ae009c28283c7008a07040ab80e9119a04fc30481a902b229bc5b8873305d9182636586c90c9a44643e4449b80920b5c169815700560c5402280d70a22009c28283c700d243d45444159808a024c02d851101ae009c28283c703820124074802b137a0b5c1698157027e0c54466855b07461b3c3658fd30f060d541ac836d06ea193c2c6815903322b22176c133024103a63ad809301ae0e8c0248b9b179e126c341880c80b700ac013804905ae0b4c074805b000200240ad8af705da051404980d7074600ac02281a90d961b240cd8a9f0aae15f6339867508e6095c825419b86422c3a074c09301ae0e8c02480050f62042407482ed1716066c5cd42ed8126035c1d1802b062a01140d488cd027e22d40a2cb8306422a3209fc3150d9a1b2c4df85370a66232a074c13f0aae024c06b83a301d22e4a09fc13f139503a64da80e881af45a40154093809200ac04c80930a2e149437f80011395024e02281a901261cb406b912d1769035e049872d0fbe01245d480990b7e170c5d6887d175d024e1d4804503521b3c3658145104e0b5c04c804900560b3c049857d13821bfc000904c8127155c0a2809301ae009c02281a90d9e1b2c288850b0b1a0db446083550f021e1c3e586d902ce1bec1ce860902f6004c17646fb809200ac1cc86fa8c130124015831515822b24897865b01d10bb62ab804900560c5402281a90d9a1b245ae89db111e228a0a2c09301ae0264024802b062a01140d486cf0d9a1b2c16b82cf0f9e2e2c4e0839906360db454688a3225e051439a819d0a661624525880d0aae19345c940d7804e144428283c081270264176404980560c5436786cd146500ae02286cf0d960b5c16782c70092149401582170132024c2c48587073206743b181c8812700ac02485250d9e1b342a583430a9a009c10b8099008a1b2416b82c70aae0724093861b01ae2efc5e086ab01262bca06bc6cd0d921b3c02485250056153402282d7042e026416381c9024e186c16e80d7135618243ef874787521cb2304c6cd0d921b3c02485250056153402282d7042e026416381c9024e186c16e80d71356009c288850507821d1c30480e917211d1e36686c90c3640c206bc6cd0d921b3c02485250056153402282d7042e026416381c9024e186c2ab80d717262f745ef90a11129035e024802b042e026429286cf0d9a152c2a688570e8e) (ReplayFast.packedGroup 6 0xb4c0ab90f504fa0c5401e830f005200ec01382d7059e01a403f81a702e2001c2af803717b100f613e83150a22141432b40378052057400f853105ae0b4c0ab85390a66009c36785110a160e6c05788ac805314cc00f853105ae0b4c0ab85390d9e0b3c013819f10ee04fc13f808d062a144428582c70392220440d90a30546073c0be8a4f115a1b5c539803d027e1294299808d099a14e422c86cf0d7e2a3419182bf21a2090c41c4025804e0b5c16982cf058e2f645b4817d1725007e13e8533011a00f426684590a720c5429880270d9e1afc288850505ae0b4c167830f003e0094014815b033e04fc0948877094a433437e881d006a03c41ef81d909fa061c03c8059078d00a601481a9004a09f418a830f074600ec013803717b22f044da8ccf172500de365803d08e61b2433b8257005209f418a830f003e06a401283a30a6600dc0098144806f059c39e87cb0b3d00a6012801f04fa0c5418783a3004e144428282d7058e04a41e38029021a002c009808b03b601b480b80e522ea3efc5db819b101a2a641bc8a808053009c8444025803e09f418a830f0a6614c401d82d705a6182c094815b004e1b3c288850b05ae0b3c0058109001e0e7c045817101b2157c5e088611592215448580371051007e13e8315061e00ec01382d705a60b3c1638005003e182c09682250002000c0d3817102de157c12b8231141e3fa45ee87c91285007e00f8533000a00f40148129059e0b5c013819f011a133422c86cf0d961afc28580010006009406c86fd1046249c46b883f10a203c41ef81d3094a0a8c1218281057d00a62998539000a0b3c16b8027033e007c046803d099a116401d86cf0d961afc288850b00020e7c37e892710ee20fc48584a5024e03bc1eb86e111ea205c15086010d6d007e00f802902551bf685686fd16a2060455646fd82fa0614558460b8a2214140e083c6803f0c5413e83110006007a11fc23f0d0d09f629886cd0d92143c282827d0c32182c2218a6d21be4042305c08f0c16144428283c10a7214cc29886cf177a2eb418b83a9173e03fc45946fb835224bc7f3839e8c172c442888505007a0f0404c85390a6614c418d860b02f11b5e000839e8c17009c36786cb05ae0b3c30586d706a2292445985d90ada262c01589128daf1b3c1d48a188c170db41d486cf0d9629242e5880c896714c401d915b176a0c6c0038a9e84fb00ec298827d22b62f7c312896084fb1b2c01e84730d9219dc12b8533011a1b3436b86250c0217ec13e8bad0bde08345378751041509f6299808d0dae17fc31285110a0a0f0404c85310d9e143c13e87cf170e2e3c1d48a6d088228ea13ec31b062e14cc04685fb0bfe144428283c10d9600f423986c90cee095c298850f0a1629bc52c86d91fb6182c0bc84b3010205940b38013030206a437f85991fce43ca0bcc8db000e2a4a01ec533011a00f42fd827d02f21b5e81e8bae82f309f4298853900760c5436686c90c3205e48ad8685106603fc44141798d921b3430c861b05ae0b4c16782c702f241e400f41798a2209f428285310a6614e401e86d707821b2436686190c3602342fd817908b200ec18a86cf0d960b1c37d888314c6211c52187610b96090c26a89690c6a0a8c3f8880f0d6d1bee04c8315004e1b3c36686cb05ae0b3c1fb84950d0a17b43e786ff000a067c88f817d124e172c59f46d78d921b3430c89af04fb14cc046803d0bf609f4359cbbf0d5b3fa45db427d807a14cc04685fb007609f43438fe917963fa483b8b888d0f2f7c83b8b9084fb00f4299808d0bf605e401d831504fa2f7c343830f07460d643c386d90d961b2416982c70d5a19dc12b8167035206bc37e8b7e8d5b143c282831107ee1112343c08d0bf6009c36786cd0d96144428586850bda0e6c4ea8bdb0b9628b213ec03d0d9a1b2c7f4827d0bda3efa13ecfe90a1e142c13e8589002210922c4c6cd0d96027c2f7427d8d9a3fa4365850f0a1610a42f7850f0a163fa421380130dad05e60138bd70b12023a01ec027007a2eec18a808f0a2a1e144cd8358811f009c3058baa807b14cc0468459062a14c436786cb0d7e1444287850b0a0a0b5c16982cf058e00f44df87090a2a1f0c3c2856f0ae20f5c07f827d015e05e40c0808f06e60ddc55983590746135427e8187061e1bfc5ca8017208201f42cc807f1061023e2988315137e03fc36786cb14c6236c5cb82df14a60c441fb8bb6807b14e42998531007a15b404780af0c062e5c190837f1526000455d460394de145436c87851322058a057c03b015e05b65e08373174502be057837320ee2e0a057d077170d00f68078533062a009c288850b007a0e6c3428acf0d9a1b242e486250bb22efc30c8bb70d9e0b4c16783f7083608744ca403d8a7214cc18a85310d9e1b343658a27115a03fc46d8311176e3fa41fb85ed112e2efa01dc6cd0d96192c301808d0df600ec327864d0cfe00f4057816d0d0e403c2f68bbc8d0f1b3c288850b004e0e6c3848feb144e023436686c9080220cc30c8a230bfe0b9c5d0416d82da29b48078bb68d0b009c288850b0d660bea0b6d00f177902be01386cf0d9a14442858a2b00930e7c006839a807b1bec01d8603011a194432586cf0d9a15b401e89e7124a0b3c163851902da09ba01ec5310c0600ec37d856d0a72023c33f808d0d9a)))) (q (q (ReplayFast.packedGroup 6 0x172c2ec8a371fa6262c89090e91146423c08781a9033e14bc3ee82f50ada2862074c0270b7a03a20c3c6cd0d962de448a81631fae3f4c2e5891682371eec8af4107804e144428582d7059e068c1cf8933220a1fd40da8ab0811f0ebc406403b8b7e3f4c8078fd713a6059a01bd14d02c500ae01b808f007600a401385110a1614141e0802b073e041c0a283791571041e04c82d7059e009c0d185310d9e144428783a90efa061c083834a80570034015410786ee0dbc01386cf0d9a1b2c35f82d7059e16941d4808d148e2924318862f0ada176434485cb1226262c7e98a59033e041c8748fdb1166423c8a781d10546046c2698a73057d051601386cf0d9a1b2c3969117145628b450c867f0b9621348ac90a0806f00ec0478037013214c401386cf0a22143c2858505175a05141a581d9078216941d48a190df61cd20ecc5310a22143c0a2834b0076026401b8b8f175a023c36786cb0a0a0f042d283a9149215b408d8f13211d051601b803b011e00a40a28bac830f16941d489f6805700ec0478037005214c401386cf0a22143c285839b068e0764216802b173e0dcc2d289ee8057144428580270736143c298834701321b34364802b06e6061c5c1822f0b7a18644ea422f8d961b247e986031fae11cc0b2825713a619dc0b641d98052023c288850b004e0e6c2878531068e00dc01d809903b200ac1b98b951706061c2e0822e830f1b3c3658186845f29643018fdb06a20c02015c0270d9e1b3436582d7059e27bc4f989f102f2176429a8901005625f20ecc50f0a2214c41a38099004e0b5c1678b9f06e605e4480819f0016068a047c0370052009c5ea808f004e2eac182819b9fb6444a047c50f0a2214c40478347004e00dc5ea803b00521b343648505085a18645eb86250b7a29643dd8541139e04bc1e088a2811f009c01b8bd500521704047842d15f22f1407fc41b07f5023e0139145175500de013808f006e402c57c408f807602640148531004e1b3c36686cb0a22143c28582d7059e023c07f875f07362e0c1a3837313de27c44808535033e228408385ee81ff023c29885110a1e1f34047803b013200a40cd868505ee14c40bc80ff149d066e01385110a160e6c5c1813f86e605e2047c0290a62009c36786cb0a22143c285808f027e29b41cd834702f2061e2b5856d141905e636786cb13de15a44f9413f805200ec04786cd0d9617b429886cf0d96144428785050782169409f8a4913ee15b41a382e9143104fe1d48ba6811f023c01485110a0a0f0404c85310a22143c7e98fd702c606a408d834b0ed5023e366803b013200a429886c90a22143c282808f068e0d2c1e085a5011a046c0b1873d0f761f2c29d908f0bf6407c09f86188237009c16b82cf03522de40cf81a30f3e3f9c404408f82f21b24366802901321b2c2f7808f02362ebc30c803b0b4a009c36785110a1604fc1cd8b9506e627ba0bcc0290076051636785110a0a16941d483c113ed00ae01588a0827f29b44d7411b804e1b3c36686cb0a22143c28585050bf218142fd8a0114162844220856714da0e6c4f8408f804e1b2416b82cf119a00ac482403b80762efc2e28ba500762efc52c8fdb0f76009c5dd80290b4a023429d85ff060900ee5d28029156e1dbc7ed8feb14b21b3436486190d96143c28284430b822ef453685ed106e2e5a014c0290132007c18a80270d9e1b3436485110a1e142c28282d7058e0f0412d81c90076186430d808f024e1694451844302360ea409f839b172a0dcc515413f8d0a106c578411b8052141401d86c90d9a026416b82c7003e14441e0825b0392186c18a8127114614c446d8ba5000e27d201dc029003e144428283c1007614c408d8ba5063605e208dc25b0352026401386cf0d9a1b2c08d89cf203e0ea42d2872d14d217147e991591fae15b40b1411b84b606a401386cf0d9a291c2d28b8d17ae171401e403b896600a601d802916510426288850506220c3c21683c70f720894429402982120244014801f062a41dc08d86cd0d963efc2f6858915e9046e2d2899b1fa629643c190e90f76423c29e81a9025e04a408d812f035214c40d78fb9000a27fa08dc35522820de44c0800d155d04260148bb6815f04a45ba4029a0ee024400f8315005202bc062c2d705a60b3c16385a513363f4c52c90e90f761fac188908f0a7a10b40d4812f0c1e04a408d8b7515de450469f40af8122169404890771fd22e440148a590f763f4c874801f062a14f4097899b211e06a40d7893a805341dc7f480290b8a2e42014c0290b823fa45df8091003e0c5401386cf0d9a14442858bdb150e02bc536837302120e6c04b8595145500a62de8091062a02bc09f8315012202bc29880c5005204b209fcfe905a60b1c4668607111604a411941098d9e1b34365897112da159c2b4830f07462302057c6cd0d961b240d48311061e0e8c057816702c6095c0c0817d0cee0fdc2f68b6500162b12057c73d0f96423a048c027164100f636586c914de145436c878502ce1f541ac4037804e2f12014c2d3058e21fa00fc029003e14cc29c86cd0d920b4c16390190a621b3c16b82d3058e08bc5848091111900a600f85330a6214e401d86cf0a220b5c1698157005200f4057803721a220e483b8a9f00362074006808a815f009c83b8bd8807b0c5400f853105ae) (ReplayFast.packedGroup 6 0x6ce49e85c3053d04562e181b30af902be0138b210a22014428590730a4214ac29686cf0d9a075c5cb8bbd1772169423c84b30ada02bc2e585d3124a04544cb44b397722ef436786cd0d9614442878a69137e18943598346815f01442968b970a22142c839852b177a14845dc85a508f20dfc55d85170d9e1b3436586c90ada19fc5e086730cea095c259892503223f4c5c38fd702c206a40d780ae896701442908bb90a562ef429686cf0d9a1b2431285d90bae2efc30c82711326045448d44798d9e1b342118a2b115a172c2eb85390c39075e28880510a1641cc290852b0a5a145c36786cd0d961b240eb8bcf17360dcc04b84b30d0611e45e886ab17a619cc29d8a2d145611042ff8271144514ee36486cb0a2e19cc23985930a6f3ff41a944b38a22014428590730a4214ac5e786cd0d9614141e088ab143a0d5450d87850b96145223cc5210d01075e295852d00a21b3c36686cb0b4a075c1b98b9f028a11e4534862510f2275223cc2d305ae0b1c1b9852d059e0de4559852b173e014428b86cf0d9a1b2c364856d0cfe05b4339847310f227542de86250c0624940c88b8283af1694046851100a2142c83985210a5614b436786cd0d921afc2878423145622b4120853913de0d1c23c8a7d094a287c22a84ab03ae2f6c31a86190ff63ecc50c84d5074e1b820ebc2410d561ad42fd8c5104fe075c3ab44a5973e143c2858401084a0b847f4872917b617ec28a44798d9e1b34515850f0a16189422085cb0bae10943848fe91fd60b845d044418d9e1b3451585d7143d108e36786cd0d9628b4457853514610dde29b81008647009c2118bcc85eb2f5c0be8b66857f05cc1b4825708e6199210dc5db04362662151c0190d9e1b2c2d6895885432f0c28e8bc684e71ef42b94223811a159c00c40db862a154a03fc70918a21f0c5e885750a3a19fc5ed405180a22c6a029d029204101460138b2100a2145c85e82cf058e014c06d82bf00fe169401380510a2e42f436582d7059e0b1c13982a116960a8c2ca82f5033e2cb459e8b2b0a3a05f41118b3e85eb14ac2908b8b179e059c2df8fca8547145c85e805100fe0a845a582c7059e09cc01386c905ae00642b4867f11fe067c2958b3e8543145c85e8051109101fe02980db00a201fc28b90bd059e0b1c17a827305420d6c424808d004e1b3c36686cb0a22143c16b82cf13d2279c4e8856d11f6067c085852d0a56148408a897b0bb22f745e786ab148a2f6c7f483468543036c17a808d054a0a8c28b90bd058e014416780db05ea09cc046807f05ae3fa41dd891103960a840da895b16950a8e1ff8517217a0b1c02882cf04e60d3c2878505088e17e4424808d0d9e1b2c4f4847913c1014e028807f0a2e009c36785110a1e142c28282d705a60b1c15180530646039c072806b0776124c14083fd05f224a4000800900160d24215851d02b61bfc3c488a68647014428b90bd059e0b1c15f86cf0d9621b416782c704e62d2c328886880a70a8c0288517217a009c36582d7059e16542d2805306462d2c596889f0a3a148459f819f165619fc0be886486470a8c2ca85a500a60bd60288517217a0b3c16382bf8926427a029c05100fe145c01385110a1e142c28282d705a60b1c07380e500d60eec249828107fa0be4494800900a60004005842b069214745c58b5d02b605f43c488708547014403f80270d921444287850b0a0a0b1c04680190ace15a404b835b0546039c1dd83fd05f224a40048053000210ac1a4851d0dfe2412151c08d0032159c04b8569004e1b2416b82cf10ce067c0d180550a4202e444f405180fe145c85e8099077601445a5802716420afc35580190cfe0a8c59142bf81323fa459240518a2e014414042a38a3a1aac04685a516390a860138adf15ca2b8c355808d0032169433f8add0a3a2b82140c49306d10146288850b004e01fc1ad83fd05ea0e8428282c701ce014405c422f82ce1bdc03142238cfe23f20ecc17d0f1d01fe28b90bd059e0b1c886807f04ae09cc832836703b2088c28b852d220d088e01382d7059e43e20ecc36d08e602647f480270a22142c16982cf06260c3c1fb82f9062a0e84004909d001614c428e82231696171c422808d0032199c0ec88070ad21ca41718b9c83b31b34364801911e624ac48e823d0d8501fe28b910d217a009c16b82cf00fe14b40ec81a702e61bf4117427d83961f7203fc517221a42f403f827d1091096e0138b8d12220a04046851d0b4a2e2a03fc505058e145c88680e5004e144428582d7126a01fc0ae81cb00de0d9c119c047074101fe49a8505058e145c88680e5004e1b3c36485110a1e142c16b825b01321cb40e58b8300de0d9c1d0807f06922a3418c8233138d09f60b9827d220e0d9a12dc30f0a22143c12d8521000a0d32140cb93122243f45c7425b8a2e3fa485e827d1722096c5c9427d8a2e009c16b82cf02e643e41b3425b8a2e4394239836a8467270c2c989cc845f0b3c16b8027033e0b1c13986cf0d92212447c88ff0b2623ea0ecc38f06cd07460138bab173a0c6454c41458b4a14442858505069e0f0401581d10752213401b90730a5a254c0a240378e5a026401386cf0d9a1b2c16b82cf033e2d5c0be8927006e24920e8c34f0056144428283c10b4a14c404c80270b921b3c36686cb05ae0b3c5248a470bae)) (q (ReplayFast.packedGroup 6 0x189446287b51ffe0bbc3f78b7502120312255c0510d590bce10d808d0a52036c01b8091015e145c36586c905e62d9417c8bdd0ce619d42398257075a12945c7817d0b560592252c6c90d96145c339805104da17145ed42f98d562212179c0af012200dc06d851f0a52086c179867f05f22a445b58fd30e1243a43d6908f03521b3c366850f0a1604a45c08133118a165c2eb85d917be22ec4438fe9013e10a21d6c6c90d96145c45843a78d9e1b3488442f98d921b2c28b867308e60d643c185c11fa50bce28b86cb0d922f3c33f868317a619d412d8841171509fe305812884b71b2436585170cea095c33984730c11086e294851f01b600dc04880510a2e1b2c36485a50ace2ee45e7867f0d062f4c33984730a6d036e06d83a3006e0bcc1874137801a2b0206dc051004e1b3c36585110a160e6c06d809704b6164c51640db843604dc1d1803701220b5c16982cf058e0dcc1bc80db1565096e048851100a2142c013839b0afa0234057821b0a5e04dc1d7884d074600dc28b86cf0d961b2416b82d3059e0b1c4568949061e0c5412d827f16a60b8c3b387290f061454326918f16d509fe28880510a16009c1cd86cf0d9a28ac046850f0a0a0b5c167813301fa0b8c2cc8b710382067c5c1827182fa242a07ec2410b921d9c39487bd0a2a15cc32685fb04fe03f44c285eb143e12ac22a868b219618d212dc51100a2142c013839b0d9e1b34515808d0a2e1b2c3648b5d17360b8c3b387290f7a14542b9864d0bf605f45e98bd1171609b4339421b8a2201442858027073604dc01b8091015e1b3c36685310a3a154c19e8315043615f428880510a16009c1cd83af074e0eb442683a305ae0b4c16782c704b62d4c5b2837305f1096e28880510a16009c1cd86cf04e2162445688bb06e6096a138c08d0a220144285802707361b3c366827106e628ac17c84a484e3145c36586c9173e19fc5d1831304e219ca2c4c0270d9e1444287850b0a0a0b5c1678589143e25041b9856d0b322a3c48d8131033e07045b845898d9e1b3435f84ab04b60dcc51584410482115453e894e86fb42043d2425b973e11042e885dd0ada42c210dc3af109a0e8c36786cd0d961444287850b0a0a0064151859314d2231c516831306e60d445aa8b9f0b322a3c531813104e22dc452981c10b9a466c5c14137874600dc04880af00a21b3c36686cb05a60b3c53b8b5904b600642c984d514d2231c187831505de2e5c09b8bb90a3a2ef41bd821b14a50dee0288b97006e143c2858401084a0b947f4872911a904de36786cb0a2201442858027073628b41bd837d0d9a29a41208531026e14bc2c484010bd60b944cc876701fa1ef42b845898b921b2c36686cf14d2006435f8a530be2115410686e109fa1fec31a85fb0d6a42c40c1870285df014428f8333177204e4549425b80a202bc5ac83a3006e024436786cd04b6147c2948bb9177a169418782ef06662a4c09c879b1189096e0488051004e1444285839b04b615f62c98fd484b701440578b59172e14442858027073600dc04886cf0d9a096c5de852f0aa60c5417c856d073211e62de86b2873329bc38490391fd604142ee82e485f31b3c3668a2b05c6172c859425b80a202bc5ac85110a16009c1cd83a301221b3c28e8bb904b615b40c288ad157604e41cc425b811a01445cb80af16b200dc01385170d961b2416b82cf04b6067c17c864d178219cc13685c5177d0be636686cb0e1242c47f5820d0be210048b482e484b7014428e8b970a22142c013839b006e0244367890b06fe2aec06dd09d061d00de04880af004e014428b86cf0d961b24288850f05ae0b3c04c819f01b619cc33a847304ae11e442684b30a7a05f412d81610e821cec7eb8785202600dc7e9857d020a174c17c8bbc8afb1b24365851701b619d412b8479109a009c028853d012202bc259817d02c23f5c33984730e821e1401b8fd3059e0b5c04c819f04b61b3c366851f0a5222ac5de85a50b96249201bc2cf05ae009c04c819f00a212cc29e817d04b621341d4835706e6159c5ca8529006e2eb229ec0990e8e2e1a259cb5907522d5a23cc0af059e0b5c0138099033e014428885050782024436786cb0a1611e448b8a490b4a15ac50e839b0a3e12ca23cc0af059e0b5c0138099033e014428885050782024428584790ada1df41cd82eb0a3e228c259c323171511e636486cb0a2e036c33a82570ce611cc05782cf05ae009c04c819f00a2144428283c101221b3c2858b79122616942b3877d0736147c81d8b8a81b702bc16782d7004e02640cf80510a2214141e080910d961b2416380db16b22e1c5e0817d08f2245c48c865104de23e223cc09100a2026406d8b87015e2d640be8bc1059e0b5c013819f0d9e1444287825b0cfe2ef429482f98a3a0d1c45588db0b4a240a12dc6cf0d960be206dc0af059e0b5c0138099033e024436786cb01b621341d490a10e5a2d5c0be81631fae096c17cc0190b26249a12dc051012242dc4558fd30b4a193404640db815e0b3c16b80270132067c02885110a0a0f04048850b01b62de42dc856d0efa075e17c839a81b702bc16782d7004e02640cf80510a2214141e080910d9e1b2c06d80251726245c48985671181036e2e3809901221b3c36686c9199e3f4c52c825b0e5a43a47ed8619211e10b45c580db229d) (q (ReplayFast.packedGroup 6 0x164c01d809381262f62150c5d90bae155213fc0970d9e1b34365890f121a242c2e585931019075e0138b5f0d9a1b2c37e8ac302020dd4393890f121a1ca42eb82e680ff014401b80270d9e144428582d705a601fc294852b0736056c0ab82410212075c5c68b5f173a000437e8ac3131e0dd47da809711a6165448541d783ae169413f41d780fe14ac2948b5d03ae2e6a13fc03705ae0b4c03f852b0a22014428580270a520e6c120815b059e0b1c10d837306f2000455941d780fe14ac28880510a16009c294839b06e61b3436581d70be2083404b8037025e145c36481030e4e1c9480987850f7a09fc2d285930e120d4c23986530ce62f4a13fc21b02ee15ca0ebc07f0a5214ac120840106e61444028850b004e0e6c0eb821a84830b4c01b82d702b6009c1678738843700dc16b82d302ae056c01386cf0212242c00086fc83af1444028850b004e01fc294839b06e6025c2c991371fc5060e36686cb146215a4486407f806e044403f416d86ea20320a2c6cf0d9a1b2c5168a2b0bb2261209bc6cf0d9a1b2c1d389990b9e29a203fc13716ca00dc03f85c7025e145c36586c9026e2f743398675094a11cc12b80c5171e268453341378b8201fe01b802700fe2d7c5b28b5d028a0c3c1d1802716be0b5c16982cf058e20341bc84af155501fe01b807f05ae0b4c0ab81770212009c37e800d0a5d04260288517013203f6187860b02e103160138bd502fa2e3a03fc70920263edc01bc0510d9e1b3404880fd0b4a01fc01b8553015f2ee41b98379026e2e6a01bc09101fa01fc2b585a5006e02bc062837902122b040048af682130dcc28f851d16aa2e7c4ae80db8b7a21ea062c315012203f403f856b018a169406d8037015e014436686cb16b22ee428f851d172e2ef423c837b0a2a29bc394903905ca04142ed8bb714960c241fd407f81fa02442d2803700a21b3c366807f1772147c28e8553172e2ef418a82e308f242ca03fc0c5003203f42ca80910b4a16a406d8037015e014436686cb0d921afc2888505021205b450e894d115e28c41e3830900d6090430c8a2510d617fc22784d301d60a945b386370fe21ff440787030d6e060c2e3807e82db014401385110a160bac1cd4109818a014401386cd0d961444285810903ae28c2084c6cf0d9a154c0628051004e1b2c288850b0212075c4f94109812203f42d280af14f2031400c85950b4e036c01b82fd00a21afc22c81090eaa17dc3fd816d0a522f3c3418fd30a761e0c5e983530d5e11d43d3416d80a2009c36585110a160e6c29788af0b92090431c4109804e1b2c288850b0a0a0c9419482dd073628744a688af078e01a400e882a81fb031406d803705fa024402886cf0d9a1b2c3648a691492231c12080fd0bf218641848553141a26fc22c8bb90c6e1fe42fb816d021228b20b6c3d706e60c9207ec51100a21b2c36780c501b629243668a69003200dc04880af004e142c07e85290a3a0e6c51689d50d5617fc0b68a5d04363ecc1b989bf173503f602880270d9e1b2c16b82cf021228b413f80fd006a0de40d38b59030a249a13fc6cb0d9a1b3c534801900a2009c29789d50aa617fc1848a5c81fb1b2c36788c70d9a29a400c851f01fa0ccc1848a5d026e17fc5b381391539042602880270a22142c1cf839b05d600d407ec51f137e04da062c0db006e02440578051004e1b3c36685110a1603141cd810901fa14bc2a9833d0542023417782f3145622b450c8309144617fc5b38bdb153a19fc2e5813117be096c5bf827f17210bce028837313aa2e7c35585bd075a05b2177c6cf0d9a1b24287850b0c323fa41848425148e286451b83730bae2e7a150c3150a22014428580270736145c36686cb0d92143c16b82cf0ace025c2ca82a10c323fa41848425128a1df450d8a17033e05a42eb867505f22f72150c5690ace1444028850b004e0e6c04b8595118212ac1508bdd17461f241cc8b6a8543145c36586c90ce611cc1a9877f0f063fac15082e317050a867e985c1094903f6084851100a2142c01380c50736024428e80fd0b4a159c04b82a10fb62f442e2853a8543024407e85a50b9200dc136cfe9054103f628e81090a2201442858027018a0e6c06d8037012202bc28b86cf0d9a1b2c36482d7059e03f433982ef0c323fa443c826d06e6067c5e18a2b115a28644858539061205e2177c6c90d96145c339847302121444028850b004e03141cd80db01220bbc4ea85c507590bbe04686cf0d9a28ac45683530efe1e0c7f58fd30bf62f441798ba081fb023428e81090a2201442858027018a0e6c06d8037012202bc36786cd05de1f6c07e84ab80a21aac326864f13aa14da177c08d0a3a1444028850b004e0e6c36785051fd212641778b9b17a60dcc3278a2685df142c02885051fd2126436486cd0c320234288802707361b3c177864f01fb2e8c0b68b6b145622b407e82f38a720b8a177c6cf05de290a084c03700a21ab408442ef861222f2084c09100a22efc084851d177216940469067043714742e286c90d96145c33a809100a22ee406d8fd321d2423c0d4812916ea06bc581826b170d042602880af16b203145cb80370122009c36786cd0a5e2ef446a855308f21ca418a83990ada0b8a062c037012202bc02886cf0d9a147c294821b05e62d645dc8bbd0cfe2f0423c84ab177e) (ReplayFast.packedGroup 6 0x9c5e68b8b05ae0b1c56e81cb036a07420e7c027006e00ac5e6809917162c5436785110a160e6c5cd8373012e21bc460419b830e04fc013803700562f3404c8b8b162a1b3c36582d7059e004c0cf89171226159c5bc88c0830f00dc01588aa827f009c01b802b179a02645c583230302002c56040518a22143c1a58027006e00ac5e68b150a160e6c5cd86ff027d00960128b15004e2dec0c38379155e1b3436780370a9a0b1c16982cf05ae0264577805102a614442a5850f001a0d220c3c02516e61b343678037162a152c18a87e080a3009c5bd80370d9e1b342a583150a9a04bc16b82d3169e05540be834300a22dc2012c099059e0b5c0138763033e00dc3a286cf0d9a152c18a854d162a061c01289cf096605f48ca87dc804b2c5401b86cf0d9a152c18a87630e8a061c04c82cf05ae009c0cf802517560c0c3b98fd7039e003437e4025806e1d1416e87630d9a1b3c2a6812f013200943b9872503362d5c0be8100833700dc36786cd0a960c541814025859e0b5c013819f0d961b247eb878306aa0d641bc836f08e6066c12b89d30cee00940e7cb7902c5066e0b38165039e16e40be8748830f2c5404c872d07521d7c181819b171d060e0c38b15006e00ac0c186cf0d9a1b2c36485110a0a0f040e887010f56152c18a81af06061dcc7eb878302ca0d6412b847313a619dc5c041d18d9e1b2c0ab8958830f00dc0158b150d9e1b34455854d025e0ea45b987ab0fa5060e0138bcd1756273c01b802716f60574851903e82af23042b38954828b009c17a4137804e2f5c0c08ac6822309747ec410f8b861452085c55f12ad042636786cb011a25bc327896881fb0b5c1698001213a056c46640e9830628aa062c2d3059e0b5c1638aec81271b2c04b8a290ca2267a03fc6cf0d961f4201dc2d705a60b3c163807f06f22acc1b9807e806f00dc088803a80ff009c5ce8375158500ee01d80370a8e0b5c169897880a30dcc3c7403b806e04bc028802705ae0b3c01d807f02ee042c5ac819f01320904080851d2026024a03fc03700a2009c288850b05ae0b4c03f80c5073641cc28f810902ad031603f809900a2009c01d8bbb006e04bc28b80c5157603a45ac81850202404c07e805105ae0b4c0ab851d0127024c5de40e9804e01445dd852d0a5614840878b97177a2ee41bf85a50289031603f8099006e014428b82d705a605c4187860b0002002c0aa407f80a2009c01d8bbb006e04bc288850b00fe14b4295852120e6043c5cb8bbd177216940a2813706fe1c2455d87ad093614fa03fc05100762e1c01385110a160124013805100762eec5ac817d006e04bc36786cd0d960b5c169807f1772056c2d280010436249c49280c51575036e288850505ae0b1c1e3827c818b009c0288bbb06fe2e5c1758529177901fe013805100762eec5ac817d006e04bc28e8bbd02021c948098fd700fe024e23c870880ff014428b86cb0d92144428283c116f2058438482570caa19d45e0403b80fe148416782d7004e024c0cf803b0a220144285851f0736147401b812f01b60dcc0c3830f074603a45b280c502020d543c2872681d30dcc29082cf05ae009c0cf851100a2142c28f839b04fe1444028850b004e147c1cd80970a420b3c16b819f006e1b3436586c9058e03a42ca81830ad2226c0e481270c3626a43008b24830f025c36786cb0a2214141e0877d0ef212cc138853c81b701fc29082cf05ae009c049819f00761444028850b0a3e0e6c28e850505a60b1c5a98b9f170605f413f80db07822e541d4818681b7088c18783a303a1024e01d807f0a42147428f8051006e04bc28b85110a0a0b5c1698099061e0f1c02c809302e206a40e0806902aa005c0eb8b9f16e2036c81341d78a2e05c40d480990a22014428580270a3e0e6c28e853106e6025c0eb8b7d204e12945ee86ab04da2f6a0ebc51100a2142c013851f07360dcc28b81710352026417e85210a3a14c436580e90b4e060c0eb8b4f204e16fc7f987c883af0a8448789f31056061422c87b309ea0ca2049c07f0a4200dc04c830f00760b5c169817703ae024c0aa41d7804e0b3c16b873881270e8c04c80510a3e1474097860b01262e7c1b9880d0b8e12943e440938a42147c16b82d3059e0b1c0498b530202404c06d870883a321e417940938a22014428580270a3e0e6c36686cb06e6025c0748595129a252c2e5809281d31444028850b004e147c1cd85210a3a1b3c36582d3059e051451682130881024e1b986cd0d9625344a587090bae2aa201dc07f0a42147401b812f004e0b5c1678b5f17aa00ec0bb819f0202026480980e90e1100ee01b807f004e14745ea851100a204bc28b85050076026418780e9078e05c40d481c1204e2dea01dc03700fe024c013851d0a3e014436585110a0a0b5c1638b8d0076075c1e089fb0b72074415181510391075e00c802717aa03a412d862917b1024e01383a3061e273a01dc051004e2e3401b812f00fe1484288850b0a3e0e6c28e8bd5173a075c177809316be00ec36686c90a1e0bac50982df21a6295a049c517004e16542c988b501250bbe01b812f00a21444285802700fe147c1cd852116be14745ea8b9d171a00ec36786cd0a1e0bac50582df21a62942175c5cb0bb20a96390810280771b3c36686cb012e00ec51682a1145500ee28b80270b2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60c37587590431036e594825d007a2ca401b8fd320be199c498900b108903165948bdb21764392028cb230d9a1b2430d82c705a608b436680370d9617b42f782cf058e09bc594850f0a160b4c0288fe9013e08640098426812f3f2c0b04051806e14442878505088629b480883f70e8a0d1c86f89c4807b171c594403b84f60b92014c3bb06d5009600f8561006e146200fc02916522c540488113003e0dcc587401f803e002c0048037141e024404b8025018a3fcc16782d7004e007c005819f01d23fa404c8b15020e17ec0408b0a803f044c0128097018a3fcc7f4809101322c54013850505ae0b3c16381a3007603a408d801f021a014480b810722ea17ec072803c803f0b5c288811b000a022c28782d3001e02b404880971fe60b3c01381a3162a044c01d80e9006e1b3c366854d069a036c0bc801f1639046e04b80c51fe6009c01b86fd2022009404b80c51fe60b5c167802703462c54089803b0d96243c04886cf121603a47f48099020e15f42fd880c8227025c7f9809101322c5401386cf1126003400986fd154e2c2c1bc811a818b03140048af4818b009c16b82cf018a069c0078ae8818b04dc0488037027e044c0c09077018903a636786cd01d1031601386fd001e0312089c03720ee0244367890b01322c540898b0a827f0b1c16b82d3059e2af209bc091162a0b5c16982cf058e0de455e411b9216044e2c985951181036e367883d1042242c4258874807b00dc0148b150a220b5c163800f0016001404580db00da01bc0d481c907461d8c57b803d047d041e58a8029006e009c16b82cf0d0e2f6c083800b034604dc13f4107962a009c16b82cf033e051413f40fd82362962075c4950171036e16b82cf004e068c04885110a0a0b1c1e381cb01d62a8406d818115a503ae0488b15075e041a057c55f04d605ca04bc0270a22142c0244093818e01fe3d986df0e25016e3dd87eb0a8242bc3074029804a009c288850b0052085c1cd805b00fe18a404b407f962a009401482170076009c4d9805b804a00a410b80370d9e1b342a5833d05ae0b4c2a68b150126055402d800b0075016e04985110a16009c0128029042e0e6c04c86ab006e1b3c366854b062a15340978b150c96141402d807f09323fa45d08b7f05c61d943b38fc10f060484426835280b7024c288850b004e009401482170736026435886af006e1b3c366854b162a1b2c35f82d7058e11d43278a2d146216542d38593129a28740e6806b061201644358a2501d6037c227805a80ff026436782d7058e289c03f85950392251a049c5110a16009c0128029042e0e6c04c86ab0ec6024c46440998446025a049c0290ec614442858027004a085c1cd80370d9e1b342a583150a9a04bc325850505ae0b3c07e8093033e026424c8fe913aa2e840ec8b9081331b3c3658099121224842b3891e812703f401487630a22142c0138025042e0e6c58a80af00fe27547f4813e80ff1b3c04b807f0126289c0b48595128d02be08980370d9e1b34014854b062a15340978025042e192c58a850b0a0a12640578fe906f225cc5d0411381fa14442858027004a00a410b839b030a02bc04c40fd804a00a410b80370d9e1b342a58315162a194c07e8fe9173242cc55140fd8ca600940148217006e1b3c366854b062a275485a8ba0815f14442858027004a00a410b839b0c96141424c8fe913aa2b1c0048845012d02660bb86cf0d963f3c03f4051806e076a014c02500a23fa4013815317ae0e740578b8d013200dc0148b150d9a1b24288850b05ae1aac07e839f02262b0c04b8bd5007618941ec8007044a022c54c8a59106a1eec03b854115be04d44298b7a81fb002c07e4153804a01447f48099004e00dc0148b150d9e1b3436585110a16054c0c38a8717b60b741b985ed0736025c20082e10e521694516864d0a29061e04c81838b4a44920abc1350241054e33f80190b7e00940288fe9013200dc0148b150d9e1b2c2d28a0d1fa61ef42b78379213a257a04cc02500a23fa40138bcd17a202645e7867f0d56006204cc02500a23fa45e88027179a2c54288850b14da0e6c5cd83730d56025a028cbc3006e00a404c850b0c96141424c8b15004e144416b82d3001a0004005805101fa0e6c0ad864f027e108a04cc50b0c96141424c8b15004e14441cf8153004e1b2c16b82d3059e0b1c5e28abd06f202620a9c0270a22142c1cf8b150d9e1b2c16b82d3059e0b1c5e18bc5157a0de404b864f0b4a28b209fc027178a0dcc5cc40af8c96009c0ae8037211102661ab8097224628a2028c6cf0d9a0b5c169909d0002002c5028a0302b614d4452402b86e62302012c0af00a2009408c803700560264288850505ae0b1c1e081c900e204fc5c58323030504fe01b86cf0d9a0b5c169854d0a9600bc0aa40af804a046404c8b15006e144428283c3015e04fc0a9872d07022b4a0a9c09902320b5c16381c7006e009c36786cb101240fc4aa8959175615a40ab413f89f22c52057c099004a046416b82c7038e144428283c3006e00ac58a802717162f344558701220a0742028c13f006e00ac0578099004e144428582d7059e28d4005800500260e7c0d186ff00a2240209fc0370d9e1b34288850f0a9a152c0a9801306910096288850507820092057c027015e2f32012c025027e061c0cd81ce83a3) (ReplayFast.packedGroup 6 0xf2232ac31905c9194e25a84bb06d1194618b83048c9f0c6486d42d382ee0b4a0e3c491038e07441b5464d896a031231bc33d0621176e08185db0a8118d609986318422040a317c40107f610b42874629842215b63da8a6f14c21f1c81c85e50ada041230ec37314c1185e18b86268c230974304460b84ba0592304c17d206a43fa01dc319026200ea06ac19501a9165e1c980c4848309041b5405b8b7a016a077c0ef0b2d0afe2b082be8a6f03bc29b4607854e08c20efc6c503bd0df6077837c89f30f4427c433381e20cca10fc21f025917862de85e08c0b16f48544441871a1102110c2210259174e12985d28b9f11742e744f58ab213d2111c55f0445071e2ae81c68c0706040b145fd8ac20da20c6c463031917ee2b08174809f12fc02744c5898a1b6a2fbc32105c90bbe095812d0286050417745f1852612f435240d58abe03522c4c5c30b1117ae874872e8bbb116429986368baf12e435145d388d21dea2e8c4df0d75173e12186368b9b1e3438245cb8cba0a7435b405b8c4a016a2dcc17b216116b61b68a608b57156c0ba45a9887a0ffa2d3cf070b4116662bb85188b2f11748aa45898d5618422bec5c71fa515be2ac839506d115ae20c83fc8ad317147e945678a3a18ec2a545478a3a18ec2a6453d8f96167229dc3af036a230229bc24308ba1ea229ac6a70cf10df6362824308ba0df431b451383c6069a288c17b0201143e18b91448a1707040944505836a167a27cc44d09a213f2210c56106cd107e20f8421018913d61c6836889670c441f28312895f0a2c10c44ab86d20f8c1b544a58aae1a3c33c40a98706119416180a889371eec39141bb838606ec04c44798bda093c2fa41d187c604dc1ff81d107f911060bc84dd06d1108e2af868f0cf219d415b870a85d7158413382eb0cf50f867e990e9211d0f66198851f0a9d0f0e0c28100875b06a449e43a781f203cc1dd806e873b04c42fe827887371d0c08043998c7617ba1c0c67f0b7e2b5c2ba437ba0020d5a1b7c00915cd0d4e28e863b0aa100ce0a68033049309240954347849a091409543438642189417283010a81069619e830e8343068416581a486670f6c25487a48653119c22f8310864b13fc28483c68647071403682b102590c0639487be85f30eec1b342f5861e0c4c230834c85e706440b942f189721a92086c10d02510bbe0df809885d7158415b82ad02e90ba62b0836720ca0b8618783130483136c12042db8b4a15ca16bc37505c50b4e0d48170859f0dd489b82e6858f09ac05e42ab84d619e2151c4c301b10a8619082e2853f01dc010427f87e216da13ec147025509ee1f183c684e313a435d426d86320b8a134c49107fd09860ed816a84b70544094424188c203a211fc3af06b1088e0cb80d584c205ca059c1992266015c14380b300120352110c561043f05d4094821b82e20a9c12381d8842f05d40ec817084270ac40f6c4e701cd07ae15580e683b715840b941d983d60a1404c41d781f203cc0e0806c83a3117c0e7c4e30189071e248836883470dcc1aa419f83da43c20cdc55d06d1063630a9192830f118c323418389ca0acc30b86b882f30e348a14169826a150423b812282a7000c00080d8828b148408b413f89220ff209bc4b709760ff208fc55720e9046e0a782290255006600c9176822700648d04109803245c2083c01904d103a600c83e081b7006417840c58032144a04cc01905b5025e11082c9043d00962db80f703d2007e0c681708033007c00c855d004a1cda048d101060500de1b683a306cd006600f8037003202362b08518803300640484051853e168201ec6d50209009e39487e6803300dc28c8b29004e274c01e801f059e0b1c00c867f0c9e023411180990b4a15a41ae805104de268c04b4051806e1b3c36686cb171e2e2c2f685ef0a961004106831505d22e0c85f8b510dd61d8c80d40199652009c4e986cf0d960b3c1638019018a006406d8911006e1b3c36686cb05ae0b1c08381c900a225bc1d185a501d21b42083c01901b6046c48840e98d921b3430c82d705a60b3c16381c915de014456583090e59036e594802713a600f400f82d7058e036c07481c900a20d7444d8177012d03a606d8b2900321aac01389d308e600f400f86cf0d96143c28282d7058e03a408d8113021229740e58447088a0eec18783fd020e0d9208dcb29004e274c01b86cf0d9a1b2c36482cf058e186c137893913d2049c2d2854d163903a6013847301d1044e59480190d5600f42d287db0ec6051404b40e9885a0ffc58d40db9652006401389d30d9e1b2c16782c7018b165413789e880a316e4151402796521b3436482cf058e09bc013867f0032014448886190c3628fc4248b29007a007c53785150e661cfc06290eb09262e22062c225085a006401b86cf0d9a0b5c16982cf058e16942ca8593171615342a5812f062a047c1808aef0e5a049c18482a280a32ca4013825d147d009e16782c704de2ca401b86cd0d92014430c80c5004e036c12e80e91262402c57e4107862a10041b682e90c3a2e82074c01f006e1b2404c89e506be146206dc6ab0132007c01b86c90a320d7c12e89e4804f2ca400f8037004e1b2416b82cf12222e4404680190132060c2b486eb0a32067c1af892280a30b3c59480370d9a1b2c1698051018a17bc06d89111722)) (q (ReplayFast.packedGroup 6 0xe342ac858681f3148c2cf40f588023fba079c72b033a2c4c079836d01f203d40cc8b0c81e703cc589819d833a2c02079c0f3164e224c2bec3570f0615f2449c47311262c0244dc51b165d22663c38354833b226458b419986ea0dcc5528b1f00ae002c0cc819c9133124c449472b80222b9a176c2ed204e1cac8098201020503ce07980f5162e03ac58048978262040a16ac2d520a922560bd803c912703cc07a80b885ef0bdc1fe488f8b7a3f4a446c1b50365222e1d781b5127905a6312816886df442c16acfc322910b362ab8a96833b0b54166836f03390e6e0d6839a911306bc1d488c0804f17dc0138604910f147c2a8488589c61112441c31721b52206239804a90ff136c1fe41e582560794096487d8d420bc48c686a483e307c4045487b88be12f406248798aae400a43bc35109461e8c3cc847c90eb14742a74639a19618e2438c6bb0c310a46148816e832306440b7428d897e10a206cc28d01b121be099831706061dbc3bb90130e66219e08181f90245165e122859681ef0f9c0eb855b0a1616d40a580f68ca7194c433486d87ce3cda1adc4b706b61272435c56102e11d6e25b849c821b06e408645ab8f9624f20a0c75b016d04360a0810c834f16ac0d3486987ea16da086c18910d2145c0864869831206e40b846a38b16161c14984bd0d45219e22f81ce90cb12d422f84db018921861ba835690bb091412585ee90b70cd45b1854a90b3061408247af83c61eba169c13104f20b4c0904857835e29ea428ccfd00062fca2d7c51d0b5d071e2ae81c6873314741cc48418a3a2102220c559088102ce1ca80b30add1ebe05f82b503991236428848d0f5d215606480b690a31ebc24286d68437155c44c41d783ae086a387c68f0ce50a7e1908139053d085e0e081d70e1e085a426c33d0aa11b3e28581d7108e053c367410d821a045a385c1d70e15212e425851d0cf6146c425c1a50c6e0cf40a884e322c61542424c55d214d20860a8812a83b3157c0ec45af834a0cf441042178a160704423821684830eec120433b87760c4a133c33b04cd167e347907e84cf3f6c7e083030b3e04820ecc1d7038216bc285817104ce053c0ec47b38aba1eca3a2c55d0e89211e11581c50259210e1f68842908b1544421c1f30b69210631d85ec907f15642da483d994a0c5c65548398d1e161a0cbc55b032e097c0b9434d87e60d322cfc12f19d50ae615c86bc8677168c2cf430d86760c3241bc227204120d61ba883382f60dea397c20d0e5e17ca418c375195920ae2e28e3c8d931b24080482982ee06a41cd42ad844a0ab21d6c3a30759209e19c863f0a95090618782410625208e108861084e309c430c4743841a1d0a410c63b0ace15440f990028d973cdc2a645718f8615c22c4c7b50fde1622069c6cb01a6194c050481d86da0d921d3c63b0be509061d383bb04820be240dc63b0c3120262af81748be317c42f747ff866a16d23fec099037609940b747f984be06540b742ad885a1622127c2ad0d79061e2fa85ed049e061a3fac65307f11fc62ae85188fbf17142e38dfc8eb31d6428d85211c491f76746852b1c490dde1bf818506ed1f6e82c85728faf1f4439b47d582fa058a3e9c49b22bd1f461b987c08f271c5c3c947cf8ef604121dfc3bf076e03123e6c43f077e0c4a3e4c7270f831ca43c287ff05c51efe24b856e8f6f0ebc80247b3892e0da23d8c17d108519ee33d86368f5f0dac36a83688f570eec1d382e88e2b1c5402642e186d60b841b347a98c461aa430c42718c3e0acc13842e186b60b8221bc339086e0c423d3c7a70a4214ac74347a79c461474713479f8f4e14843cf47a79d4a1474754479f8a563bca3c6c78d0a46146c743479b88e60fe23c6c78d1d091e3e706851b1c1d1e3628e8e8c8f1339c428d8e728efb1e1c8bf477b8dde1c9a3bccfc102491dd6708851d1c191dae0c290a48ec739fc3b0c51d1cf51d7e657852919450e6e099839b05d91d263a487088eb70a440b947599d0a149c71147579c1e148c708475586fe233a3a9c2111b711d267f588ce8e8f17042e38faa8e8b125c1b5470586321c123a1c67d0ae91ce62e38fa28e6f05f44c1472f8c461502396c12d048e04a2392ce5d0a3e3a1a387c22902591c2e28b821b8382214c285821b0b5d1c164b5826c8e0704a4096824702b5176e09c85da8e030c6418146ff864204e43c743778a2a3f4c38487290f7a404c1bb82e28d931b242b946fd8b8e35921e0c4ff0a120f02139c2730ecd17ae2cf85eb05d90dde1bb85728df70ad4072442788be109a375c18b02e51b6e26e8f388cf706940a881290256063433d46d7871203141d983668dab0ee41c445398a721c22368c45f08551b3e0a580988d9b04bc08146cb85160a0c0ed46658cfe19922bac1050aea1b263de87248d8710b430f46bf858a0b440a589648d6b0adc30d4597854e02621c4c3890b2d1ace18c83048d6304b484981288d130a9c34446ada07206a456681028d4f10cc19483fa8d170dcc8b241cf86d612ac0e74689855204b2343c5090a1a10aa342c2b501cd19ee184867b0d09079e0f380888d0b0c2480185528d0710cc19c8310850b0a1402b46818eda0b9a33dc1e90aa5199e25c869e85034434249828107c60ffc27183c88caf0c541884539a0263fac3db810305ca14e42f144e989d2) (ReplayFast.packedGroup 6 0xb44708459006201ec14a884f0512237c13a82cb00ce031426084b911c600bc475406785260a3c06f88e70512237c14e802d11c2116404488ed07ba00c403d8295109e03b413a82cb0a0e0d2447484651076029426a84d911ca218c03388dd0c02173c21887f2814b090c07687a501de1f9486a81e1006a029440f801701150d2626985ff0dc2205c3fd86b70c66192c2e4869e81bf0a4c147802d11c2022447683dd006212f407980c511d211ac26985ff06fa20ea053c4b90cd61ae42b3869e80cf084c033881f00361642017c3d701da197444f84cd08e2239427e80590e2e1b8c01780c710c600e4033881e81130b2c2da857f0b31021e31f80c480f70a3c14982cb05821b1c36086c511da23cc477807b010e022431e86b90cd21462044c2cb0b6d021e2a1857f0b7501ee160805d818a1a5c35d403185260a3c01688e1052a213c14488df04ea0b2c27f85010062238c03d805d0d8e1b0447688f309da193426f88e511d602ec1a88b33107e0d8a03dc50109fe0a4c14782c908a61164226845b11ce23bc474883b0bce232c21d906b000e109202ec3d7098e03b423884fd00b21b8c017886309c213b427588eb11e6239432e887680630a3c149828911be0a5442784c7005a23840768275059600c440f805d10c60a6c03d8819010e022427e83dd07a50226147829305120a5428084ff11c21b04479864d09be139447280bb11d20bfc1858b30810f1404263829305120a3c46f82c908a6116422688e711de23a446584db09ca17e447588f30cba1ada03dc27505961c5c37180c7005e00d402c808680bb03b427684eb09ce23cc47288e90d8213e438b90dc80630a3c1498289052a213c01688e104ea43741ef88df109e140426384ff01da1c3438b807b0f2e0224431805d11ca193427188f311d21b0422684fc805b0a54149828f109e0a2413a802d0062437446f80c5098e1c3438c879700f6022446288628113131c27084ed09d623ac479847d11c901ee38687970e32237c263802f10c6138427688eb11e6197423d4031851e0a4c237883b08da23bc121846111d20a54427827521ba1c4486a807a805f0a6c06f402d852a0a4c147884f05120b2413a82cb058213fc28384c10d2e12f434e84b921ba1c4438990d50dbe00c4017802d01160024056402f909e239c47180a1107600bc0458089001a02f46c583491b260dcc6c783bb06c900be00b802f014e21ca018c84f11c6237c4758057103e00e41ed80310142326432e83cf8d7623ca018d06d002e00c403e81dd10e50376149828f0e360f3c472828911be0a6c14a884f0596127c27984ad0962129c47388e311d61374062846b08ce20ec470824301ba1c7486a80a5002e006c40f804701151c6e149828f052a213c16085030e3612c425388e311d60fb41f188ed11ca164c47988c78cd61aea38dc29305120a3c14a884f04ea231c218871a91931b14076827511ce11542c0c7a308631f6486e43cf85260a2414788df05360a5442786c501da09d416583cf11d21604218870d0fb21c643cb80df00b2017440f8089002e232447384550b221e8c41d83d1005a2382464c29305120a3c46f87a901e623ac27288f308fb19741d7847c8b030a3c14983cf11d20a5442784ad119a117c4734431851e0a4c14a884f04ea43721eac59307a723b42c085b4879f0a4c144828f11be0a6c14a884f0d8a03b413a82cb089e037438d87190fb210c406387a1006a0f541e983cf103e23b447188c9011510c61478293052a213c14488df0536037438e8795089e0b0425684a711ce23ac466850108ce238417f84310bf217fc479866b0d712336149828f052a213c25388eb093e0314149828f09b6137c47488f3089e0a4c144828f052a213c36280ed0596164c47685b50b02238c25883cf0f421c6446348cb8bce1912464c4c10b02001c1d048c791be231614d80dc88e30f5c3d187d9018e00d401c8087103d095612a847120d5230e25d83eb01890a1614382848c27184c8cc48c187c6423245ec43b07fd22ee0c283790d93169436442ab8ac2125c15548b58a2e44fa3e9c1390fa640921a5c3e5069522ce1d481af209522c68a5812483e30fa40f848af836a3f62456ce750422387a455c211185122a671482111d25229e1138d80914b04c45fe468d8206080452c46399b460604641423d847a1a342ec8638914708446fb48a182ca1cec809913a913f132c1e78876913b05ec89d489382f6041229ec0b9050e09ba0a0c25f0281062e0c581b902dd05362d2853d14b105260a4814d01311b6e1fd86db07fd21ee12e8eee90cb157412047fda08a0482079c0f310f5194e0798652839f03cc0e747a981e621922cbc0f30b2d1236079848c8daf03cc3fe42e181e60b821dfc0f3077d071e07981c6871303cc1c446d581e61b52330c0f30dad107e079841e85df03cc17741bb81e606ea0e8c0f303a10ba607982e8844303cc110421f81e6087a00cc0f30031044e0798112821303cc084410781e6041a074c0f301d1036e07980da8c9b03cc84a40c581e6031204cc0f30131163e079831309ba12cc1fd86a70c99161e33f85bf0f6a1f1c40285df0f52198213fc38506cd07be079838d0a4a0bec198832f065a110427a80c50972161c2c781ef04fd1dee0718c448e5704142cfc77b20c1067621e8f268333))) (q (q (ReplayFast.packedGroup 6 0xb7c47988eb04ee102c33585650b92199a026c2c104ea0b2414a828f052600b4017801b0a06213c02c804d00ba2392026c3e307ce238c476803900fe013200dc84f0062239c25683cd01da006c0338075109e239c25683cd07e20fb447088e300ae0b7c01c87e500222ad200dc84f0062239c256850d00ca02b441d807b0d8e2a0c476801b07e2238203dc3cd01da1602032c84f11ce12b41e680ed00ca019e47686c70b01019603a88e7109e0fc41f688e1000e238c02b82df00723222018c8e708a6115422588e111de23a41f283f10c26239403288ec805f00b414a8293051e213c076828911be09d401788ed07e20fd41f688e1103e238c01884fb08b2113447788e90bce06342e988dd10e60a5c0ee82350e2900c614a8293051e213c016802f11da0fb447184b107ce23941fa881f0a060f3407682750582013438987170dbe00c427e805d89aa132c03388f280630a54149828f109e00b401788ed07da238c1fa881f00720fc447083cd0d8a0af4477807d0bce174c00e8872805f00b414a8293051e213c076828911be1b1c01788eb094e00c41f583e311c2239402e88e909f21c5c061405d85260a3c01788eb0512237c14a884f01860a4c147802f11d600b401883e311ca132c1f588e1052a213c25386c70a1a0f34076828911be0b24160870d0fb2203c3d1845911de232c30985f90b9623ca018c293051e0a54427802f11d6129c01683cd04ea0b0447180310992132c26788e911ca218c1f483e5103e238401c81e1018e024c38980590dbe0e0c03e801b107500c6149828f11c60a2446f8295109e00bc47584a70d8e00b41e680ed04ea0174477871b10c601ec018881f00720224063908711d100c6160828f05260a54427802d0a061b1c01788eb006223cc07683f307d223844728459113e192c35d40898d8e03b401c80c701261f6402c87a30152117441d407b894e03b406187d90f46117404a883a80bb0a4c14788e3006223cc14488df052a213c01788eb094e1b1c016850d079a142407682c90582179c309864911d2030c3ec87a3089a238419f83ff084900c61498289051e237c14a884f005e23ac016850d05920a7432e84cd006223bc46585f90d6e204c3ec80c280630a4c144828f11be0a5442786c7005a0b2413a82c1099a197414e80890d6e17e4300823111b900be016850d0a120a54149828f109e00bc47780310d2a1a4433588f300f6238c258805d11d20fdc21280110851022625883cd01da204c40b87d90dc2013422c881f07e6238203dc3e300f500c6149828f005a00c41f188e50a060b0435d80658b2623ca018c293051e00bc01685030a120a5442782c111c612c4018806507ee126435d88f305260a3c2f4836100f7164c47240658d360a4c14788ef005a140c16088e9079e017622786c7005a0f34284829505260a3c42780ed0512237c14e83490a66164c47083e511c900c614a8293051e213c01788ef0b4600b428183cd0a1203b414488df059209d416582c10d3e159401886b911e60a740ef887300ba162c2ad855909320fdc47484d30e36218c2c9859511ca234403581ca80bb146c293852502b6000c34340318b461434281850900621a8c292842507ee21c2018c5030a12156435d849907ee1862017c6c70b4600b428685030a120a3c14982c905960b042f388cb0c9200bc34f851b0062162c2ad85590d76126447983f70c42164c2ca88e511a20f940e481270a9d00c62bd8518805f0b24016850d119617e42f38649079a142414a8293051e213c076828911be192c335866d0a3223cc89c8545053a109447083f711d2113426986b7102a205c3ca86e1085e12c417f88e307c62392016c28f05260a5442782cb005a127c25684b1094e239c47188eb005e23cc01888ef08d2031426e83d511c900c61498289051e00bc4798295109e00b425388eb095a239c3d484b111c613dc277849f04ea0b2c16080dd10c61384062846708d620ec1e988e111d217fc46f829d0a6614dc0f081d5103e23440328593039623941888260805f0a4c1478295109e00b425388eb0582137c463402d85260a3c1608031005e23cc02e8293051e112401788f3005a238404488ed07ba00c403d8295109e03b416080a50f421e5c35d8293051e192c335847b11d50296149828f005e23cc018829505120b0435d866b11d6133c43180bd01c9019e46388ea805f0a4c147808911da00c401688e1005e0314033846911de14cc06f4067806200bc06280a505260a3c01688e1011223b41ee807b052a213c13a80a711de14cc03386951192134c474846501421abc6fa40a585260a3c01688e1011223b41ee803100f60a5442782750582029434a851b0d3a1aec06288f30a96029e22480ed01dd0296149828f005a238404488ed07ba00c403d8295109e03b413a80a511de029c479802f018a1124077c46311d2134c2c0402f806201ec149828f005a238414a884f0512237c13a82cb098212f425c88e311ce23ac229802e814f0b0435d86bd0d2e18f406240a58a620a4c147802d11c2022447683dd006201ec14a884f01da09d4160845900ce23cc05386bb0d7a23ac34b86690bf2031489c80a5074200d406387110fb242043d185cf099220ec23288e8814b23ac16086bb0c961af422c80ed11c6227c472819b086e45e2033c293051e) (ReplayFast.packedGroup 6 0x11cc02d8ff11fde0dd405680090a7232aa056c51b0159016e05282f30012025402d836106a20b7a1b0c51b19560d461ba918085bf460c656405b814a10041fd842d04220bcc04a850f00b646041ba80091949016e20083fb087a10b48c0870914b20dd416f9013020600240998c9f00b632c2179c0a500ea025403e8d771afe17041a880971ada08441b08d7d0a3635ec1c0848b09060e0c20083fb085a143c6ba843d0866360432180c50c4a0bcc8c08bfd05be0cdc4bf43838a7235fa1c0cd7f07fa0df6200853886d335d421e8d8086c301d46bb83511ada145c06387270fce201c082817702fa35c405781731b06095c33f8665226a17921a8c517152e460c6be42c7858e14521a5c17b0c150d262e385c11f3d0c262e385c11f610bce19081390206126c2a040c78e52031a0b4c22702d10b1e39f8729060a0af621690cf05c903d61fd847301e90a768ba8495015e09ac02780bc83bb05cc0b8826504be077214bc13905490a561b9874884ef0ea43ce4253864204e436e40378e7e1ca4181803705c5090e24b82c684733c641088f8c814b01f473f8d79014a084413a40a58486391c0528e7b04a601f473f85c11af2025428b87091fa6404c7f5905f04720db41b487b308e63a0c13b8a971cfa0dfc3328ca904ae0bca13bcd791c42040c00181391845090e6bc824304eb003c710424380fa39fc2e08253014a39ec28a873f1af2025416e851701f614bc1218e8304ba09d41b383a304ee407473242778a2e09044578d1884eb0db41ca823919521db40bd90a4814b094c03e8e7f1af2025428b851b0a4239f471080a51c8e18443048e8304ae125c3d98679017a0a543b840a58a42388428d8e7d04ea09dc052857484ef1484710851b1cfa061404942758cfa19fc1558e8284a701f473f8d79012a39bc1298e7b0a4238841088e6f1cf6146c73e83730a4238840048ca9000606146118105136e0c643e48e6484c3003c6bc4253812a01f473f85c11af21454394823906ea024a121cd7900fa39fc04a84970f6615bc1b68583195208e4057876d1c8e40e444e423985c60c8403f42359cae084e0088d7880eb124c03a83fe83c301142f041dd8372026204ac09503ba147c0efc0111af5077603e80950e4a17046b98e590a36148470d82112162396c0c281c883ab3f6c8a841c98012328a0cdc43d0307163c1ff40c380022ff204ac07d012a35cc6bf852d0a4a17046b68d7d042242c40c2800d18fd025603e80c3012a004472e8e5b0a4e386c10887092026040c09c80031839049e1d490048187171c2e08e5d1d2a39fc053c41b22e902562b2853100fa0044044c00f0a5d01f62e485290112029c04a80c300fa35cc0258473092a39842e3900f06f200243af40e58b8e17147c1407d80fa02240618075012a14a472a40c3812a14a470240958186029c044807d085a03940938373012a35ac703804b087a11cc70983570f0615a2093c0e50186029c044807d085a14ac28b8d6b1c1237fc025848708fe124470a85c70152381c219866106ee326a072c0c3011201f4216807501ca049c18b83050ede3fac172840122ea02a473c412781ca01f404480750186029c07685c500ea14ac6bb8e1f06ee03be0048ca681db39dc21e8e6281cb030c053808900fa10b41b991830b8e171404a80e5087a35d406e8e6c81cb3a5c06fc0dd1b01025618b8095119d037620e9174818f1e1478140c3814e022403e851d0a521724061843d1cb235ec3ba8e89009601d42e2847321ee39c2061c51d0a52396428e8e0d011201f428e80751ce2022428e80c3083a35ea061c0a7011214746bd837307fa11cc1ab877f1fd6399c13680c180063092053c5c90f1a022403e85230a521724053843d1afa1d5c72d8e8f009601d42e284731ce6403c1ba80ad801232b2053c5231c1e14a42918e5b011214a4291807d085a029c734808922ea01f421680a90a463a42054c5c70a1d029e200841d1b8e220c6ea40758a2e124c03a40898a4639f40448d78812b435c182408981261d8429585291c42395c0c2837f0dfe01fe0018c2280fb172403e876300fa14ac710807d0a52395c03e807f011202540018c230dfe02961bf8092812b01f42958e2100fa02240c2807d00fe024e0048ca88113148c73e407f9af201f601685231afa0ffc016852900fa124c6b983fb08020ffc239802d1fe235da03ec02d1ad501ee1ff80758ca60ff2033c37907010196230830906950176286846306220f22026c8a71add00e628f902d07b2094c89e91468063285417d402f88c20312016c41d07f5006e149828f005a006c40f802f11ce0fd447686c7058209d414a884f006212b41e680ed0b020a4c147802d0036207c1f488e50a060b0402e401b805e00b41478293052a213c14488df059209d4160801b09e2013447083eb07ca0fc447188e511da00e426a84d10996078447988e911d619ac309818311de237411c829701810136160827505920a541478293005a00bc00d884f0062239c256804d21ba1c44840879100ca23b403388e507c6238c16f840680cf00b4281828f05260b0426a84d10996135c47988e911d6218c335861304261ae447788dd0bf208e42ee406584ea0a54149828f109e00bc47384ad005a0b0486e87130f161c443c882c9003600c41f383ed11ca238c26a84cb0072)) (q (ReplayFast.packedGroup 6 0x116226ec5c10c5112c6281877a88a3148c258423788a208da184c5c506110e9e25b88c083df15640f741998a4a06621adc4dd06b50bc628e83a685130a24178446788ce230a15cc4ed057116262e185888b0718ec28e85ed051e0e9a272c61f09ca186a2c0c1b9003d13be2778a6e8aff05f4393913a8887110c3d4457587de2afa2b6c18504f10e7e1f78047073d159e422854a89f713ec0bd817d18ed15560bd81851a9115162e280808a8705ec2e082988a830f9c1e343f388c20fcc062436f86de081c14c4205840a0a6229cc17d06e6222229bc13309af05ec26b42b78c7205ec0be8c92821304241ff42a9856e0aa433a45339af604d46b7424f89ca093a226cd6f114a35b21efc67909be19d2078c0f1089a0f7a043c0870b6d094e6158e291d12094c72f452f908220042b3452d887a0c2a295c49b09160312287c4db088e141c24e44fd8906105c1fc422b845608a404c44fb98d2060469c44f9992a084464144f78cd244e2138c561087a09a413884f708fe1fd227bc3b90766031423482a289e7241c0da85ab0e7913c61bc8c5089df1b6449644eb8636269c08741dd859206540ee44d989260d941dc83b307fa0ffc1b0845f097e031226bca4d1f8640aa26ac2270245134e198851f0a96209c31e8038899b1a3c41642b580de1bec038423b830a420a0f6c2b503d9028e11d84090b9a028a1efc3df0f4507d60fa88688993367c1088dea85e319bc178420583f6081401e44438a06143422144c783aa1e02260c385018912ce099829683e71374270807282ab18ec28b85670aa207cc0aa44b18d3617b2256c5570e1d129e243850309fe44341b28559074109fe1d9827e893f0b4489e8517116a07cc2a8449b87fe0ff423ec43908260312022c5bd008a1812238c3470131079e8ba81e70f6511be28b85f288d70f941f9806e88cb0ea47fb42bd862e0af4328445d8622221418742f78a52106417b82fa83d7139c0f5406987d201a222dcc3506e630ea0f2c84703ca026210ec2310582087222ccaeb047d0ca618984b309ba12d419480c4846f08dc051401f8ab6007a22ac2830b2d11262a887ff0a9910ee198843d062110c62de808085470ff41fd847f086a03120f3c493071e0e141c5841b081a03140f384e71349079e05f80b9050e0a8a048c92d07620242034c06903cd10be2de86250da510961d7837506a9102e113910e880f17142e08fa887eb0c6c13b429f875225d213ace0b053e38d413a8e4704c238841f88e830b8e0f6a1f8c0af1052042a176c13305d90fb609983db07bb081c100829687b704cc1ebca590e123f048098866853f35e40048ca904ea391c00780031c42308c00881391cae0c841be86e70f760a7c8af8d191cfa0f4e2ad81d684eb35e40048ca9004e09d41e985c70a323a0c2ab855d1cfa39bc1bc81810b4a1f6c0b242759af20024654820903fa16e413a43d39af243240bd827487130dd446c437d8e461a32088c5c702210bce1138856857f0c6461d41e183c20c5c5f341e1a1563b72052c86d0aa502560fc810280fb0dfc5304027804e35ac03e80111c0901f6013807d1c22170470580951c1e1e3c2938dff042202940f04297a122040a0f0ce0f0a4e37fc3c7837d07f5025601380951c1201f470885c12306382a04ac07d004e38442e08e0b0a2e0784702809507fe0fec13484730802385414b8dff152e14847078e0d0cfe01142ef86250b0e384a14bc0271c160784702809507f6100403e8e110b82084414b85390f1d0a5e03e80271c22084470581e11c0a02541348e151ad60fec208840107fe121c2e0867f0c22179470183d30fc61fa464d905f20720e240828177057d078601381cf802235aa04ac07d004e38446b58e0b012a38343c785211bfe08440e38e150cfe0f4c0048c9a8153145c8b981ce812b009c04a8e0f0a4e37fc052c07d004e3844108842d0b82382c2878e07087a384c52c87090fd6404c3dc8103044a089c097812b1c010256216807d004e38442e08e0b038e385433f80a9012a381c0fc843d03c2384a04ac42d00fa009c70885c11c1602a4703843d1022384a013c2f3001e009c052807500fa39d42e0809505e6387c456829707ae10042b643d7915a387c73a9175001239e465383d58cfe0f4e1bf81850ae90a5e03a8789052e02260018c20804f01f4013808907aa17041e943d58fba149c71343d3804e0bcc052809507a600241a88c9c87a7003c1794169864205a21e6c5c50b823a4a044c09505e60b7403e83cd0aca02221e6c027014a025429887a70eb217048c1439587fe0fec23984011fe1009e17980a5012a01f401385c70b8a170474a8e931e4e45d421e84011cd60024657838387520b3a013c02705e6029404a807d23020dd402dc009195d009e17980a5012a084402d83fd07fe1004216802700120e0c1ca87650eda1da47ed90390f8e040c2f183cd06ea45447338253079f000c60f43cd9956414c652439585ca0b9c1ba883c8707146c04a80a505e6084402d802707fe10b41fe840107020b9c3b2876d1fb640e40829151194a0614734402787fa1044200917307fe10e421e80c50012009c28d833507020b9c2aa8769025e1f1c2f1862316c6154a1c0c37310610d8605c81eb0179009e01382df86ea2982013ccab1962009c056c00317c9016e10882f3012a) (q (ReplayFast.packedGroup 6 0xd6c17d46bd80561a5e0088d848bd716941d481af0bd5197e819902a8cbb0ff432dc3fb08cb11cc216846487c70f8c08946058c0a45aa015c02b1c0919661ba87c08b4f06bc06b402b8056384a2d0c25d219101460d783a900a2169c32d865f0b421c7c1ac45a7875206bc45981670cb2169a028c1af1fb2401432e8050805700ac70486b90dbe3aec75886bd1d66170c74c86971d6a1c2459783510a4632d475b8001068630ba37fc027165d1bee38485151fd61e147818e088d2b1a5477246f7800232f2287c3fd0a1e0fea36fc6df0d7b1ae470585c51c121c2428a8feb0f0a226c35e46e38146008a370c25d21fd1b7e6ff85c514b23f0411383cb1c191b761ba88ce8d6f1adc60a46b98d723802369c5bd0b863bfa363cebf196e0ea4000870118611b160be90c88d8314543c287091fd61af67818e0e8d73089c2e28a591f823eec70146b786a2000464d46b5a07216da356cc33000232e234ecfc11f751a561b9917f098e1dfc2168feb23460fea343c51d20ee3a6c1d481a3035e1de43c045df8d0e0c42015ce130056380434e86951da2177c74e46959c121a746ff861b0d2a081435646af8b8a4052356cec51d863afc2e282948d3b382434e811f0b8a1a8e102843e8d3b382408f85c5040a1a7c34e46a182fa222234fc0811c1d1a7675f8ec50d3317143454691885a131a015ce131c0a00ac704861b1bfe1a447598eb50b8a1a5e38483771fd632d45a68001185d1a4670482050d221a562e2808107b63bc2348cec30bbf089c2e285de8c37155c2a2c0270a3100ae0158e090a8a3aac76b8eed1dfa047c77c82051d92031c2bf45459c1213de702811f083f383c2e289b0840b009c83b402ba14e157c08f8e09040a38140d283a31c12380c20f8eab1d723be40be81af0055107e2a28e0e840b429c2af811f083e3aac7648eb91df205f40d78205116110fe76980811d79107e2e28e03010230ec75a8ea707b304c40f4c2272029052e0989014810f18ec28f9147010e216c08d843f029613dc20f8582810f18b48a384e3066214a409483d90aa207a443683e7010e107c1cb82fa89ef08ac04c86b50259139653787090c4e40e43d684010e5e040a161c129025606a411281b31f5a1622126c12f025204ac0d482250e0d055631d90a702aa221c1618247049a139430d839909ee1aea346c7210ad9137e26f86711e71183e2e790a70ce2206a2bbc5c50a3a146452c87eb0c1e188c2a68551062a0d143138f37080215dc83e466f830e0ff410d866e854b04ac09782a48c0b10f421c84330a52106430283e30189055e2fb90e302ad1a1e328830e8ceb06cc3568a6e8cdf12e424e466b82523cdc2a3466989024632333c3af2281199623987b68b0f3a9428f851b1d3a3a9c2c38ea101eb0dcc07a45879d4a146c753879f087a0fec20085a908e609a42c38eac884f0fdc213402f89b600ba330c3a902d914f629e80be8ca704c4615465188660efa153c17b054d193682281228c933b1412e8efa866f0cdc062432d865a0ecc18742a38546121c1fe45d787ce05e22c5c529083245ac06d82fa833314942ac819909ea175c2c5463d867e0bea1dec3b50779175e14985d689b3124c26c8364882711fc8b64109882611f4084852b0db60c2a2c7c58f07f60c44196863907fd11de2d284768c7310342aa46339d7e0974772462988320fe2309cde1030a32322c7c61308660ecc23e858e8c27454c21c8433071615541b246118c2233b40bd8f288c2306042f18cc88c171554062813706c913661dd84d88c0b14a40c384b90ad510a6284850d085111de0ab8477026910a621483e3865a0bec1f191528c03465c127916e8bff0cc428f85668a270cc417b44c18342144c40442c5856a022c55f82c51d5d0e2e1c584c08bfb10842fe83b30aa9179e06284150d3217b22f2c43d049d09fe2ac81ef04fe1ea427a43e585f60f941b344b785f212dc01444c7898e45fa2dbc7870b6d03d621e80f50b510b5628a83b1134d0a6e0d6914905aa41a4398829b0f0a0d641aa84a30155178e0c2817d19a909ce13982e28b1f0ff42aac4870b1d0e461c88387018914fe76c825d1d7904d609a853e89f713ec63585551a690a9e0d788b0834f0abc15382c50582069c0b745e182f640e442f4457825e142a217c17b06ea00fc4dc413b885e04ec22b42f185e21d0c420403f8e821cec3778729202600fc171801d0201177e0999014829b170c355814c8bb7328c1c08ca686871eb480983210272176c1a145dd826606b481345d38b7e1c222e8cfe306e622fa2e7c50307fd173621685888b970ec488189068b771f040978741025206a44dc451186ea1f2428845b78eda3c0a2c2c2930b0a144a2dac5c314dd167e1bf81850b3e0f0a2d5d0292291166628b9196877b0ef4062432f865e10cc1884597826a29322cac12b025a04bc0d485948037006c35042518dee0182124c251049116561f089ad01f9164e096872d0e060b1411845918a36147433d4297844e0a5a177c22b05dd152e2a888430a9502a60c1843905d202a41d9858f88fe0312297c3731fc60b8c20083150a5d135626a8227025e183431185528a0718ec40d861f05661742276c21108d90a5e098829683cb06f411581e488db04e408144578b7a2042051c45701450176236805c843b091410e4459875e) (ReplayFast.packedGroup 6 0x381411e802b02be0afc704850f0802383470a85c30c3a185c76f42bf89be00ae702815f047a0afc37f85c51c1229bc36c802b1c1a381c3a483751c06385464d80d7000206a42c942bf8dfe3824015823d02be37fc15f85c514b21f2c1e88e02857f060c2e2845b0872148c3378401082a189c18a85de847b08f470942b3890245ca11ec2050c36382415985c50d81057e705815f1c0907de1d4867482bf07dc1808dff0056384c0af8e09113608f42e1850f08020dec30e83510c4e1bdc15f437b8b86187476f423d8d2a3bea0afce0902be08f42e1844f06f6043c2da90390db21d4439486e90f62192406b81a904b604b40948c3b044a04bc18c865504160b8c01184a90422028a1bdcedf1b1a18cc411837302fa3b84440837a889f170c75f810f14b21cfc3e58538847b2d1c5a48ecb1df617141ab90f71dfe11cc0258d9682bf382470a85651c06170c29886ab0b6a29643da90390fd620142a481a9025a04a4112812f0b1218340818101089e057c872866308ea08f22a4c5b50db2035a29cc3a9127a1c040d4825b186107de70581f71c2514b612e852d044a082c3a5874d20263f5c081882f01ad14b6095812d025e06a4081903301ad13de0a8884c83ef38140fb84df883e3822152c0091b2d07de44d85651bfe00ac18085311c120a943698a590a2a1ed453787eb0e9e201481c84df0f820dc40fb8e150d5609742c4860d0416198c227823c88b7116c0fbc6d314de40e426f8225025604b409781a9020607dc7ec44df9d963b1c16182110d990a9670486bf0b8a29643e58e03054a0f4670a888b1a150a9628a87c106da1a0c152822507a20c4c1d183bf200a10543cd43d1885a10e4405862307a1116e70a841b8b1210b40c142a58a3604ac09682a5131e053c0e2820d02ee026434d85ef0a9216321e8c51b10b6179a180cdff00563824325830108360f447768ecf166e2ce47758edb023e3ba41b98357116e3b043c281d9190a34a21e8c41b0c9637fc704811f07a22d045a18ed71df23bf41ab82051d910f4608f841b1c120f4476a85bd0d450f4610285c51c12047c34f8ec70b7a0f4220dc3011bfe382420d8eed1d9e3b6c10d86991dd1106e28e8e09023e41dc20d8ed71df23b8c764837322fe0ea440681ff0f0d106e08f851d20ee382415985c5083510fe3c287368837382408f851d20ee00ac52c85151fb61e141e880811dbe0ea48bf870106b2116c23981511042096c1ff8225085a15da1e8d1831d890c066ff802b1c12047c27b82051dae3be43eb8ec88567171421f4279818a0cd42ef426d875228e2015c02b1c0108b620d865b20c5075618190d90ee610043c1919082ab1c8427641358a121272015c1cf00550146003833102a900ae70282791c1201440ea802b1dce3ba42bf85150e522d34116402b83aa382413c805100560acc707819b026a09b4201830084db0dcc28a8351052a1ca465d826d000230e209ac1351db90c062e38ef6826b04cc2d288bb0d5a0c845a6830102690ace7048ea706e63a940cd83d083ab0754705422d986e000c6c841d580a209e40158e090a5a14e42d384df03aa17042e38efe83ab18ec28e84c703aa10b440d85030c3e0acc1fc822d082a0b24352885c8a731bec707452f8e523c0a296c52f1c1d07fe0be90390db204140ff816489bf171c77d40518dfe09e40158dff09be14b470480510af214e420185a68a733f4c7eb84030a7115e62018ebe80a33bdc76180511db914b60cd8e0a89bf00ac13c851b09be38242968e090af2161c2d381af04ce1cf433845a78b8e3b922c3c5c71d9515e61a88a591fa63f6c7eb86c704ce14e62d38ee48a5b3bbc76080511db5137e28d85390a3215fc21e85a9080a1b6c1fd85790a5a100426f831505ca18843b282250d3915fe2e38eee8a73380c29c887b1f9915e676585bf1d8d14e621e83fb0db6100429683150c4d101621e85030b5109de18b827687b305f41784267835e0ea413342799c163824015827907b214e401390770a32155c2028ed31d9a3b442f58ebc880b10141b98579026615fc0be86c88aff0a7c75f45799d861a8476e44059de23b7c201c3a910dd0f6674e8ea50c363a9c1b980f507a30a7c74f427984f2382a1abc3730afe1ca43c28fe305c6068c1ab8403080a0f442658cca84f309e40158e0907b214e401390770b0e15e41b985af02fa222414c85c11dc116be1b98ebf1d8e17048b24587823e41dc3434539833600aa297c0f51c110f6608f85311d3a0f642c38e9f1d523a9c1d485c122810f6608f8ea706e641dc74d81af01ea3a7c1d4917f04ce1e0213cc02b1c1214741ec8ecf1d4609e483b8ec0898f1d943e2852e85e30dcc17884010ba2430c33e820d073109e613c8edb023e14e477442798a3a047c83b8ee90b5e3b040d78c3702fa1f54819827887b314740158e09023e41dc1ec84c70d0e19b46c48e070a72362a336c51d0a321074025866d10811a1e76f8ec5075206bc133873d14b219c610481668af33af476681af07521f5439e82678f96099a263c63b1d3a3a9c74f83730d0e089436184c687b3147428c843d103619c41ff402b87b200ac0088d8687b3384c35e802b0022001c1ec42f788320bdc8b582fb09b61d6a1ecc5c507b22ffa289d1390662147c2bc85b10d4e042417d435b8662147c20c85130c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f6200cc6690032177a127c0550055044e1db85df087a044c240918d097a07341e888b4839b19cc127867881d7306c0008ca080a30144075801119f1014607580550c9601440e6829b06dd073602880eb00aa00ac13381cd040e0bb429283a0839b01540e682ed07560e84099864d085a3c9c0088db2874300446da41cd839a125414e90631b61099e075851f20ee0da2028c0eb00aa00ac1338051035a0e8413a819d0022360213ac2751cf50e862e285dd03bd0dbe0088d76835b00446ba4051835a015408c836f02120f1474091a900a239f473f821107c50dbe08f836f00223752133c0eb00aa00ac13382ed06d300446b8426781d60154015851f04ce042483b8e4684cf07ac14e8e6483d700446d741cd9ea60fc47ca40eb81d6344c0e681eb00aa00ac0758d1706d2099c1d083d91e4e45d4064842d0802220c68343d9880635721d0c5c10b8a0e840648cf88743358c6b083d90436357a133c05500560da401383db04ce35740648d0684cf099c52c436986d2170401e8c7318f20374631403d82f60824100803c86d31454020873f18e6469c79341cd81d6344c0f58055005603ac0e6836907360e8406482751ab90e861038209040212cc44a8c7487370f6c68d43699a020e6c1ed8d06839b015401580eb039a33e40648d18839b07ac02a802b01d6345c0ae8369039a10242e2811f09f60e841ba820107bd1026632817b06ea0f7c0fe90c887bf430c20091751a31010653785150de240e4394878500810e86639819d18f507366378d5702f60dd48ba80dd080207346ac436980aa00ac0758d171a020da41cdc5c51a0a067468443699a0a0d4463141eb81d6081468841cd8422430a075c1cd01d6015401581eb0c960a6c1e2805500560e6c79380c906d10e6e0048d7883d735dc73780c9819207aa176c3f1053a39ea075c1cd00aa00ac075826b02160a742478d7881d735c40648e47092a3c9c07584e706c107ae24a8f2701d607ac3fb420f9e820a747b441cd80aa073410783a1073606b41768caa873706b41cd89b90e821cec37787290f0a404c0208e588743329c1cd8e70841f073402a864b0742329c107829b87560a6c0d6820704063f62107c0550056083c0e683a1194e0f7c66e8cdb1e4e037421e811f19c2338c2188cde87bf01540158ca922ea037408f8401195e137465643a18742073602a802b039a328414e8ca8839b083c02a802b0812073426641e38006315a0e6c055005604642568e570232015401584ad00aa00ac0e684531cfd073608580af03c609ac2af81cd0982050414983df0d09133602a802b099a39041ba8e4722ea037420082e70eda40e472486351c99133672080550056391c8ba80dd023e100472684dd1c95114e2e082388813391408c84ad1cdd083e63f8055099a06b46bb89b90e821cec37787290f0a404c6b9804182f60dd4430810500820b9c17184a10422083c86e84530f261022266c027099912b624a84ac855317146f641cd82320aa40e645858d223c9a266d0771ae1123e3fb8855091e1a1207cc55701f213341b685a30e6912b6135810b0f5e02ba252c4a5049e12b2211c26b0846042a282c5a30a090aa62ab868f05510f8e81b87d486ab0ebc1aa41d586320752084c11f0a3e10ec19883e30832103401c81090b66400c316457f88e616a21cac3731fea10b41ca453786ea1a02292c133036e409a287c52505f5135e28f82fa85d7089481042a7836e444211ccffd084907461738fed084902ee2af90a680ab071c71082eb0176015424b87b3071e1d140e8836d07760e8c0008e571cca1c1461140558472015405d84970e8a1ecc0e882a70022135c65442a799ba05ec1538203040e432211cc0550176125c3a287b303a20db417583bb074608e428789750e0a150c62b450f99ca14dc7c4423980aa02ec24b87450f6607441b682eb07760e8c42482390e0a143c2a1c0031af1143e5f5854318b508e667282390a1d151e0008c4a80ab0bac05d874500aa125c3d981d11c8d015624b87b30e8a01540dd42eb838e34642a38e0b0f7e0bac73e836f82fa0dba175c11905d6391a2a3c0bb0e8a1ecc24b81bb03a2391c68c87450f66125c0e88ca9074305ec1b740bb838e382a02ac26b021602bc035805501750bae24b855d04d6042c17586eb0399090e3d9824300aa02ba155c5a30a8d088e1d084ff079106ee3d9810b015e1614155401f844602640dd801e8af30c6401b44d789ae04c40038c088aef10041fe4549835e444229cc26909be10e4219839089bf04fc13484910aba16a421c84de8a1f05ec32f810489bf180425e86790bca19ca1cdc17b0735127e2e38ed888eb17142e38f0088cb0dd48be886085e7171417942cf87520b3a22dd16b08ca15aa227c04b08ca00b21e2c5c5044e16aa167c2cf08021972123c50b10a60704123859304620ac41e281a6829306fc0a44415844a1652015c1cf00550d6e1ad860487a3127c43c437b837a4572180c15104b619ec19e81a50a3a21b42a7402b9c1600ac70241d58752075215fc62f0c2d057e65e80091b2500ae0af802b057e171c70a42bf9c120afc1d48a590d6e3f6c380415f805638140af82bf0c3638347048e0f06e625d41d48e08857f066c703415f9bfe057c1028e09023e383c701823d83fe16da0afce09023e1b02015ce0b1c26) (ReplayFast.packedGroup 6 0x6a40d9434384ba05ec86442538336094c6c08d6d0e12145437290131fd61f041b8837518fe00045fe834302720c8423686e30bed094e004825318ca0abe1ba80ec84a7094c332804a84a700240cd82af115232c41ba800304a50abe0cd85690e1229643c187ad0fd60abc126842519650d5e2b48fd705be0d5c09d81a906fb04441acc1631c5605ec659413b825a04a4112812f02750d5e32c8ca0867b389465685e11c950b7e7138e4d0bc232ba027c041009e003c6bd40cf819e0b7c0ce8e0085bf033c6b78e011056004406491751c5e327c20082de864b002464f40cf8336343c0a080ce8623033470b8e3b02aa3062067c0cd019d01161088044819f38bc71f833d019e38b2157ce930ad21e0c157424d911e43a431285c30d560454126842d0cae34ca180ce291c9e22a429642af884a016c6bf42458b8a171c7d740418082091412cc00f1add09160cd81cb84fa051c09482af0a421afc1188245049605142248193039503362e285c71e7d010629880410622060c21c819b023e0d3c084802720ee00ac0668d711ada35cc3eb8d7c819b047c180868301ba033413c885a80c709640558062862314c4020811f069e042432580271ade2c147178b071c72385c83b8e0101ba38b41ab8e3a85ef14a417b42d18c1e0ffa13dc15d0c2106661c6819881531a9c0544279876e190a12ac38507c90856206847c80bb140402e420d896a109a0f6c3f70885007e07d801e83bf439471e41ab8566060c068c43304f1013e02081df00823a2c6bd85c71a36396400483af02da32aa020c041009e03440a0c0111add04062a0862c807300e42ff900305a21912068c041009e034421e83ff07f611cc2008e2d113638bc7f88e3881a3343c7168e3f0b8e38bc067ce3d064a0ebc0d9816d035206ac64f404f869e013c21d8214809f0d3c015868303360df435f8183113610b421c830101a20504311804f019e34f408a8d3a819f066c06783111e623cbc2e28666819f0e9478a404f86fa066c35f8683069e060c44d84390602034419a8141061e0edc12a83a307ce09ec1f4851d0c82153c097804f08e60fdc1ac877f2026040c080820d02ee17d426280a100ae0052027c3fd00960d8400a804f019e026434481bf02dd034606680c501a200520a0c33510b60c3c28b83e7043e154c0df81ed029e050404c437d86fa3c2c7878d350b8e0ebc4068375198a00246cd43a583360c421bec19b06fa352c6a085c519fa00241a88c6a80cf0614033437d9ca2060c216819b075e393c2e2858903f219d2188ce1b1c5238642e1889b0cce389214dc35b227200e42898562849f14ac241849a80830d3c0158041033638ac714829b1a1901061a7837d033601040068215074901060cd824f1af6002472c8e8919561714020424f82ba066c12783111cc2348c61681b5085e0f4665980091b050c46341819b02ba0d3c12e80270622429c1598563030610b421c80c5066a216c2d8830f0c46153c1d1812f07a2144408a83d79b0200246584311804e09742e3868303360e641db885b019a10e4245831306220fe41d183150802189c1e8ce5f09e6344a066c009018a120c06643b78c8a464c0a7812a874b18147458cab1d0e0e7612e817b11410e662e38d7f042214b21bec183087a0cf671f8d0f053638f2192cd0f1c5e199c71c40cd819a0d82159c48323190a6e1d7888c849f1afc410919d04b508568a3862d08720c9413d83c707ce162c01c41e39f9626e20e1c5e114dd034627f80d109060d820d2c3750541042e0858e0a80ab0edc8a9401f834a0fb400f8055038600ac14e8e488387070c1f6801f03a6078a0d2c1c3049e0fb400f8e7b01ba000c74381a51849070e1f6801f1af5044e216802c815f0a7401540798002301201ecc910002302a00fc01f049e00f403c8003015e05dc08581a9053a0e7462d85c112b903b63e08514803f0144127803d00f2000c0578177021606a414e8011003e03b41ce8c4d18b20bc45428c5c81db093c01e8079021602bc001817703520a7402a839d18a9007e08581c30d1e007c2118215073101e6127803d015e05dc08581a9053a01e41ce8c0880f3093c01e80af02ee0a7402a80791bd6132408285c10e4101e60858007015e05dc0d4829d043637746e18de905e22a146f6403d849e014402a80791e4e45d4216840108be044c00180a701ba03b414d82b3067a029c0018c1d007a000c0048be48567306c3278e40853745d4793845f056609e40018c1f03a704c409040ed856609e421681d301da3084327829b0a9103b67c3821101d909e621c827883a710b46248f591e86084432780ec8227093c03c8f27085a125402a8d7102260424003856b03a635d45fe833d826206bc1d487fc83a7301c6f181a58b821522089cd71049e01e402a8d77022606946b98f27085a45d4200864f17f906960008d73007a31fa089c051049e01e4089824f023235d4226819d1b02229c35741139e4e044c6ba40ed98420a5c0764113834a0cf40894079842601e2090c3dd07ad01e62a18d791846395c098805100b201547378e4707a2399418c803d06fa3f6c3738fc10e021acc0118021024604841d2823703a6295403c43d1826200242888ca8807b00f402043a194b23f647e0820302490bb67e0901305a50a6e2e285c11eea19b47b942678352)) (q (ReplayFast.packedGroup 6 0x14547458e2b1d2a13b41ab80011859015e02082b3030619442ef843303960bd418a834d0b260fac23582e505c606a420083750222058c1fe8cb302ee02c402b41bd9cc203940de83851c3506f61a181c91ae503f604080411c06393c7288e411c920e943da8515058629643f78729025e1eec1268e4d0566060c32885df085a10cc0e582f5062a0d3408a846b01fa0b94038862301c2392c20081bd0a46114423885f2835706ac02040f5885a0c4c27e83be81db072c0c140d18ab20902040c04101020cbc0088055049e35aa040c0d101ea186c8ba840101e60204005800501da39dc7278e5f1d123a3c6588c2b06e616940c0832104e503b62e285150e5208fc0768e711cb23f8c74240ed81da099c173807d0bb5099e72a8ca3030213c2076ce5b0bee309a040c0f3010239dc0768e4e810303cc8ba84010b8a1454394823f04d202041338e8484d30a5c70f42678a2a1ca45378e5b067a17dc000800917f908fe7228e411fc6392a07ac0f3005638247098e05059a107a068c0f30082047c34186bf01ea034401540f58d06047c020852101e90346793849522ea00640688279097e12f405e81cd020e145c0a78448839710e42198041066e177a07ac1470892006413c40ed9cbe03b474740e98b8e0dda026ce150b12384a020c04104ce342a020c0f50082072c0748e1301ea01040e5823f009a03a423a82691c01072e02085610926136488684ab07720d8426186a70189013602080f501d208fc2b0804d04420b840e5826703520e8c23a8adb066a158417083a3044206a41538ef507c23be219acef707c23bea07ac23f0336099c70a847501e9099e138804084930924835423f808208fc3f88041009a149c26f423f8082157482d804c82773c9c24a84a4808301040268139801e35da026c04d0b1e0134020836e826f0ecc19a830e819b16247bb40a984ce04ea044c075011901360268d0d009a066c04481c7040602a40cd8d21044e106c06640a99a1e29bc67c800918ca178468880a9011903360e38d228113010468b405184220f52026c04d00a202240cd80cd1c510226044819b1c51022602985c7061629643e58e171c3208841d682e880a7071c71540518082387a026c08900a2066c09b85c700a6046411f8003009904de0cd8e97019b17141344089811204dc0cd8e3d0272066c0e380cd06161c2480983639c5a15841b181a903660e8c8868e0086c717ec435825702ee439489d84731c760d760258d6e8273071c71f41378112071c0cd83a5026e04e41388e1282730b0c384812f2026040c108830b02720a9e11082a705d104e66b88e4d0096124c09c430b84ba22ba09bc089038e066c74b830b05d20ecc1dc8136861717147288a6f05d717841e840898082022471942a783520e8c0d940898336010473b80410b8a0a9c1618709025e404c08182971caa35dc45680090112329c5a2859f1ce50a9e02082a7040a39e2153c041052f17147228a6f0bc203bc6bb427180ea136424981830a320ff421c835d08ce0c3a09bc183086617f409b80c484d3089c029423f8b8e06dc0299027044e194a09fc1b5022103a621e85a904e20fec243842106163cd407441398b8e03d653786d91c06097448340f3892215740cd8269027e10e40e685e901e614e41d9836281af3f1406b4041808203d40078cf881bf170c87b87090b1211cc7f5842d23460fe2020c23f00820bac06f80f504360f3415340df85d60a5c09c80df1c2504e6175813900820a5c1db8e5e852f0bac02080f5078a004c2e282971ae6037470241398022073c14e8138878b010411383cd00a50ede1e6829685d70edc11fc43d008206dc2d48473047e11643c086a91f820bac31043b781ea01041d282a794b23f0441b819c852f1c247e98a591fd61e0c7e08f03106e3a3a0cec00f1b0103d602080f5003e343407a834f052e06740154297808203d400f8e29003e0a5c1a780ae818f389c70d8e251c56031c4dd41f98b8e348a07ac1f901ea10f40168041080a0a9a1cdc5c71c550a9e6b683ed1af507e60fc80f5008233e46918d21005a089c2e642038b8a171c6b441f981ea0e940208fd31fae07e45a28053044e080c82a8e4e852f0f1470c40f5833603d40208309052e0c2415342978736343207ac29701ea010421e863711360edc1c08d0d17de152468843b787be0f7214bc30900820f646908d1f1a1a348c11382110b120a5c21683b687b30104153c053044e229c71482a7000630aa07ac0f507b201041ef870920260f7468d8d1f0c6a343207ac3d908760f7c1ee8d1d01ea344a1eec3af07b90f7e2e385c11d290f762bf900487b3010418483d91a423434113814b19f2000c5f743d9808207e628a8fd30e121e14874901300a6089c0fc8e291d1e04141d781b70c550ede31b8bee8703171c2e08d6684a7162472840ed8fae38a2020c0410336009c83b85190aae04e400880ed1c26107c70241399ae2360467c81391af903b628c855720ee002400880dd079a03b46898e4115aa396a076c38101d904e62e28ad4819f04e419084e4809f04ec0d481108083033c0cd8041074a013c1298605000e066c1d2801117fa35fc0aa80131ad90e962e285c71d2d0dc60078d6a84a7094c1b88385801e35ca1b8c00b001e0abc63f42538336094c6898e5f1cc235cc00183af0b26) (q (ReplayFast.packedGroup 6 0xf0a022c0450a29064612f816e83070024084417580ae06040ba810900120dcc00c83550efe1bb411d8ca8830300642ad821f035206041d78ca900ee109437980608303065c2c0855b043e06fc04c81a9003200241958def075e06cc6f6811b04e905d600c8e7c80af0064611404180ae0102040c3750101058e1ba853a82af0064737414b803209d2092c0191c41043e0018109803235e207ac0191c8d03ce00c8e3481db0dd45308515201e203439484a109960b5c23d831d063e417206fc25d21c9035e0bd84ee81a305ec0b240578c6e208430a8056818f006472b40c18f0a1fb2040c5bb0a2101362e087471e76007c79540458032196467640418032212a01cc5c51f4900a62e28f7a8033066c022819d009a011400c8029113638a4744801f074a0f6a014c04d008a00a406880391c523a3c73b8e5f003e0e944d840298082006404083bb0ac20be401484b7090e443415a83ef0b1e08ca040c04d008a38a47478e891cee04cc45d83d6809b010400c804d008a00640208e3d009e00246c040458032171402280d10072020411380c10a42003c83b8d771ae6360c06f8d7d01ae29ba060c081044e006402285c5018e047c2ad8b4514de1ed439987510fde201409280f3035205d412b820b018238ac71386ab0152198a063c081044e006402280d10b8a009c0159077035629bc3998125035203cc0638e1f02963082063c0d114de1d4481c803901da031a079c637000610b42c48d82818f082c12b816f02ee041406340ed8182386c4d88e248183052c455408180820064040804d801e01346b74081803201140688041007202041e9811f1c5e38cc71f810f1ade1f040048375193d02062e28019008a034428a8041007203040e08853009e1cb4303808081831e147178e330a5e38e2040c1c110a61cb40b78231032a067c191404f8382214c39681a7046100e60848038808b010400c8081008a030402740d78e66089c2ad8193230e05c2060c00f044e171480a80050a662ff2027c5c5008a29bc3998227009e388c6bd814b0181013e2e2840b07b6305c023c0031ad901160208019010201142e28e37008e156c0278e330a2a1ca40a08e2f1ade000c0048c19034a327a023c0411c7e1aac71b85c51c7216940a681a91fa643a42cd83a300e601c415c81f5008e096470b40478b8a1c2480985a50d5605740a08e2f06c60ddc7198c9f06e6011c5174081809a091a027c04107764434076404d8382142c42980050e5a08c434482b1032201cc0f8806c808b0064079829d009d00e6020868300aa093c01c4019808a01340408e4f035e00640888e968033010408f801f1d1e38a4005801919620f340c082988103013402285c5044e020407a81af01ae360c004800f1fa63f5c1ac40f581a2171408480f5035605a412b8fcc81eb034408f802b0b8a06bc707800b1f96180c64d4081809a089c2e2804500821a0c0408e0304a603d46b8408181a2391408f81091c96460c720404d809a020471e403986b600e2040c045009a171471680811c7e35bc004800f193e0d0c70b40a98b8a18342ec820a81030344719811f021238e48c18e2e8073010434180550662451c316821509ae00e42ef4045808a02040ab800d015218140098163061206bc53786d906f9058e0228157015218140098007061205867268e491c32055460d4157839e0112040c045009a02040038013015218141888e3681530104793917500aa0852040c04d1c0101160268161008a38f47278e89035e02041e68a6f0e66165c61580031b01020672f8e8902223a5c8ba80810802055c615404582c2011405482f302c505a6793849522ea02f404d84bf0da1058e7208e491c9a05a4075cc1b000635c2054c0a905e617147208e491c8a29bc399840b06a203aa022c161009a38b47178e3702c638ec31280451c7e09740ef8a41022901162e2917501e610047198a61008a0dd470b800b193d058e2e28e2f0a2a1ca42b48783015238cc7818e39027638fc12e81df08e60d720b0ce13009a1ae20a2c47310c103b61b3802915f60e1c2438555058a10cc18640a98566010424984d901da177c83883fc81030acc07640578b2213da026c041010201342c7832f00aa015c19891470c5a0a6c2ef82150356135c01cc3970071015e040804d0c0a0c240208055065e093c7068e131c063854708825d01510136026805701a31a0c02083bb067604dc21c860a80af020402686830082013c0d5827900ae0344290814704fa2d84007854d035208742d1814502ee36046c186ab04ba1674783816081a3015c1d280d106023a5a068c3a514de034412e82c3022243940a781a908e604b407ec6070462038405f40d185d638aa02bc3a51c9e39447268a6f058640e409781470c623862027c371005501360408041074a013c19d80d104e210b47078e0d082a0132027c081074a03f40de8057009e39dc00582af1961013e1d281630016003c0028d77074a072428a8729030635ec0278d7e83930abc659418380820acc0c186510bbe10cc18a834d05c601c41ba81a9022232ca0b1ce0d1c2a1aac12e8803015211cc708804b1ad5015e04083a501fa06f401581631cee3a5c180851514de1ca436c805682c700ac13480fd01020e940de8a6f0a2a1b64394805702c604440d4859300060e646b64163a072) (ReplayFast.packedGroup 6 0x14fc8728070809f147428c8419027a00340038413077a013c1b281ed0c52139c1c5404f86be18f42aa4039805200640238f211e2e3c7c6b681bd00963c3423980de805300a402780390436219408781df023e013462a8f991f2a17040aa4039809e00a4432807f0052013c4328039016a077c0cd80a10fae39ba05ac04d1ed901fe0268f96807300a4026804f0052219408340298052013c0e0810a80533994014804f1c4202d401c8f53075201fc7a281750b823d8410d83a91ebe0dcc382829f189603847ae41758cc233540048db280ff013c00691a902ea33547af83790fda20343bf85c120261f0c7b083c305b615cc09782ab1eb900e610981e300fe170401c8e7e834717841ba8898807302d471082130072068a0f8c5e10a6d078e05a8e6e834739bc73e83a90196395a014ce651c8e02d473781a30052101c03fce570a2a1cfc1d4870100fe35e2014c0390051068e71080290072101c0068007002207940d481e3191d00e610d804e8053388405a804f00523d3c7c28f8f1f1617141934029834600a47af8f531ec63d141d485c506e61984382854719a900a673781f1007200a40ff83730ef907c602781f11f4a1a2c7bd41f1864e39f20d1c00d03463d7c7a98f6319aa0ea42e2908a834f0ea43f641a380220aa4006800702ea28f40f2410780223772065c43f034502fe423837b0236026408380ca80ab02f402a80be8197032c05e40e9991e13242dc40b5809e02c62ae8544814301347a9404f809e02c401540719f02466c7a5406d988e0a847a8404f9af2004405081c1001201c41e98221009e077c036804d1f363db46748f9701d23e52038c0b1014235e40018009038207940388274816306f4050ce211af200247238e8303de0d0c654406d8f9a000c00481c100da1eac0d386cf086e126405a80b1049212d40b7828b0141079609686b1056201b207ec12d0e5a03f2039c1e5025101b6039806d03e204a20c5c23104ca062a038c50b03821b3c1bd8151034e1fe40f980710931082e2f08cc082eb05d42f18f5e81730adc6db8185190d01ae05c806b06d507d61068502822b147408a40e182a20d4c1a2866a806720840a8825b0066092c1a286ca80d7038403586b0811713e408140718a120f04045807083df171c74140b9817e02e4143868904dd07b6039806f0aea0d920f3c0190391062e0e087f9126e062c070872d0131077e0268f22810f077c1968331228e18b42ff83b900ba1114062838b010e121426b828d06c1077e13f84f5065207ba0d5c4690c31011e71081ab03ae011a0e4c561050106ae0d581c91c56077c0048d6c83bf171c1d4816d1939076618c81cb86ea1f820d5ce21008e35b400181c90356072c07b8c3e83570e6c2b081ab0a29075e14e81c70055027e2b0809e8397171c79241c99c3600446b640258ab602ec27a8441071a009423f8057081a0d0428741bd8ac2075a01bc319006d06ce1b98704835715e460b41a783821b3c12f8291017906060c08e0a834b05e422081998332175c1e4419f801a013a0c0c2430375011e0238e1881ef0c641634053869e1254015404780a6388407b80471c36075460b40539c3e38840298dff038e124c7158d0d04ba020c1ff40539bfe060471080f7033e000400180530926171c0d38e2907fe0ff4216843508020694215851509761cfc7848364834b124c15981a4834f0bf42fc849307fa0ffc22f844709c6129a0cfce21038e06040cf8e21092606042e383ff07fa35b422f8401082e069203ac49300ea0acc31d83bd018a0d941f5854a834b0ef42d6836481370ff41ff809b082204020cfc49318820c640cec3ff07fa0636216840121b5060607b8e1a810710b42e540339042092c12d8151006615442a980830a363cda0b2c8f70e0104060f6844709ce02e207bc0f71c4208b46b640f79c3e03dc71081c700cb001c05d838d02f213d40cc85d70aaa18e4287834100ca0fea07bc0f71c4203cc34b40f78022367c0088da301ee040428f87f1001a36940b2825d1b4d05962e08a6f0db20adc0b24101801a03dc6d08da5056e16940808d8503ce369a09ec5290a1a0d0408ac63f0acd04062e9867f0ae103de0088d9a81e7124c2b540bb871a104c05d40258332175c01240c788220a8a05dc58b02f100de01b8514813f106429482550545015e2ac83bd07220d9a02ad085057219da026c0191c420116022810f03a6015a022c04500320134079814b228e18b419880810032027c1e9885300aa03dc2ff84d3031a18ec22e409f80220064682404d80b2052c022851f066202041a780190022451c187842d09c604041e3813d0852188c31d90771bda04546f740458296020400c8181008a171c02680810b8e170405d889b030600641a7810f0056070438581d90d9e1d1c3fc825f0b0618ec00a816f013e17c205dc0191aca02ec6b04045803238d40c08081069e043c00c802b018e01141e98d18830302040ce8180809b013405d8f3c833b171c00c802720ee3a0a0c1c01905b202ec2034181803238d40c18081069e043c0158181018d066e2af81d68303060402241258b8e317a079c0111b55020609280810306074c0794183821e015a040c0810032084a060c0c10e6d020607a80190306031c0408ca882eb003413d404582ea060c02280190fa21c9c6548d1908ae)))) (q (q (ReplayFast.packedGroup 6 0x1ee65083831c8101d67a188831ea901ce014829d1ae101be014803900de002406e80a702d2095c1318033008e01cc30d807480e7263c4c38229025e01ca03ac17b02fa32b2037c039008e186c01481c71afa35dc1d480c1019631fc0068d72809f1ad41e140398072000403785c7009e001c0018d771ae601ae3308c7e809f00a4019806f0072011c42381bd009e000c0358d7080df00e4036c0031b05010e6598e6106ea0ea4330829f03460f7c7458e51168a038201cc047005200e402180658b8e09b202acd7303aa2ff2021cd83001200441d48cb300ca068c7304039805200cc0138047007201b400480110b8e010c0468c2101ee3952021c5c7008639140e18ca68087171c4238055009e0974362804280db00e40148033008e211c6bb81bd00aa013c035c1071af900e602380331b06004473c81bd108e00a402a804f007101966168e611ca20ea41e981b31d21015e6e080f7180d01567288c1b0b8e03dc1b48e40809f156403d847f090e015c35d850d086a06ac1514043984e03dc72d40399d2230b47308e150632124c07b87d3117a0ffc1ef8e8b086a01d2019c03900660d3c01480430056000400c8f2722ea1254001805508be111c080826309fe054a021c03900660d3c015802900323c9c8ba845f088e040427384e300de010c2584039809e091c02781c100660d3c01c404f809e00cc014806500da09140198029003217142e38f9307520c2422d80e5062e07541c4806a80db17142e38f6700323e4c1d48309069e147428c8563014203940d181d500d733dc0008c6080cb00cc014806500fe01ac00c80a919a2026c0368f40815300640048dae80db1454394801906ea01b40018dae813700640f5406b80ca01fc53786d9009e00cc014801900d60d2c04d802900323292035c0191f222ecc5d880a91ed603b403540a9803200446ed407f80ca00cc03f85150e7e02b40668009015103363948e491c821b7465040ad800e00a409384730ad6058203fc03300ca29bc36c804f019a0d2c03f800100122ff41fa8d7a80ff32ac63f83f501590196014801900ca390c0328029009e01fc00c81110352096c0f2809b801235d203fc01914de1784035cce70012376a032c07f0066013c01480df1fa643a428a873f00ca01ac0548009000607940d4809b19ae19847a440a9875236b43308701190e0004601406b9b7a002403540658152004403240df80660d3c0158033024e11cc0668111035203f2066ca6f0db2360c004800303ca06a41ac40b58222360a054c51b214e028600c916b083215ac26d844708c2118c287857b0bd901fe019834f00fd026e1d4893c80d733643308f4a80cb36f43a981f71b75013e0148019008e3872019c03300ca00ac0148033009e155c00c8f2722ea125409d81cd08be1a4c080809b08560034842404f80660f4c01980651c8a00cc032806b006601940278029003202d453786d91cf20d2c653406b801235da032c029038e00a40de80a9014201ac2e4830900ca156400c80cd1c0e084438485152026040c0978129035204446c48ebd000615e461840cd94de3b2c152820a815306f4050802900d602a445c8efc815301ac45c8ec70b8a29bc6ca85e1001232fa035c559092601aa050c0290032011c78f81c71e4222e406680a1037a3c32050c5c514b21fac53787511fa6417c355825d0222198c0d48fc7015100ce01480330142006405a85c114de40e4739821101be3f846d8800901c5037e22b8102814300a40e38029037a006405080df0b920c24725821114de40e4081812f025206a40888e9081bf08442e4830914de40e4082817d030a35c40048ca08143172418480471e423c6c78f8f0d0d56097433f87b5100a198a019c0331cea00a40e381bd061200640668e8d14de00a40508db900120b7a050ca6f038e02846fd80090bc233d2066c0471e3900ce01980cc815f168c2a7407186323c9c0c69174806700cc0388029015e00ac2e280dd1bc902be019807101be00a400c80af021600ac06e8dce815f02bc014410b805203dc53790390a2a1ca47e987bd02163d5c624800119a60dfc3aa818507860b8c2b98f55025e0c542d18874821700a401580f714de03742f08c0700023232071c85919a5037e01480df1b82037401540df805210648ba802a819b00cc0388029003202d60238f1680e3071c014403380e200cc123807f8ac61512038c51d0a3200cc2b181c10073096c01c802a809f17142e38fa080730704396885303160792019c029006606f401c804f00e2171c2e28f6680e3006475f8d8901ee000c6184039805200e40de804f08ea29bc2f0919b02bd013e00c849301fa0ff41ff81c5081e14f40718446806700e40198029009e01c47b88f771eea3dbc2e1814d14b237040d487eb005a0ab409640718a5214641238562809f00e401980290a3a14642b18853044a067c7ba80cd02263702019c0290066013c06f4033806600a40de8f4b1e9236b42e38070806700a401980df00fe039400180b480ff00a401980df00fe042a06fc5290a3214a420c856b22d60d7c0c382fb10fa0a3c23082c90c8e11ba019c0290a3a013c08580df04b6208401981c50461042e7c18f7f020f09742e386c481bf00a4027807f81ca06f403f8009016b371c6e680a182fa168203fc0e5002a01c602584730926) (ReplayFast.packedGroup 6 0x10b45f6805501ee33fa02ac5c70c9e3552026cd19003b006c00a801d00aa0132031c5c71b05015e14e80dd1b59015622d844f00a9013600d801d006e0054026806300ae01a409f8e7880d3037460380711b81015e0e3849300960ffc21689631b05013600d801d006e00540138063009a018c0348e790b8e2244089805680d3124c046804b1b7a36b460185c701ed018e079836e80a718ec2f6858310f901360e3829d1e8601c4624401d802a013400e80531d06171c0344053809a007409f80111bdd007600a801b009a0074040864b00a6080410488950c1233b40048de880a706d41d5880d14de049c45786f90946018a00ec04d002a014c7378027127e0072034c51506161cfc7be806918bd016e2e38342803b308c0da801d02223e9a029c01b1cde212413a404d9c8e005410282131846395c0348fdb03de296200dc053009a006c00a8d1f0b8209b468b4053802a014c026805b00c31704136405f948205fa02dc01500a635fc00883ab1cba30a418c838900b5014e00a801b009a39d461085c100a6145439f80691ca9014e2e08891085a03fc6bb404d9a32005402680531cfe170472b86610a2a1cfc0348beb00123022029c01b1cdd01360268e7f001a1704029405d80c2017c0d880aa80a70044074404d801a39fc00d8e6f1c8e00541d58c231952017403b8e7d0b02021400a83ab04220bf40b588250022025a00dc037002a006c03981c7092601d41c0808701120844029856f011e013403f876d207204140be8d1c811f35544118d5080a708440e3808f00a601fc3b69039020a05ec632405397f6014c5f0408f9aaa014c636408997f2354c859807e810f01d40448d1080eb021c047809101321704249856f038e01d46168823184d0266249856f038e39844118e5a8123124c2b781c71cba30a403f87671fae3a543708e8c811f021c0e3808f0122170410881c700ea30b40298be48123084465180531cc1023e04381c71cba30a403f87671fae3a541a58cae810f0bf40e48e41183601fc3b28fdb00d101fe24985770ca901ce68c801b002a01cc3a38e57184601d647b806880e7006c01b801505fa157424b87450f6612ac73f807300ea1efc1c9807e80eb08443d9836d0e8a0e8c61180750e0a337203ac17b0e5501ce03a80870f7e01cc7af40878f660db43a283a303763d143828c4a80eb159403a80731c8d01fe2ae851909d2166203ac565092e157425587b30e8a0bf411140738f660e4c24b855d01aa09ac29a401b806e01cc0f38011012e005417e81c7034a003403a8211003601fc6fc8053192501fe4118d82803700446db8211001a068400881c7017236f400d867f11e101d60088d7e80e701cc00a82fd0162069473f821100ea3e9c029800d19d901d64118e8280e7005417e8037184601cc0d28e7d006e308c0398e7f0e8e08440068ca9030a42c2039c7b3071e06ec6a3849709ea1ecc1c7836d1ebe33547b085e320c208443e7404d97ee208c5fd401d82fa24b4048804d0e760074873404d876206d4128892c806f013400a80731a4a00ac5f88d29006e01d469885c700fe34b405d85590a46349c85380cf1a5501fe0838d2480eb34a4248804b19f500de5f8802b1a5e08442e081c71a62208c0298d2d18ce156400680371a4d01ce0158e0b00e6071c09f8e1480e70134701406987621c02026cd6b002a00ac7058011038e158460a8e150b8e00dc7024015802a387400a804d1a29014e1a5817b20690136026801500a639b47318d750012171c0088ca50472394a02ec7ed22c208ea026c01500ba013400a80531cda39947038493039215bc7358e691046390a026c015009a01767328d750096124c703404d802a329400a803500a639b47218041873a39aa01ac0270119005601a801500a604fc00c8e82802b005401ac0191a310056026815700e6014c0a580f50082088417481b9037e01a402e82a7006a0054004807f086e046c36a8075013101fe00c8dec802b006400a807f19dd00d600c8035002a01fc740405d8032017467880091bdd017602e82e9074608840d48041006a01dc00a806100fe1bd40c18fd280bb0104174822100d2006462f82a718ba01fc054805d002901fe17483b9044206e40df8561026e10dc08d8249018a034c04c4075832a0a140ed405d844206e40df82e90ac2077424680990a0e0ce402e814f01660292039c07300220282039c019029600440438e0a80a701fc05880751e2e01cc78c8d9d00a6012a040c5230aae0ebc0da80f902ee24b429d873d06da1f2c282883880e701fc03a8f1d0b8201cc69b80b11e2e3c646ce805320c63c4474f81b50f6e023c7ec847306ea095c3fb8cc680eb01fc68a8075016201fc0158e65019235d203ac07f194a01fc0408073016200ac731817b014e45d420080751ca5029e0b18f68810306b403fc07301620574040815680e701fc0398daf003236ca03fc07f0032060405340a9803230da053c07300fe028600c804d1bb901fe039807e81371dac2db407f83ae3742039c073040a391a039c0730032075c0e38f4c80e700641a78073005600448ba829d041e10046a1807586ea0742039c34f00560064064829d19a101be0f885e108021e1c0a283fc807300a401c81c7005600a40198039038e3c9c8ba829d092a10b4200806f00e6002405380bf00ea)) (q (ReplayFast.packedGroup 6 0x27c275808280af00c4005809d003201240308035011e015c027408f811e026c6e783af1a01026e16e83b10135027e6ba83a91aed027601380490b8e41dc6c1408f93b2373c0b68c8a809f377c6e98c9103b2302a024c00f0063013c0188009009100c60308029003200c2027c0610052006401c80351cc50126030801500520044047850b025e00642ad8039194a00640218049009e394a03ec10d0e16070403e80a10dad01860308e34812302445f44099864a35ba030c0191c6200d471980611c76113c6b74061806a018471940918012300202ec18900b9009600c8024805f156c01740898a4e0262041c295184d01fe70b8039008501f60c7819080bb063c17740499c7200e4734402f83260244052402b8026003401580111ae201f412e802f06da01240088d6d0ad635dc63f8473106500be0088019002600bc018c0391ae900be8b5856b09b6106429482fb08c20064223916b083214a417d856b002601f40088031056600bc19f85c71ada35ec1ed8d6e806345ac20c852905f611842b584db009201f4325849d006212e44204049802201fa015c049005645aa024c561013900ae20c804910fe00aa024c07d0c96118402482f6805700ac0544049805614a420c8019056603cc2b583fb09b6111c286846105f62d14024402b968a1064294807d0c96073c02980190022004c02e83fb085a001c159800d013e022423c85f5043212bc06c82c105960a0c0ad802b02de142c0d4808281131064294807d0c96073c02980190022004c02e83fb085a001c1fe800d013e421443e828905820a4c015816f03520704041cd6f0112171c8a28515010602aa044c0890b8e409a029c89b00a500c603e864b0a52106400c856b026a00c2055ce7106363082054c019088d01f60088d8300fa00440548013002a35ba054c00d083245d42b583fb0cd2122405480db07e60ad2054c529038e106417d866904360e7c2b583a722ea122415a407d80220064031807d0022360a053cb450e8d00ae05e802b016d029667c800f002902860a18347022d026e67f8d0704ee340a04cc147021a064c2ad817304fa115408b409780c6007c026409380c6387a048c1c102e1023e00a821700650236627801118250226099813118a5021e20e851d0cda014a042c2a3018e105c06285551179020e39f91a722d500960bc8441038e02ec01281988103018c023407f81e635aa03ec01f00b901ee64a85bf193101de2e38dee80bf171c02f857c80eb17042e38dfa80e7003c6c14063800a018a038c0131ae5018e009838500c6003c084806d801e35d2031c07304c2018c038837080c701b4007806280db01b4039c00f17f901b607b826080d3143408a405d808e3672022c0fb0089015e0028014807300e400a403380660052014c029002901562e284d4809b011c021ce210032387201bc0191c8500ae27080e680371db43bb82bc802b0054023805700aa010c01b801b00ba00ac6898001009a171c6a68d5b00de31f2026c04d06a23192026cd45038631c2015c015003600dc021805700ba01a401580010006018c036402b80e63544026802a80e735546a785c7000231b41bc916480d3005400d804300ae0174101803700d20004001806d9a0619846314069800633fa02ec057008607e400d804300e600045378017000621442f08c6280af015402180370036005402b8001038e0a748ba84011a26186c68b805d03e231dc11e868a80bb0e0c63540578056071c02a404d832e01b2021c01500ae009c02680370036017403485c700021d7402183a480d3171c2e08075043639e202ec01500ba09b402b801b000635da02ec01500ae00ac026801b1cde0eac03b85c7041201a413a825b1c8e06a40b3904b02b208bc39e84a3099e02ac7ed904300ba11ec15d830706061e640784069832e01a4036c58100d901de00a80571cde0eac03b8d7902da024a03bc0371cad01d63ae8f9e80db08ac09581490259015e0268027127d013602a80370036005402685c700ae01d403d8201041200ac000806d00ee020c793407b80ae01342e3805503ae3a4203ac057009a171c02a801b00e608041048001038e01b67b2889519e5015e02b804d0b8e015401b801b002a01d40368201041200ac304800100ee3d6c04d8cd880ef00048ba840100f63912036c1d700d901d602685c700e6009c10082090c121fc47284057806e396c02685c70b82015401b801b00ea0804104802b0c1201dc7a580571e8d01de0eb80031b9901d602685c700aa00dc00a82fd040208243048075038e3d2a03ac1c70392127a026c015006e006c03a8077009a00040018de10cc2324a026c0270002000c1d8868b05aa1c244ec8613191a0c543e18ddf06fe054402640779cb6000c0008dc119120eac8454075803601cc03a8001000636dc0e18c9280eb006c00a803700aa01cc03a8003000202e42778d89190e22442498f2d00f901d600080031b5a035c644407380aa005400d82fd0ac20a040018d6a80d3171474040558a86006a026c0af0ae500de003801a803b16fc136401b80aa007400d8037002a013468c806917de07540328d5480d303745f6807119fd013602a801b002a116c02640558036013401b801d002a01545fa80691a9e0c640388d5b0b8e0b1a034c0111a0501560e380f30926012c1fe83ff0802) (q (ReplayFast.packedGroup 6 0x94005801f014e00bc12087390dfa171c19081b708ee3e9a009c01d0022001400380451cdd00460318047001604c4008870102ca1dbc3bb90130e660052008c00b0026008418c801905c612a452c8723112e175409880a300461ba4398801080430c64005801300320b8c0988fdb0dce3f0418280230042048c22584d1004e0ccc86a8236804f001458c401982621d943b687291f8240e428a8015824607ec44b40138632002c040803b0262189c32a87651f8200460fd8122801f0014723400d800a38d2003ce65000b0064003806d000a003409c8006801b001c007800700e200440068d7d06e61a2c2e385851b05003630d80651b05001600681c7000e004c00c8d751ae6360c00285c701ee2ff2008cd6b001b003c003c019001a381c01c800d1c02003400380110412081c7fd4011801a001c0d783a0800f001c701400d803200346ba800d0086004400a800d0012009c00c8ca51ca6005c3c3876d08ca398c24987f1009601047364015801a001c01b400d801a00540038e18802b00540908131001a001c0754015801a00e40038e2c801b009c01c80151c2e00646b78099002e1e1c3b68011001a119471987f100b638fa00bd0390db2224c0fe80d0802b06bc00b802d005600540038c1a8057005c0038003005500b61d08209040e3ef2015cd6d1ae2007c05a4017802a00e400380171c5a00c40488c0113721cec809889d1c7600ac02580dd188611cc249802d106a38ca018c0031add005e6cc8003187900560188039000e38b40188017007200540e38e3302820754717403183a6011a00ac0150072385c00a8039005a059c39d90131ade00e400c8099113a38ec015804b001a124c2178e32802b00b40b3801900620464019801500fe35d460f80110012394c652806f02f6398c01f8493010a0ed440e4031805a059c39d90130e821e14394873d1f82006460f8031008604c404a811c806300647828da90012333444e8e3b0056012c7998465092638ca016c25d005a38fc0398019007239b2016c2090741003672980391c5d001e00d802d000e0032016c01d005a00c46144007807a113c003402d8b8200f41368006803b018c026401b80060032003c0350016024c003804f003e012473a8e791ce60144077801c800f002c049801f000e171c73c4007807a013c16383150036012400c8007005a021c02584db00d2111a00dc03d0126013c738800b057e006c81c8733204607ec1e540498016024c00f80550092171c1f68f9c80930124029803d228a10b4016800680a7014c02ac55b214e0122029c049005600f473883171ca901260058093003e0d24024889b1ce1013e72a8011001901261ed800a804b0094005403d801a006401e8031079d00f603180428063074c005402f8032429c3a340258e120bb452c400d9af2001e017800b00c635b400f8019000e007401a8025001a37d46ed8dcd1bf6379c6fe889b05a20ea46fc842d060e3f6c263400d804a00d400e800d003200bc0318d6d009e00f46e98dd71bb2373c44d8dd505e20614018403d8016018c6b6804f004a00d4006801f1aee00f460887df0cc2000464b403d805e007401a804f1aee003401e889b009237dc1b9805e807b171c330803c8093002c01a80631ada35dc00f8048809f009401a801d000e0064017800b00c635b400f8dc51b7e37246e08dcb0093173c21685c702fd00960038d73009200d4006800b003200bc0278025006301e46454025801600bc01a8049009e170c163802500623242027c5c300320d446ef8dcf00620b1a024c035001a001c00580631ada007c6098dcd1bce002c00f80191bb600041678c9880630c542e38a591f821ed43f78fd321d21aac11380550b12168c17f859a803b00646ba801d000e35ca00ec03500c635b400e802f004a25740358ddf1136184a012c00d0185007600580631ada007c2df8d82801b018c6b6800d0b82002c0988709202618c2006c0191aea003400580631ada04c400e80070016018c6b6800d01ee37240178dc5003e372c85385cf0ac210b40bf8dc0803b07a4005400d8016001c0318d6d003200bc00f85c71bea376c6e68dfb063214740ce87df03ea014a003c00b0032001c006802b005e018c6b6801f0062009444d8ddf1bea374c00e8df2806300ac005801f0062158489c8df51be632446058df10b7e1a32018c02b0016006400f804f00620124393878500f6015c2df8ddb1bce069c6fc4031801604c401580630e1200c4809808a80af375c6fb81a71bc5013e609804f17c5012609880490b7e37dc1e18c948093007c64c856d1bf100c652c8fc10e12404c16e800b003e00c4046856d05a6156c6fc40318e12404c015800b009200c42b0804f026215b44518102809f303c6068067180d00c652c8fc10e12404c018800a809329647e087092026002c2ad803185a62ff2017c00b00c635b4099801f005e00c40918733009100c600580631ada007c01781330062040c81c80498b8e01d403b802b0032373400d8dda806307ec017c00b00c60f6c6b6400b809235e4018800b009201c2005c00b00c200c40a3850b0112006402480351aea33e46bb83951af9002e00c8049006200d402b80050016013c0178d8d1c1207840e58c80805f01840188059005e001400c8049006a0a7403e8d8300ba35d46c08d77074a) (ReplayFast.packedGroup 2 0x1d0016074c0068007003a0014000812518be29bc60486d900120d2c5f5400180020014006800f14de171c0018dee801f00740038005002e32a2006c0970017003403180050051001e0028235001e001c00d80051845001e00780050026158400e8011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36363 : (runProg 6 (evenMask 217) (s36363,get4 s36363 0) p36363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h53 h55 h66 h75 h89 h115 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36363 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3868,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u25 (R u9 Z1264 9) 25),Z5776,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨Z2136,(R Z6751 u10 10),Z2136,Z2136⟩,⟨Z3006,(R (R (R Z7294 u11 11) u13 13) u75 75),Z3006,Z3006⟩⟩,⟨⟨Z383,Z5336,Z383,Z383⟩,⟨(R u32 Z1535 32),Z5956,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,(R (R Z6902 u10 10) u13 13),Z2327,Z2327⟩,⟨Z3164,(R (R (R Z7381 u11 11) u41 41) u75 75),Z3164,Z3164⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5464,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z6234 u11 11) u13 13) u75 75),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R Z7044 u10 10),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3397,(R Z7488 u13 13),Z3397,Z3397⟩⟩,⟨⟨Z1105,Z5616,Z1105,Z1105⟩,⟨Z1948,Z6448,Z1948,Z1948⟩,⟨Z2774,(R (R (R Z7186 u10 10) u11 11) u75 75),Z2774,Z2774⟩,⟨Z3663,Z7762,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4804,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1358 u89 89),Z5801,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2179,(R (R Z6771 u11 11) u75 75),Z2179,Z2179⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R (R Z7313 u11 11) u41 41) u75 75),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z508 u73 73),Z5373,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1579 32),Z6032,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),(R (R Z6920 u11 11) u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3206,(R Z7403 u13 13),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5501,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1834,(R (R Z6276 u11 11) u75 75),Z1834,Z1834⟩,⟨(R u113 Z2552 113),(R (R Z7066 u11 11) u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z7538,Z3488,Z3488⟩⟩,⟨⟨Z1144,Z5662,Z1144,Z1144⟩,⟨Z1976,Z6564,Z1976,Z1976⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z7209 u10 10),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3758,Z7817,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5001,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1431 32),Z5827,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,Z6805,Z2236,Z2236⟩,⟨Z3093,(R (R Z7333 u11 11) u75 75),Z3093,Z3093⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5410,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1643 96),Z6080,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),(R Z6945 u13 13),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7427 u13 13) u41 41),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1016,Z5548,Z1016,Z1016⟩,⟨Z1858,(R Z6341 u13 13),Z1858,Z1858⟩,⟨(R (R Z2652 u50 50) u51 51),Z7108,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3524,Z7643,Z3524,Z3524⟩⟩,⟨⟨Z1186,Z5707,Z1186,Z1186⟩,⟨(R Z2024 u119 119),Z6628,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u49 (R u25 Z2902 25) 49),(R Z7249 u10 10),(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5192,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1501,Z5863,Z1501,Z1501⟩,⟨(R u112 Z2273 112),Z6883,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3126 u53 53),(R (R Z7361 u11 11) u75 75),(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨Z764,Z5433,Z764,Z764⟩,⟨(R (R Z1733 u33 33) u50 50),Z6160,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6998,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3337,(R Z7458 u13 13),Z3337,Z3337⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5571,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1911,Z6389,Z1911,Z1911⟩,⟨(R u113 Z2726 113),(R Z7155 u41 41),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3620,(R Z7670 u41 41),Z3620,Z3620⟩⟩,⟨⟨(R u32 Z1221 32),Z5743,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z6713,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2968 u50 50),(R Z7267 u10 10),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3874,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u25 (R u9 Z1273 9) 25),Z5782,(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R (R Z2159 u10 10) u41 41),(R (R Z6757 u10 10) u41 41),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3018,(R (R (R Z7299 u11 11) u13 13) u75 75),Z3018,Z3018⟩⟩,⟨⟨Z404,Z5349,Z404,Z404⟩,⟨(R u96 Z1549 96),Z5976,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2333,(R Z6907 u10 10),Z2333,Z2333⟩,⟨Z3176,(R (R Z7386 u11 11) u75 75),Z3176,Z3176⟩⟩,⟨⟨(R u66 Z921 66),Z5476,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1796,(R (R Z6244 u11 11) u75 75),Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R Z7051 u10 10),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3436,Z7495,Z3436,Z3436⟩⟩,⟨⟨Z1122,Z5624,Z1122,Z1122⟩,⟨Z1954,(R Z6468 u41 41),Z1954,Z1954⟩,⟨Z2782,(R (R Z7190 u10 10) u13 13),Z2782,Z2782⟩,⟨Z3672,(R Z7776 u41 41),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4872,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1395,Z5809,Z1395,Z1395⟩,⟨Z2185,(R (R Z6776 u11 11) u75 75),Z2185,Z2185⟩,⟨Z3056,(R (R Z7318 u11 11) u75 75),Z3056,Z3056⟩⟩,⟨⟨(R Z614 u75 75),Z5380,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1600 96),Z6045,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z6925 u11 11) u41 41) u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3211,(R Z7408 u13 13),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5505,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1843,(R (R Z6292 u11 11) u75 75),Z1843,Z1843⟩,⟨(R u113 Z2556 113),(R (R Z7075 u13 13) u41 41),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,(R Z7547 u41 41),Z3496,Z3496⟩⟩,⟨⟨Z1148,Z5678,Z1148,Z1148⟩,⟨(R u55 Z1989 55),Z6580,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2844 55),(R Z7218 u10 10),(R u55 Z2844 55),(R u55 Z2844 55)⟩,⟨Z3762,(R Z7830 u41 41),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z287,Z5053,Z287,Z287⟩,⟨(R u96 Z1445 96),Z5833,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,Z6821,Z2242,Z2242⟩,⟨Z3104,(R (R Z7337 u11 11) u75 75),Z3104,Z3104⟩⟩,⟨⟨Z702,Z5414,Z702,Z702⟩,⟨(R u96 Z1648 96),Z6100,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),(R Z6952 u41 41),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7432 u13 13),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1021,Z5555,Z1021,Z1021⟩,⟨Z1866,(R Z6347 u13 13),Z1866,Z1866⟩,⟨Z2672,Z7113,Z2672,Z2672⟩,⟨Z3533,Z7650,Z3533,Z3533⟩⟩,⟨⟨(R Z1196 u119 119),Z5714,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R Z2028 u119 119),(R Z6648 u41 41),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2946,(R Z7254 u10 10),Z2946,Z2946⟩,Z3818⟩⟩,⟨⟨⟨Z336,Z5264,Z336,Z336⟩,⟨Z1508,Z5869,Z1508,Z1508⟩,⟨(R u112 Z2280 112),Z6887,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3133,(R (R Z7365 u11 11) u75 75),Z3133,Z3133⟩⟩,⟨⟨Z777,Z5437,Z777,Z777⟩,⟨Z1749,(R (R (R Z6172 u10 10) u11 11) u75 75),Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R Z7009 u41 41),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3357,(R (R Z7469 u13 13) u41 41),Z3357,Z3357⟩⟩,⟨⟨Z1070,Z5577,Z1070,Z1070⟩,⟨(R (R Z1922 u69 69) u97 97),Z6398,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2749,Z7172,Z2749,Z2749⟩,⟨Z3637,(R Z7734 u41 41),Z3637,Z3637⟩⟩,⟨⟨(R u96 Z1236 96),Z5748,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z6718,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2989,(R (R Z7273 u10 10) u41 41),Z2989,Z2989⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3881,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u25 Z1316 25),Z5786,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2166,(R Z6762 u10 10),Z2166,Z2166⟩,⟨(R Z3025 u51 51),(R (R (R Z7304 u11 11) u13 13) u75 75),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z498,Z5362,Z498,Z498⟩,⟨(R u96 Z1559 96),Z5996,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,(R Z6911 u10 10),Z2338,Z2338⟩,⟨Z3191,(R (R Z7391 u11 11) u75 75),Z3191,Z3191⟩⟩,⟨⟨(R u66 Z925 66),Z5480,(R u66 Z925 66),(R u66 Z925 66)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6260 u11 11) u75 75),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2484 112),(R (R Z7056 u11 11) u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3454,Z7522,Z3454,Z3454⟩⟩,⟨⟨Z1127,Z5631,Z1127,Z1127⟩,⟨Z1958,Z6488,Z1958,Z1958⟩,⟨Z2786,(R (R (R Z7195 u10 10) u13 13) u41 41),Z2786,Z2786⟩,⟨Z3710,Z7786,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z187,Z4899,Z187,Z187⟩,⟨(R (R Z1409 u75 75) u89 89),Z5814,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2214 u11 11),(R Z6781 u13 13),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3067,(R (R Z7323 u11 11) u75 75),Z3067,Z3067⟩⟩,⟨⟨Z648,Z5389,Z648,Z648⟩,⟨(R u96 Z1604 96),Z6056,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R (R Z6930 u11 11) u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u55 Z3226 55),(R (R Z7416 u13 13) u41 41),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z992,Z5526,Z992,Z992⟩,⟨Z1847,(R Z6315 u13 13),Z1847,Z1847⟩,⟨Z2628,(R Z7081 u13 13),Z2628,Z2628⟩,⟨Z3505,Z7566,Z3505,Z3505⟩⟩,⟨⟨Z1162,Z5684,Z1162,Z1162⟩,⟨(R u55 Z1996 55),Z6597,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2878,(R Z7230 u10 10),Z2878,Z2878⟩,⟨Z3767,Z7852,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5098,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u96 Z1456 96),Z5847,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),(R Z6849 u41 41),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,(R (R Z7342 u11 11) u75 75),Z3109,Z3109⟩⟩,⟨⟨Z706,Z5418,Z706,Z706⟩,⟨(R u96 Z1652 96),Z6120,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),Z6973,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3318,(R Z7447 u13 13),Z3318,Z3318⟩⟩,⟨⟨Z1025,Z5559,Z1025,Z1025⟩,⟨Z1873,Z6356,Z1873,Z1873⟩,⟨(R Z2678 u115 115),Z7132,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3561,Z7654,Z3561,Z3561⟩⟩,⟨⟨(R u32 Z1206 32),Z5721,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z6668,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2952,(R (R Z7258 u10 10) u41 41),Z2952,Z2952⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5313,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1515 u89 89),Z5874,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2287 112),Z6893,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3145,(R (R Z7371 u11 11) u75 75),Z3145,Z3145⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5441,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u66 Z1753 66),(R Z6200 u10 10),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u48 Z2459 48),(R Z7021 u41 41),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3380,(R Z7474 u13 13),Z3380,Z3380⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5584,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1929,Z6412,Z1929,Z1929⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R (R Z7176 u10 10) u11 11) u75 75),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3644,Z7743,Z3644,Z3644⟩⟩,⟨⟨(R u96 Z1244 96),Z5758,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),(R Z6733 u13 13),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2995 u121 121),(R Z7278 u10 10),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨Z158,Z3886,Z158,Z158⟩,⟨(R Z1354 u89 89),Z5792,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2170,(R (R Z6766 u11 11) u75 75),Z2170,Z2170⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7308 u11 11) u75 75),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u66 Z502 66),Z5369,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u32 Z1574 32),Z6012,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2342,(R Z6916 u10 10),Z2342,Z2342⟩,⟨Z3201,(R Z7398 u13 13),Z3201,Z3201⟩⟩,⟨⟨Z936,Z5487,Z936,Z936⟩,⟨Z1822,(R (R (R Z6267 u11 11) u41 41) u75 75),Z1822,Z1822⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R Z7061 u11 11) u41 41) u75 75),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩,⟨Z3460,(R Z7532 u41 41),Z3460,Z3460⟩⟩,⟨⟨Z1131,Z5648,Z1131,Z1131⟩,⟨Z1969,(R Z6544 u41 41),Z1969,Z1969⟩,⟨(R u55 Z2807 55),(R Z7202 u10 10),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3735,(R Z7800 u41 41),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z262,Z4948,Z262,Z262⟩,⟨(R u32 Z1420 32),Z5823,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2226,(R Z6787 u13 13),Z2226,Z2226⟩,⟨Z3078,(R (R Z7327 u11 11) u75 75),Z3078,Z3078⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5396,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1608 96),Z6068,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),(R Z6937 u13 13),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3260,(R Z7421 u13 13),Z3260,Z3260⟩⟩,⟨⟨Z1005,Z5540,Z1005,Z1005⟩,⟨Z1852,(R (R Z6323 u13 13) u41 41),Z1852,Z1852⟩,⟨Z2648,Z7090,Z2648,Z2648⟩,⟨Z3515,(R Z7612 u41 41),Z3515,Z3515⟩⟩,⟨⟨Z1175,Z5702,Z1175,Z1175⟩,⟨Z2014,Z6608,Z2014,Z2014⟩,⟨(R Z2891 u119 119),(R Z7235 u10 10),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3774⟩⟩,⟨⟨⟨Z300,Z5179,Z300,Z300⟩,⟨(R u25 Z1477 25),Z5852,(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨(R u48 Z2259 48),(R Z6864 u41 41),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3117,(R (R Z7356 u11 11) u75 75),Z3117,Z3117⟩⟩,⟨⟨Z723,Z5429,Z723,Z723⟩,⟨(R u96 Z1657 96),Z6136,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),Z6981,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3328,(R Z7452 u13 13),Z3328,Z3328⟩⟩,⟨⟨Z1040,Z5564,Z1040,Z1040⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6372,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),Z7142,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3616,Z7664,Z3616,Z3616⟩⟩,⟨⟨(R u32 Z1215 32),Z5729,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z6688,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2959,(R Z7263 u10 10),Z2959,Z2959⟩,Z3829⟩⟩,⟨⟨⟨Z377,Z5330,Z377,Z377⟩,⟨(R u32 Z1523 32),Z5930,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2316 u41 41),Z6898,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨(R Z3156 u121 121),(R (R Z7376 u11 11) u75 75),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5456,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u66 Z1757 66),(R Z6216 u10 10),(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R u48 Z2465 48),(R (R (R Z7037 u10 10) u11 11) u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3390,(R Z7481 u13 13),Z3390,Z3390⟩⟩,⟨⟨Z1099,Z5597,Z1099,Z1099⟩,⟨Z1934,Z6428,Z1934,Z1934⟩,⟨Z2763,(R (R (R (R Z7181 u10 10) u11 11) u41 41) u75 75),Z2763,Z2763⟩,⟨Z3656,(R Z7748 u41 41),Z3656,Z3656⟩⟩,⟨⟨(R u25 (R u9 Z1257 9) 25),Z5765,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6745,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2999,(R Z7286 u10 10),Z2999,Z2999⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3869,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u25 (R u9 Z1266 9) 25),Z5779,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨Z2150,(R Z6752 u10 10),Z2150,Z2150⟩,⟨Z3009,(R (R (R Z7295 u11 11) u13 13) u75 75),Z3009,Z3009⟩⟩,⟨⟨Z386,Z5337,Z386,Z386⟩,⟨(R u96 Z1546 96),(R Z5963 u10 10),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,(R Z6903 u10 10),Z2328,Z2328⟩,⟨Z3165,(R (R (R Z7382 u11 11) u41 41) u75 75),Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5469,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z6236 u11 11) u13 13) u75 75),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R Z7045 u10 10),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3399,Z7491,Z3399,Z3399⟩⟩,⟨⟨Z1113,Z5617,Z1113,Z1113⟩,⟨Z1950,Z6456,Z1950,Z1950⟩,⟨Z2779,(R (R (R Z7187 u10 10) u11 11) u75 75),Z2779,Z2779⟩,⟨Z3665,Z7768,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4809,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1359,Z5803,Z1359,Z1359⟩,⟨Z2182,(R (R (R Z6772 u11 11) u41 41) u75 75),Z2182,Z2182⟩,⟨Z3052,(R (R Z7314 u11 11) u75 75),Z3052,Z3052⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5374,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1581 32),(R Z6036 u10 10),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R (R Z6922 u11 11) u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3207,(R (R Z7404 u13 13) u41 41),Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5502,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1837,(R (R Z6284 u11 11) u75 75),Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R (R Z7067 u11 11) u75 75),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,(R Z7539 u41 41),Z3489,Z3489⟩⟩,⟨⟨Z1145,Z5668,Z1145,Z1145⟩,⟨Z1977,Z6568,Z1977,Z1977⟩,⟨Z2840,(R Z7210 u10 10),Z2840,Z2840⟩,⟨Z3759,(R Z7822 u41 41),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5028,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u32 Z1432 32),Z5828,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2237 u75 75),Z6808,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3099,(R (R Z7334 u11 11) u75 75),Z3099,Z3099⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5411,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1644 96),Z6084,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z6946,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7428 u13 13),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1017,Z5550,Z1017,Z1017⟩,⟨Z1860,(R Z6343 u13 13),Z1860,Z1860⟩,⟨Z2665,Z7109,Z2665,Z2665⟩,⟨Z3525,Z7644,Z3525,Z3525⟩⟩,⟨⟨Z1188,Z5709,Z1188,Z1188⟩,⟨Z2025,(R Z6632 u41 41),Z2025,Z2025⟩,⟨(R u49 Z2904 49),(R (R Z7250 u10 10) u41 41),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5209,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1502,Z5864,Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R Z6884 u10 10),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3127 u53 53),(R (R Z7362 u11 11) u75 75),(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨Z765,Z5434,Z765,Z765⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6164,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6999,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3339,(R Z7459 u13 13),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5573,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1918 u97 97),Z6391,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2731 u119 119),(R Z7156 u41 41),(R Z2731 u119 119),(R Z2731 u119 119)⟩,⟨Z3632,(R Z7671 u41 41),Z3632,Z3632⟩⟩,⟨⟨(R u96 Z1229 96),Z5744,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),(R Z6714 u10 10),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2970 u50 50),(R Z7269 u10 10),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3875,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u25 (R Z1276 u17 17) 25),Z5783,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R Z2162 u10 10),(R Z6758 u10 10),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3020 u51 51),(R (R (R (R Z7300 u11 11) u13 13) u41 41) u75 75),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z405,Z5353,Z405,Z405⟩,⟨(R u96 Z1556 96),Z5980,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2334,(R Z6908 u10 10),Z2334,Z2334⟩,⟨Z3181,(R (R Z7387 u11 11) u75 75),Z3181,Z3181⟩⟩,⟨⟨Z922,Z5477,Z922,Z922⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6248 u11 11) u75 75),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2479 112),(R (R (R Z7053 u11 11) u13 13) u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3437,Z7502,Z3437,Z3437⟩⟩,⟨⟨Z1124,Z5628,Z1124,Z1124⟩,⟨Z1955,Z6472,Z1955,Z1955⟩,⟨Z2783,(R (R Z7192 u10 10) u13 13),Z2783,Z2783⟩,⟨Z3675,(R Z7777 u41 41),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4874,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1404,Z5811,Z1404,Z1404⟩,⟨Z2188,(R (R Z6777 u11 11) u75 75),Z2188,Z2188⟩,⟨Z3060,(R (R Z7319 u11 11) u75 75),Z3060,Z3060⟩⟩,⟨⟨(R Z616 u75 75),Z5381,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1601 96),Z6046,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R (R Z6926 u11 11) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u55 Z3222 55),(R Z7409 u13 13),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5507,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1844,(R Z6296 u13 13),Z1844,Z1844⟩,⟨(R u113 Z2557 113),(R Z7076 u13 13),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,(R Z7549 u41 41),Z3498,Z3498⟩⟩,⟨⟨(R u55 Z1152 55),Z5679,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z1990,Z6584,Z1990,Z1990⟩,⟨(R u55 Z2846 55),(R (R Z7220 u10 10) u41 41),(R u55 Z2846 55),(R u55 Z2846 55)⟩,⟨Z3763,(R Z7831 u41 41),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z288,Z5055,Z288,Z288⟩,⟨(R u96 Z1446 96),Z5835,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),(R Z6822 u41 41),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,(R (R Z7338 u11 11) u75 75),Z3105,Z3105⟩⟩,⟨⟨Z703,Z5415,Z703,Z703⟩,⟨(R u96 Z1649 96),(R Z6104 u10 10),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),Z6953,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7433 u13 13),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1022,Z5556,Z1022,Z1022⟩,⟨Z1869,(R Z6348 u13 13),Z1869,Z1869⟩,⟨(R Z2675 u115 115),Z7116,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3553,Z7651,Z3553,Z3553⟩⟩,⟨⟨(R Z1198 u119 119),Z5715,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2029 u119 119),(R Z6652 u41 41),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2947,(R Z7255 u10 10),Z2947,Z2947⟩,Z3820⟩⟩,⟨⟨⟨Z346,Z5283,Z346,Z346⟩,⟨Z1512,Z5870,Z1512,Z1512⟩,⟨(R u112 Z2281 112),Z6889,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3134,(R (R Z7367 u11 11) u75 75),Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5438,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1750,(R Z6180 u10 10),Z1750,Z1750⟩,⟨(R u112 Z2436 112),(R Z7016 u41 41),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3359,(R (R Z7471 u13 13) u41 41),Z3359,Z3359⟩⟩,⟨⟨Z1072,Z5580,Z1072,Z1072⟩,⟨(R (R Z1923 u69 69) u97 97),Z6400,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2750,(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),Z2750,Z2750⟩,⟨Z3639,Z7740,Z3639,Z3639⟩⟩,⟨⟨(R u96 Z1238 96),Z5750,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),(R Z6724 u41 41),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2992,(R (R Z7275 u10 10) u41 41),Z2992,Z2992⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3882,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R Z1333 u10 10),Z5787,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2167,(R Z6763 u10 10),Z2167,Z2167⟩,⟨Z3031,(R (R (R Z7305 u11 11) u13 13) u75 75),Z3031,Z3031⟩⟩,⟨⟨(R u66 Z499 66),Z5363,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u96 Z1560 96),Z6000,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2339,(R Z6912 u10 10),Z2339,Z2339⟩,⟨Z3192,(R (R Z7395 u11 11) u75 75),Z3192,Z3192⟩⟩,⟨⟨(R u66 Z926 66),Z5484,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6262 u11 11) u75 75),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2487 112),(R (R Z7058 u11 11) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3455,(R Z7524 u41 41),Z3455,Z3455⟩⟩,⟨⟨Z1128,Z5634,Z1128,Z1128⟩,⟨Z1959,Z6492,Z1959,Z1959⟩,⟨(R u55 Z2795 55),(R (R Z7197 u10 10) u13 13),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3715,Z7796,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4900,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1411 u75 75),Z5815,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2217,(R Z6784 u13 13),Z2217,Z2217⟩,⟨Z3073,(R (R Z7324 u11 11) u75 75),Z3073,Z3073⟩⟩,⟨⟨Z654,Z5393,Z654,Z654⟩,⟨(R u96 Z1605 96),Z6062,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R (R Z6931 u11 11) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u55 Z3228 55),(R Z7417 u13 13),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z993,Z5529,Z993,Z993⟩,⟨Z1848,(R Z6319 u13 13),Z1848,Z1848⟩,⟨Z2645,Z7082,Z2645,Z2645⟩,⟨Z3506,Z7588,Z3506,Z3506⟩⟩,⟨⟨(R u55 Z1163 55),Z5686,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z2004,Z6599,Z2004,Z2004⟩,⟨Z2885,(R (R Z7231 u10 10) u41 41),Z2885,Z2885⟩,Z3769⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5137,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u96 Z1457 96),Z5848,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),Z6850,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3111,(R (R Z7353 u11 11) u75 75),Z3111,Z3111⟩⟩,⟨⟨Z716,Z5422,Z716,Z716⟩,⟨(R u96 Z1654 96),Z6124,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),Z6974,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3320,(R Z7448 u13 13),Z3320,Z3320⟩⟩,⟨⟨Z1031,Z5560,Z1031,Z1031⟩,⟨(R (R Z1892 u33 33) u53 53),Z6362,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2679 u115 115),Z7134,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3564,(R Z7660 u41 41),Z3564,Z3564⟩⟩,⟨⟨(R u32 Z1209 32),Z5723,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z6672,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2953,(R Z7259 u10 10),Z2953,Z2953⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5314,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1516,Z5906,Z1516,Z1516⟩,⟨Z2295,(R Z6894 u41 41),Z2295,Z2295⟩,⟨(R Z3152 u121 121),(R (R Z7372 u11 11) u75 75),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5442,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u66 Z1754 66),(R Z6204 u10 10),(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u48 Z2461 48),Z7030,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3384,(R Z7476 u13 13),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5585,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1930,Z6416,Z1930,Z1930⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z7178 u10 10) u11 11) u75 75),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3645,Z7745,Z3645,Z3645⟩⟩,⟨⟨(R u96 Z1245 96),Z5759,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z6736,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2996 u121 121),(R Z7280 u10 10),(R Z2996 u121 121),(R Z2996 u121 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨Z159,Z4789,Z159,Z159⟩,⟨(R Z1355 u89 89),Z5793,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2171,(R (R Z6767 u11 11) u75 75),Z2171,Z2171⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7310 u11 11) u75 75),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R u66 Z503 66),Z5370,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u32 Z1575 32),Z6020,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2343,(R (R (R Z6917 u11 11) u13 13) u75 75),Z2343,Z2343⟩,⟨Z3202,(R Z7399 u13 13),Z3202,Z3202⟩⟩,⟨⟨Z941,Z5490,Z941,Z941⟩,⟨Z1828,(R (R (R Z6268 u11 11) u41 41) u75 75),Z1828,Z1828⟩,⟨(R u113 Z2549 113),(R (R Z7062 u11 11) u75 75),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,Z7534,Z3462,Z3462⟩⟩,⟨⟨Z1140,Z5649,Z1140,Z1140⟩,⟨Z1971,Z6548,Z1971,Z1971⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z7203 u10 10),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3739,(R Z7802 u41 41),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z263,Z4953,Z263,Z263⟩,⟨(R u32 Z1425 32),Z5824,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2227,(R Z6788 u13 13),Z2227,Z2227⟩,⟨Z3080,(R (R Z7329 u11 11) u75 75),Z3080,Z3080⟩⟩,⟨⟨(R Z667 u73 73),Z5399,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1631 32),Z6072,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2385 112),(R Z6940 u13 13),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3261 u119 119),(R Z7422 u13 13),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1009,Z5541,Z1009,Z1009⟩,⟨Z1853,(R (R Z6324 u13 13) u41 41),Z1853,Z1853⟩,⟨(R (R Z2649 u50 50) u51 51),Z7093,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3517,(R Z7615 u41 41),Z3517,Z3517⟩⟩,⟨⟨Z1177,Z5703,Z1177,Z1177⟩,⟨Z2016,Z6612,Z2016,Z2016⟩,⟨Z2892,(R Z7236 u10 10),Z2892,Z2892⟩,Z3793⟩⟩,⟨⟨⟨Z308,Z5183,Z308,Z308⟩,⟨Z1481,Z5853,Z1481,Z1481⟩,⟨(R u48 Z2260 48),(R Z6866 u41 41),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3118,(R (R Z7357 u11 11) u75 75),Z3118,Z3118⟩⟩,⟨⟨Z724,Z5430,Z724,Z724⟩,⟨(R u96 Z1658 96),Z6140,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),Z6992,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3331,(R (R Z7454 u13 13) u41 41),Z3331,Z3331⟩⟩,⟨⟨Z1041,Z5565,Z1041,Z1041⟩,⟨Z1899,(R Z6376 u41 41),Z1899,Z1899⟩,⟨(R u113 Z2714 113),Z7151,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3617,Z7666,Z3617,Z3617⟩⟩,⟨⟨(R u32 Z1216 32),Z5731,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z6704,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2962,(R Z7264 u10 10),Z2962,Z2962⟩,Z3830⟩⟩,⟨⟨⟨Z378,Z5331,Z378,Z378⟩,⟨(R u32 Z1532 32),Z5934,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2318 u13 13) u41 41),Z6899,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨(R Z3157 u121 121),(R (R (R Z7377 u11 11) u41 41) u75 75),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z883,Z5460,Z883,Z883⟩,⟨(R Z1759 u97 97),(R Z6224 u10 10),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2466 48),(R (R Z7038 u10 10) u13 13),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3393,(R Z7482 u13 13),Z3393,Z3393⟩⟩,⟨⟨Z1101,Z5604,Z1101,Z1101⟩,⟨Z1936,Z6432,Z1936,Z1936⟩,⟨Z2768,(R (R (R Z7182 u10 10) u11 11) u75 75),Z2768,Z2768⟩,⟨Z3658,(R Z7752 u41 41),Z3658,Z3658⟩⟩,⟨⟨(R u25 Z1258 25),Z5766,(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6747,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3000,(R Z7291 u10 10),Z3000,Z3000⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3870,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u25 Z1267 25),Z5780,(R u25 Z1267 25),(R u25 Z1267 25)⟩,⟨Z2153,(R Z6755 u10 10),Z2153,Z2153⟩,⟨Z3011,(R (R (R Z7297 u11 11) u13 13) u75 75),Z3011,Z3011⟩⟩,⟨⟨Z400,Z5339,Z400,Z400⟩,⟨(R u96 Z1547 96),(R Z5964 u10 10),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2330,(R Z6904 u10 10),Z2330,Z2330⟩,⟨Z3166,(R (R Z7383 u11 11) u75 75),Z3166,Z3166⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5472,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6241 u11 11) u75 75),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R (R Z7046 u10 10) u41 41),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3433,Z7492,Z3433,Z3433⟩⟩,⟨⟨Z1114,Z5621,Z1114,Z1114⟩,⟨Z1951,Z6460,Z1951,Z1951⟩,⟨Z2780,(R (R Z7188 u10 10) u13 13),Z2780,Z2780⟩,⟨Z3668,(R Z7769 u41 41),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4830,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1360,Z5805,Z1360,Z1360⟩,⟨Z2183,(R (R Z6773 u11 11) u75 75),Z2183,Z2183⟩,⟨Z3054,(R (R Z7315 u11 11) u75 75),Z3054,Z3054⟩⟩,⟨⟨(R Z590 u11 11),Z5377,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1582 32),(R (R Z6038 u11 11) u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R (R Z6923 u11 11) u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3208,(R Z7405 u13 13),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5503,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1839,(R (R Z6288 u11 11) u75 75),Z1839,Z1839⟩,⟨(R u113 Z2554 113),(R Z7070 u13 13),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,Z7545,Z3491,Z3491⟩⟩,⟨⟨Z1146,Z5669,Z1146,Z1146⟩,⟨Z1978,Z6572,Z1978,Z1978⟩,⟨(R u55 Z2841 55),(R Z7212 u10 10),(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3760,(R Z7825 u41 41),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5035,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u96 Z1440 96),Z5831,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2238 u75 75),(R Z6811 u41 41),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3101,(R (R Z7335 u11 11) u75 75),Z3101,Z3101⟩⟩,⟨⟨(R Z695 u13 13),Z5412,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1645 96),Z6092,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),Z6947,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7429 u13 13),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1018,Z5551,Z1018,Z1018⟩,⟨Z1863,(R Z6344 u13 13),Z1863,Z1863⟩,⟨Z2668,Z7110,Z2668,Z2668⟩,⟨Z3528,(R Z7645 u41 41),Z3528,Z3528⟩⟩,⟨⟨Z1191,Z5712,Z1191,Z1191⟩,⟨(R Z2026 u119 119),(R Z6636 u41 41),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u49 (R u25 Z2908 25) 49),(R Z7251 u10 10),(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩,Z3811⟩⟩,⟨⟨⟨Z334,Z5220,Z334,Z334⟩,⟨Z1506,Z5866,Z1506,Z1506⟩,⟨(R u112 Z2275 112),(R (R Z6885 u11 11) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3130 u53 53),(R (R (R Z7363 u11 11) u41 41) u75 75),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R Z773 u75 75),Z5435,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6168,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R Z7002 u41 41),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3351,(R Z7460 u13 13),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5574,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6392,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2734,(R Z7157 u41 41),Z2734,Z2734⟩,⟨Z3633,Z7681,Z3633,Z3633⟩⟩,⟨⟨(R u96 Z1232 96),Z5746,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),(R (R Z6715 u11 11) u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2971 u50 50),(R Z7270 u10 10),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3877,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1307,Z5784,Z1307,Z1307⟩,⟨Z2164,(R Z6759 u10 10),Z2164,Z2164⟩,⟨(R Z3021 u51 51),(R (R (R Z7301 u11 11) u13 13) u75 75),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u66 Z496 66),Z5359,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨(R u96 Z1557 96),Z5984,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2336,(R Z6909 u10 10),Z2336,Z2336⟩,⟨Z3184,(R (R Z7389 u11 11) u75 75),Z3184,Z3184⟩⟩,⟨⟨(R u66 Z923 66),Z5478,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6254 u11 11) u75 75),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z7054 u11 11) u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3451,Z7503,Z3451,Z3451⟩⟩,⟨⟨Z1125,Z5629,Z1125,Z1125⟩,⟨Z1956,Z6476,Z1956,Z1956⟩,⟨Z2784,(R (R Z7193 u10 10) u13 13),Z2784,Z2784⟩,⟨Z3677,(R Z7779 u41 41),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z185,Z4875,Z185,Z185⟩,⟨(R (R Z1407 u75 75) u89 89),Z5812,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2189,(R (R Z6778 u11 11) u75 75),Z2189,Z2189⟩,⟨Z3061,(R (R Z7320 u11 11) u75 75),Z3061,Z3061⟩⟩,⟨⟨Z617,Z5386,Z617,Z617⟩,⟨(R u96 Z1602 96),Z6048,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R (R Z6927 u11 11) u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3223,(R Z7410 u13 13),Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5508,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1845,(R Z6304 u13 13),Z1845,Z1845⟩,⟨(R u113 Z2558 113),(R Z7077 u13 13),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3500,Z7554,Z3500,Z3500⟩⟩,⟨⟨Z1160,Z5681,Z1160,Z1160⟩,⟨(R u55 Z1991 55),Z6592,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u55 Z2847 55),(R Z7228 u10 10),(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z3764,(R Z7832 u41 41),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z289,Z5056,Z289,Z289⟩,⟨(R u96 Z1450 96),Z5836,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),(R Z6841 u41 41),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3106,(R (R Z7340 u11 11) u75 75),Z3106,Z3106⟩⟩,⟨⟨Z704,Z5416,Z704,Z704⟩,⟨(R u96 Z1650 96),(R (R Z6108 u11 11) u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),Z6962,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7444 u13 13),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1023,Z5557,Z1023,Z1023⟩,⟨Z1870,Z6350,Z1870,Z1870⟩,⟨(R Z2676 u115 115),Z7117,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3557,Z7652,Z3557,Z3557⟩⟩,⟨⟨(R Z1199 u119 119),Z5716,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2030,Z6656,Z2030,Z2030⟩,⟨Z2949,(R Z7256 u10 10),Z2949,Z2949⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5308,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1513 u89 89),Z5871,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2285 112),Z6891,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3139,(R (R Z7369 u11 11) u75 75),Z3139,Z3139⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5439,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u66 Z1751 66),(R Z6186 u10 10),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2437 112),(R Z7017 u41 41),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3372,(R (R Z7472 u13 13) u41 41),Z3372,Z3372⟩⟩,⟨⟨Z1077,Z5581,Z1077,Z1077⟩,⟨Z1924,Z6402,Z1924,Z1924⟩,⟨Z2754,(R (R (R Z7174 u10 10) u11 11) u75 75),Z2754,Z2754⟩,⟨Z3641,(R Z7741 u41 41),Z3641,Z3641⟩⟩,⟨⟨(R u96 Z1241 96),Z5751,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),(R Z6731 u10 10),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2993 u121 121),(R (R Z7276 u10 10) u41 41),(R Z2993 u121 121),(R Z2993 u121 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3883,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1349,Z5788,Z1349,Z1349⟩,⟨Z2168,(R (R (R Z6764 u11 11) u13 13) u75 75),Z2168,Z2168⟩,⟨Z3035,(R (R (R Z7306 u11 11) u13 13) u75 75),Z3035,Z3035⟩⟩,⟨⟨(R u66 Z500 66),Z5365,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u96 Z1561 96),(R Z6004 u41 41),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2340,(R Z6914 u10 10),Z2340,Z2340⟩,⟨Z3193,(R (R Z7396 u11 11) u75 75),Z3193,Z3193⟩⟩,⟨⟨Z927,Z5485,Z927,Z927⟩,⟨Z1818,(R (R Z6264 u11 11) u75 75),Z1818,Z1818⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R Z7059 u11 11) u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3456,Z7530,Z3456,Z3456⟩⟩,⟨⟨Z1129,Z5643,Z1129,Z1129⟩,⟨Z1960,Z6536,Z1960,Z1960⟩,⟨(R u55 Z2796 55),(R (R Z7199 u10 10) u13 13),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3719,(R Z7797 u41 41),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z247,Z4902,Z247,Z247⟩,⟨(R u32 Z1418 32),Z5816,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2218,(R Z6785 u13 13),Z2218,Z2218⟩,⟨Z3075,(R (R (R Z7325 u11 11) u41 41) u75 75),Z3075,Z3075⟩⟩,⟨⟨Z660,Z5394,Z660,Z660⟩,⟨(R u96 Z1606 96),Z6063,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R Z6933 u13 13),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u55 Z3229 55),(R Z7418 u13 13),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z999,Z5534,Z999,Z999⟩,⟨Z1850,(R Z6320 u13 13),Z1850,Z1850⟩,⟨Z2646,Z7083,Z2646,Z2646⟩,⟨Z3512,(R Z7590 u41 41),Z3512,Z3512⟩⟩,⟨⟨(R u55 Z1164 55),Z5692,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z2007,Z6600,Z2007,Z2007⟩,⟨(R Z2887 u119 119),(R Z7232 u10 10),(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3771⟩⟩,⟨⟨⟨Z293,Z5161,Z293,Z293⟩,⟨(R u96 Z1458 96),Z5849,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),(R Z6856 u41 41),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3112,(R (R Z7354 u11 11) u75 75),Z3112,Z3112⟩⟩,⟨⟨Z720,Z5423,Z720,Z720⟩,⟨(R u96 Z1655 96),Z6130,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),(R Z6975 u41 41),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3322,(R Z7450 u13 13),Z3322,Z3322⟩⟩,⟨⟨Z1036,Z5562,Z1036,Z1036⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6364,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2680,Z7136,Z2680,Z2680⟩,⟨Z3613,Z7661,Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1210 32),Z5724,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z6680,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2956,(R Z7260 u10 10),Z2956,Z2956⟩,Z3827⟩⟩,⟨⟨⟨Z353,Z5318,Z353,Z353⟩,⟨Z1519,Z5914,Z1519,Z1519⟩,⟨Z2303,Z6895,Z2303,Z2303⟩,⟨(R Z3153 u121 121),(R (R Z7374 u11 11) u75 75),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5450,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1755,(R (R Z6208 u10 10) u41 41),Z1755,Z1755⟩,⟨(R u48 Z2462 48),Z7035,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3385,(R Z7477 u13 13),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5586,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1931,Z6420,Z1931,Z1931⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z7179 u10 10) u11 11) u75 75),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3649,Z7746,Z3649,Z3649⟩⟩,⟨⟨(R u96 Z1247 96),Z5760,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z6740,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2997 u121 121),(R Z7282 u10 10),(R Z2997 u121 121),(R Z2997 u121 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨Z160,Z4795,Z160,Z160⟩,⟨(R Z1356 u89 89),Z5794,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2172,(R (R Z6769 u11 11) u75 75),Z2172,Z2172⟩,⟨(R Z3048 u121 121),(R (R Z7311 u11 11) u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z504,Z5371,Z504,Z504⟩,⟨(R u32 Z1576 32),Z6024,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,(R (R Z6918 u11 11) u75 75),Z2345,Z2345⟩,⟨Z3204,(R Z7401 u13 13),Z3204,Z3204⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5493,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1830,(R (R Z6272 u11 11) u75 75),Z1830,Z1830⟩,⟨(R u113 Z2550 113),(R (R Z7063 u11 11) u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3463,Z7536,Z3463,Z3463⟩⟩,⟨⟨Z1142,Z5651,Z1142,Z1142⟩,⟨Z1972,Z6552,Z1972,Z1972⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z7206 u10 10),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3741,Z7807,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z267,Z4957,Z267,Z267⟩,⟨(R u32 Z1426 32),Z5825,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,Z6793,Z2229,Z2229⟩,⟨Z3086,(R (R Z7330 u11 11) u75 75),Z3086,Z3086⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5408,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1640 32),(R Z6074 u41 41),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2386 112),(R Z6941 u13 13),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3262 u119 119),(R Z7424 u13 13),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1014,Z5543,Z1014,Z1014⟩,⟨Z1854,(R Z6328 u13 13),Z1854,Z1854⟩,⟨(R (R Z2650 u50 50) u51 51),Z7094,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3519,(R Z7617 u41 41),Z3519,Z3519⟩⟩,⟨⟨Z1180,Z5704,Z1180,Z1180⟩,⟨Z2018,Z6620,Z2018,Z2018⟩,⟨(R u49 Z2895 49),(R Z7237 u10 10),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3794⟩⟩,⟨⟨⟨Z309,Z5188,Z309,Z309⟩,⟨(R u25 Z1484 25),Z5858,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R u48 Z2261 48),(R Z6867 u41 41),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,(R (R Z7359 u11 11) u75 75),Z3121,Z3121⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5431,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R Z6994 u41 41),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3333,(R Z7455 u13 13),Z3333,Z3333⟩⟩,⟨⟨Z1042,Z5568,Z1042,Z1042⟩,⟨Z1900,Z6380,Z1900,Z1900⟩,⟨(R u113 Z2724 113),(R Z7152 u41 41),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3618,(R Z7667 u41 41),Z3618,Z3618⟩⟩,⟨⟨(R u32 Z1218 32),Z5734,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z6708,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2965,(R (R Z7265 u10 10) u41 41),Z2965,Z2965⟩,Z3831⟩⟩,⟨⟨⟨Z379,Z5332,Z379,Z379⟩,⟨(R u32 Z1533 32),Z5942,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2319 u13 13),Z6900,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3158,(R (R (R Z7378 u11 11) u41 41) u75 75),Z3158,Z3158⟩⟩,⟨⟨Z894,Z5462,Z894,Z894⟩,⟨Z1765,(R Z6228 u10 10),Z1765,Z1765⟩,⟨(R u48 Z2471 48),(R Z7041 u10 10),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3394,(R Z7486 u13 13),Z3394,Z3394⟩⟩,⟨⟨Z1102,Z5608,Z1102,Z1102⟩,⟨Z1941,Z6440,Z1941,Z1941⟩,⟨Z2770,(R (R (R Z7183 u10 10) u11 11) u75 75),Z2770,Z2770⟩,⟨Z3660,(R Z7753 u41 41),Z3660,Z3660⟩⟩,⟨⟨(R u25 (R u9 Z1260 9) 25),Z5767,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z6748 u10 10) u11 11) u75 75),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3002,(R Z7292 u10 10),Z3002,Z3002⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3871,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u25 (R u9 Z1270 9) 25),Z5781,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R (R Z2158 u10 10) u41 41),(R Z6756 u10 10),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z3012,(R (R (R Z7298 u11 11) u13 13) u75 75),Z3012,Z3012⟩⟩,⟨⟨Z403,Z5348,Z403,Z403⟩,⟨(R u96 Z1548 96),(R (R Z5968 u11 11) u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2332,(R Z6905 u10 10),Z2332,Z2332⟩,⟨Z3167,(R (R Z7385 u11 11) u75 75),Z3167,Z3167⟩⟩,⟨⟨Z920,Z5473,Z920,Z920⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6243 u11 11) u75 75),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R Z7047 u10 10),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3434,(R Z7494 u41 41),Z3434,Z3434⟩⟩,⟨⟨Z1121,Z5623,Z1121,Z1121⟩,⟨Z1953,Z6464,Z1953,Z1953⟩,⟨Z2781,(R (R Z7189 u10 10) u13 13),Z2781,Z2781⟩,⟨Z3670,Z7773,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4848,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u25 Z1375 25),Z5807,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2184,(R (R Z6774 u11 11) u75 75),Z2184,Z2184⟩,⟨Z3055,(R (R Z7317 u11 11) u75 75),Z3055,Z3055⟩⟩,⟨⟨(R Z591 u10 10),Z5378,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1599 96),(R (R Z6040 u11 11) u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R (R Z6924 u11 11) u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3210,(R Z7406 u13 13),Z3210,Z3210⟩⟩,⟨⟨Z967,Z5504,Z967,Z967⟩,⟨Z1840,(R (R Z6290 u11 11) u75 75),Z1840,Z1840⟩,⟨(R u113 Z2555 113),(R Z7072 u13 13),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,(R Z7546 u41 41),Z3495,Z3495⟩⟩,⟨⟨Z1147,Z5671,Z1147,Z1147⟩,⟨(R u55 Z1980 55),(R Z6576 u41 41),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 Z2843 55),(R Z7214 u10 10),(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3761,(R Z7826 u41 41),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5047,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u96 Z1444 96),Z5832,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2240 u75 75),Z6820,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3103,(R (R (R Z7336 u11 11) u41 41) u75 75),Z3103,Z3103⟩⟩,⟨⟨(R Z697 u10 10),Z5413,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1647 96),Z6096,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2401,Z6950,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7431 u13 13),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1019,Z5554,Z1019,Z1019⟩,⟨Z1865,(R Z6345 u13 13),Z1865,Z1865⟩,⟨Z2670,(R Z7111 u41 41),Z2670,Z2670⟩,⟨Z3531,Z7649,Z3531,Z3531⟩⟩,⟨⟨Z1195,Z5713,Z1195,Z1195⟩,⟨(R Z2027 u119 119),(R Z6644 u41 41),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u49 (R u25 Z2911 25) 49),(R Z7252 u10 10),(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩,Z3813⟩⟩,⟨⟨⟨Z335,Z5221,Z335,Z335⟩,⟨Z1507,Z5867,Z1507,Z1507⟩,⟨(R u112 Z2279 112),(R Z6886 u13 13),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3131 u53 53),(R (R Z7364 u11 11) u75 75),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨(R Z775 u75 75),Z5436,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z6170 u10 10) u11 11) u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z7008,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3352,(R (R Z7468 u13 13) u41 41),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5576,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6396,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2748,Z7171,Z2748,Z2748⟩,⟨Z3635,Z7687,Z3635,Z3635⟩⟩,⟨⟨(R u96 Z1235 96),Z5747,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z6717,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2984,(R Z7271 u10 10),Z2984,Z2984⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3880,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u25 Z1312 25),Z5785,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2165,(R Z6761 u10 10),Z2165,Z2165⟩,⟨(R Z3023 u51 51),(R (R (R Z7302 u11 11) u13 13) u75 75),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z497,Z5360,Z497,Z497⟩,⟨(R u96 Z1558 96),Z5992,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2337,(R (R Z6910 u10 10) u41 41),Z2337,Z2337⟩,⟨Z3189,(R (R Z7390 u11 11) u75 75),Z3189,Z3189⟩⟩,⟨⟨Z924,Z5479,Z924,Z924⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6256 u11 11) u75 75),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2482 112),(R (R Z7055 u11 11) u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,Z7511,Z3452,Z3452⟩⟩,⟨⟨Z1126,Z5630,Z1126,Z1126⟩,⟨Z1957,Z6484,Z1957,Z1957⟩,⟨Z2785,(R (R Z7194 u10 10) u13 13),Z2785,Z2785⟩,⟨Z3708,(R Z7780 u41 41),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z186,Z4882,Z186,Z186⟩,⟨(R Z1408 u89 89),Z5813,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2210 u41 41),(R Z6780 u13 13),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3066,(R (R Z7322 u11 11) u75 75),Z3066,Z3066⟩⟩,⟨⟨Z647,Z5388,Z647,Z647⟩,⟨(R u96 Z1603 96),Z6052,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R (R Z6929 u11 11) u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u55 Z3225 55),(R Z7413 u13 13),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z989,Z5513,Z989,Z989⟩,⟨Z1846,(R Z6312 u13 13),Z1846,Z1846⟩,⟨Z2574,(R Z7079 u13 13),Z2574,Z2574⟩,⟨Z3501,Z7560,Z3501,Z3501⟩⟩,⟨⟨(R u55 Z1161 55),Z5683,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R u55 Z1993 55),Z6596,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2866,(R Z7229 u10 10),Z2866,Z2866⟩,⟨Z3765,Z7842,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5089,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u96 Z1452 96),Z5837,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z6847,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,(R (R Z7341 u11 11) u75 75),Z3108,Z3108⟩⟩,⟨⟨Z705,Z5417,Z705,Z705⟩,⟨(R u96 Z1651 96),Z6116,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),(R Z6964 u41 41),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7446 u13 13) u41 41),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1024,Z5558,Z1024,Z1024⟩,⟨Z1871,Z6352,Z1871,Z1871⟩,⟨(R Z2677 u115 115),Z7129,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3559,(R Z7653 u41 41),Z3559,Z3559⟩⟩,⟨⟨(R u32 Z1203 32),Z5720,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),Z6664,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2950,(R Z7257 u10 10),Z2950,Z2950⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5312,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1514 u89 89),Z5872,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2286 112),Z6892,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3141,(R (R (R Z7370 u11 11) u41 41) u75 75),Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5440,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1752,(R Z6188 u10 10),Z1752,Z1752⟩,⟨(R u48 Z2456 48),(R Z7020 u41 41),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3378,(R (R Z7473 u13 13) u41 41),Z3378,Z3378⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5582,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1927,Z6404,Z1927,Z1927⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z7175 u10 10) u11 11) u75 75),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3642,Z7742,Z3642,Z3642⟩⟩,⟨⟨(R u96 Z1242 96),Z5757,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),(R (R Z6732 u11 11) u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2994 u121 121),(R (R Z7277 u10 10) u41 41),(R Z2994 u121 121),(R Z2994 u121 121)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1353,Z5789,Z1353,Z1353⟩,⟨Z2169,(R (R Z6765 u11 11) u75 75),Z2169,Z2169⟩,⟨Z3044,(R (R Z7307 u11 11) u75 75),Z3044,Z3044⟩⟩,⟨⟨Z501,Z5368,Z501,Z501⟩,⟨(R u32 Z1573 32),Z6008,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2341,(R Z6915 u10 10),Z2341,Z2341⟩,⟨Z3194,(R (R Z7397 u11 11) u75 75),Z3194,Z3194⟩⟩,⟨⟨(R Z931 u81 81),Z5486,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1821,(R (R (R Z6266 u11 11) u41 41) u75 75),Z1821,Z1821⟩,⟨(R u113 Z2507 113),(R (R Z7060 u11 11) u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,Z7531,Z3458,Z3458⟩⟩,⟨⟨Z1130,Z5647,Z1130,Z1130⟩,⟨Z1967,Z6540,Z1967,Z1967⟩,⟨(R u55 Z2797 55),(R (R Z7201 u10 10) u13 13),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3733,(R Z7798 u41 41),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z261,Z4903,Z261,Z261⟩,⟨(R u32 Z1419 32),Z5819,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2223,(R (R Z6786 u13 13) u41 41),Z2223,Z2223⟩,⟨Z3077,(R (R Z7326 u11 11) u75 75),Z3077,Z3077⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5395,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z6064,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),(R Z6934 u13 13),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3234,(R Z7420 u13 13),Z3234,Z3234⟩⟩,⟨⟨Z1002,Z5538,Z1002,Z1002⟩,⟨Z1851,(R (R Z6321 u13 13) u41 41),Z1851,Z1851⟩,⟨Z2647,Z7086,Z2647,Z2647⟩,⟨Z3514,(R Z7598 u41 41),Z3514,Z3514⟩⟩,⟨⟨(R u55 Z1167 55),Z5694,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2010,(R Z6604 u41 41),Z2010,Z2010⟩,⟨(R Z2890 u119 119),(R Z7233 u10 10),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3773⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5164,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1466,Z5851,Z1466,Z1466⟩,⟨(R u48 Z2255 48),(R Z6863 u41 41),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,(R (R (R Z7355 u11 11) u41 41) u75 75),Z3115,Z3115⟩⟩,⟨⟨Z721,Z5427,Z721,Z721⟩,⟨(R u96 Z1656 96),Z6132,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),Z6980,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3326,(R Z7451 u13 13),Z3326,Z3326⟩⟩,⟨⟨Z1037,Z5563,Z1037,Z1037⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6368,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2712 113),(R Z7138 u41 41),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3615,Z7662,Z3615,Z3615⟩⟩,⟨⟨(R u32 Z1212 32),Z5728,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z6684,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2958,(R Z7262 u10 10),Z2958,Z2958⟩,Z3828⟩⟩,⟨⟨⟨Z354,Z5323,Z354,Z354⟩,⟨(R u32 Z1522 32),Z5922,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2309,Z6896,Z2309,Z2309⟩,⟨(R Z3154 u121 121),(R (R Z7375 u11 11) u75 75),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5453,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u66 Z1756 66),(R Z6212 u10 10),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u48 Z2463 48),Z7036,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3388,(R Z7478 u13 13),Z3388,Z3388⟩⟩,⟨⟨Z1095,Z5594,Z1095,Z1095⟩,⟨Z1932,(R Z6424 u41 41),Z1932,Z1932⟩,⟨Z2762,(R (R (R Z7180 u10 10) u11 11) u75 75),Z2762,Z2762⟩,⟨Z3651,Z7747,Z3651,Z3651⟩⟩,⟨⟨(R u25 Z1255 25),Z5764,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2110,Z6743,Z2110,Z2110⟩,⟨Z2998,(R Z7284 u10 10),Z2998,Z2998⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨Z161,Z4800,Z161,Z161⟩,⟨(R Z1357 u89 89),Z5798,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2176,(R (R Z6770 u11 11) u75 75),Z2176,Z2176⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7312 u11 11) u75 75),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u66 Z505 66),Z5372,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u32 Z1577 32),Z6028,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2348,(R (R Z6919 u11 11) u75 75),Z2348,Z2348⟩,⟨Z3205,(R Z7402 u13 13),Z3205,Z3205⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5499,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1832,(R (R Z6274 u11 11) u75 75),Z1832,Z1832⟩,⟨(R u113 Z2551 113),(R (R Z7065 u11 11) u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3467,Z7537,Z3467,Z3467⟩⟩,⟨⟨Z1143,Z5652,Z1143,Z1143⟩,⟨Z1974,Z6560,Z1974,Z1974⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R Z7208 u10 10) u41 41),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3756,Z7816,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4962,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),Z5826,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,Z6798,Z2232,Z2232⟩,⟨Z3092,(R (R Z7331 u11 11) u75 75),Z3092,Z3092⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5409,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),(R Z6076 u41 41),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),(R Z6943 u13 13),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,(R Z7425 u13 13),Z3264,Z3264⟩⟩,⟨⟨Z1015,Z5547,Z1015,Z1015⟩,⟨Z1856,(R Z6340 u13 13),Z1856,Z1856⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7100 u41 41),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3521,Z7632,Z3521,Z3521⟩⟩,⟨⟨Z1185,Z5706,Z1185,Z1185⟩,⟨Z2021,Z6624,Z2021,Z2021⟩,⟨(R u49 Z2898 49),(R Z7248 u10 10),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5189,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1500,Z5862,Z1500,Z1500⟩,⟨(R u112 Z2269 112),(R Z6868 u41 41),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3124,(R (R Z7360 u11 11) u75 75),Z3124,Z3124⟩⟩,⟨⟨(R Z749 u11 11),Z5432,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1723,Z6152,Z1723,Z1723⟩,⟨(R u112 Z2430 112),Z6996,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3335,(R Z7456 u13 13),Z3335,Z3335⟩⟩,⟨⟨Z1044,Z5569,Z1044,Z1044⟩,⟨Z1905,Z6384,Z1905,Z1905⟩,⟨(R u113 Z2725 113),(R Z7153 u41 41),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3619,(R Z7668 u41 41),Z3619,Z3619⟩⟩,⟨⟨(R u32 Z1219 32),Z5739,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z6712,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2967 u50 50),(R Z7266 u10 10),(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z3832⟩⟩,⟨⟨⟨Z380,Z5334,Z380,Z380⟩,⟨(R u32 Z1534 32),Z5946,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2326,(R (R (R Z6901 u10 10) u11 11) u75 75),Z2326,Z2326⟩,⟨Z3163,(R (R (R Z7380 u11 11) u41 41) u75 75),Z3163,Z3163⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5463,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1770,(R Z6232 u10 10),Z1770,Z1770⟩,⟨(R u112 Z2472 112),(R Z7043 u10 10),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3395,(R Z7487 u13 13),Z3395,Z3395⟩⟩,⟨⟨Z1104,Z5614,Z1104,Z1104⟩,⟨Z1943,Z6444,Z1943,Z1943⟩,⟨Z2771,(R (R (R Z7185 u10 10) u11 11) u75 75),Z2771,Z2771⟩,⟨Z3661,Z7761,Z3661,Z3661⟩⟩,⟨⟨(R u25 Z1261 25),Z5773,(R u25 Z1261 25),(R u25 Z1261 25)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6749 u10 10) u13 13),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3005,(R (R (R Z7293 u11 11) u13 13) u75 75),Z3005,Z3005⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36363 ok36363)
