import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s29841 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9371657637358869921808) (lf 1106053) (lf 1106053)) (node (lf 11068316686594672459788) (lf 9372026971011221946454) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738501) (lf 7305658325498614562824) (lf 14832738501) (lf 14832738501)) (node (lf 139104933028053) (lf 7748434241857140441124) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 95118293049477) (lf 7822230218754297856024) (lf 95118293049477) (lf 95118293049477)) (node (lf 837769598330101906) (lf 1157562552583929868) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 102762974726248130400518164) (lf 7305712370893166362636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14020102025499227422780) (lf 9002956971651933814852) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 100615582834835) (lf 9372080982320913285148) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622837) (lf 107762944606234) (lf 16711622837) (lf 16711622837)) (node (lf 6241820701) (lf 9224263827654508593166) (lf 6241820701) (lf 6241820701)) (lf 3162407)) (node (node (lf 122606218043535) (lf 7379508373079091216430) (lf 122606218043535) (lf 122606218043535)) (node (lf 1515697) (lf 1157555959272161348) (lf 1515697) (lf 1515697)) (node (lf 16175128745) (lf 7748380190965030502422) (lf 16175128745) (lf 16175128745)) (lf 3309935))) (node (node (node (lf 11208351879) (lf 7600869285471334072336) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 141296371138568) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 7748272099076415275020) (lf 13893165199) (lf 13893165199)) (node (lf 1684412239320891446) (lf 8781596025174830497828) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 43433863667727) (lf 6862900449926877265948) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573477) (lf 1098966829294845966) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 78067070566414) (lf 65426780905495) (lf 65426780905495)) (lf 9445881521099197104318)) (node (node (lf 1253401) (lf 7379508364282998194206) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 801730904430362660) (lf 4094124085) (lf 4094124085)) (node (lf 8523604047) (lf 747687700647411732) (lf 8523604047) (lf 8523604047)) (lf 3277107)) (node (node (lf 3020234789) (lf 9372062977818008420398) (lf 3020234789) (lf 3020234789)) (node (lf 116561924391109) (lf 1157559258746617938) (lf 116561924391109) (lf 116561924391109)) (node (lf 16913400012) (lf 882795691481792538) (lf 16913400012) (lf 16913400012)) (lf 3424633))) (node (node (node (lf 110512261111943) (lf 9298086833846011674640) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040452239) (lf 1098966828892192776) (lf 16040452239) (lf 16040452239)) (node (lf 16174948559) (lf 7231799293808627335180) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710259286072) (lf 8781532975879558823974) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 26939175837705) (lf 7822194192156302082076) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 108862456250388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901719) (lf 1098956382188814350) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 3959660571) (lf 7822347315643144585246) (lf 3959660571) (lf 3959660571)) (node (lf 12684992669) (lf 1157522971909570598) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 882803388063301652) (lf 1827037) (lf 1827037)) (lf 3342661)) (node (node (lf 161631833538599) (lf 9371909859828724056118) (lf 161631833538599) (lf 161631833538599)) (node (lf 1035945575865450695) (lf 6124949611188743929864) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 140203773255855) (lf 891810587452260378) (lf 140203773255855) (lf 140203773255855)) (lf 3359103))) (node (node (node (lf 122893) (lf 6862900447727854010392) (lf 122893) (lf 122893)) (node (lf 11879686313) (lf 1157516373094875148) (lf 11879686313) (lf 11879686313)) (node (lf 133605361377491) (lf 7231862344203410636812) (lf 133605361377491) (lf 133605361377491)) (node (lf 1702429936633724986) (lf 8781532982476628590642) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 115460667523219) (lf 7822257242551085383708) (lf 115460667523219) (lf 115460667523219)) (node (lf 9076653869361651925142) (lf 1157522970835828758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9150562459341049888920) (lf 9002758783581515202574) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3277079)) (node (node (lf 85837127663781805736230924) (lf 7379508369780556333096) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325175) (lf 1157532868319674418) (lf 17114325175) (lf 17114325175)) (node (lf 1982694) (lf 891795194289274902) (lf 1982694) (lf 1982694)) (lf 3342675)) (node (node (lf 92919941079177) (lf 9372026955618059157562) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270279) (lf 738665108095582216) (lf 14564270279) (lf 14564270279)) (node (lf 16577880275) (lf 1108000964973576218) (lf 16577880275) (lf 16577880275)) (lf 6715317483540607893520)))) (node (node (node (node (lf 9463472261) (lf 8043537100045640073232) (lf 9463472261) (lf 9463472261)) (node (lf 11879686309) (lf 9372081016405773746266) (lf 11879686309) (lf 11879686309)) (node (lf 14832738445) (lf 9002893888271801679880) (lf 14832738445) (lf 14832738445)) (node (lf 1135043461982863572) (lf 9224173767756588924964) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 918820095555379332) (lf 9371765728147973521432) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1089973376620322962) (lf 88520215707662) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134704470319301) (lf 9076599801972504543244) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549853) (lf 9076870048736472842308) (lf 16980549853) (lf 16980549853))) (node (node (lf 118209782161559) (lf 8043537107742221467678) (lf 118209782161559) (lf 118209782161559)) (node (lf 9150418326558640242840) (lf 115459526115354) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 105181121517887267174711324) (lf 738672804676943892) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3309863)) (node (node (lf 999903581619609742) (lf 9150404811357684154414) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105521) (lf 1126007669787672644) (lf 2105521) (lf 2105521)) (node (lf 16712081609) (lf 7305712376390724501526) (lf 16712081609) (lf 16712081609)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 7896026197850478526480) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585063) (lf 738678858701897736) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532684431) (lf 9224011624975863758860) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204444672183) (lf 9003083054849314373668) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113811198713999) (lf 7895918118056491204636) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002857885867424759972) (lf 1157562552718147598) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 882783596853755918) (lf 122609976631495) (lf 122609976631495)) (lf 1056893)) (node (node (lf 84628054252200188107210772) (lf 8043591150937750011934) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 1157533966891794468) (lf 4094074909) (lf 4094074909)) (node (lf 17114587355) (lf 945846087204503572) (lf 17114587355) (lf 17114587355)) (lf 3359031)) (node (node (lf 95119098552453) (lf 9371765743541136310324) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 1157562557281550418) (lf 1630279) (lf 1630279)) (node (lf 138554572898476) (lf 1098968476816801818) (lf 138554572898476) (lf 138554572898476)) (lf 3539321))) (node (node (node (lf 92919001325701) (lf 5829873772398985314328) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288719401) (lf 1125988426656464904) (lf 3288719401) (lf 3288719401)) (node (lf 14027399313) (lf 738667307118837772) (lf 14027399313) (lf 14027399313)) (node (lf 16712114393) (lf 7748524314949199642662) (lf 16712114393) (lf 16712114393))) (node (node (lf 82209907429036952849072140) (lf 7822203199355556839452) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 130852689133588) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 6567779558648170446862) (lf 5973286937) (lf 5973286937)) (lf 3514795)) (node (node (lf 6107160603) (lf 9371873817837565493278) (lf 6107160603) (lf 6107160603)) (node (lf 4228341791) (lf 1157533967026012198) (lf 4228341791) (lf 4228341791)) (node (lf 1826977) (lf 891820483057057812) (lf 1826977) (lf 1826977)) (lf 3260743)) (node (node (lf 100617059360903) (lf 9372062982216054931510) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575865442438) (lf 9002641686692668473352) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1144046262788145326) (lf 1107983372787269658) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 5756068777307456864272))) (node (node (node (lf 1946296333) (lf 8043492068447412797464) (lf 1946296333) (lf 1946296333)) (node (lf 32439284441139) (lf 1157532865769537548) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954121427) (lf 9002749775282748817420) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204578857147) (lf 8781541989675883348018) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 46732801187861) (lf 9297996768450533867548) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 945844442500841494) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694811) (lf 7305712371992677990414) (lf 67626072694811) (lf 67626072694811)) (lf 3424537)) (node (node (lf 990895282853224588) (lf 7379535391378320605224) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 516145) (lf 1157540564901183538) (lf 516145) (lf 516145)) (node (lf 1958119) (lf 1125982378402201622) (lf 1958119) (lf 1958119)) (lf 3178845)) (node (node (lf 12416524455) (lf 9372081006510169096264) (lf 12416524455) (lf 12416524455)) (node (lf 13490495625) (lf 945830694041632776) (lf 13490495625) (lf 13490495625)) (node (lf 16309182643) (lf 1126034055449444378) (lf 16309182643) (lf 16309182643)) (lf 7822122127965194256400)))) (node (node (node (node (lf 13221601413) (lf 7600842263873569800208) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 9372081032898448162936) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 9076743914961557405704) (lf 1695823) (lf 1695823)) (node (lf 1135043461982617780) (lf 9002893903664964468772) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1171471) (lf 8043681219631762702360) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 1157516373229092878) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854716114) (lf 9002893890470824935436) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243729007) (lf 9002956972751445442630) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 118209782210711) (lf 7600842271570151194654) (lf 118209782210711) (lf 118209782210711)) (node (lf 67623924949019) (lf 134151224066074) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853149) (lf 90162369609748) (lf 14832853149) (lf 14832853149)) (lf 3506473)) (node (node (lf 270365) (lf 9150512897748741242926) (lf 270365) (lf 270365)) (node (lf 5167980613) (lf 1157555959406379078) (lf 5167980613) (lf 5167980613)) (node (lf 136355549855912) (lf 8781532967083465801750) (lf 136355549855912) (lf 136355549855912)) (lf 3211639))) (node (node (node (lf 40133852274697) (lf 7527172381168909221904) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702671) (lf 1157522969896304648) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 882782497342128140) (lf 5436465169) (lf 5436465169)) (node (lf 9372063017957968363702) (lf 9224471005331995918372) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 927828394321764486) (lf 9297870667660967264284) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098981675520925860) (lf 17247191060) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976533143) (lf 7231799294908138962958) (lf 122609976533143) (lf 122609976533143)) (lf 2105597)) (node (node (lf 119307280507017) (lf 7527109338470707314718) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107741) (lf 1157555957124677668) (lf 8389107741) (lf 8389107741)) (node (lf 17114587343) (lf 1125990074983677972) (lf 17114587343) (lf 17114587343)) (lf 3408193)) (node (node (lf 94569275629700) (lf 9372026952319524274228) (lf 94569275629700) (lf 94569275629700)) (node (lf 179226167279687) (lf 1157562559160598638) (lf 179226167279687) (lf 179226167279687)) (node (lf 62129856700463) (lf 882796790993436698) (lf 62129856700463) (lf 62129856700463)) (lf 3244411))) (node (node (node (lf 110512261177481) (lf 6715317487938654404632) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703085) (lf 141296639574028) (lf 7583703085) (lf 7583703085)) (node (lf 185823237144659) (lf 891789696731136012) (lf 185823237144659) (lf 185823237144659)) (node (lf 2056315) (lf 8781596026274342125606) (lf 2056315) (lf 2056315))) (node (node (lf 114908697059465) (lf 7822230220953321111580) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418983) (lf 135250735710228) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885015) (lf 8781388847497343172622) (lf 16711885015) (lf 16711885015)) (lf 3211529)) (node (node (lf 33537051025429) (lf 9150566932148176764958) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341879) (lf 1157555957258895398) (lf 8523341879) (lf 8523341879)) (node (lf 1810593) (lf 1107993268392067092) (lf 1810593) (lf 1810593)) (lf 3490121)) (node (node (lf 1035927981128999046) (lf 9298077849736501100602) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535120453641) (lf 7305550239107557474312) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974511) (lf 1071964470836232218) (lf 1974511) (lf 1974511)) (lf 7600743184681767469072))) (node (node (node (lf 24740957921293) (lf 7895963151853741735960) (lf 24740957921293) (lf 24740957921293)) (node (lf 168229171806259) (lf 1157540562351046668) (lf 168229171806259) (lf 168229171806259)) (node (lf 1089990970954113170) (lf 7231871351402665394188) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1144052860663513274) (lf 9002956961756329164850) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 30238650343447) (lf 8043699236229295472668) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639529) (lf 1107974029086474262) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 7305793436785970806798) (lf 16846151899) (lf 16846151899)) (lf 3391773)) (node (node (lf 52228882915351) (lf 9372062974519473537064) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 1107983375673507890) (lf 1564857) (lf 1564857)) (node (lf 16577847527) (lf 7305649325995941199894) (lf 16577847527) (lf 16577847527)) (lf 3473761)) (node (node (lf 11342749833) (lf 9371909873022863589454) (lf 11342749833) (lf 11342749833)) (node (lf 1687756) (lf 6567779555349635563528) (lf 1687756) (lf 1687756)) (node (lf 68727597867093) (lf 7305658340891777351716) (lf 68727597867093) (lf 68727597867093)) (lf 6715326490739862650896)))) (node (node (node (node (lf 10134560903) (lf 9150368766067990708240) (lf 10134560903) (lf 10134560903)) (node (lf 1417357) (lf 1157502079175065608) (lf 1417357) (lf 1417357)) (node (lf 16040730831) (lf 6124958620587021942796) (lf 16040730831) (lf 16040730831)) (node (lf 66528440148023) (lf 8781541981979301953572) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43432789811215) (lf 6198817663272125448220) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593222676) (lf 891801246435426318) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 9076689873965052117004) (lf 1761367) (lf 1761367)) (node (lf 115457138711704186097745982) (lf 9076897078030818508882) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7896026205551489900690) (lf 9297942726354516951070) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12819325107) (lf 137449758998554) (lf 12819325107) (lf 12819325107)) (node (lf 6376087631) (lf 108856348983316) (lf 6376087631) (lf 6376087631)) (lf 3457327)) (node (node (lf 1319069) (lf 9150548926545760272430) (lf 1319069) (lf 1319069)) (node (lf 117111747322053) (lf 1157560357452955718) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980517069) (lf 9002956946363166375958) (lf 16980517069) (lf 16980517069)) (lf 3309943))) (node (node (node (lf 92918464454791) (lf 8043681215233716191248) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745419407) (lf 1157533965012746248) (lf 11745419407) (lf 11745419407)) (node (lf 5436416017) (lf 1098955282677137420) (lf 5436416017) (lf 5436416017)) (node (lf 9372058511608756486326) (lf 7748434242956652068902) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1187857) (lf 8043537106642709839900) (lf 1187857) (lf 1187857)) (node (lf 65424633258007) (lf 141298384551956) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571222) (lf 801718802353176590) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3219847)) (node (node (lf 972878685320454280) (lf 9150422816960100646942) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091067) (lf 1157560355171254308) (lf 16980091067) (lf 16980091067)) (node (lf 778321) (lf 945847186716147732) (lf 778321) (lf 778321)) (lf 3522881)) (node (node (lf 30239724216359) (lf 9150512902146787754038) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 1157562559563251828) (lf 118210990497927) (lf 118210990497927)) (node (lf 1648386740299874350) (lf 1098969576328445978) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3391869))) (node (node (node (lf 7379454313395251101828) (lf 8043483061248158040088) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702701) (lf 141296639623180) (lf 11879702701) (lf 11879702701)) (node (lf 118211795902611) (lf 1107962482066145292) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827243499579) (lf 9076870032243798425638) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7674638256168252833928) (lf 7896026204447548293148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322647) (lf 1157515274254319638) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368537) (lf 6567788565847425204238) (lf 14564368537) (lf 14564368537)) (lf 3178773)) (node (node (lf 51131384569883) (lf 9372080983420424912926) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819325087) (lf 1157560355305472038) (lf 12819325087) (lf 12819325087)) (node (lf 2105553) (lf 1098993765584617492) (lf 2105553) (lf 2105553)) (lf 3195219)) (node (node (lf 26940786663433) (lf 8855419042361449857082) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 6124994647185017716744) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846332147) (lf 1098987168514752538) (lf 16846332147) (lf 16846332147)) (lf 9371630615761105649680))) (node (node (node (lf 112709673787525) (lf 7600842268271616311320) (lf 112709673787525) (lf 112709673787525)) (node (lf 133602810945683) (lf 1157559254048997388) (lf 133602810945683) (lf 133602810945683)) (node (lf 64327135158293) (lf 9002758782482003574796) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 8781541999571487998020) (lf 2072701) (lf 2072701))) (node (node (lf 1252047977422454807) (lf 9150566931048665137180) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639129) (lf 91270269943834) (lf 12416639129) (lf 12416639129)) (node (lf 6241869901) (lf 9076680867865308987406) (lf 6241869901) (lf 6241869901)) (lf 3522847)) (node (node (lf 52228882882575) (lf 8043618180232095678508) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548473) (lf 1157533969039278148) (lf 1548473) (lf 1548473)) (node (lf 16577781927) (lf 9076536757075279380502) (lf 16577781927) (lf 16577781927)) (lf 3211631)) (node (node (lf 1425580) (lf 9371909876321398472788) (lf 1425580) (lf 1425580)) (node (lf 1495245659191222284) (lf 9002749773083725561864) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 8389566517) (lf 9076545771971115532324) (lf 8389566517) (lf 8389566517)) (lf 8043492064049366286352))))) (node (node (node (node (node (lf 1204357) (lf 6420223621556246741008) (lf 1204357) (lf 1204357)) (node (lf 1351112876781576204) (lf 9372081014206750490710) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1679557) (lf 7748380183268449107976) (lf 1679557) (lf 1679557)) (node (lf 139104933028021) (lf 8781451909986754379812) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112710479093893) (lf 7896017195049270280216) (lf 112710479093893) (lf 112710479093893)) (node (lf 1089973376620331187) (lf 88520215658510) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 119311307530437) (lf 7748434228663000907788) (lf 119311307530437) (lf 119311307530437)) (node (lf 14020102025498824769596) (lf 9076743947946906239044) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 118207768879251) (lf 6420223629252828135454) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416524441) (lf 141300398063642) (lf 12416524441) (lf 12416524441)) (node (lf 8389369933) (lf 9076897040647423164430) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 855771900802154638) (lf 7600869301964008489006) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1515681) (lf 1098986072023400516) (lf 1515681) (lf 1515681)) (node (lf 16711999689) (lf 9002758787979561713686) (lf 16711999689) (lf 16711999689)) (lf 3342703))) (node (node (node (lf 13355835527) (lf 7822230214356251344912) (lf 13355835527) (lf 13355835527)) (node (lf 26941189316623) (lf 725162012505718792) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845519) (lf 8781289767206029213708) (lf 16040845519) (lf 16040845519)) (node (lf 1684415537855774774) (lf 9002956954059747770404) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 96216999387271) (lf 7379409283991684235292) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025317) (lf 1107974028549603342) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 738668406630416398) (lf 119311441748119) (lf 119311441748119)) (lf 9445881518900173848766)) (node (node (lf 13745439023113) (lf 7600869293167915466782) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124077) (lf 882795697723179044) (lf 4094124077) (lf 4094124077)) (node (lf 8523603999) (lf 801730896981164052) (lf 8523603999) (lf 8523603999)) (lf 3309875)) (node (node (lf 3557138469) (lf 9372080992216517935150) (lf 3557138469) (lf 3557138469)) (node (lf 112163609419908) (lf 1108000967859552338) (lf 112163609419908) (lf 112163609419908)) (node (lf 16913399980) (lf 891802890870751258) (lf 16913399980) (lf 16913399980)) (lf 3449251))) (node (node (node (lf 84122371432581) (lf 9371873810140984098832) (lf 84122371432581) (lf 84122371432581)) (node (lf 105015105872015) (lf 1157559253780561928) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 7748308127873434304524) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710125068344) (lf 9002893904764476096550) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 44531361882121) (lf 8043555121041219354652) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 141300532297748) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 1107963581577773070) (lf 8120901717) (lf 8120901717)) (lf 3416479)) (node (node (lf 6107144219) (lf 7896134291938117009438) (lf 6107144219) (lf 6107144219)) (node (lf 16980091053) (lf 882796797234806822) (lf 16980091053) (lf 16980091053)) (node (lf 1827033) (lf 945853783786012692) (lf 1827033) (lf 1827033)) (lf 3162439)) (node (node (lf 100617059377319) (lf 9150666024534118629430) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583378350214) (lf 7231754255613330292744) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1144046262788341966) (lf 945853783786012698) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3383707))) (node (node (node (lf 221197) (lf 7379409281792660979736) (lf 221197) (lf 221197)) (node (lf 11879686289) (lf 801729253753634828) (lf 11879686289) (lf 11879686289)) (node (lf 120410953375891) (lf 7305649320498383061004) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067229371) (lf 9002893911361545863218) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 29139004497941) (lf 8043618171436002656284) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 882794047717539862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 9076545759876487626766) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 103364831715468) (lf 9371756729744811786280) (lf 103364831715468) (lf 103364831715468)) (node (lf 12819226783) (lf 891810593559330866) (lf 12819226783) (lf 12819226783)) (node (lf 958533) (lf 1071939182068449302) (lf 958533) (lf 958533)) (lf 3391829)) (node (node (lf 11342766245) (lf 9372062984415078187066) (lf 11342766245) (lf 11342766245)) (node (lf 13490512009) (lf 747672307484540936) (lf 13490512009) (lf 13490512009)) (node (lf 16577880243) (lf 1099009158747635738) (lf 16577880243) (lf 16577880243)) (lf 6862891436130552741904)))) (node (node (node (node (lf 11074084997) (lf 9150341744470226436112) (lf 11074084997) (lf 11074084997)) (node (lf 11879686285) (lf 9298276037806919712880) (lf 11879686285) (lf 11879686285)) (node (lf 1679501) (lf 7748524298456525225992) (lf 1679501) (lf 1679501)) (node (lf 1135043461982863540) (lf 7305793448880598712356) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 918828891648401540) (lf 8043618169236979400728) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 738678859104550926) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 7305793435686459179020) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980549821) (lf 9076897070334237114436) (lf 16980549821) (lf 16980549821))) (node (node (lf 100615985488019) (lf 6862963501421172195358) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 141301337702426) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 747680004065902612) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 8191210140627843072142) (lf 7600896323561772761134) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105505) (lf 1157562556342026308) (lf 2105505) (lf 2105505)) (node (lf 16712081577) (lf 7748434234160559046678) (lf 16712081577) (lf 16712081577)) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 9371765723749927010320) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 747686057956655112) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125265038) (lf 76967558938636) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905775308983) (lf 9076870031144286797860) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113811198697607) (lf 8043492070646436053020) (lf 113811198697607) (lf 113811198697607)) (node (lf 1098981675520925874) (lf 88520752545812) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135804116164807) (lf 1098956382188765198) (lf 135804116164807) (lf 135804116164807)) (lf 1056889)) (node (node (lf 84628054252200188107210760) (lf 9371756724247253647390) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 945846092506480676) (lf 8389107765) (lf 8389107765)) (node (lf 14967070879) (lf 1071946878649925652) (lf 14967070879) (lf 14967070879)) (lf 3522871)) (node (node (lf 99517145063557) (lf 7822257255745224917044) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834058006599) (lf 1099009161767583854) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 1107975676205760538) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 110511187370117) (lf 6198808653873847435288) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719377) (lf 725157614727577612) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 747674506507796492) (lf 16174948497) (lf 16174948497)) (node (lf 136905641107641) (lf 8781541983078813581350) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 82209907429036952849072136) (lf 6715425576528734748700) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669463) (lf 141303216979988) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901657) (lf 7231862345302922264590) (lf 8120901657) (lf 8120901657)) (lf 3547567)) (node (node (lf 50031738740763) (lf 7896161313535881281566) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 945847192018108454) (lf 8523341883) (lf 8523341883)) (node (lf 1810649) (lf 945863679390810132) (lf 1810649) (lf 1810649)) (lf 3293511)) (node (node (lf 819750800968704134) (lf 9372080996614564446262) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1646665) (lf 6051171642093026263048) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 1125997771565187098) (lf 1974385) (lf 1974385)) (lf 5829855753602429288464))) (node (node (node (lf 5167521805) (lf 6862945483724127797272) (lf 5167521805) (lf 5167521805)) (node (lf 1378133375436881971) (lf 891801246301208588) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 981902380739747986) (lf 9076536751577721241612) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204578660539) (lf 9002902918560800620594) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1243039680132481045) (lf 9371783744745506291740) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825639449) (lf 1157555956185153558) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 7748434229762512535566) (lf 14832853203) (lf 14832853203)) (lf 3473689)) (node (node (lf 1302559) (lf 8043618178033072422952) (lf 1302559) (lf 1302559)) (node (lf 466993) (lf 1157555958064201778) (lf 466993) (lf 466993)) (node (lf 2023655) (lf 6125057705276382412822) (lf 2023655) (lf 2023655)) (lf 3318163)) (node (node (lf 11342766217) (lf 9372081008709192351820) (lf 11342766217) (lf 11342766217)) (node (lf 7969930299079227113608) (lf 1098953083653931016) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224480056519836713138) (lf 1126035154961088538) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 8043483056850111528976)))) (node (node (node (node (lf 13221798021) (lf 7822203192758487072784) (lf 13221798021) (lf 13221798021)) (node (lf 1417381) (lf 141303216980001) (lf 1417381) (lf 1417381)) (node (lf 44535523106831) (lf 9003083039456151584776) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 9076680879959936892964) (lf 2023543) (lf 2023543))) (node (node (lf 2080514063) (lf 9371909843336049639448) (lf 2080514063) (lf 2080514063)) (node (lf 64324987412501) (lf 1157522970298957838) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098997070630109380) (lf 9076680866765797359628) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827243728991) (lf 9076870049835984470086) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 118209782145159) (lf 7822203200455068467230) (lf 118209782145159) (lf 118209782145159)) (node (lf 11585104751533025091610) (lf 141303619682330) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832804045) (lf 91262015455252) (lf 14832804045) (lf 14832804045)) (lf 3522857)) (node (node (lf 270361) (lf 9298086850338686091310) (lf 270361) (lf 270361)) (node (lf 5704851525) (lf 1098987171535028294) (lf 5704851525) (lf 5704851525)) (node (lf 131956832010408) (lf 9002893895968383074326) (lf 131956832010408) (lf 131956832010408)) (lf 3228023))) (node (node (node (lf 40134926016521) (lf 7600959357463881646096) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040468655) (lf 882794046778015752) (lf 16040468655) (lf 16040468655)) (node (lf 7583965261) (lf 891789696731086860) (lf 7583965261) (lf 7583965261)) (node (lf 9372063017957968232630) (lf 9224480012531250675748) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 927837190414786694) (lf 9371657643955939688476) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1499191) (lf 90170758299668) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 9076473702282449567758) (lf 135804116066455) (lf 135804116066455)) (lf 2105593)) (node (node (lf 972865490711134344) (lf 7822257243650597011486) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107381) (lf 1098968479837356068) (lf 12685107381) (lf 12685107381)) (node (lf 14966972575) (lf 801731996492808212) (lf 14966972575) (lf 14966972575)) (lf 3440961)) (node (node (lf 98967322140804) (lf 9372080995515052818484) (lf 98967322140804) (lf 98967322140804)) (node (lf 179226167328839) (lf 1108019659557224564) (lf 179226167328839) (lf 179226167328839)) (node (lf 69826438094895) (lf 891803990382395418) (lf 69826438094895) (lf 69826438094895)) (lf 3277179))) (node (node (node (lf 110512261243017) (lf 6862891440528599253016) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670225) (lf 725162012774154252) (lf 3288670225) (lf 3288670225)) (node (lf 185823505580115) (lf 945832893064888332) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827377979483) (lf 9002956955159259398182) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674566190327676371080) (lf 8043591149838238384156) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135801968418967) (lf 137449758998548) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384921) (lf 9002749776382260445198) (lf 14564384921) (lf 14564384921)) (lf 3440913)) (node (node (lf 51129237069845) (lf 9298140884738121613342) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341855) (lf 1098969579348983846) (lf 8523341855) (lf 8523341855)) (node (lf 1777873) (lf 1126007667169984532) (lf 1777873) (lf 1777873)) (lf 3539273)) (node (node (lf 1035927981531652230) (lf 7896161328929044070458) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 7748272096877392019464) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974481) (lf 1098986069003108378) (lf 1974481) (lf 1974481)) (lf 7822104113566684741648))) (node (node (node (lf 42333143965709) (lf 8043537104443686584344) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619602099) (lf 1071945231396356108) (lf 102816619602099) (lf 102816619602099)) (node (lf 1744981) (lf 7305658327697637818380) (lf 1744981) (lf 1744981)) (node (lf 1144052860663316666) (lf 9076870038840868192306) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 47830836387863) (lf 7896161312436369653788) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 1157560354231730198) (lf 8120639513) (lf 8120639513)) (node (lf 16846119123) (lf 7748515294555805351950) (lf 16846119123) (lf 16846119123)) (lf 3490077)) (node (node (lf 34636696870927) (lf 9372080988917983051816) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 1157560356110778418) (lf 1564849) (lf 1564849)) (node (lf 16040911047) (lf 7748371183765775745046) (lf 16040911047) (lf 16040911047)) (lf 3490145)) (node (node (lf 12416524425) (lf 9372026966613175435342) (lf 12416524425) (lf 12416524425)) (node (lf 1786060) (lf 7231862342004387381256) (lf 1786060) (lf 1786060)) (node (lf 68727597867061) (lf 7748380198661611896868) (lf 68727597867061) (lf 68727597867061)) (lf 6862900443329807499280)))) (node (node (node (node (lf 11208302727) (lf 9297942718657935556624) (lf 11208302727) (lf 11208302727)) (node (lf 11879686285) (lf 725157614459142152) (lf 11879686285) (lf 11879686285)) (node (lf 14027448463) (lf 6567680478356856487948) (lf 14027448463) (lf 14027448463)) (node (lf 69826975031351) (lf 9002902910864219226148) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 43433863553039) (lf 6346391615862070296604) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973740197) (lf 1157533965415399438) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003847) (lf 9002956940865608237068) (lf 65426781003847) (lf 65426781003847)) (lf 9445881521099734106334)) (node (node (lf 7896026202252887867526) (lf 9371729702649489375262) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16845889723) (lf 141304022384666) (lf 16845889723) (lf 16845889723)) (node (lf 8523604059) (lf 115454224056340) (lf 8523604059) (lf 8523604059)) (lf 3162419)) (node (node (lf 1319065) (lf 9371909855430677545006) (lf 1319065) (lf 1319065)) (node (lf 112713432342661) (lf 1157562556476244038) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980517037) (lf 9076743922658138800150) (lf 16980517037) (lf 16980517037)) (lf 3342711))) (node (node (node (lf 110510650499207) (lf 7822347307946563190800) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452263) (lf 945844441561317384) (lf 16040452263) (lf 16040452263)) (node (lf 7583965201) (lf 1107962482066096140) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 9076599816266155704358) (lf 2039929) (lf 2039929))) (node (node (lf 9346855575561) (lf 9371702679952213475356) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 97867339808788) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 882783596853805070) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3252619)) (node (node (lf 2080612379) (lf 9297996769550045495326) (lf 2080612379) (lf 2080612379)) (node (lf 12685058221) (lf 1125990077601628196) (lf 12685058221) (lf 12685058221)) (node (lf 761937) (lf 1098969576328445972) (lf 761937) (lf 761937)) (lf 3547567)) (node (node (lf 1324087980348211239) (lf 7896161326730020814902) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127008023109831) (lf 1157562559697469558) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507191861423) (lf 1107976775717404698) (lf 132507191861423) (lf 132507191861423)) (lf 3416479))) (node (node (node (lf 7379454317793297612932) (lf 6198817661073102192664) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702697) (lf 738678858970333196) (lf 11879702697) (lf 11879702697)) (node (lf 133605361361107) (lf 1125976880844062732) (lf 133605361361107) (lf 133605361361107)) (node (lf 1702429936701104218) (lf 9076897053841562697766) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 12013723795) (lf 8855256896282189807644) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 747686058896179222) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885001) (lf 7231871352502177021966) (lf 16711885001) (lf 16711885001)) (lf 3293461)) (node (node (lf 51129237020685) (lf 7600842277067709333544) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325179) (lf 1125991177113255974) (lf 17114325179) (lf 17114325179)) (node (lf 1712289) (lf 738672804676976662) (lf 1712289) (lf 1712289)) (lf 3227987)) (node (node (lf 31338833174537) (lf 9150566947541339553850) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502125765) (lf 7231799291609604079624) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443662547) (lf 1107994367903711258) (lf 16443662547) (lf 16443662547)) (lf 5829873768000938803216))) (node (node (node (lf 95118293082253) (lf 7822203197156533583896) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816619585683) (lf 1107974028415385612) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 9076545758776975998988) (lf 64327672045589) (lf 64327672045589)) (node (lf 14020102025499227619420) (lf 9002902928456405270596) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1252047979033067543) (lf 9298140883638609985564) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622839) (lf 141298384551962) (lf 16711622839) (lf 16711622839)) (node (lf 8389369947) (lf 9224254820455253835790) (lf 8389369947) (lf 8389369947)) (lf 3178789)) (node (node (lf 86441664369572614550798350) (lf 9298140892434703007788) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 945863684692525124) (lf 1548465) (lf 1548465)) (node (lf 15503777959) (lf 9224110709665224228886) (lf 15503777959) (lf 15503777959)) (lf 3244399)) (node (node (lf 1523884) (lf 9372026969911710318676) (lf 1523884) (lf 1523884)) (node (lf 14027432133) (lf 9076536749378697986056) (lf 14027432133) (lf 14027432133)) (node (lf 68727329169461) (lf 9224119724561060380708) (lf 68727329169461) (lf 68727329169461)) (lf 8855148803294062952464))))) (node (node (node (node (node (lf 1204359) (lf 6641584550441164013584) (lf 1204359) (lf 1204359)) (node (lf 1351112876580175884) (lf 9372026973210245202010) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 13758931085) (lf 9002812823478508863496) (lf 13758931085) (lf 13758931085)) (node (lf 136905641074869) (lf 9002812838871671652388) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112711552966797) (lf 7379517368183718068248) (lf 112711552966797) (lf 112711552966797)) (node (lf 1089971177462849682) (lf 141296773791758) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704738771155) (lf 8781451896792614846476) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980599029) (lf 9224317900536851087428) (lf 16980599029) (lf 16980599029))) (node (node (lf 118208171548823) (lf 7379454321087469649950) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622825) (lf 108862456250394) (lf 16711622825) (lf 16711622825)) (node (lf 6241755165) (lf 9224480000436622770190) (lf 6241755165) (lf 6241755165)) (lf 3227943)) (node (node (lf 999887088878010510) (lf 7600878309163263246382) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 2105529) (lf 1157559257807093828) (lf 2105529) (lf 2105529)) (node (lf 16711999657) (lf 9076545764274534137878) (lf 16711999657) (lf 16711999657)) (lf 3408241))) (node (node (node (lf 11208417415) (lf 9371756716550672252944) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060967) (lf 1157507576733286408) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966972559) (lf 9002650696090946486284) (lf 14966972559) (lf 14966972559)) (node (lf 140204444672243) (lf 9076743930354720194596) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 113809185431687) (lf 7526983236581629083676) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702859460773) (lf 1157560353694859278) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 747675606019375118) (lf 135804250415303) (lf 135804250415303)) (lf 2105473)) (node (node (lf 31337759301653) (lf 7822230222052832739358) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094124061) (lf 1157532867380150308) (lf 4094124061) (lf 4094124061)) (node (lf 14967070935) (lf 882795691481792532) (lf 14967070935) (lf 14967070935)) (lf 3326259)) (node (node (lf 1315079681447624741) (lf 7822239241346715402292) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 116561655931012) (lf 1157560358258262098) (lf 116561655931012) (lf 116561655931012)) (node (lf 16107798700) (lf 945846087204503578) (lf 16107798700) (lf 16107798700)) (lf 3473785))) (node (node (node (lf 92918464454789) (lf 9372026932528314974224) (lf 92918464454789) (lf 92918464454789)) (node (lf 8781505959783715618958) (lf 1107974028146950152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 9002686724887965515788) (lf 14027432137) (lf 14027432137)) (node (lf 16712130805) (lf 9076680881059448520742) (lf 16712130805) (lf 16712130805))) (node (node (lf 82208726765350394861289480) (lf 9297933718055750565916) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 101717107957911) (lf 115459526115348) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 1125977980355690510) (lf 5973385241) (lf 5973385241)) (lf 3449251)) (node (node (lf 50031738724379) (lf 8855364983772758523934) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 1157532867514368038) (lf 4228341815) (lf 4228341815)) (node (lf 1827025) (lf 1098976173398310932) (lf 1827025) (lf 1827025)) (lf 3211591)) (node (node (lf 96218610196615) (lf 9372026953419035902006) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035941177416278150) (lf 7305541231908302716936) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1144046262788341934) (lf 1071954575231434778) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3408255))) (node (node (node (lf 221199) (lf 7600770210677578252312) (lf 221199) (lf 221199)) (node (lf 16174686353) (lf 1157522970164740108) (lf 16174686353) (lf 16174686353)) (node (lf 133605092909203) (lf 7748371178268217606156) (lf 133605092909203) (lf 133605092909203)) (node (lf 139105067032763) (lf 9076680887656518287410) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 46731190542357) (lf 8855274910680699322396) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 891801246972297238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978075) (lf 9224119712466432475150) (lf 67626206978075) (lf 67626206978075)) (lf 3326231)) (node (node (lf 120958896832669) (lf 7379517376979811090472) (lf 120958896832669) (lf 120958896832669)) (node (lf 17114325167) (lf 1157533967831318578) (lf 17114325167) (lf 17114325167)) (node (lf 958501) (lf 1098960780235325462) (lf 958501) (lf 958501)) (lf 3424597)) (node (node (lf 11879653543) (lf 9372080998813587701818) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 801715503818293256) (lf 14027399365) (lf 14027399365)) (node (lf 16846315731) (lf 1108016358136594458) (lf 16846315731) (lf 16846315731)) (lf 7379400270195359711248)))) (node (node (node (node (lf 13221568645) (lf 9297915697060171284496) (lf 13221568645) (lf 13221568645)) (node (lf 1450157) (lf 9372063014101892137072) (lf 1450157) (lf 1450157)) (node (lf 13758931085) (lf 8781541966586139164680) (lf 13758931085) (lf 13758931085)) (node (lf 1117027414004367540) (lf 7748515306650433257508) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 918828892453732493) (lf 7822320290746845429784) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 33538661834773) (lf 1157515273717448718) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206597) (lf 7748515293456293724172) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445872513900345000124) (lf 9224471022924181962820) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171532435) (lf 8043555122140730982430) (lf 118208171532435) (lf 118208171532435)) (node (lf 67624059232283) (lf 130852689133594) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853197) (lf 882787994900283412) (lf 14832853197) (lf 14832853197)) (lf 3424553)) (node (node (lf 1318945) (lf 7822347324439237607470) (lf 1318945) (lf 1318945)) (node (lf 9445588753034933305504) (lf 945864784204152902) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16711753897) (lf 7305793441184017317910) (lf 16711753897) (lf 16711753897)) (lf 3506545))) (node (node (node (lf 1122313) (lf 7379535378184181071888) (lf 1122313) (lf 1122313)) (node (lf 11142328850567662002190) (lf 1157516372826439688) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436465225) (lf 738667307118788620) (lf 5436465225) (lf 5436465225)) (node (lf 135805995245751) (lf 9224443983734231646244) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 113811198828687) (lf 8855148809891132719132) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098979476296319140) (lf 141297310679060) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 118211661586583) (lf 1107963581577723918) (lf 118211661586583) (lf 118211661586583)) (lf 1056881)) (node (node (lf 84628054252200188107194376) (lf 7896026205547059920926) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 1157540563961659428) (lf 4094009373) (lf 4094009373)) (node (lf 14967038159) (lf 1098968476816801812) (lf 14967038159) (lf 14967038159)) (lf 3506491)) (node (node (lf 99517413499013) (lf 8043618184630142189620) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468220762757857351) (lf 1157559260625666158) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 69826572574799) (lf 1125990074983677978) (lf 69826572574799) (lf 69826572574799)) (lf 3195259))) (node (node (node (lf 92919001391241) (lf 6346382606463792283672) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703087) (lf 1157503178955145228) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 801717702841548812) (lf 1728595) (lf 1728595)) (node (lf 16711884985) (lf 9002902911963730853926) (lf 16711884985) (lf 16711884985))) (node (node (lf 82209907429036952849055752) (lf 6862999529118679597084) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 105015642841239) (lf 134151224066068) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384981) (lf 7305649321597894688782) (lf 14564384981) (lf 14564384981)) (lf 3383707)) (node (node (lf 6107389979) (lf 9371909846634584522782) (lf 6107389979) (lf 6107389979)) (node (lf 4228309039) (lf 1157540564095877158) (lf 4228309039) (lf 4228309039)) (node (lf 1810641) (lf 1071964470836232212) (lf 1810641) (lf 1810641)) (lf 3342663)) (node (node (lf 1035927981531660455) (lf 8043681238323460374586) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 48933166964805) (lf 6124958618387998687240) (lf 48933166964805) (lf 48933166964805)) (node (lf 13577380161132323012656) (lf 891820483057057818) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6862873421732043227152))) (node (node (node (lf 3020136461) (lf 7379454317788934766616) (lf 3020136461) (lf 3020136461)) (node (lf 168228903354419) (lf 1157533965281181708) (lf 168228903354419) (lf 168228903354419)) (node (lf 1089988771796639890) (lf 9224110704167666089996) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 138005018534075) (lf 9076689894855773044786) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1243039680132513813) (lf 7527172387765978988572) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8120639541) (lf 1098966829831716886) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 9002812826777043746830) (lf 16846135515) (lf 16846135515)) (lf 3490073)) (node (node (lf 17044242358287) (lf 7822320299542938452008) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 1098976176418750514) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1892551) (lf 6567779563046216957974) (lf 1892551) (lf 1892551)) (lf 3408225)) (node (node (lf 11879653541) (lf 8855401038958056620110) (lf 11879653541) (lf 11879653541)) (node (lf 14698537165) (lf 1107960283042889736) (lf 14698537165) (lf 14698537165)) (node (lf 2007157) (lf 6567788577942053109796) (lf 2007157) (lf 2007157)) (lf 6420178585559972954128)))) (node (node (node (node (lf 882795696314450053) (lf 7895990169053459496976) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12684992653) (lf 134151224172660) (lf 12684992653) (lf 12684992653)) (node (lf 61028197523471) (lf 639588114242846732) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511255) (lf 9224254832549881741348) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3154255887) (lf 9372026936926361485336) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 882794047180668942) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 9224254819355742208012) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975227999) (lf 9076897071433748742214) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6715326495144419672198) (lf 8855220868584682405918) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685107379) (lf 135250735710234) (lf 12685107379) (lf 12685107379)) (node (lf 16980353229) (lf 97859890528276) (lf 16980353229) (lf 16980353229)) (lf 3391789)) (node (node (lf 270353) (lf 9371873826633658515502) (lf 270353) (lf 270353)) (node (lf 5704884293) (lf 1157559257941311558) (lf 5704884293) (lf 5704884293)) (node (lf 136354878521512) (lf 9076680872263355498518) (lf 136354878521512) (lf 136354878521512)) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 7822320286348798918672) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403519221927) (lf 1157532865501102088) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448785) (lf 945832893064839180) (lf 5436448785) (lf 5436448785)) (node (lf 9150697582724241866934) (lf 7231925408891845099558) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 927837191354318991) (lf 6862945485923151052828) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 30239992635415) (lf 141298250317844) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 738668406630465550) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105585)) (node (node (lf 972878685320454294) (lf 8043618172535514284062) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107373) (lf 1157559255659610148) (lf 12685107373) (lf 12685107373)) (node (lf 17114587295) (lf 882796790993436692) (lf 17114587295) (lf 17114587295)) (lf 3473729)) (node (node (lf 98967590576260) (lf 8043618185729653817398) (lf 98967590576260) (lf 98967590576260)) (node (lf 118211393167559) (lf 1157560360539963508) (lf 118211393167559) (lf 118211393167559)) (node (lf 1648386740367253550) (lf 945847186716147738) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3342715))) (node (node (node (lf 6198790635083801870468) (lf 7379400274593406222360) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583703081) (lf 1157507577001721868) (lf 7583703081) (lf 7583703081)) (node (lf 185823505596499) (lf 1071933684510310412) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827377979451) (lf 9076743931454231822374) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850316) (lf 9371756723147742019612) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642742935) (lf 88520752578582) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 9076536752677232869390) (lf 14564368585) (lf 14564368585)) (lf 3490065)) (node (node (lf 33537051025421) (lf 9371927861033094037534) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325111) (lf 1157559255793827878) (lf 12819325111) (lf 12819325111)) (node (lf 2105561) (lf 945864778902454292) (lf 2105561) (lf 2105561)) (lf 3391821)) (node (node (lf 1384489) (lf 8043735281518988918842) (lf 1384489) (lf 1384489)) (node (lf 12101460473106039095304) (lf 882780298318872584) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1974449) (lf 1107993268392067098) (lf 1974449) (lf 1974449)) (lf 7895891089861657165840))) (node (node (node (lf 42334217707533) (lf 6641602569237720039448) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617462112403) (lf 1157555955514064908) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135158341) (lf 7748380185467472363532) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135045111048782010) (lf 9076897060438632464434) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 47832447000599) (lf 8043735265026314502172) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 90170758299674) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967399051474) (lf 8781532962685419290638) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3408159)) (node (node (lf 52228882915343) (lf 7822230229749414133804) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 1157562555134066738) (lf 1564833) (lf 1564833)) (node (lf 16040911015) (lf 8781388851895389683734) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 6789194545579406164104) (lf 9372062995410194464846) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1786062) (lf 7748371176069194350600) (lf 1786062) (lf 1786062)) (node (lf 8121131061) (lf 8781397866791225835556) (lf 8121131061) (lf 8121131061)) (lf 7379409277394614468624)))) (node (node (node (node (lf 13355786375) (lf 9371729694952907980816) (lf 13355786375) (lf 13355786375)) (node (lf 11611185293) (lf 1157503178686709768) (lf 11611185293) (lf 11611185293)) (node (lf 14966972615) (lf 7231763265011608305676) (lf 14966972615) (lf 14966972615)) (node (lf 1684415537923154006) (lf 9076689887159191650340) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 3154370575) (lf 6420178592157042720796) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025331) (lf 945844441963970574) (lf 134702591025331) (lf 134702591025331)) (node (lf 47834326425623) (lf 9076743917160580661260) (lf 47834326425623) (lf 47834326425623)) (lf 9445881521099734106302)) (node (node (lf 7896026205551489900678) (lf 6715425577628246376478) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16845856947) (lf 747687708901818404) (lf 16845856947) (lf 16845856947)) (node (lf 6376087583) (lf 134148203429908) (lf 6376087583) (lf 6376087583)) (lf 3195187)) (node (node (lf 1319057) (lf 9372026949020989390894) (lf 1319057) (lf 1319057)) (node (lf 117111478853765) (lf 1157555960211685458) (lf 117111478853765) (lf 117111478853765)) (node (lf 16174915757) (lf 747687700647411738) (lf 16174915757) (lf 16174915757)) (lf 3375481))) (node (node (node (lf 92919001325703) (lf 7896134284241535614992) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819226767) (lf 1071945231127920648) (lf 12819226767) (lf 12819226767)) (node (lf 14027448525) (lf 6051207673089068548108) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070710259515448) (lf 7305793449980110340134) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 26939175854093) (lf 6641602571436743295004) (lf 26939175854093) (lf 26939175854093)) (node (lf 93694038668630720082395158) (lf 107762944606228) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 891790796242763790) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3285391)) (node (node (lf 32437673631771) (lf 9371783745845017919518) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 1157562554194542628) (lf 12685058205) (lf 12685058205)) (node (lf 729169) (lf 1107976775717404692) (lf 729169) (lf 729169)) (lf 3195205)) (node (node (lf 161631296618535) (lf 9371900852629469298742) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393151111) (lf 5239505895649074839560) (lf 118211393151111) (lf 118211393151111)) (node (lf 140203773452463) (lf 1125991174495322138) (lf 140203773452463) (lf 140203773452463)) (lf 3473789))) (node (node (node (lf 7379454317793767399558) (lf 6641539518842936737816) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702673) (lf 1157515273583230988) (lf 11879702673) (lf 11879702673)) (node (lf 120410819158163) (lf 6125057699778824273932) (lf 120410819158163) (lf 120410819158163)) (node (lf 1702429936701104186) (lf 7305793456577180106802) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 14161207443) (lf 9371765730346996776988) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1157516373765963798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564270233) (lf 7305658328797149446158) (lf 14564270233) (lf 14564270233)) (lf 3326229)) (node (node (lf 85837127663781805736280084) (lf 7822203205952626606120) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 1157562554328760358) (lf 12819292335) (lf 12819292335)) (node (lf 9445732885817342951584) (lf 747680004065935382) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3277139)) (node (node (lf 10920724719606218145800) (lf 9298140900131284402234) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512069) (lf 8781325793804024987656) (lf 13490512069) (lf 13490512069)) (node (lf 16443662515) (lf 1126008766681628698) (lf 16443662515) (lf 16443662515)) (lf 6198808649475800924176))) (node (node (node (lf 112710479126669) (lf 6715425574329711493144) (lf 112710479126669) (lf 112710479126669)) (node (lf 133603213631667) (lf 1157560353560641548) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 9224119711366920847372) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025499227619388) (lf 9224263857341322543172) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1252047979033116695) (lf 9371927859933582409756) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622761) (lf 97867339808794) (lf 12416622761) (lf 12416622761)) (node (lf 6241869853) (lf 9002902898769591320590) (lf 6241869853) (lf 6241869853)) (lf 3195173)) (node (node (lf 86441664369572614550765582) (lf 9372026947921477763116) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 1157540566109143108) (lf 1548449) (lf 1548449)) (node (lf 16712081639) (lf 7231871356900223533078) (lf 16712081639) (lf 16712081639)) (lf 3260783)) (node (node (lf 1523886) (lf 9372081013107238862932) (lf 1523886) (lf 1523886)) (node (lf 1712333) (lf 9224110701968642834440) (lf 1712333) (lf 1712333)) (node (lf 7852433461) (lf 7231925407792333471780) (lf 7852433461) (lf 7852433461)) (lf 9150296708473952649232))))) (node (node (node (node (node (lf 9798992004) (lf 7822176171160722800656) (lf 9798992004) (lf 9798992004)) (node (lf 11068316686594672459788) (lf 9372063002007264231514) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1810637) (lf 7748515291257270468616) (lf 1810637) (lf 1810637)) (node (lf 139104664330421) (lf 9076599815166644076580) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 774704907479523460) (lf 7896026202248525037592) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1089973376486105234) (lf 1157507577135939598) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 121510330785989) (lf 9002812825677532119052) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067245789) (lf 9003083072441500418116) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 118207768879239) (lf 7822176178857304195102) (lf 118207768879239) (lf 118207768879239)) (node (lf 16711622809) (lf 141300532297754) (lf 16711622809) (lf 16711622809)) (node (lf 8389369885) (lf 82465117093908) (lf 8389369885) (lf 8389369885)) (lf 3260711)) (node (node (lf 999903581619609750) (lf 7896026214343152943150) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1450145) (lf 1157560357318737988) (lf 1450145) (lf 1450145)) (node (lf 15503794345) (lf 7231925400095752077334) (lf 15503794345) (lf 15503794345)) (lf 3441009))) (node (node (node (lf 13355901063) (lf 7379517363785671557136) (lf 13355901063) (lf 13355901063)) (node (lf 34637770711055) (lf 88519813054472) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040714383) (lf 9076437672385918910476) (lf 16040714383) (lf 16040714383)) (node (lf 140204444672231) (lf 9224317882944665042980) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 113810124972175) (lf 7822131141761518780444) (lf 113810124972175) (lf 113810124972175)) (node (lf 846777897163571364) (lf 1125988427059118094) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441649815) (lf 801718802353127438) (lf 119311441649815) (lf 119311441649815)) (lf 1056895)) (node (node (lf 31337759285257) (lf 7896017198347805163550) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107771) (lf 891802896977936420) (lf 8389107771) (lf 8389107771)) (node (lf 14967070927) (lf 891802890870751252) (lf 14967070927) (lf 14967070927)) (lf 3391797)) (node (node (lf 99517413531813) (lf 7896026217641687826484) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924366468) (lf 1126015366369067090) (lf 116561924366468) (lf 116561924366468)) (node (lf 16913105068) (lf 1071946878649925658) (lf 16913105068) (lf 16913105068)) (lf 3506553))) (node (node (node (lf 110510650499205) (lf 9372080975723843518480) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288719405) (lf 1157560353292206088) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 9076473701182937939980) (lf 14027432081) (lf 14027432081)) (node (lf 16712130745) (lf 9224254833649393369126) (lf 16712130745) (lf 16712130745))) (node (node (lf 82209907356971112272592904) (lf 7379481341585722294300) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107859607) (lf 141301337702420) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 6125057700878335901710) (lf 8120901705) (lf 8120901705)) (lf 3482023)) (node (node (lf 3959676955) (lf 9150512888952648220702) (lf 3959676955) (lf 3959676955)) (node (lf 4228341807) (lf 891803996489564198) (lf 4228341807) (lf 4228341807)) (node (lf 2105567) (lf 1107983372787269652) (lf 2105567) (lf 2105567)) (lf 3227975)) (node (node (lf 127005875314855) (lf 9298276005921082507318) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575462789254) (lf 7748263089678137262088) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1080995317645164718) (lf 1098976173398310938) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3473791))) (node (node (node (lf 1155085) (lf 7895918115857467949080) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 882794047046451212) (lf 1466419) (lf 1466419)) (node (lf 133605361344659) (lf 8781388846397831544844) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204578857179) (lf 9224254840246463135794) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 46732801155093) (lf 9150422815860589019164) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 1157533965952270358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626341195803) (lf 7231925395697705566222) (lf 67626341195803) (lf 67626341195803)) (lf 3408153)) (node (node (lf 990895282853224588) (lf 9371765736944066543656) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325151) (lf 945853789087875122) (lf 17114325151) (lf 17114325151)) (node (lf 565285) (lf 1107967979624284182) (lf 565285) (lf 565285)) (lf 3539285)) (node (node (lf 101716168335497) (lf 9372026963314640552008) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270277) (lf 891787497707880456) (lf 14564270277) (lf 14564270277)) (node (lf 16846315699) (lf 1108019656671526938) (lf 16846315699) (lf 16846315699)) (lf 7600761199080276983824)))) (node (node (node (node (lf 11074117765) (lf 7822194185559232315408) (lf 11074117765) (lf 11074117765)) (node (lf 12684992677) (lf 9372081028500401651824) (lf 12684992677) (lf 12684992677)) (node (lf 14832738445) (lf 9002956938666584981512) (lf 14832738445) (lf 14832738445)) (node (lf 1135041812513849524) (lf 8781532974780047196196) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 918828892453707908) (lf 7896107267041817853976) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 29140480991253) (lf 747686058359308302) (lf 29140480991253) (lf 29140480991253)) (node (lf 990910679573217476) (lf 8781532961585907662860) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2089087) (lf 9224480030123436720196) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145171) (lf 7379481342685233922078) (lf 118209782145171) (lf 118209782145171)) (node (lf 67624193450035) (lf 141303216979994) (lf 67624193450035) (lf 67624193450035)) (node (lf 16980353243) (lf 1107967979624251412) (lf 16980353243) (lf 16980353243)) (lf 3457321)) (node (node (lf 270367) (lf 7896134300734210031662) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 1157540566243360838) (lf 1613893) (lf 1613893)) (node (lf 136355549855944) (lf 7748515298953851863062) (lf 136355549855944) (lf 136355549855944)) (lf 3539313))) (node (node (node (lf 22541666230281) (lf 8043618164838932889616) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702695) (lf 801729253485199368) (lf 11879702695) (lf 11879702695)) (node (lf 7583965263) (lf 747674506507747340) (lf 7583965263) (lf 7583965263)) (node (lf 9372063017957968363734) (lf 9076897052742051069988) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 783713206245908614) (lf 9150296715071022415900) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1098981675319574692) (lf 10804740116) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116164759) (lf 6051207674188580175886) (lf 135804116164759) (lf 135804116164759)) (lf 2105599)) (node (node (lf 101715094462601) (lf 9371765731446508404766) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 1071946882073083940) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1107975676205760532) (lf 14967038111) (lf 14967038111)) (lf 3350935)) (node (node (lf 98967590600869) (lf 7822320306140008218676) (lf 98967590600869) (lf 98967590600869)) (node (lf 179225630408775) (lf 1157560360137310318) (lf 179225630408775) (lf 179225630408775)) (node (lf 69826572574767) (lf 801731996492808218) (lf 69826572574767) (lf 69826572574767)) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 6641530511643681980440) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288702993) (lf 88520081440780) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 882782497342177292) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445854497302812229816) (lf 9224263840848648126502) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 79724190736521) (lf 7379508363183486566428) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 141303619682324) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 7748371179367729233934) (lf 14564384969) (lf 14564384969)) (lf 3178761)) (node (node (lf 15944730714125) (lf 8855419026968287068190) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 1071947981584711718) (lf 4228309023) (lf 4228309023)) (node (lf 2105565) (lf 1098986069003108372) (lf 2105565) (lf 2105565)) (lf 3457353)) (node (node (lf 1035923583082487942) (lf 8043699252721969889338) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 40136939708425) (lf 7231763262812585050120) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200477232) (lf 945863679390810138) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 7379382255796850196496))) (node (node (node (lf 5167620109) (lf 7822176175558769311768) (lf 5167620109) (lf 5167620109)) (node (lf 168229171789875) (lf 945844441829752844) (lf 168229171789875) (lf 168229171789875)) (node (lf 1089990970819895442) (lf 6567788564747913576460) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1144052860663513306) (lf 8781596032871411892274) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1237015) (lf 7822320292945868685340) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 1157559254720086038) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 9076599803072016171022) (lf 14967070931) (lf 14967070931)) (lf 3522841)) (node (node (lf 34636696870935) (lf 9372026945722454507560) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564861) (lf 1157559256599134258) (lf 1564861) (lf 1564861)) (node (lf 1892519) (lf 7231862349700968775702) (lf 1892519) (lf 1892519)) (lf 3440993)) (node (node (lf 12416524453) (lf 9150548944137946316878) (lf 12416524453) (lf 12416524453)) (node (lf 14631420108) (lf 6125057697579801018376) (lf 14631420108) (lf 14631420108)) (node (lf 8389599349) (lf 7231871364596804927524) (lf 8389599349) (lf 8389599349)) (lf 6641539514444890226704)))) (node (node (node (node (lf 9597689991) (lf 8855220860888101011472) (lf 9597689991) (lf 9597689991)) (node (lf 1548461) (lf 725156514947497992) (lf 1548461) (lf 1548461)) (node (lf 14027448519) (lf 6051171644292049518604) (lf 14027448519) (lf 14027448519)) (node (lf 69827109511223) (lf 7748524313849688014884) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 25840603766799) (lf 9372080980121890029592) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 1157532865903755278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854716100) (lf 9002902897670079692812) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 115457138711704186634616894) (lf 9003083080138081812562) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7895918115861830975622) (lf 9150368773764572102686) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16845873339) (lf 141303753916442) (lf 16845873339) (lf 16845873339)) (node (lf 14832738461) (lf 107756703137812) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 1319071) (lf 9371900848231422787630) (lf 1319071) (lf 1319071)) (node (lf 1459212463857270853) (lf 1107994370789785670) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 136355549610152) (lf 9224254824853300346902) (lf 136355549610152) (lf 136355549610152)) (lf 3277175))) (node (node (node (lf 1188989886728962057) (lf 7896107262643771342864) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12819226791) (lf 891801246032773128) (lf 12819226791) (lf 12819226791)) (node (lf 7583965257) (lf 1071933684510261260) (lf 7583965257) (lf 7583965257)) (node (lf 9372063017957162926262) (lf 7305712385186817523750) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 927837191354310790) (lf 7379454319987958022172) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 65424633258023) (lf 91270269943828) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191327264458147414166) (lf 747675606019424270) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3187075)) (node (node (lf 7969822190145161576584) (lf 8855274911780210950174) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107357) (lf 1107975679092113444) (lf 12685107357) (lf 12685107357)) (node (lf 778329) (lf 891803990382395412) (lf 778329) (lf 778329)) (lf 3506497)) (node (node (lf 1368103) (lf 9371846809433940754486) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 1126034058066739316) (lf 113812943986823) (lf 113812943986823)) (node (lf 1648379043718479918) (lf 1071947978161569818) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3375485))) (node (node (node (lf 7379382255801213173892) (lf 7895909108658213191704) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703057) (lf 88520081489932) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 1098955282677186572) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727731871803) (lf 9224317884044176670758) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7674638256168252850312) (lf 7379517370382741323804) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 738678859641421846) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 9224110705267177717774) (lf 16711885013) (lf 16711885013)) (lf 3522833)) (node (node (lf 51129237069837) (lf 9372026940224896368670) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 1107976778603741222) (lf 12819325103) (lf 12819325103)) (node (lf 1777825) (lf 1098987168514752532) (lf 1777825) (lf 1777825)) (lf 3162451)) (node (node (lf 22542605918217) (lf 9371900854828492554298) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039078920) (lf 1107960283042840584) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16577896691) (lf 1126007667169984538) (lf 16577896691) (lf 16577896691)) (lf 8043465042451602014224))) (node (node (node (lf 95117487743109) (lf 7822194189957278826520) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816485367955) (lf 1098966829160628236) (lf 102816485367955) (lf 102816485367955)) (node (lf 46734814781461) (lf 8781397853597086302220) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144052310303523002) (lf 7748524331441874059332) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 47832447049751) (lf 8855419025868775440412) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 141298250317850) (lf 12416639145) (lf 12416639145)) (node (lf 6241869909) (lf 9002893891570336563214) (lf 6241869909) (lf 6241869909)) (lf 3490079)) (node (node (lf 52231030431771) (lf 7896026213243641315372) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 891820489163980868) (lf 2105535) (lf 2105535)) (node (lf 16577781959) (lf 9002749780780306956310) (lf 16577781959) (lf 16577781959)) (lf 3539297)) (node (node (lf 12550791341) (lf 9372081009808703979598) (lf 12550791341) (lf 12550791341)) (node (lf 1679437) (lf 8781388844198808289288) (lf 1679437) (lf 1679437)) (node (lf 66528305913909) (lf 9002758795676143108132) (lf 66528305913909) (lf 66528305913909)) (lf 7895918111459421437968)))) (node (node (node (node (lf 10134610055) (lf 7379508356586416799760) (lf 10134610055) (lf 10134610055)) (node (lf 12684992653) (lf 88519813005320) (lf 12684992653) (lf 12684992653)) (node (lf 16040714439) (lf 7305550241306580729868) (lf 16040714439) (lf 16040714439)) (node (lf 1684415537923153974) (lf 9224263839749136498724) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 5301854223) (lf 6641539521041959993372) (lf 5301854223) (lf 5301854223)) (node (lf 134702859460787) (lf 1157555955648282638) (lf 134702859460787) (lf 134702859460787)) (node (lf 65426781003799) (lf 9076897039547911536652) (lf 65426781003799) (lf 65426781003799)) (lf 9445881521099733975230)) (node (node (lf 7896026205551422750854) (lf 6862999530218191224862) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1126004373065261234) (lf 1157516374705487908) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6376054815) (lf 137447140966420) (lf 6376054815) (lf 6376054815)) (lf 3227955)) (node (node (lf 1351717) (lf 9298276001523035996206) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1098993768604794962) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980222125) (lf 801730896981164058) (lf 16980222125) (lf 16980222125)) (lf 3408249))) (node (node (node (lf 110511187370119) (lf 9150512881256066826256) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583343) (lf 1157555955245629448) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 6567716507153875517452) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950812216) (lf 7748515307749944885286) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26939175854089) (lf 6862963500321660567580) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 141300398063636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 945833992576516110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3318163)) (node (node (lf 50029859676187) (lf 8043699237328807100446) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 801732003941990438) (lf 16980091061) (lf 16980091061)) (node (lf 106390194915959185433296928) (lf 1125991174495322132) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293509)) (node (node (lf 161631833489447) (lf 9298122883533751631926) (lf 161631833489447) (lf 161631833489447)) (node (lf 127007486173319) (lf 6051162634893771505672) (lf 127007486173319) (lf 127007486173319)) (node (lf 131407143362735) (lf 882803388063301658) (lf 131407143362735) (lf 131407143362735)) (lf 3506557))) (node (node (node (lf 7379454317793767399556) (lf 6715326495137909162008) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686383) (lf 747686058225090572) (lf 16174686383) (lf 16174686383)) (node (lf 133604958691475) (lf 6567779557548658819084) (lf 133604958691475) (lf 133604958691475)) (node (lf 1702428837122097210) (lf 7748515314347014651954) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14161436819) (lf 7527109337371195686940) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 801729254424723478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711884953) (lf 7748380186566983991310) (lf 16711884953) (lf 16711884953)) (lf 3211543)) (node (node (lf 85837127663781805736280076) (lf 9371729708147047514152) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 882803394304573490) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 882787994900316182) (lf 1990887) (lf 1990887)) (lf 3293523)) (node (node (lf 10920724719606218129416) (lf 9371927876426256826426) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 110514274869385) (lf 9076473698983914684424) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846348531) (lf 1098993765584617498) (lf 16846348531) (lf 16846348531)) (lf 6641530507245635469328))) (node (node (node (lf 112711552868493) (lf 7379508360984463310872) (lf 112711552868493) (lf 112711552868493)) (node (lf 133603213598867) (lf 1125988426924900364) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632852) (lf 7231925394598193938444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672658288700) (lf 8781596042767016542276) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421443301523) (lf 9372026939125384740892) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 141299189956634) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 9076689875064563744782) (lf 6241820749) (lf 6241820749)) (lf 3309861)) (node (node (lf 105014031999119) (lf 9372080991117006307372) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105533) (lf 1071964474259128388) (lf 2105533) (lf 2105533)) (node (lf 16175128777) (lf 7305658333195195957270) (lf 16175128777) (lf 16175128777)) (lf 3285391)) (node (node (lf 1417261) (lf 9371927891819419615318) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 6567788562548890320904) (lf 14027432077) (lf 14027432077)) (node (lf 136905641320661) (lf 7305712384087305895972) (lf 136905641320661) (lf 136905641320661)) (lf 9297870661063897497616))))))
set_option maxRecDepth 524288 in
private def p29841 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfc1bb826b063d3ab62ee8eac9ee315cc1e446cf8e021eac36747218e161c841d84f6f895a0f227b6c0270791231613081a703e922fe45f83270646231245fc8bf065e23a27b2c4451ec918de2a386af0c6d3dae1bb854703113da60cc81649ecf1e843204f6587320faa7b1c43f0a4e3d642ae83ed1ec313541d34f5f94ce29a41c64f5d8a8e15241c64f5b8bbe0b827acc50b0a1a0e9a55acab515660e327abc73106d93cee3198f3b0c62178400383b9096d3d562eb86309ea70edc00346378b8a10aa319c6330abe18da7a8c6cb0eed3d3e36287a084030db410087310f761c527a6c1990a2e1f0e04281668ec71eec3b147738d921dcc29f47c18f861f0236fc7af0dbd1c9e3dd8726967b098419d81a714bb297452d838c96772cec59e838c9e97066c79e855507193d262ef85609e8f17642b042a9834e0cec1544f458af615827a1c33b04c20e327a0cab715720e3279fc56f0ac13cf60cd81368307065c1ac81829e7715e42bb802b000d1b0636081bc9e03127478083b09e7315cc2b04f378ae2158279ac31d03f93cce35685cd1e630db43c4878b0e693cbe3dd87849e5b1d6c3d8c7950f613cae10880869e5317742f18c9e9e4f178c2b046e18efe1b82792c54f0a8e037c27a4f2389d23c12790c55907160e2403f80d49da71784769426b8d621abc13585e71e3f0c743384e9d9d3a0eba78ec76b0e951b0638584550d821d8278dc01701613c6675f87009e2b1b043854efb8e160ecc390c6c10e9909ae13581b70d6a1acc35886af0e42177c2b8866f0ce23b4c2e1862f0c62138c185841109320acc20f8efb04e23b6c38e8b8f0d721d141d94efb96d23c0c5b24ed19da20702390c26b0d6a1abc7848efb04d61ad435886af0e4219cc337830b0abe171411082411e2a3b1615b8ec51df13c5e35a86b30b1e16441e581d5075e06f474ec74b0ed61c22390c4111df606dc1bb838505be09ac27184f3084e107c3908e9d1e2b2c5c0328aa49e2715a42c74e9d8d6a1acc35886af056e3c4c35c871d04e20c2c338855f0b8a08840e087090d7e1d2c74e83ae9e271ad435987030e8a06fc1d78f1183aa0f2c2cb472184d61ad43598b8f17320adc3908ef90e3a1ae42b485910e063b92390c6b10d5e0c2c33885d903fa2e5411087211e1f070435e87069e1b3bfc1d94efb84d63bec5b48f0b8bca3c1e2b485609df72dcc1358f0b1df6138c7834f0b8d6a1abc784c5690b853c1e208841f16ca3c1624d8f0387663c0622a8eff8e8a1ebc3ac4efb84d61ad435886af0ce619bc2af8eed0b8909ae35886af04d619bc2ec8ea314ca3bec5c28efd8ace2cd277dc5650ac62c9277cc2b704e13bde24889bc933f0f741e3426b9d46267c13585610bb2179c5b78b618ac62d82771c5e70ac13a8e35a86b11db92e860088405074d267e35886af0abe19c418e899e938f1ad435884050b41267e135899f16de158c4e34a658d6a1ac4775499f89e609ac271855f0d621acc305860906fe2bfc5b485550a9e0e1424782a7133e088453281f893871eac36c499f8abe1ac4359860908e62bfc22980130eb21ae43818a65037a07540d8426b89e6138c35886af1386157c338830b133e3b8c77a8ba104d60adc2b58ba484d7157c35886b30c160a2c133826b0e3a1ae438187450ad606dc1c2837705be3a8a77ac55f0d661ac477a845508a611cc304856b176a126c2b68b949deb157c35986b10ebe1afc391827104de0adc145860b0ad62ed2771c6b30d622e745d686090c1611cc1458eee933f0c2c2718ee3133e15ac2b68baf17223bce15b849b1db53bc62f985f11ddf09bc76c845294171dac3af499f86163b8c271899f0e461afc3af845308ea271a4cfc30b0d6a1acc35886af04de17e42fa8a0b142216bc4cf8eed83ee168a3aec77f0eb93b8e5ce856b1dc53bae10985a29dc7099c0db838506ee0b7c5d282b704e21c7435c87030e8a3a8e35a86b30d5e15b45c781bf038207542cb83cb075e16c42d989c4938713cc13381b70d6a1acc35886af070a0ddc2b085d90bbe0b7c7518ba5173a2e8415b8ee3171e3ba44e1858f0b220f2c0ea81bf0e061c2435c86bf0e3a1d2c13683b10be618544e54ee98d6a1ac4773c3ed0b41270e35a86b30d5e27244e185ad13713b8e35a86b30ac62df41ee858e9d471ad43588ea30b42168c2018b850ace084c59a4ea39dc606dc1338377070a0b7c27186b50d661c8435e87071d453b960ea81be938f1ad435885a10806102c581806314d11c8635986b10e421d7413689c708a53b8e15b8ee1976a3b7e35a86b10ac62e1c76ec4030b413b6e22a82711db31d7c3b587229daf08ac0e04ed58022001a769c6b30d5e0e141bb862f0c6212bc16e49c78bee17ec4e34ed18e061ae438e82709d9f039c5674ecd8d6a1acc2ac85550ada0fac2cb4ecb8aaa153c00984969d93053c0764ec784d63b160e08e9b0e393b0e136871d0d721c0c0df4ec1856a2bca75fc7ab0df53af635986b1070a0dfc75dc2a70c153ae635a86b10b413ade3bf87209d6b00ec06b4eb3819e005c0594eb18ad62eba757c61b134127d630c89f49d5b1acc35882a10c153aae01180069d53012c09c4ea7803e001a752c017000d3a8e0df81d50b213a863d787449d3f1acc3588983132217cc4c94e9d8796163a74dc7af0e052996108806314c9) (q (ReplayFast.packedGroup 6 0x132c0c98067005a0024067812b108a015402b86e903aa0f2c36281bd0da61c2406386bf08621d2c1d749f38d5e1ad44ce870d018b024435786b30d6a28347ec889505e6132c0c98067005a033c09588450dd2092c36286d301891c361dc821103f10ee65128add0d6a1abc1c4838503ea2b640eb896e80770ee401c80a3014a07e403f83f080731acc35a855907160e2406b803b0072165a1dcc6af0d6a1acc1c48377108a1c341dc802d002e006400e801b0082279c21c89f3133a3c4c12249f38d5e1ad42a383770716062c4ab86b3141a3f6444a82f30996064c03386a50496025c0668a870da63f7c36286131ecd0ee635786b5108a3f6444a83b91fb6279c0188fe313e628fe35a86b31e2527ce50e8a390d6a1abc2ac8547085628fc20a89f29fc71ad4359801f004228947ef856b0b1d3f860718fe09fb71abc35a8fd9112a21141dc85550ab23f6a7eec6b50d5e0e241bb81c50b8609121dcc00500021ad435786b30a8e0e2c1bb80270046062c4ab856d0772163c5008f5301e627cc04c8a868e1b1abc35a8845000a00047ec88950326019c4b7802f04a63f8c7d4870d0d8a1b4c06680c5086202444f98f531fb91c36129802f0d5e1acc35a8a0d05e6132c0c986a50dd21c343d0812b01de3f9c0ee8641036e184c7ef4fe7800a000435a86af0a8e0e2c1bb8f53004627cc50e818b0132255a7f1c6af0d6a21144b782531fb2225401786b3141a0bcc265819300ce1a9400b8019003a006c7f380cd0da61b1437487a11fc604aa7f3c6af0d6a1acc2ac8547086227cc2158fe58ad216427f1cfdf0c2619027f0c16511fd3f7e35a86af0aaa151c1c28377097a0b941deca0101ea0aa21dcc6b50d5e15641c58389077a00741dc89f301ae279c4228031013228727eec6af0d6a15641c4838b01ae21142aa843913ce3f6e75c840507d53f667bb8fd31fb203bc35a86af0d62283c3598a0d0d4a03fc7ea81030202036c06e895711fe2804154863309821864174834f162e2e945b9813f027a3bc44f0863f1ee61ea416086cb0e553f660038fd78aaa0e2c1c2800902713f562a7838b06fe05927e9c38b070a155409a4fd185e618fc0968fcf8f4e3f363ba86ec9f9709342e74fc98a0e14fa7e3c021000d3f161988160865717cc1954f9d96de2d541c2837715de0b747ce4fc38dd21e8c3b74fc18ad217127dfc12d1f1205827dec6230e3a1e463d787909f77114476c826c9f731acc35785770c613ede35986af070a0ddc16e82df0bae15dc259862e9f6b03644224fb38c3228027d8c6b30d621abc508861914053ebe29f86431e9e1dba7d6c9a30b6227da7d5c389070a0dfc1bb801b004a3d2a760cb731d822d627d4c6b50d66165a7d3c6b50d6615642aa8389070a07d41f5856f0b1d3e9618f81fc9d9f17cc7674fa387d20e8a7d0c6b50d6615bc7cfc1eb0b213e7615a82a89f37011402385969f331b2c36b4f2f8d661ac42aa854f0c1618442ed848e840f094419782070b9e3cbc38a4f9786da1ccc36287a10c853e563528f938f3e190a7c8c55907160e2402880d89f1f1ad4359856f03c616427c6c267070a0ddc2b7856b16aa2ed416f8f8b856e0aa27c4c6f10f761b9a363c6c70f113e1e2f682b09f0b1ad4359859100a6163a7c1c6b50d662cd40f885969f03190c1eb87a50f161d3a7bfc0e701ca235277bc56b0c612c4e2aa838b070a04d47bb8a7981b6001a4e4c6b50d661ac4304855f0b1d271635986b1070a0dfc3088609074e177400982a6937b12b408d49b78732125a4b3c6430bda125a46ec55507160e1409c4889894227021b5c25708760332154c6af0d66272435a86b10aaa153c2d082a906d6130c26389bd136e0e6424747c384ae10ec2e7432b86561a0a1b5c2a90d6a1ac42d085a30d5e153c1c5837f14f20dac3e188dc86d71abc35989c90d6a271435889cb0d4a15541c583850a0e0cc4341882b0f720dac17882f30d86259c44487850272173c0298437136d29e635786b313921ac44e585550a9e17b42f88ef690570cc428386430d061e7c380c7bb0f710aa635a86b10b42168c35786b3139227144e586a50a9e0e2c1bf82a912ce0bc412a870114f2190c3cf87a10d861b143dc87870b9e14ec21d868310560cc403f8b1294f31abc35989c90aaa0e2c1c284c10986131c26589c1137a26dc444845902723ddc02580068e031ac435786b3139217bc4e546b78ab20e2c1c486b68d733b342c846b780fe0362154c6b50d62168c0ff86b3070a0dfc0ea82a90bb61824305856109120a2c0d382a701be0a24185856f0ad61adc1c4838506fe0ddc58f8b3904d61ae459d46b7834a1bec35b87010ace06fc5a246bd8ed61cfa154c6af0d6627247bf86b503aa1ac42d189cb070a29e44d482a90bd2037c2b08289061617bc2b7856b16aa2ed41358bb90d7306fc38187070d721af43d687970cc2188c271849908e129e635786b3139226dc26386b50d6216842d189cb0d4a17cc19582ed0c861e7c36187b90d06141c46e808514f13dfe35a86b10b461abc35989c913960e147bf85870ac217a415489a90be61ad435885a3043229e27bfc5db1efb161c2b04f7b8d961bba7bcc6b50d62168a7bbc55507160e1409a801902713dd62a7838b06fe05a2589c16911b929e65898a790d5e153c1bf838b02ce23740a78ace9ee7) (ReplayFast.packedGroup 6 0x1acc2aa838b070a04e405f80c5108a01342cb40c58d6a1abc129896f0092001a05fc6b50d5e013c029884504a625ba05ec7310dea1b9c35886af0d6a283c198819100761acc50686a50ab20e2c1c482ed018a225410285370982131c50089e71fa60414084895705520d3c1b6817d0122035442280bf0d6a1abc2aa838506d2094c05e896f02fa014c4ab81051e7902fe35786b50d66283410284c713ce130450085370dce031444a82ed0e621bd43588a0f0662064401d86a514aa0414084895705520d3c1b6817d04a602fc4b780531431081635786b50d66283417686b1141e17cc7ca415f8d5e1acc35a8a0d0206040450086190551031617681910996038c094403b8d621abc35a8a0f0d6628340338fd9112a064c26582f3065e26c401d8fd5058100ee35886af0d6a283c3598a0d065e26c42f9815f12ae3f6444a82f30996019c352838506ee03bc07882a900760b84309863f0f3e1b0c37880c51faa23fa062c1930a0e038c7e2403b8d6a1abc7ec889502be255c0798a0101de0814062803b0aaa151c1a286bb09710d1635986af0af20b442f18630865f03141c2837f1f1e0ac4062856f1f1e0ef435786b30d6a3f6444a86b10bba182436282bd0d92036c13a832f05520ee41a246c980763b52362c205007615542a786bf891e1aee06f80068d731e2c387467f83263efa1dec0c5070a0dfc7c782a687731acc3578f54868b1abc35986b5141a15542a38af309723eca15ec6b30d6212242ed8608848f1e8c37442058d5e1ad47ec8895070a0dfc0078011018e3cbc15386af0d661ad45068fd9112a003c00880c70bda0bcc26586a5068a190c3d086c50e661e7436687291e5e057c4ab80c5036e099c12382a901e20d3c15e40c78d621abc35a8a0f0d6628342aa854f070a0dfc063415f80761abc35a815f0496001c008800f1fb222543588a0f0d6628342aa854f070a0dfc10280c68497151c1c5837701b6061a102c20502be177475685ed00761abc35986b5141a3f6444a82f309961ac435285550a9e151c1c583770006002400883450c8618247d387a1091e1b143998247137a061a123c0c50d5e1acc35a8a0d1fb2225417981930d62283c3528273038627844ce8327068e0db41258247108a01dc4be43458022002435a86b30d7108160af85dd0d661ac4305415f80761ad435786b1141e1acc506838506fe0ddc0af820505c2042c003800f00220a9c4d885f31e5e2cd4567828f16dd08161bb85470716057c06282db030d057e154803b0d5e1acc35a8a0d1fb2225417984cb0326019c3588a0f0a9e0e2c1c2837f02be001c007800900220a9c4d885f3040a03bc0b282c191fe141c0718fc51f1204a2114c73306d908167978aef1486048c567415f8d5e1acc35a8a0d0a8e0e2c1bb815f0c322804086818682bf151c1c58377030e03bc06281b70d5e1acc35a8a0d1fb2225417984cb0d62283c352854f07160dfc1bb822902ca17b447f863f0a0e0cc43ce879f0d9a1b0c39487b9058219fc1a28651063e2782062c03b0d6a1abc3598a0d040a031400380db02be255c085810d055228043198619162e2d645b9826b1ee62eec18889e082bf1abc35a80c5040a00ec0038fd9112a08a42f686b3141a0bcc26586a502be1b0c7c9415f8d621abc35a8a0f06fe0314102803b000e153c1c5816511fe0cc42838fd9112a08a42f680dd0326019c35285470de21ee40af867f027e194427a8a0484531ac435786b5141e1acc50685550a9e0e2c1c2837f01b60374155849102ca26c44fd8f7f0be62b3a062c20500761abc35a8fd9112a151c1c5838506fe0ddc06280070d760ef41dc822905550ee635a86b30d621abc2aa8547070a0ddc75683b905ba182415480f51402116425b8fb909710ef635a86b30d621abc4d883bd0d621abc35a8a0f0d6628342f9854f07160dfc35f46bb8d5e1ad47ec8895018a00ec10280070d62283c3598a0d0a9e0e2c1bf832f136217cc35d86bf9fc22b3a35dcfd9018a1abc35a889500760814003832f0d661ac41dec60b07731ad435785550a8e0e141bb85d70bb60b9425c83bc865f1ad4357854707160e141bf8377054e08a613a82a9030e03c44ab4225870a0dfc15842058d6a1acc2ac855507120e140078009002207d47d483eb040315b42c840c7892e0ac44fd8ecf1361031601d86af0d6a3f6444a86b3141a0e241bb80c7018a0894122857304520ee40078211040a001c38a87bb040108a6062838906ee089412280c70d6a15cc35983e30b1d081603386b50d5e1ac4507819f042225f41978204844b00ec0638fd9044a002406783e300ad089653283b884031e7c17984cb0d4a0e141bf86430ac206d42f68279055503160638add0d5e1acc35a8a0d1fb22254179819300ce1ac450786a5133a1aec575822b0452089454380c50772067c108897d065e080235dc6b50d5e15cc2e240c780761abc35986b5141a3f6444a82f30996064c3588a0f0d4a15542a7838506fe031c01680090256001c37686c90f4e190c2f685f10be627ec4d884910863037c15540c78d5e1ad42a383770716031c0c58957150e2b9c56e85590712035c38688450442091404c85691e2d031e56e8ae713e6088406383b9001e084412081b115d607540de87050d761dec2da40c7812200ec35786b30d6a28347ec889505e6))) (q (q (ReplayFast.packedGroup 6 0x20c4f540c18e1a1ac435786b3142217b41c583850aaa04e444b82f30d4a132c32187a10f461e1c2a780c107ba080438783b513ee09442ee8609091e11640034251807610bc79786b10d5e1a941c2837f054e069c4bf82510b9d1c3e060856d0e1a0f7435786b107160e142aa8139112e1acc2a7870f0bba1afc30440c18e1a1ac435786b3142217b41c583850aaa04e444b82f30d4a132c32187a10f461e1c01d86b50ab2151c1bb83eb057a12dc06085dd0c120e644f584330e2a13044e582e50ade16440e18fcb13451c5635986af0ad618ba060c5550a8e12dc35986af01821c3e37885d70c5d1bc635886af070a0ddc378470d8d621acc1c286b50b2e163c2af856f0c1623147bc46f9897a130237ac2f105e625cc02988968de710dc2638f808de30b8436546e78bb63af2060c6b30d621abc2aa8547096e03044e586cd8c661302365c4c113951b262eb86c58ad61582361c4ad022d19ce00683df0745130635886af1f621304501463f83260bcc26581291f9e190a318c7750de518b6596856716f917ce2eb85608a3f15b41e442018d6a1acc10044c181ea2bca195c37f06ee0cac1dc831f077b17741a640c580761acc35886af0d4a25c445d897312be06442838331049a031434187010e610ee62ec834c8657153c1bf838b02ce1abc1de83b9069a157c0fd84c1020e084c1954107820e23f4475814b116513061c582051ed50cae35a86b315ee163c1ee832a820f041c49e813f13bd0ef635886af0bb219c21dcc54f0a8e13d41b4c5db069b15b42b0432f95ee0cae2b38b0285d30e241c2837f06ee29a4160c56714b9081621083f482bf1b2c37c415d9e62173a083c145027a255205ec3dd074900ee35a86af0a9e0e2c1bf803b017a05a447f41059eca3ae2063c5550a9e0e7424740c585d20d341b640c1870a0ddc16e857905c102f605e80ef00761ad435886af0a8e0e2c1c28377030e255c0608a05027e147452c815f112a03c415480c501c626c40638b1b0ce619bc1398f5a818f1ac435786b5141e0dfc1bb86510cae2784139831e818b1abc35986b5141a0bcc26586b1141e0cc4283819100761a942ac838b0712057437886c30dce1db4096853f005a030c7da40c1817a03bc35786b50aaa0e2c1c281070d5e1ad406080c713f6039455840c1818a0304082415f817a03bc7e94107826a2252082c15f000d031e35786b506ee151c05e80ef0716061c4ab855501e603c450082a908ae041425c40c58d5e1ad41bb8547017a03bc1c5818712ae04f44f0837f018a0c7c27980e081831abc35a83770a8e02f4077838b030e255c09e89e102de06443588a0f0d6628343528555070a041c10289fb0be2130c09a80c1112a00b400680f101ca3f4406382a90c26184413982e0840b1abc35a83770a8e03bc1c5818712ae1acc35885550a9e0e141bf8135112a03cc500845709ea12e424885df063a3aea083c0bd01de1ad435785550a9e0e2c1c2800b002604d444a80f3140203044fd80ff88ae123a060c6af0d661ad4506838b070a02f40778555026a22541798559071200ec06c88450d62283c19881910d4a041c07f86c314a2288439880c106d9031607786b50d5e15541c5838504f60aa409a80c482fb1ad435885a882bf1abc35a83770a8e02f4077838b030e255c05e816d0076057c526814f1509057e07786b50d5e0e241c2837f06ee005c01180211e96225407980f11fbe280415481058ad618b42b040c581e2225205ec6b10d5e1ad450783310a0e1acc50686a5070a0dfc05e86c30f72031419586831f0e26c2062ceb90d6a1abc3588a0f0d66283419880bd0d861ee428386a50d0617c44fd85ed018a15542a789b6818b03140f88fa8818b02f436186f10d621abc35a8a0f0a0e064401d86b3141a15641c5838901b221140af85ed0be626c40828fc500e225f40d38fa90d5e1ad405e86c3020e03144fd41058d6a1abc08389fb0aaa153c08280bf092d057e35a86af017a1b0c3dc86b1141e0cc428386a50d05041635786b507160e142aa8139112a038c4d88559071200ec06c884513ce3ea408281a700e225f2083c6af0d6a1ee43588a0f0662141c3598a0d0d4a17c434140ff8d6a1abc2aa838b070a039407f41058d5e1ad42ac8389071600ec06c88450aaa0e1450c803101ff04e444a40c5817e3e3c35786b50ab20e241c5803b01b2211405e86c30f721ac450785070d662834352855507d615b42c880c500e225f40d3832b136103162aa854f07160e1452a80270272123c24b80dd095a3ab47db811a817b1abc35a819100761acc50686a50ab215542a7838b07121b9c3cf80bd112a132c179812b025200b407280d913f6211401889e712ce02fe1cc8eb8817b15541c58385026a00ec35786b30d6a15641c58389017a211406c804d009e165a05ec6af0d661ad450680bf140202f417880c512dd02f635786b5017a26c405f8a010d5e1ad4352879f0d662834260855507160e141bf813901fe002c15885ed0c8503fe7bb83850d5e1acc35a8a0d09821a941bf80071626057c15585ed0c7d03161c583850aaa04e47bb86af0d661ad450684c10eda1ac4507850703221a94029804913ce10e429f851f12ae03fc00340bf8d5e1ad439886b1141e0cc40c886b3141a1a9408281030212041c4ab82a905d20d3c1b686af0d6a) (ReplayFast.packedGroup 6 0xe141bf82b11366028c3798acf071e039c01e403f8d5e1ac47e988970a8e0ddc1c5818b12b227a401680831f062b6401f8a8c81471ac4357854706ee0e2c0c58959052a2ab4542803f82f2063c35886af0d662844263803b086e020c35285550a9e151c17980f3140612f430986410f421e943d387a30f161dd43b7874f0dda14fc1eb812d08f60e3c01ec49713f900e635886af0a8e0ddc1c580a30032062c4ac818f00360074016803b0d6600fc4f484370d6a1a942ac83890072165c423803d04ae225c05285cd0b56010621582450081029635886af0d66284417984c7007610dc35285550a8e1e243c6878b0eea1e9437587510c8204ac1ea861309420caa051c6b10d5e00fc4f4838b0ab215542a38389070a0ddc06b8847014600a401381370316225c4ac8031143a025c51f82451345028e35786b10ab20e241c580d7108e00fc35a86b30a8e0ddc2cb8a3f085601040e2824480831ac435789f70076268c2d88164807f1ad435886af0ab2031c42380a308220edc052803f0ad2032c31b403f814602942d583b700761abc35880c7108e10ec12b81950d662844352838b0aaa151c1bb802d0032010401f818b12e6225c4ac82f1099617343c4878b0f4a1bac320812b0c260d12065c221018e1ad435985590aaa0e241c283eb0b2207140fa80cb0392093478b8a2d01762982126ca39017629b20e4c0010422101404540cb95363c5c54840a38d5e1ac406388470d6a0e241bb89f70146032c01281651e1209120b2c6b10d5e27dc35a89a30b92026c54f40cb8d621abc4fb80cb0146031c42386b5071615542a3838506ee04dc0c5889712b2026450e8a9f005e17244b985871fb9032e051803b085e1abc35880c7108e095c0ca86a50716151c1bb802d0032062c4ac80990b9a032c3c6815b8eea1b52063c38b0ab20e2475a40a3800a000435886af00761acc2aa854707120ddc2d585b1134609147d581c9004a006c014889713963cec37c40838d621abc3598a1100761a942f680831eee225c0c982f30996190c3d087a30da61e1c0638067014600e442382570876173406685ab006200bc4f489730b0e02944fb8fdd068d02962ac8547076e10aa051c0c700ce1ac435786b3142217b40418f77112e0bcc35284cb0c861e843d187870da6064c01d80910192211c05180a5134627dc126842f0b621732064c25708760322063c6b10d5e1acc50885ed01063ddc44b82f30d4a132c32187a10f461b4c0c9803b071615542a7838506fe05a448080c7108e095c21d816502b6024401180210192032c0388073006200bc4bf89eb13d225cc4628f650c21056e01d86af0d62020c063884704ae1a943598a110bda3ddc44b82f30996190c3d087a30f0e10ec2e685ab0ab2151c1c4837702b609440138025085609147d643478b62268a128c25101762a140918a8684a329440918a5482b71abc3588083018e211c0b2803b08760dfc2a7838b02d224043598a110bda3ddc44b82f30d4a132c32187a70eea1bb43d087a30ede064c2a38377143a2864510812b02b603bc29f818b02f225620b2c03b04ae1a9435886af0d6628442f680831eee225c17984cb0c861e843d18787087617342d586d303260e2c2ac854707120ddc016801d0036006400b80cb031610ac122895913ee02844d140c7871615641c480d9002e0352041c5ed0d621abc3598a110d6a1a941c585550a9e151c1c2837f06ee020c0168fa104a20f8c1a3816912020644063889705e6132c32187a10f4e1e8c3ba87870dda04ac07781651f2216442b584bd05ca1b2a0b2c03b0d621abc35287c3108d031e358854f0716020c12883e902ca1acc2aa8385018d0d1e041825107d2059435886af0d660e2c2aa854f070a0d1c44b80c7826a3e142af80c70c110d1e0338083005a17b435886af0d66284401d86a503260bcc26586430f421e8c369834706d6211a1a3c6b10d5e1acc50884cb05e6020c01681930bda1a9432187a70eea1bb409580ef04a20f8c35a838b0aaa151c1bb80cf00a2062c2c889590ad60d16079832b897a280a128c37f070a020c35a86b30b2e07c4358858f0abe182c15381650d5e0944589889684a30dfc1c280830d6a1acc2cb81f10d62163c2af860b054e272435789e902ca00b42f68a1100761a942aa854f05e61bcc1c786be82cb020c2f686b10d5e1acc508803b0d6a1a9412889e90b2e131c0248045112e211c179816484a31ac435785ed0d66284401d86a50096011c44b884705e6132c0b2c6430f421e8c05fc7870f85020e2f686b10d5e1acc50886a5071615642aa854f07120e141bf8139112e1c3404180ef0c7e02fc79783eb065608040b28003001e0a9c0fa85dd059e182408d84ad091d059635786b1112e0e2c2aa854f06fe059448080e513fa031e24780dd000d02fe38680bf0d621abc35285ed07160e142aa8139112e1acc508808301de18fc2a7837f13fa0394060c1651201020e38685590aaa030404183eb07360e744e2408381821c3435886af0d6628442f6838b070a155409c889705e61a9426586430f421e8c399876f032600ec1c4837f06560f74100800f1e5e0a9c0fa85dd068a182406380830982272c13981c313ca268c126834706da0c941918901010225fa041c03b0d621abc35283b508ae27dc504842f0a3214fc27e84f91202)) (q (ReplayFast.packedGroup 6 0xe2c35786b1010600fc026803d112e125c027803913fa05a448080e913660ac4155800b162500f601e80398072013400b803f0106014c56780070016029201ec03f01061ac4357838b0aaa153c1bf8497009e00f2026c03f01061ac435786b314220e2c2ac85550a9e0e241bf804f01b2211c0ca804d01de237444b82f3099601643d186e90252125c01ec1690079013635786b10ab20e241c5804f01b2211c0ca803f0d6628443528555070a04dc44b82f3099601643d187a10dd2190c03d89e9006228d4026812c80f715542ac803f0d661ad41f5856d0b221abc35885590716013c01f83850aaa04dc44b83eb0072008c3598a110d4a132c17980590f461e8432180bf014601ea05fc0230ab20e241c580d9070a07d411c84210165028e04186b10d5e1acc50881ab1d96028a02cc6af0d6215641c4838b009e0364423803b0d4a02fa027c04f00721ac4357838b0a9e0dfc0638017000e016406040c78d621abc0418555007e153c24b89fd009e00e41c58559070a04e444b8fd5120201640728007157e288401183eb15860f3c4f4404f807e0024007804e80f7001c7ba890100b300fc04186b10d5e15542a7838506fe125c4fe805301d203944d9889716260aaa029c6b10d5e020c2aa803f0a9e125c4fe86b314220e141bf8acf157e17dc23a89b308622b1a01fc03f01061ac435786b314220e2c2ac85550a9e0e241c2837f001a0044009816901b20ac409c8901108e26cc44b80e3159e28842fb803113fa0e744f4403f8072020c35886af071615541c2837f00a6001c00b8021003e04dc44b803f05563e7402c89b305262b840918a30807f1abc358838b070a00e400f8555002e04dc44b8021007e1ad4359837700f60acc172856b0bc616442c7871503aa0f2c24c80c7019602e456e81231459032e57381231471031e55c8ac301731c840df407b8d5e1ac41c583850072007c2aa8017026e225c01f86b313961b3435986af0aaa151c25b84bd0bd23bda02cc6af0d620e2c1c28039003e155400b8137112e008401f86b31422151c1bb82dd1396016407a8a03096e12f42b58ed280b3132c17981930d4a04a45708add0dda0adc3ba87a70c81014e03d80830d621abc3598a11071615541c2837f00a62b3c1f48139112e01644fe85f713660aac13a80db0496272c55680f112b101ee35886af071615541c2805307d204e444b805913fa03947ea890080b3020c2aa854f0922117c06f845901ba1c54378405381061ac435786b50d660e2c2aa854f070a0e942c784910ad6037c22c80dd0de204d444b4041847207f201ec9fd01ca240201cc039007a01041f183dd009f020c35886af071615542a7838506fe0ac409c80a5092e26cc44b8acf01ce27f201fc3dd007d010601e803f8d6a1acc01f4039807a1ac435786b30d6a0e2c2ac83890072211c06b83e3007f15b42c74039807a00fc1f1803f001602e401c81f100b100fe01e803901061ac435786b3142215542a7838506fe00fc033800f008227a40278acf07ba125c55f89fd08ea17dc56389b30d760aaa027c6b10d5e019c02089e907160e142aa8139112e00f4041854f1faa240407289fd07ba125a020c6af0d620e2c1c285550272225c04186b3142200ec018804f14860134510403f8d5e1ac41c583850aaa04e444b819f007a020c2a7837f02d2014c48080e501c627f44d98497007e01c44bf81a7040100fe1c786b10d5e1acc508803b070a0ddc50c804f005e27a44b98399167a05f201ec6b10d5e0e2c2ac85550a9e0e241c2837f007a035c4238041027205a444b890100a6039401f89fd020a1abc358855907120e2c01e80d7108e1ad43598f8f018d014e5288a2101762a12028c4050111010635886af1faa24042ac8389071600f406b8847138e0102027c4cb0876095c0ca8031019a0f5c36b873b0ea5010635786b107160e142aa8139112e020c2ac854f07d6125c4f489fd00620394510403f81061ac4357838b0a9e0e141bf81690562240407189b2807b1ac435786b3142200fc37a803f01960fa409586af0d6200f4423802d009e1e3c39d87130f121e2c3d286b314221a94020897300a607c444b84cb014a190a027c03b0d4a173a020c1d50d6a1acc0ee81b71fca010201ec03f07d2032c01680830d621abc3598a11071615641c480d500a2013c0338973112e0bc40c984cb007a05e44fe818b12fe01ec48080e502ca04b419486ed13661dd41128711033e077a0c5c6b10d6a07fc2d44179810615542a78496807b1ac435786b31422132c03380830aaa153c03f807d12fe2404196803d02cb0394280867e825700b404186b10d5e1acc508803b071615642aa854f071214f429d843b0866211c4f580d500a2013c03f807d00ce25cc44b897f12020bc4196867f01ca00f2065c03b0d621abc12a825712e60144423404d81061ac435785550a9e0e3c23e803c807f1abc358803f112e1acc35a859703d6013442380c79e2601062ac854707120ddc020403f807e03bc35886af0d6628444f484c7007610dc01686b50d4a064c179812b0dda1bbc3ba873b0f4e1d4c32183d7071e165c0f880a581061ac435786b3142215542a7838506fe0ac424b80a3936617dc4fe403f8d5e1ac47e9889713d200b435a86b30b2e07c401f86b10d5e1acc50882f3010600ec35285550a9e) (ReplayFast.packedGroup 6 0x53c56141918aaa151c02284b50abe1acc35886af0a9e07f427a856902222e445cd8b99171e2c1c34884e9007227fc5038619055209cc30585ef1729044602281110322151c2a784f507ea10445328ea3065e3c8c316419194ca3a8c59c8567170d04462a3854f09ea157c35986b117762ea424d83f508220ecc3a287af0eb211442398609177211d47518b8a808b1ad435881111dda0112062c38b0aaa0e141124045822208842af80df008a0cac2368473089a1ad4358838506fe0ddc0fd8289050e0acc172828b003e001c1eb81ad056216842f682bd07ee06440628b2883230b340c881c107362c7a0c8c015005a1c24385876b0e5e1b6c39f87830f360e640c886910b72188c1d5839705d22afc7648b02832306442b3824c859b0e241c2837f06ee2cec2b38b8a8223157c06f804508e20cac1c283770222007c16682e515ce2e445cd8b9916920aec34882a88223001c0888eb8859b157c06f804508e207f418581f90656138c23686b50d6615541c2837f06ee007c00b82e5050a23142cb8ecd07963d9415e83f10562104410883af0e8a1ebc3d6839d073e0b34217c6910cc10b361668b16873f2c3c0318a74873b2c6c0318a8086571ad43578241084e1722022c0df0d6a1ac42aa8547097a007c2b4804517222e6c5cc8b490d220cac1108eed0932157c14482b30c463c3c3cb432b81be001c2af86b50d6216845328111165211bc1cf80c58ace2de2022c0df0a8e155425e801f0ad2126435a86b1065601140628eed000e157c35a86b10b4229940888b1f08de0e7c1cdc5671689031606f801f07ae1ad43588eed01be001c2af86b50d6207e42d08a65022211bc1cf83f508220ecc3a187470e921eac3ca877f0db21bec3bd8797073211cc0ff854f06fe0e2c0b380df089a157c1c4838506ee0e6c34880390c4618742dc82b3037217bc14280c50516069457b8b3d1d922ad21cdcedf0322159c59c43999662159c5c0411187da0e62022c0df003e001c24c855f0d6a1ac40fd81fd05120a1c11082b3022206b42d08045163e15942b38b55057a2d12022c6b50d660704384876b0e960ecc1d88411079602c42cb80450d6d0cae06f85470aaa12f400f80070932157c5ae832b07360e7423743d7800e0e241c28ed50012003c0fa8ecc873b007c0038389070a0dfc1bb83f3073e2e2c532856716750e6e35a86b11dd23bb41ccc1f90d6a1acc1f880b31f361ada195c55f0d6a1acc1c4838506fe0ddc0fd81fd05120a1c0ff822105660a2c0d681c116761c24381876b0f5e1d2c37e83b11e220692125ca651d462a342b38a96810315ac19585690102092a12ac65304a90dae1bb838505be1ac45d88b51175e2dac5ce82b709360aa44df86550ca63b6a125c5550a8e12d40a086af0a9e0dfc1bb831f09ea07f4110839b04960dac1ce82b716ba2d341cc8afa873b151c2a784f50d5e2dd457f8b6907331a4424d84e913fd0dae2a3854f09ea0dfc1bb831f0d661ac45dd8b5916e62e9458b84e90622277412a89da84970dfc1bb831f03fa08841c282df073a0e62112c225009204e2112c6b50d660e2c2aa83851d52165a040c36b044205041bb838505be157c1c585550a9e0e6c0408225073a092c00f80dd0236001c2368139001600343738496873b157c35986b107120e141bf837705521a445ae8b7503821c0c3d7871d04da0a2c3058bb90522299459d422586ee0e1416f8b170732092c00f80dd0236089400342cd80c629f20a0c377070a0b7c5c88b9b17322d241668b648103151c2aa84bd01ba007c003849906fe0ddc18f81fb06d608841c282df0d5e0e2c2a7839b010205041ce8411015a04547eb816707ae2d7457d86911dd2041a1ebc2b707662dd41eac7470d221e543bd85b8873b0dfc1bb831f0abe1acc35886af073a2d745a08afb0d220c4401c89e307ea115c30489d70be23e321cec2b707ea157c35986b108ae0fc43048b6f08062d820a0c0dd003e001c1bb838505be2c5c0a080ad022a08960318fd714f905061fa855f0d661ac422b86091dc102061bb838505be1ad415483990d222d7458d81c1044a1c243b5874b076616b403181411502020446d439997762d645b98399162d0e6e5d88b51175e2dac58782b707330c44768436b86ee0dfc7d2432b8ad60caa0eec6b50d5e07744c7432b955215a4195436784423b421a3c61713dd092e1258add1d820ae45a043458cc23cb422a432b86ee0e1416f8a9f15222a9454982cd8d223e2a12acef11de909463058b54849b2ce40058a4684973b0415b82bb15c108965dd8ec516e9080634885b8820b1acc357810483bb27c42d789ec820b04140ee86170c2a261a0eec6af0d6604141548619133507263d78778838b3bec0e04191976a2e9415e8b86831712641d9417d80220e8a0bcc5ad102e026448a4169856607020b2c6530cb227420b0c9790caa25ea01dc5b30b6200ea02fc6b50d5e25244a285af1221017602f800100b904de13180d4825714a4351410593123abc4cc40cb859a0a241ac8114818f1114286855c81831ab42e640bf86621a02052c53506ce1a8c35080a38bbe1b12041c00d1f4501ee267852d087e157202cc01f015d014e0ca80730a0a0582027c191065a01c40b0404d83221aa47e4403f85e6132c29f8fc3025100f600c8a7880730dfc1c2854f0aaa)))) (q (q (q (ReplayFast.packedGroup 6 0x1dac36d439b8f161c621ccc78b0e2d0e2e3d1876487131eec3aa43778f5e1b421a3c7ab068d0db63bb853e86d71dbc29f43518eda14fa1a3c7690a110cbe39b836c86571cd41b6417b831e05ea095c6af025504de0ce813680a3004402842f180260e92064c19501910ba635687c2857f009c7b742a989aa3d92135c00f1e5503660ce80d881a7067406940d7833a035a06ac19d01a9058e0cc8162830f065c0c34139833604e2099c19b026504d60cd813484ab1abc35142518d66193a0c2c197030906260cb8188849b1abc350424b8d5e1a7a113c6af0d39088e357869a83bb1ac434641a986da14fc7a8873883230db439d873882f315cc214802307910506067808a822717842b04105844207f2062c5db0ac1028621d853f0ee21e2c3c487c2813708e401080b6813317942b04081843207ea02fc2390042074a026c2390042158413e81d280933a8438e404589d2114a01cc0390ac100f625083b2807713a422a40398ade0ddc01c804501220e242b4824506d607f201cc56f0ada15a42a38559008a02442158377071209141c5837f03f23dac01d803d07e23c847a680390ad6041420a8b9880731acc022809106ee0e2412280490072151c2ac842b07ea05042af86b50d621abc2c3804d0132207440d81790c2a205422b85ef05d1013635980490d6a1ac435786a50fda246c48a8919121e227421d82570a4205e4263804d0b9a1b1c3b84049922e026440c403d808a00f42b58065162d00f601d8251008a02442b4837707120914040403b87160114048856906ee0e2412281fd1ed607e42a3855908561ad435986b10d5e0dfc01e832f0136028401d83f1044e088c5098b911e423d3420987ff0fb61fec40087fd0662041430b87f104e63ccc17687ee807b01142b4803d0ad62d641158bae807b0e2c02280910ad20ddc1c4824503fa3dac0fc85470ab210ac0a080390d661ac435786a5070a0dfc3098587018a0fc47908f4d007a0b941398049022618540c884570212017c04b88330fa221043f388211076131c17585fb1055017e02f8865124625040738aca8227252404b88428093251c04b883e807b0114048856906ee0e2412281f90a8e1564215861307e23c841c58f6b0282037c01c855f0aaa0e1414288c5022612f400c803d00920452089c1dd0d661abc126834713e103162b4804501220ddc1c4824503fa07e40a080df0072157c35986b10aaa153c2a3838508e211bc25e80c504e6044c3058007035207d40068496818b0e2c02280910ad20ddc1c482451ed607e40a080df0072157c1c28285118a006401e80c50229077635986af03ba27d415441dd8c2a186c4dc40818a8e1564022809108561acc4c881410d4a0e141bb861307360e640ee82e50496263c07782730212020474f898310f2115c31f80e71319092e35886af132a264c4c581dd0caa2d740e28b9a807315bc022809107120ddc125856d007209ac0fe8f73008a095401c80910d6a1acc35886af0d4a0e2c2ac854704ce3dac2b4842b0ad6165c0828b99162e0f2c20a89951322264c4ad891102220d44178816d057e1cac39d85ef0f5218f212ac03904aa09ae2b58b5884ab00e4022822b020b15a475840398ada0954309804501221abc2ac8547070a0ddc01c856908562d44197899507361a4416f825116b900e60fe8f730282011412a81fd0122157c35a86b30d6215642a380df0ad2165c21583cb00720acc13981c10c161c243b5874b07e2041424c8a6507622ca42b28b94820b05042af85550a9e26dc23640398a8e1564022809108560504135855f0d661ac4357810506560e6c20a83f51736115c3488609007226844cb85f117290e6e1cc898486570cac02243998d661abc4ca8617132109560fe825506d73dcc022806515f509562b685470ab201140488569085607e4357838b071209447b5836b16a20cbc5ae8afb00be1a4404b816d10862b7406b825500790dae022856904560cae0328b0e859b1dfc3cb42bd8efe1eca12ac38b0ab20e2403b80d4828315b40a041dd8d661abc4ca8615132105062b781408323250c04b883c828315ac022809106ee0e242b482450a8e1564215832b070a0b7c2aa84b50d661ac435781fd06160af40a081dd06d60b340c88415045604144ca899113262dcc12a8ba4857b01140488377071215a412281fd06560af47b9832e83bb02441bb8389048a151c2ac842b0aaa12d40a0836b082a07720c8cb9b03222eea166c2cd16b10af6195855f0d621abc33784e31ee62d2415e8b58865f2d2420a8b508103151c2ac804501220202195c045012215642a7854704a215a421584f507e90ba63048bac859b2d2424d8b4c857b3c145a642518abe1ac43578f1e849b20a404b892c849715a4122419189362ea2040c42b07e901162b7856d008a15ac357855f0d6219c418e826b16822d645a4866f09c60c2c3598389070a0dfc1bb84f3169a126c22a875f0ed61c8c7a0826f05160a4c12840458102092c2b5804482cf0ecc2db81ad0e8d044674e81c0808b1abc2aa8547008a12d40b38f2501b615a40888b91173606445cc422587aa0eca0d6c7950ef506465c78b0715ce1a44274849f13fd059e0c882410aaa151c02284b50d5e0e2c2a7837f09ea04445c88b9b17322e3c583869109d227fc24f8ae7003e0f5c0b38a6d11fa) (ReplayFast.packedGroup 6 0x41c1819d06fa048c071802f0f5e0a9c40f4941949e0e0c1be819b10da048c07187af054e2582037c383032e06641be838706ea01bc009801114ba07d450b8a5f03ae22dc482893d8276295a037c383032e06641be838706ea3d7c5a18a33001e2c8c0fa81d7116e241409d8b0080d706740cc806b00de1f92459c4431165248e17e82f503a10876007821d0369246e1f1801d07891fde651816d1a2112fe3fb80f10fa912ee25f8543097513fe26784b486d710d427f836a9233006408f49178c0e168248ac4d5099a0f1a13cc2790369244621083f0921f15bc2c9490d8af23d22485c42707e10b5601282d503a523fe24e845091fb112406b48eb8a4e10aa474c00f0816087404548dd83a20d7417a8038903b08bc0fb881c90cb08dc157481d83c607e40fd881d035e08dc17a8864907f084441f48db84261692462c00b03e222ee10981b0907f07e40fd873b107d22ce12e80a901a922a61b2835b03f91ee61ae87b8913b004c422489b8a620d6c125489787e2004c1d383f30da61354293850b087e0e3244ac3f107ea0f141e488018a4a2002421c2130b4d20fe00782110dda20fc42181b490cb0ccc1574857800221160fd81f9036206d442083331089210e1998842908f07ec0fc884586ae210e12d82ae908306d417e81b0907f084400786ed05fa06d241ec005003e18b423784cd097920ee29781888ef700a43bd482b8016078441548338a260e32415c1b1067606ca410c4b3023520760f1856f036200040e8481b80520f22107c20f03f52066298824c83cf006c0f381ca8da315ec36848178ade3d1a40ac4f30c590cd60fe833503f1200626780c6862f085c18b81fa8fff11dc69147fd8432020404687fb866e3da23f7c40107b60e323f6c57b005207f40e781f906aa0bdc3e847e783fa07e43e8c261066a0aba3e1c1e30ade16521d5c3ab0ec11eee0e587b986aa07f23d9c0210f2d1e8e0ce819b00361e8a3d7ca5f0e06294a3d5caf9029e2ada3d1c00b0f451c0e0cb819b0e051e8e0f080548f4306740cb87968f3b0c7427a4797847202ba3cac26b0f17298c0318afc8f13127478147878ace2c823bfc5e908d90cfe2d185a5067e145628a81dc8ef715ec1e24779847607f23bbc0fd07660f543a64775899a1dc6296838c86ef000c0008ea106ee3a6c1d88037037e126409082b302351dbe1ac852b030d05060678009028202243b6c3411ed11dae06c876984ba07e23b2c62b0c811d7e2b48f468eab037425785e108d91d4e20183f08ea3137c18381388e9f133c26e811a823b137c09a41198232001408e474b89e60fca3a2c5df1e6d1cfe11d86e282fb10340be473b83f20d5c0fd47398ad217442c786030b45171e2b485d10b8d1cde286851308dd1cd6047808904c6035a207c40f0e6717442d246a583d20b240e8403980721a92063c039018d01ee01c807a8abb00e47b1447b807211ea1c6c0390ab90abe01c838c855b0abc1bc82ac8e6308340fc472f807207e40e781d3041a0bdc1c6472d89c61cae20883f48e1b1c344a94729827e23a2392c411075d1c6645480f110ad1c5e478893f027a273a38ac2ab03691c4e44d890d028a242a388c0cf00ad1c3e25982de8e1b277409e88fa8e1712b42384703859e04520a0c00902811bee01481d08df305ac11080b68def00940e743458d220d1237ac01b000d1bce20283f08de312641d846ef80520f1a376c211001e06c2374c00b0dd11bae0af836c8c3b1a4430e46e983c206c2373c49905660e1620881c48073299437380391d460e12373c56300710dfe21086d680731b9c01c85dd1d4629941bf46e79d462e145328efc8dcb08ac0de46e3843207e236ec0df08e11b6e00e80068db31c041a843858aca2c921bfc38506fe0a9c79746d583c21b5236bc40b07e11b5600d81ce8da7004c1d146d18052074a366c36303111b2e54a8a970ab91afe1e585928d77097406c46b783c619f40e881b305ea0d7417046b58b66188a359c2b303a11ac615c82708d5f061c05b468189421a02352c33b04b20e322b9c57307891a8e5388a6f07191a865858b0907191a7e15b826c8d3b11d469d469b89b204d234cc2cd0e0d1a5e15081b28cfb15bc33e468d9e9e117a341c49f057603f2340c2bb0c4519fe24d83b08cfb078c0e7467b85be0452327c0df0511190e00480068b9f0fa42e7464185f60942173c0df050d0b8e173837105c518fe24483a48c7b0f2c1d14637891211b400183a68c5b1794238461b83d2073a163c56f03d20b1c0e8461987960e8230bcdd308f2345a30ac2510b2d17ee23c84508bef00a42e643df801a0f7c1d245f187ba0e822e7c00d074917362b6899e8b5f0aec0e045ad8dbe03f2209c413065d16a616685008b0f104c39645598e021e122aac4510a9f0f2c23983a48a8f07540e8453f876214f677f84508a770bdc1704535888e035a290c47905263eea28cc013074d142602483b08a0b0f7c00e80568a03188c22a868f09c619da01fc193007d1306354882a814b1abc05242078d52081a065c0db019502fe35480be88f70bf47a1445f8d56190a22cc6a70d2d115e3538698832b1aa433e40cd832a0332096c193025904a60c98128886f1aa434144338d5219ea218c6a90d01104e3ba86f687af1cbc39243d58e5e1b921d5c72f0db90e7e3b586e2873b)) (q (ReplayFast.packedGroup 6 0x3a8436f8e9b037a297c56d8a2b11460ec4414803101f523b624d849d15e1235e2b585610dce11342a485510bbe13d2463c5630ace2cca45bcb930ac62dda451c19d032e06640cd88a28a43127415a852091471c6403484be8dcf15242a886e70ad615842ef85e109e9223e2ab855109220e82444c06514ad21fe0ce81971e3520c65cf856316f501ae0ce819900d620c403488ec906b06740cb887e8dcf1e5c2a48383033a065c1be838706ea1b9c032806314961a8c43687b309e629fc125883514e621fe1208427016920d652f8a6b14f6155c2a4838306ea1a4441a801f14a60b9425e82bb111120d60ce8197033602bc0588221082208043c087831e3a3c5401e81c114a60acc06e81148dcf1e5c0ce81970336295c0308a8910da1ecc5848b0515f220d400f805901ba045405882210dce045a41acaf9160a2c542ab8549070606740cc837505ca12f456a82bb106921b60ce8197004610840584835894220b6414806911b11fd658283cf144d1f961e780368f9f0a3c13747af8ace2d0a361c1970336037436146cb8c8a182a123c571022503fe2b38b2a80df155c2a4855b0aa21b2c23b8a9c806f06740cb81990336000400187af006e003c03787e50f9e1fd441680e5106a091c07f8839027e20de40f8b00848f06740cb87f503361f3c08b883701e62b5c2b38ae28453091c11448558a460d4c0bd482d806e003c3d78827957a0df41c1838706ea209a037c037001e1ebc1c1837d070e0dd40378abd104f159c55a4797833a15440d5c40b0ff901be01b80090f5e00042ab8549033a065c2ad8551033606ac4318093104e01bc3cb86ca904f066c0cb81ab10c6066442a80370276003c40fc56715e91f0e2b38ad68d9f159c51441c38aae15240ce81970ab6154411080970f8506ae00080030336065c36787af006e0024519812315c60454017800f0356155c2a48383033a0df42ad855100de1c0c5af82a7051e24844b0809303861f0e05786ca8d9f00040018037001e00242b381aa812b06740cb8221012a09ce0578a1a8377177414241ab870606740cb8199070e066c5148123005e2b5c08a81ab114622dc0fa81c3015e06ec46341ab8336065c514812315ae04540178383033a0e1c07181ab12c224840fa81c3015e26040ddc097151506ae0cd8197022a0e0c1be8387054e1c0c13981f512d2241409e8af4806f1ebc1c1819d032e06641be838706ea299c44780370fea228c4778905149e038c2b389210356297201bc7af14ce0e0c1be838706ea00dc43f81ba806f293c44787af0aae0e0c0ce819906fa154443687e5105a00dc36780e501c6209c41a881f092e181413987c3054d21b63d78a6707060df41c3837510da00dc0ddc8d7037523be0ce819b03aa00bc02e8a16911f06740cb819903361f3c42a886310da00da446c411016121fe09e8a568d9f00dc00180010aae15240ce819703360acc08a8a530d9e075402e81d1142e15e42bd8a7b097a29ac25084bf005e223a367c0010006066c0cb82b3022a294c367803703c61ebc160ca6707060df41c38375058121b60498a4b00021e82367c19703362414078886c806f293c0ce819b006e017450b8a5f0f5e299c2ab83830aa20dd400a88ef110a250c43f82e50ad6165432286ce90ff250c4a38037033a066c02e8a1714be1ebc00a88ef110a299c00180010706065c1ba811701fe223423e847701d229dc537887f0eaa250207fc5570aa203fa4a3c19b032e218c448813f14ad250e01b819d0336017450b8a5f0f5e00544778885000600042ab81970aa20394071812314a6045c24c8943005e25b405c848f095a29aa4a1c557070606742a88375106a207c2478497095e250615082de910b06740cd8965110a00bc41348ef8f5e299c00180010aae065c2a8819b0566045452982b50576048c5318a7b0bc60a1415086cf892e29dc23e888c806f297c00180010706065c1be819b149e00dc159811514a60ad415d8a6314f6178c14281ab0d920ac201bc1d5000206740cb819b11de1f3c43180370442025c0578a4a806f1ebc533838306fa0e1c1ba80370377285c00582c0806f00dc36781ba91df07543d78a67000600042ab8383032e0df42a8838706ea066c07280e30ace297400581ab142e26bc091848f14a6045c24c84ad017229aa46bc02d0f5e000c0008557070606740cb81990aa20e1c0cd87e510aa00bc45b89410442235c15981c303ea297c0d581bb149e233c384812301ce3c7452988ef022e123c24c84ad076229aa46bc19b033221540cb88a30006000408a88d701e2294a4a0c199032e228c0ce87e5000202bc4a047af800600041c1819d032e06641c3819b002600340088a4f142e1ebc3f288a310aa048c0178a53116e04540fa81c300b225064a388c68f5f00340088a1706ea0e1c1c1837d002629744a081d503ae1ebc52f4941801a004450b8a4f0026000c0008383033a065c1be83870336250409180e314a604544a182a7103e24844b081f5038601644c08947812e292a4a1c00100060044529800d071e1c0c0374941801a00440098001070606740cb838703361f3c436886303ea024c3cb8a4a8f5f004400981b7000600042ab89410ade16540e887af12860b4432089458bba15824a1ca4f06ea0e1c1c1837d14ba066c1538a63051e21fa3d7ca4f0006) (ReplayFast.packedGroup 6 0x1efc363863105d227644bf804f00a625e42ce816492ff155c1c1837d0aa2039407182ab092226aa01fcbb702e615240cb819906ea00fc1268bab020e1a445d9897d8ad63c9a01fcbb7142a0df42a881dd02e6155c2a48383033a065c0c6819906ea066c2e88f070bc617a41258251173e041c274893b13b2276c49a88e3111620bc01f89dc92f725ec4138b3312f6159c4898b8292f70e0c2ab80a304a20df44bd82ab0a920dd42f386771e0e09524bdc173032e06644bd897d028a052c44f85f5115d25f60cb819911f217d4494813d11a523e60cb819911f125ee0b9897b13b617d44d6497b832e066443085f5123e04fc46649738aee15824b8c19703360004001811692df15e42b0496d87060df414181fb04260ac20b9c1fb04262bd4489817292d3092c4b3c5d11f8125962b885f292c3159457a4951884e0fd24a0c5e31e0d239e34886228c83102c1f9453d854212421b6c3eb006d0cbe0f881b082ef19142c841758a7a0eca0b9c567160104a611080ae819305cc21d825703520cbc0a9815702b63f34064816d025105ce12b8172807f095c26582f3066200fc0b9c17702ea05c4197815b1f9a254201fc3310a0e10ec12b84cb05e606a41b6817302de3e64064814f007d0d3e0cb893503320d4c1a781070c8226d2114c2ef04a600bc197822902b6239a320c5570a920dd431489410c8124e62f6845e91cf053c0664229805e094c114812c8caf065c0cc814b028a195c4584861832e066449c813f11cd1ca60cb81990e51214e0cb81990336214c09f886092a303240a7812891f323e409e895092a704f4283895290d3065c0cc819b10d204f442c493b832e066432c86550e19194e0cb81990ca61ca6394893a82cb065c0cc81650e2d257e20280110de60fcc2ae83a28bf7126c2fd495d83d615bc4adc1d100b6165417c811c92b324541c647f78fee34224abc9551a5a11dc708476d8a221db24aac47508f234920c9c31503f503e60c9818f093a03e24a4c2ff128f136409c49438472073a4a0c24b0ebe0952297c52f030d248613180d8891b122c246838c9227100c1f94907848207f2482cf71100215ca481c3c7087e0f22477c3f3087a0fd243dc5d90d0a19d2401c00b1d491dd611e8231055d1cde30483010c1d0fbe20283ee8dcf07fc18581fa8d8310f42f287370bca18b43ba846e8c7b120c1d245bf88ee114a2c3c0091d4914662298f2d0cbd0c4e1f885bf03f905a63a9852707e504ae2ec86850cea19c42b083650b7a04aa037c3490626161c0bd406b8dce11342ab855109c61b0420883ed00de01ac239816908a61d64750848f0c7a0eba0b4c4e30dce1b04037806b0aa2155c22684730822000400188030922113c36488ec80d71b041f6806b074e01ac0ce819900a220b4001800102d206740cc806b00a201bc1d486c108221b9c22685570a92065c0cd80af0442146408b8115093212d415982db038a297a28cc169033a0664035805100de1b0420886e709c61e2452941698d820fb40358519033a0664028806f08221b9c271806302d20004001800d105a200c2ab844d0752152425b8383033a065c1c3819b0f6607d457a8af9155e289c56a81d7093a048c4384803832e066c401811682d31b041f683a700d71e5c27186e70d820fb4037887b02d201aa3cbc797105901ae2088383033a06641be838706ea3c0c24c849d00d6022452e856714cd01ae1d48557032e156c0cd80010006045c5298ae300120fac51183cf00d5113e1d98eff089d21ee03786c107da104437384e310f620b40b48f03089a15242a8849b14f6028c27a41698d8201bc20886e7033a065c0cd84e300c62c04477805904421ecc5578af908ee3c0c22984990eb2046474d816891df01bc360806308221b9c271878915a921ee0ce8199001e0222401c4991e0501be0378797100620b2437c1e303a1209e10981fa9027088410045478566151c0d24803833a065c3d941c3893e0d1204ac27d0ac101be36083ed10de24440378a8f00ca2be2037c6c107da244420f86e7105a0e1c1ba8245089a155c1c1819d0332154402880890002003c00481f5091e23bc413819d033601bc5458b23145208ac23b895d10f600bc409406f833a025403788071026075c1158a1a80df11340ce806f08ee08ac51981d7100502562268197012a01bc23b822b012628cc0eb8902812b065c04a81d7120e25742b381c2812b065c50d80950126244a477cb7f0ace2cba437c6c107da1b9c46b8b47089a155c1c1819d0332156c2a883870336019c028808916ee003c00481f5164e2b042478a3707d6075c23b8037100e00c443748d794d6018c582470f8706065c1ba819b004e0454387811680d701ac01b46c191ae1b5c3604893832e066c4e0894d01e2224a451c499022d222608a8119004e12d2360c6e7033a065c271882d10da21fc05a80b104420084360482d905a0184444482d9496018c54447d5803e02c2360c01f105a23b41ba838305ca11342ab8549096a1b0422a87591d423a6c3ea8b5714f62bc445181c08fab06740cd83b111de288c01980350fa923be0ce85af14be28ac4518033105120b61ba838305ca11342ab8549096a06740cc8a6b172e2b945a3849f057620b2360c44d0aae152425a88ef172e2b945a3849f0d8123be1ba838305ca067447684550eb2))) (q (q (ReplayFast.packedGroup 6 0x14c4558173007e21ec03a81070a46238c1a4804f017e066c42c82f3099606743f586ab0bda0634061824f04ae02844618155022616740ca88f10e0210d4281835081871aac0c68f968183065c0cc8173007e21ec0298075020e238c4558349009e02fc0cd885905e6132c35585ed031a0c3449d8f97014306640ce87eb11c605cc12782571186166c0aa40758a920dd40504053807e21ec0b98549032e06641ba805300ea196408380a1849a2594125407582e6014c0a28197033606640a58849009e22bc17984cb0d5606743ed803f10f617b42a4818d06ea01d4452843509f2117c3d287a70d8e1dcc174851b115a041c2e8824c80eb065c0cd8199109222bc17984cb0bda117c0cc819d032e1f6c3cf87a50e021b1c06088b10b320ba44564053809e00fc2f68173033a0664429886109960bcc02987e300ea028446f845f0f3e1e9438086c705d223942cc8729018313ec21940a1832e0664450851d033a1f8c42982f309961aac0c6843509f23eba03ac1970332014c450851d033a1f8c0b98853009e218417984cb0d5600fc2f6818d09ca01d446f84351f5d01d60b984e5032e066402988a10a3a06743f18853009e218426586ab007e17b40c680750f3e1e9c3808773087623942cc859d0e5222fc21b407582e6214c027886105e6132c49c803e80a705cc429804f10c20bcc26586ab033a065c0c6813f09fa1fcc029872900ea139c06089310b32028449b40c1886a01cc1a8838907f101d60cb819d0fe600fc43d85ed02e6066422f87a50d8e0ba449b85990b360234498871300ea29fa029c17310a6013c43082f3099600fc2f684c0809f00fc43d8173032e066402780c110a6033409f8053020e030c329812d12660394569412d832e181448f80e315a5030e0cb819902e621ec06080cd027e014c083851b0d4e06743f984fd10a617b40c686010c0624cc48f84c501ca0bac06140cd82e60304429887b0bda06740cb818d03321f8c45080530a3a041c35380cd0c02180c47088cd09ee131417580e701872b4c274847f0c821d9c3b18a4f1ef60d44061812c819b065c0cc88a106a614740ce87e310a6066c394865309f610cc3db87bd0f821b1c22c84570c2616ac17488e50b1616240b088b4818321ec2f68173033a065c0cc819b028a052c3ed884900a6041c32c851b069603044588327032a1edc3de87c10d8e116422b86130b560ba4456858b0b12058444c40c1832e066c0cc88490c02180c453889f01ce2b4a027c03f10f605cc2a4819d032e06641ba80cd10d203040aa86ad009e092c083834b03221fac12b82e902ae1e3c3c2870102ca0c9c190815b11f50646356817310d217b40ce8197031a04f419287f904ae0ba43c7878503221c0417589290c06044c4a9843682cb17b40c68199032a064447d82eb02b7180c4694157832e06640b9887b00a6041c455834910d217b40c6830d12760c44300860311ea234c17580e71eae1c9c14b40c1819a00fc43d8645018105560cb819911ee04f44a740c1832e06640b9854906ea092c0838869033a066c2e8858b0b1201740aa80c1005e00d441c4155832e066445c813d1211033601f887b02e6065c0cc8053020e03344ec864502c903360cb8935033205cc01f887b00a6041c29186a7069e0674417819b1116238c0c6825708760ba43c6878f02b605544b5858d139a00c426480cd02ae1dca0aac02f05de03340aa819082cb0674417819b111617442c5858912d6058602e802f0183292452286911479014e2a483750496189c2f9404f8c8a00fe1c1837d0aa20e1c1ba897b03ba00fc2b28053022617bc2fc80bf009e2cec06082b1135903061c1855704a205cc0cb819912760c440838b210c5218944b640bf82e623e44ed404f807e0df42a8897b03ba014c08985f90d5215940b9819d032e06340cc819b009e041c05f88e3111620bc1a789ad066205844b5858d03e203044e6803114910586129802f05de0cac35c81de81830674417819911c6044c2c6858b034e27344ec8161087201c410340bf832e06640b9897b06fa15440ee804f020e24ec05f404f8706155c128856b009d02fe1c1855704a2184c1be855112f6077402981130d5200fc2b181730a92065c0cc837517120304009824d017e041a089c173032e066438640bf869605cc434819d032e06341938113027a254c05f87f90f6e1ef43e086c708b20ba429b8539129e08a42c58908822705cc0ce819703321fac455852308b21f143e387010d8e10c4174850311ee1c5c2c5859d0361014e01f856506fa15444bd81dd02e6155c2a48383032e06641c3837500a6195c0a2814b167622c419384fb0bde10c445787b704a21f0430980c1049a041c28d834b08b1014e01f85630aca0df42a8897b03ba05cc2ab8383070e0dd439485ef10c209440298b3b1712004c089858b0b1206c42ce86d282270df42a881dd1dd503062e88eea80a715ac0b981970332194c083804f8c4a158201fc97b176e0df42a881dd02e615240cb819906ea00fc5b68311009e16ac2b485d100a613a43298b9f020e044c1254053833a0664471882f13ba27641988507086e095c21d85590181013e5db8173007e2db4188837d0aa207742a4819d032e06641ba819b049a2eac08386910ca62ecc471888b105e27742b585610662141c21b85e10f7a) (ReplayFast.packedGroup 6 0x359c06d8dc88fdf0b3447347ed893e125c35847eb863e00fa0f0c7a303c11f8e11d82968fb735a406d8dca8f8b018c0328c22864721b4210832312211f060318c1a8dab07c41f186d509ed1efe08781d084eb001400181e303a209d40d946878c1a182c343848e8f7b0f8c374c1eb12b51b5608e859483c320ac36a81e10dd207440d9825906ba248c15747bb8932239a3dbc67d03c606cc46e81b08c5f0aec0df43618c6a18bc1b083c88f5319bc1ad82548f4f20fc10884e68a5f00143d08239052d0436086852e8f1f359c15a8dba8f1b036c6b047859a2a036c68345c19a12036c69144299b3e036c6ad417986ca170440c410d800a10a41208179021a02da3b5c6e30ed602023bfc29304d91dee00287778866107c03583f48ee712a449182a689f300143b2432989f213c427683288ee307e43b5c30b06cd1d9e505879889f30fd427c83f28ecb108443688948ec70ad4355473f856a3b5a39ac3f50e5a0fc2297c0050852241c0bc8241016e0d642974657800a109c32b436186c22062396c3ed0ef620040b9471b8572239a252c3e1094a0f1a352c71b01be1a92394cd4101be352a368c6d101ba037c6b6471b9b0e037472f471788f2114a389cdbf01b6357a388cda501ba356a386ce0d01ba35ba385c16d19951c0e6e780dd1abd1c062d68270829703f40a582708ddf342406e8d288dbb090437146d99a22018c61646d39e2a0f5c19646d19c02036c6b946c780ca314a361c6c301ba037c61f46c39906036c62145338a66061a360c06119690d060b183408d67146c77f88fe8d5b270c38d4341829e23420b1c163066e0d040fd46ab8e121c8c19645358a6a0fd2354c4a105721dda352c0db1b1d195e32b83f48b5b16b438e468d89c63bba164c2c903a5198e3a68761071502fe11c80be8caf241c12086538ede02da327c3cf075d18f63ac8edb0dbe18c60a380fc8c530ae47de407d80060fc4314844301ae1cd41bd807c87570eac0764629800602160458089068202122f7c1eb0d650506067800307e617bc0a04627863a07ea043c0030432020437183150152021a29ac0050a6917be28880888a6b033c29a85598a5602c229ac0050a6914e623a84771aad14de24e8f0d11fd14d60678eb3016214761b181868a3712741d845178476074a283c49b076502167b480850a0d01f67b4807d0a0f14441f94503899a123a043c0870116145c7b444b7855e3d742ab84b689fb12b41e3432986520e3420b83f089f70fd41f885250a1a13d227cc41d0651023e0438535011d13de002800307c6016a21cc40b08721b5a273c199033a021a272c3f10a4e13d2262c1e9039910e6293873f0872153421544a986760ccc0fd44979db2114224ac35d00710ffe1aa82ae86530ffc1944493883a12a428f4481879e0ec20eec6650672077223fc3f511de1dc222cc5410a86125a07ac01b03a103ce4d3891d01e621f2078c0f5124e03c444140f785f204d207ac0f701ea2172099c133110110ee12e80d6886f10dc655828f19d9057e42a815f0f51087e11d83348437087c10d82ae8873149c39f87fd088610aa21bc291052a329a21ac1eb00b510ce20f83f5120a0fc2218c2bb11cd102606f828487f3009c1f084a7078d0f66285851307e50e6620c83ff07e10e56251846c87170ecc396845487130884371436b863a05521a8c4f30e961b041fa434f803a0f8c1e3434b8966009c1e34331892a152c249432d84e20704082c30b02090cae18884e91db50ca6204838c864f13d401f4325862213a4777432390020fd2186c4f30c810bce2a184f485d7082c11981f885d3008c41e42e787b21fba0a2c5690289044e21e811282d3100c0b442c7846e1eea152c9210ed50a5e3f686d084f3002438841778ad605da12bc0211285094e2f486dc849f0f9c31e4229800609e2103c21310ad080e06e870a834f15ac352419581b61c0a05fc025017d028606d80a08323009c36141738af6206a0b2c56d123505862bd86ee82bb13443b2415b81be1dfa08ec307023905662f4864e82af009416341558bd20b9a0a2c5d10b2104b615281ae822710fc1d1410780060e92066c41504560712064c3150ee9030e25083b0818306b438240bf8af20b6c0e940a18bc60b4c14240758a1e0772039c3390cc60772029c3fb0746013e21f83f0807f05cc0ce8197031a06640cd803f0bda21ec0278053017e1aac0508073126a222c41780750996041c29180c1065a0ca40ac8151066225e44d689dd0c0e167c4ea89cf072a0dac1c584808183014c0cb8073126a06640b9803f10f601d40838353009e02fc0cd888b05e6132c0ce882f0d5617b40c680c112f2093c7cb40c180a601cc0c68173032e24d40ce882f0142066c445804f017e1aac1798199007e21ec03a810706a6132c06489d90a4617b42cd859d0226273c2838437086a1b62039c0a1009e014c05f803f0bda05cc43484cb05e601cc260811280e705cc029818d009e02fc050832510d20bcc0ce8197027a1fe40cc803f10f601d4083834b0182055435585990b3624fc3898073049e0cac1cc820281831aac12b843b02b902860278053017e1aac01f887b0bda05cc0ce8197031a06640cd88e30fd6216445584cb05e601d4083852301420c8c1938321118623ec469859f0c0e23c447a868d06d5028606081970332)) (q (ReplayFast.packedGroup 6 0x74a35bc56f0d6d247e2b788f69237019467f49098bae25ba47dc00511f523de11c833511ed10e621c8640920b017c12b87b90a751fd63fa88f891f70b5439748f98452159c47848f78082017c455c355063d1fd613a888309d216fc3ad87b10452159c2b187f51c3622ac479c6c91101220e4228213110522ae6ff8e19062210ba3fac2290ad21744452833700c632044248c6284eb09d42b387f508ee1dee3bd8d108feb159c13a88ab045222fc24e800500061acc47f87590f2223cc42283cb0336067402b87f491e7159c45585631b5a36a42ee86c90ac23c1c6d5856f1b4e239c15d8d9c917f2c144228da29157036c1338ad5108a10a213ac22904ea22fc2b388f111560e4c78084e915a6211469848ab845209d445f856711e21274226838f115523c656088451a4d22fe2b380db0f7a342213ac27508ee158c2b3844d071e09ec24e88ab8a6e0c2620883f507e213ec184850d09ea14ac4a581470276274c3fd88f284f711dc06d827b11561b2406d8af1108a35e2455c0db093611443ac8ea10766018c20883f50dae01ac4228c3c84f72bb44228d7684eb08a41c785670ac611dc45580db089a25f425d888104f622c42b782750ac2177470d48b1968e21146f84881972e2202455c0db15ca21146b843098a160c22440c8451c3921ee2b781eb04ad0c26179848e84f7127c15d844d08a21d6436f8e9b0f2203ec2d781bf0c42048411081d50c760cd40fc81fd04f609dc18c89bb06120f642478557041a0aba114c44d0ada08a242ac7a90d0a3b9a332c6850b41196e348865a8453001433282290ac21d942ee88550ace158c14648558ac2177445f42298cca084c11485608f7b036c55588448ef72abc42247718ace1702332c52f00fa001433288a50eca159c336c0651991199603e8567114a10a2322c5631c090d862b185671c090a360328cd2843b175c3228360824b1a3c4b3407d84ce14bc03e410d8ee207ea03ec56d0ace049403e81b7000a043443d8765043904360928267021a1584336821d8e22040e0328cce80fb049403e857b0ace0a3203ec56704ce19940778125043a0a3408186b711020244030807d18c91d0610c86bf80c23192332c567024a0a34332871100ca2202332c125051a15ec45544f98d0a135a27bc1d50d7d040e2bd80050006040c3de441384320204320840b0cca169a1a4c2211d890a365a588451be504962b3856d0249042e13380e108ee0e3c2f682930efe0cc41568723134a0e74505810b01da16fc09f8924845b0c2c77c412589f211dc11688b1043a00140928563051a13dc0328765031d0a3615b80050ef6369c3a087651e2a3b5c65a418f99ae3d1c6694125800a36ac032876519a9027615a849f08a21d643b086df1d361e441eb868301f616bc0df86230d3e1ac40c78349024a027412486a710aa0a3420944f98ace13e2472c49f073e282c341814908a913e62b688b11a2213e40328ca2845b159c11688b11b3a15b4472468d871e1a14432830b09ae0a2c34687a891cb099c2b18df71e8e018c62e821901021cec18f868b11c3102c2d34865825607f2417c32b105d183e2b18df689af183c30583d909ad08b6133822d0a5f03bc07043378432102c2d2422d8af622c410e8005045a11dc2b38865066e14bc18884e9008a1d6c3b087b107ae09c4159851700be238421788e380ca3342470c56711bf019466a452f8ace14bc46ec06519ad0cde2bd85671162000c2978cb5107a2bd414b822f046e055c08182af042e07ec19b808f11a7018462448658af6159c45882670ac2176407083170ac62ccc14b8157045e219245fc567116b158c6d4422d8ace08b21cdc68b0c2108b610e88b1116a34bc4698d2b117e34c418884e90d220d1433084990f5a1ed40e483d7073609c40cd8197045a2b5a45fc8b10af63d1c45f48d395661f8a466c2b9093e3eea461c5cb0b6d22fe2b18d2c820707ac081834e9173159c6ce48b58ace3442458c56d115521ee422886d11591ea634287a910f522be342860e915b21141098375070e09140fc48ab84ce229642282130e2a0dd41be81fb1e8e0c7a450cad1108919b60028433083e0dd41be83f5042607ec336831e913f0adc76b488b8622222a44ccee50365222e27483448e8311dc00287610e8216fc22884e309320fcc1e383f707960e5a36ac12301f513de18880451db23be20f8c6d5069e07c4081c10309ed1ade00280030d6d220e1ba837d063e07ea440c52f199d1c56001871490d3000c0f188ba881f0864207413381de00b4091813290c3158c6694715908a084c1be83830e29217652087b690b3143c2d0407d881601f2429cd21156e21121b0c57706c108762b3821c90930a3c23b8324843b15dc10e85610bae158c5cf88451c4508762bb85610bbe175c27c884910a6158c42b8477064a0a2c032806319a6087461248579a5a2b3442248538ac62edc4228e309093158c5888da9108b000c1098844907b099c07048398ac635da417c06519c920ae2b18d82864f0dd42a8837d063e0c9a40dc213036920661498324902719e42d144d789ae123a3c7c2b90f1d1f1e2d7809d0d05115e15a82b91ca90e6e39a82970822204a116c2b3023105c65ab883f18f505be24f86830b5e0aec01d862302de05b40b881bf08ae09243e3839b04591fe650586aa8fe7) (ReplayFast.packedGroup 6 0x84c34285a2885b0274085819f05de11dc11480030f4e10b4261839d10360a2c7648a6b1089131e2ec84f88987067c4588497856e1aaa22fc83f193110b6051888082170bbc23b809d0ace158c085845f00ca099c22680e10ade0c5c3288f47031e2ccc216445f813a099c226838f1bee028c18b85d90d0a1d7c34684d70a82150c153848f0e6d10b611c88fa82170274177847702161fe42b380630826028c635410b813a0bbc11485670ac6386c2ec80a30ebe042c0328723199a282c2df84e30f5210941fa410b813a0bbc114844d1c3a0adc77c810b0616219470d43cd882205d21c8cea11d360ebc27b81bc868f0fd433385c285df23e417782ed0ace099c04e85630fea205c42942ef8ace027405188a11a5d07a63d082390082095c0fc831b03d21f42176c49b056e0a66369866283c3000c2b1834683bf1764457415f8d6e05062b78ee28257077c0a0847711fe1d6474d815f01de027422685670ac6038431380a3085a084c09541418282159c3bd415f84ce077c24e81410ac60a6423b85370d6623fc1e583cd079e1d643b08a0b0ace1b7c3c883d703c20ae4311862104da03f4176809f02be117a14cc1df093a158c227826701de0bbc2b387c710ae1c8c3cc82b90d62188413682ed06420a64393879f08be131c26186b285df077c15a87c70d55077e2b38229117e05060a08063013a159c2b187c70e12113c0ef80ef05de24ec24b839108ee14dc20883f500d621121c8c09d0bce15842b1800307220a8434b85850d0a182a24bc09d02570c7479a8221025621742d78e2e889f028c04e442d8ade15847a385e70d6e38121c8cacd12690bbe486856f0ac23d1c2f38065120a33b216bc49d057209d40a681490b5a1ac213ac49d0c7a1152124c41101f105061148567028211dc47841df81de113441e4141845202742b38563000a000c1a38229013a159c2b180a305ae09d424f84510eb21b7c74d879111620aec2d781bf00c603ec31082ef0492132c22f87a50d72077c091814084eb02742b380a304e90b5e002800305ae0d1e0db856f1e8e1eda16bc881093e11445058763116109d6114888084d337c45a3883f18e508467268e950fda0194185804119f9050669381410c4e0844619417b9c362e4c41f8c9682832d8c493409d8282027458c80050006159c6d6817b125236f20bdc09d126605042b38dad0452377468f84770fb6000c2b1817b0487126c12184510eb21d8474d83d704d21a7a0bdcde90d9237aa04ec14104ea02740bd8567110610a2134c28b04d22262121c49b092e3be20bdc17b0ac6159c3658477028209d44418da905ae1b241218dab11561fe46ce42d78ac6159c0028da90d9236ac24d87f908a236743ac856f1d421e4424088e70bde2f82121c8831b4d05ee0a082290ace22fa092c2d70486074a07cc6d718bd027607c86cb08ee159c04e80ef028209d40bd85630a6e1acc092841107960f3c36483470d6e0c3a1a3c00500062fc44ae8d9c82f703e4365847711fe1d647508e9b0dbe1d8424e8567013a09d41d8853707960f3c2088563024a1b240bd81b7061f000c109830f0e7206d2187c845115a21fc517417b800a381c22786830b5e1be466441258e2a381207cc567013a03bc365847704ea08a46ff80f91cda127c22887590d6e3a6c3c88e37057616bc47386230442049473440f98452158c3648e6a813b1b2c23b814104ea159c2b1809d093a23fc3e385370d661d643ab87230f3210b41e58391079a0f3c36f80f902f60786077876303c21ba4479417b85721fb4311826d01f603f418786a70d26196432a80e3013e05ec1a386ea8dd3001400186b70dd123ce6fc8b57108907863648005000621742bc81e090bb2d4c4228df6813b158c2b386cb08ee09d4114809d01de217447986c9093e11443ac87910e3622c435b88ab1c3102762b185670d9611dc0a0827504520274479c8f310bb1c5470d46e992ba2fea0f0c6e903c22172374c6e917f11ede7268e1b17261eda42bc8571a791b2e0a082750ace1b2a42bc6b71a5d1fd638a8d2c8f8f3c74505851b072623fa365c8831a21113e1ea8f150f8d0c262718640828309d40a085670fea11dc36585630612215c3fc844f00ca220c48f8cd690af220c71886c91c651fe624d82b70ff211423fac8831a611b2e4418e08889f050413a88831bf50c260a082750452159c4418e1e82830c2427482750ace24cc22785bf0eb23a8418487f504ea220c03285631c0a332436480631c0e317c24d8481081605045f8444f91061702184c857089e13a43fa8477089a0e3c184831109d2018c23b85190cf2159c13a894a889f215c2b3844f0fea09d418884e9115624dc49f834589360d12227c5670d96214c18884e900c609d43fa84770a3219e43658857089a0e3c4a1894f0613126c184844e929f220c6fc494384ea184c4a546cb8ace1fd427483111de6215c13a894308ee146433c80631295175e2eb86ca92971b2444188e118d5250e2b387f509d20c44779827510ae24fe36488831a5d05c60b88df892771134297493991c20204320850f00e524de4418d2a90af159c13a8563062213a442b84770a3219e4031871511c231a249ac83f187124ce22682750a5d238610c88e09263152c17949298ade1eda493cc81107e37fa455c005043e08ec2ba81fd1156))))) (q (q (q (ReplayFast.packedGroup 6 0x5de109817700d600fc1fa81f7033a065c1db8001001202bc41643b78a92156c0038ea5003a10ac1db88c68b8b128424e8b370bc22caa2b8c19d032e1ecc2a4855b0ac23d142ba842a82ef01ac0bb43bf833a065c3ea4177843205da1dbc56906fa0dd43af8945063d05de1fa8197007e07dc109819d0b3a1d941db886d0f66007c2138387070607d42ad838f0aae0fac20885490b2618540bb855f10aa12f4238856707060df41c38375164e2bd459b8b3b1e462caa1dbc76507ea1ce401f83f5077e155c2a483830ab60e1c2b085711e8e19a41db45718aae15241c1837d0ab60e1c1ba831f049617741dbc5c504a210ac01483b703ea16521dfc37d06ea0efc7a48f27063d0efe2a4855b077e15c42154765871e005400347398a92156c2b6856908551c9e03086a28c2b155c1c1855b0ada15ac1f586148e2b1614305470189c60c2c01f46eb804e20820e3c55f038e0a12374c68f0b891b7e0e8825b03a51b4e3d8879289a70bfc204435f89a61364236435d86ba0d5c1b8836f05620a9c2ee8288830b0d7c08d81848cab19540c3c187031219de00f811a892b006408a444b8ba215a42c94265889609921ffc4f30ced0b0e17a83fe857b0bd431384951e6908d623c881883cb080434882bc81e7177414340f181e203ca0e6c23503ca0732134c23f04d1079e16181e6809b013402046cb92b210aa35cc319046e07f235bc02502291a7600981b28d2f17a406f846e88ff0f6423f4693854206ba346c0df0eaa12bc16980a11232252408c42bd8cc20af43be466f9aea38ac2508e188867009c21942f38a160bcc24846678cce1a7469c466788fa11dc729465988221d4a32ac0db030d18f627a86378a1a0fc2299c0af0a6602ca204c5e90811072e01282cf0395099613280d48c430c6418e824a8be7176c23745ef86ba097c15745ad824603aa2b9c55f07e611bc238851308ff133423f453b8a161334292838c8a730bd417d860a8a2f2004200807b07e914161d283a3099a20ca265c5770be50b2616482b5094b084c08642c98532159c0b882c91b45117e2b6812a859305c42b6812b196a0ad40b882c88533127415a829885d3179417441f18ada07c221ac01b08690fe62ba8516872315b42524279802e09e21a7c00d0a090d2e2ed8636861f15b41fc42ef8ada0d3a170c57706950656012819485af1dac63342c980c21dac62442c7884e09042e340c787c2031a146c06104f71dac631425780be095c020812506aa14ea13ac2b50ed509a611982ae848717647a242118d0a19ba0d8c41f0ae504962bc802104721e841648124831f003c3d3417b87c616520b8c5630ace099c0d881710ade05ec1d4806500c60b5c0c7881711ee090a0c7c56f1a0607a4134417b82e205ec40b856f0362158c2b3826711ee08440148391093e0ae4032832b031e2a9c33e881d104d084613382ef093e0ae4032832b061d05ee0b8856f0362158c2b380ef04ce11342b085eb0ca207a40bd80290422078c0e88229858e0b844918213035d0846032818e82f705c40d88563042105c60d8856702f609d403182d702e106c62b1856b04523d240d883a900ca018c484826984ce23dc21c8c24836315ac11486c9051a078c37682671e9223dc2b18065036108a62b1817b04ea018c2b585610d9224e463c417b8b5a158c2b384cb02f608a42b6812b1e8e09ec134849f057220ba134c06519c508a6114806304d108a61148b9700c6117a0bdc17b0ada04ac29c822900ca340a265c5ad0ace132c2b6812b04f60194663427b8ace08a413d45ad8ad6158c2b386c902f604ac29c82b500ca018c3b58c248a730194670428d8ac6159c70d812b051913e640b8e1a899737c41148e1c84eb127415a8275029a0524380444f8ade05941a783e303d614b42ca84d109710e46014809d000e01946828063184e003c66a8849195903d62b781eb01e907a6010856f03d108460db853904210c3e47b8d0085df099c7a388f7123509ee031806504872a8c66a883f184d08a615c88e50e121c8c0e081050d6105ee031817a824b095c11c81250fcd078610981fb0b4a168c20380728363018c612412b80461d92085c8c30721027622781b10256042c2b38429013a0784177815f84f6057a0f0c1b1021604ac22787f30452090c24d878508ee11443ac8ea10902159c214809d089a0e3c0db853f07660f2c208856303c2036c1878dc683c303840f08d6485df36bc06d8d5c84871e346e0415f800a000c121815e83630274177826703610bbe04e810b05de159c2b78f47116910b62e8858e85df0bbc08588b885df10b4177809d08ee042c2b380a30ff236aa216c10b0452159c6d1427b81b6057a0f0c2a1098d042e114809d0256042c0f0842d033e132c3de812b04f5132e0f0809d0363000c10984cb114a16040d8442d885a13de1098626885b2d8c42241e183c210b409584f70ace09ee2b1827a89ef027408585670826135e0318c5e885b042c095877083c308a409581e101b6159c6b841e18452042c2b38dfe8217000c002809d04ce1134070810b03c2090e49481e30ade055c1be81b31e8e0aaa0f0c5630006042c04e87a703c2067c1778477089a028c216824310ba17643af88450a921a32216c10b00c610b2265c4c30e2910b653d884483c30274216810b033e08a400281e08987) (q (ReplayFast.packedGroup 6 0x1c406d8195032e066c02a8a1b14561ade00f88a30cf5015603880db032a065c0cd8019022e126402a800b0012003435b86f18cf620b202ac19b032e01c406d8019022e12640ca8ea500aa2a3a367c0650d7b01c42fd8b090bd2036c0cb819b0d9e126408c811702b60acc00f847315121bc43848f1d0d7a0ebc20883f107ee0e5c3a98b008de301c40ca8af91dae3c1c586467b80e2036c0cb819b0cf51b3e038819515f2036c0cb819b0d9e2a2433dc01f0cf60acc08a46cf81221e5a2fdc0a1075201c406d81950aae15240ce81970332066c22684b51112045c159801f003217ec57c8a27162a126c05c81d715ea1a86135882c8bf7066c0cb807101b6155c1d485490142113425a8117003e17ec03286ce8bf7066c0cb807101b6155c1d485490142113425a8117003e2224159819507621d243a6875d059a3c543b285e7063a3cd4280822103822d5a050c07101b6065c0cd861305a6178c08c84950512126418e86f10e921d740508a270f4200ec52440a1832e01c434680db0ef6007c1c1837d070e0dd405085fb0d4102860cb80710d1a066c16981190932036c2f18289063a1bc43a4875d0ec21d0c75f877b003e0004050828b0eca20b40ce819904d6139c57a867d83fe19f23b2c03b00ca2a9a3b0c071032a2be45a5803b16b51bc6038819705a6066c378811880e301c40cc819d0eca1d845af476580e21e1c038819d03321e52390c72103811d86028878a8e7306740cc800901111c9e560814f14d51c3e39c85608e03002c00686b68d9f2a8c24d8a988d6f1ebc58e467d83ae069233dc01f033a065c02c8765016111862ab855b07521182334c19d0332102c04440e7917a213407388c088c30fac3f243b780c629aa1d6c37d06ea179423087ea864f06740cd8668821f1b3c519407180d601c406e826706fa0dd401f831f0bca18b4257810f0ac21ce41fa415f8bca3cfa087c07101ba099c1c1819d032e0dd40cd801f0f6619ea07fc403074503ae2f086c480e301c413380a3036501c608780710752099c2ab8549032e15440cd84b501fe25c408c8025056603ac248815f08221adc04e83b717662e0c24d83a507960eb43a48eb70eba09c43808326876f1adc2a8855709220edc138877f06162af401f83ed074d0ede1d48549033a065c2ad872314161ecc215823b0cfa0eda35bc19d032e2c243d985fa82bf099c03883a9032e03fc012819d0162057c58485fb80ca2a720afc26700e20ea407f819b032e155c2a484b5023203ac0d982b3021e02740af83f107ea138c193876107ae09b42018096876f159455985fb166d0c9e22a845309362ecc23c8ad0821f099c0d980710752099c40b80ff0ad63d1a07fc5570a920e0c0cb8375033612d416f811880e303fc03882670ada0c9a07fc26700e20e0c0cb837503360c9c07f81190ad615bc16f40ff8aae15242b584b481d7155c2a48383032e0dd40cd84b505be009408b4097957a0a3c59140718aae1544248807115822b3404b80ff0ac62af204bcacd0aca2aca047c06b007d01c6133837d07060aac2a885570922023c04b8b11052611e44b0819d10460664468826b14ae01c41098974812f023c0ce819901d60a3c1498b331726025c0a7826b14ed025e149828f166615442ab8491033a065c0cc838706ea043c3f488a7076e138c436826b07ea2a8453b841f012e02ec4648a410f4609121dbc19900d623d2087c5510aae124423b8b8301ff0f7417840eb84ce0df41c182ab0aa2155c248819d0332066c075847708f22e0c5c9834f148203fc42787df00620f7446740ff833a06640a7805114ed03ae0cb819911a2249409f813d1ddd023e1338383033a065c0cc837d070e066c5c680eb01fe0acc35b800300fa2c240d98ac516f6090c1a78b9f055628ec14987b3153a043c53783b7011d043e0ce81990176053c3ef40ff804e043c5bd80eb033a065c38780ff0f662a7207fc0ff07060df41c38375001e1c9a387cb7b0d4701f4003410f958a067407580270706065c1be838706ea043c76a86a30f66018454e410f81d615ec133810f064f3d1c0d9c549064d043e01382670aae0e0c1be8551173e124415582930366043c2e641b38332066c0d940eb84ce155c1c1819906fa15441ba819b0e1e2d2c001807d16122b145bd87a717460b7c15b83dd01d62e7c24882ab052606ce4d2887d01ca232a075cb4b056e066c0ce834f14760e9423980eb03aa06fc2b687071d6e09c41888f47174d03ae44281b304da1c743918e9b073a06fc01a80ea8f4f099c387807d16f60f7417041b385160a3c0d98b2a80ab06740cd805500ae07541e580b88f4b06740cd800d07d2015a3d0ca45095e28ea3bdc19703361dea3cfc38306fa0e1c1ba8a1714d60f3c7af4793893a12845d1478d805215ec4374785856a0aec5b8477b85a604523b8c2b516e11d9611083848cd3006402b461584a210b22e2c0571efa01521dbc19d032e1ecc10c882c82ef084c0bb809d076e037407f43b7876e0e3c2ab83830ab60e1c1ba861503ea19a416e856714522b5c59085c5163a0ad443683eb164e0f3c442475f923a04ec4654669813a037c07f4615833a065c3d985670b8b2a2c030821914b50ede04e8005000606740cd805700aa159c59580df01ba2c8456b81eb03aa0f2c58e83e31efa0ad459385c50171) (ReplayFast.packedGroup 6 0x5c057822110fe10440cd80a300e301bc07888310592025a037c02d15ca049c05c81c48063028c2b68557005e0bbc0168549006100be436802e806f15b401685570a92173401ac0a30063026425c402f814600d4038819d032e1ecc01685570a9212f401887090e461e6404a802f006e1e1459f82b916ad00be04a8651006e06740cb87b307060dd401682e501220664017830b03fa241c11081c1167e2d5c5a784a10c4609b449688d90d2a0c8409e806e805f0e0c1ba802d05ca00bc1388b70805f06740cd84a10d6220a44438b3f005e06fa04ac19d032e1ecc0168af115b602540e082211e6a07f41168ade812b00b40ce81970f660e0c1ba82e50276049c2f3831d021e00fc1448ae909c600144468f02806306740cb87b307060dd401682e5006a3c7404a813b07660ec420880b1000a00c409385e700670c741444031870606740cb8199070e066c25f8719006200cc433887103ea09ac034893c82770e0c1ba802d05ca02e4087812709421dc45ab4127805a2bc456d82b715bd043e18e8158812b3c740ce81970f660e0c1ba802d05ca02540ce819b1052221c01883b0812b3c740ce81970f660e0c1ba802d05ca152405c80a1012a0ebc20880b100d60ba205cc02d11da1e4c57440a1805a2b542508b14812b065c0cc819b012a214409d885e812b06740cb819900621f8409d87f080e306740cb87b3005a15245a38ae5006e2d8c15a806b007e0c2c58280a3172e1ac47688723044202bc17488e5171900d601a8071063a13cc01f4071806a13cc0168a23033a065c3d98a2b145e0ad401a803f061609c438e8ea11d3601c451b802306ce02ba038c19d032e070411080af016a0014208818b0c5900d60168a23033a065c3d98a2b147601ac01f830b063a28bc15a827107ae21b451b849d0cc500b6016807101b615240cb8551033600d4169868d0bc61bac08c8495051228ec51b8499144e0c7427a8a4909d21cac7814035806a01c401bc31d011d00d60168037079601c406d8197033600d44b88117064e007c50d802d006e0f2c1938065144d00d60168035003e00645138065143500d624c802d006e0f2c01a8b15148a0c9c004805580c629ea01ac071006a015401b83cb0aae0e0c2b489450c2900d60cb819b00e2036c08a82b3005a00dc1e580350e0e0b344738a49064e002404a8a7e806b065c0cd807101b604541598035005a00dc1e5819d037e3b5c0e081d50442017413940958e0e0b34473806316310156016803707962c3451e83270012018c539403580e206540168a2b006e0f2c3808326805b00dc0388195033a06640cd805515f200b4019803501721f240c88b470f560f3c52f8051168500b601b838700e206541c1802d012a07d40878055033a0df455b87ab14be028401884c901c6049c0728805100e0ac430286070bda202c260880c814300dc0878071032a2be42a4819d032e06642a8819b10b604fc09e887310d60c7427a819100a22d1c1e78b42812b01c40ca805515f206740cc826b00c6297a02ac0370aae06742a8819b012a015458480a103aa00cc01a81d715ea2abc0a18b01091e11dc3e9414380e200dc1e585570aa21a7429e82f080ab00dc03881950a9206742ad838706ea066c2f48191160a01545448f07161a10ac1228415045621e401888108143025403880db0aae15240cb819b02a22c1402a8143014225f444440a180e22c2415982d3037e2c54384849b141602820a1c07101b6155c2a481970336138c0a1803e82a301c401b83cb01b6065c0cd802705c2045c08a8b1509320acc0df87090e0e282c16686230142138c01f831d16321a440d88b0c814311545844095812a0282087c19d0332066c3ee8031109502560cb819b00e2036c0138115032215242a8856d1dc613d404a803e817300dc0388549033a065c0cc8551033600cc01a87c90f9604fc09e87d70f3a1f32050c03700e215240ce8197033215440cd80b9014200cc0ed803503b21f243e5813f027a1f5c3e6831d09ea1a3431087d90a460d4c0878b2704d61c9a087c6a7006e06341e983d1021e065c038868d15a61d843488ad0821f054c0a881a8814301c41c38195070600b405081f5033a066413583b7014201c40ce8199070e06541c1802d03ea09ac087414392fa0fd4444827d0e1d043e02a882c8143028401b81970332066c018884b0276216a05cc02d006e01c40ca838303320e1c0cd819f03ae07d403580a10062212c0a18872814301ac0ce81990fba050c404405580e2036c0cb819b0d6d00de02a80a1005a00dc33480670aae156c008836c806f01c406d8027000e00440ce819904d620dc0cd819700e2036c013811700ce001c01b83b5077e00440ce819904d602e40328a948173159c0328a8a814306740cc805504d619a40048011021d0156050805511ad0286436882c80ab1af40328197033601c406d80550566045400f80a10aae15244448001092a286c0ca8a8f023212641d887431d7e1024145819d03321bc413584e70cfa2a2a02ac071032a02e435e805500ca2a3a02ac6bd00aa01c42fd819501722d2c2f4802d0752036c00f800700d6018c23783f3055200da05cc5fb00e2036c0cb819b0172126408b801f0d9e2a7403582528173015405c81d70cf606740cc86cf0d422a2a3b0c0710bd23c1c56440558d9e))) (q (q (ReplayFast.packedGroup 6 0x16b202ac3e9001a173c02a86f4886b0c74219c28705ea0a22024c03d00921ac21f6c0a908750bd617a81fd03f61ee401c41b5842622ec0fd81f9036a210412d838287a7094c154869687a300f42508749059a1c6a091c281024607ea1e6c25d11f90f0617b80d486070c0c0fa43bf863e0d5c0fc43b786ca092a1dac28f052636a21d8c5651cd50eb60eb838d856e0be216ec68905b90d562678100860b0d540c540e986720352072c30501a9038e071887501ca25d2071c0e901c621da183c513088a0402028c44700a1094626f830704a10e1e6f28d63057636da1c1c33306ae03521bec56f12890dd611d81fd0aea0fe41aa813886db17442e143678ea6244c09b80fe86a7014c1a8c48302010d3e09b83f2865f0aec25080fa8653018c360417f82fe02b40fe8335063d09ae14b88ef095a009c1358421083a11ac1ec822c864f18a4358432189b610fc08042e985d2381217cc28f1d850bc61f38100830b06140c442e98ac637f2173c2931a490b964ab8e0d1c4611f469442e189da0fca16ec5d10b410b6e2b38e3485570dec1c082aa85a7149c28f402f822e047c26c802e82e7009c27e406f85b612cc2bb817302c200a40e986fb0b1a01bc0bc863285870adc76340f18936000c38e87231d42282c07842c197421bcc23983cc857b14b41d1843d057909a61e786b2801f003c13442bd801e1412157c00f0bdd0aa6007847e852f003c2b94295801e0af213bc00f0a7509ce00782c284d7003c219424d801e145a116c00f0d95031e00780c68437003c4944207801e1f8a0edc00f10890766007872c838b003c39a41b3801e0ca20d8c00f06a106a6007821a833b003c246419b801e257a064c00f019106660078206832f003c3ba4195801e20720c8c00f0fcd063600788468317003c3e84177801e22720acc00f05cd054e00788948293003c14b413d801e225a09cc00f0e5d00e6007803880f7003c03d4137801e1572091c00f08f50406007838c81ab003c15740bd87f60fc2050c00f00460f0c29d83f4812b100c00080050ea63d4c1d1408f880617c2035c6830df216ba02ac0f5086a040417c869a80a301fc490403f81aa04dc3b44031822e00be17c8138805b15e4793400f811e003c0ce819900a200b402a8b14805b0254018800f0332067402883b7012a003c0cc819d00a200bc0478557005a152401884bd06fa0dd40358063007e0c7c0a4825314dd02560078199033a01442a48375011e00bc1258557005a00c425e80950706065c58c8b05014220b43d9883505ca048c586409789c6244a01bc00d1d4900be007802f002204f2019c5e508d100c6007803100020dd404b837d006e06cc18f81fd0ea600cc2b883ad0b9900de0078001006d00c604b800f06fa0dd405e803f063e0f7401840bd8ada02f42a4802d0aae023c27984b9001e15842ec83dd111e0fb41e040bd812e06cc00780bd08b60d3204bc56d0ac2025c00780130aae15442ee85e9092202f204bc08f02a2054c2a4802d0aae12e40cd800f033a0d3c1c1838706ea0b940fa856d07ba173404b8595000200142ee80bd0c0a0a120a9c549005a155c0478151097217dc00741518bd20d32017c02f1059052604a849d001e06740cc805107ea29fc20884e91e05023e2b58f270f2e0df41ba802f011d050e2f08972827b10340a140978ada00b42ab854907060e1c12884b90b2a0bbc0b081f480e701cc2d1400f812a00b42ab8549070606740cb837d06ea01ac01f8097001e20b443683f5160a109c01787b3161a0c7c58c824d12fa12f458a82e50142048e3488892801f025c0a8800f103d025e09e840b012e018c035803f027a05440bb80950aae065c1be855b06ea066c416886d005e0c7c1608153142e0fac3cf812310c6052444841539006002c13b81b4812f0194031813d02a205dc5278a83012e139c4368a1f08c22b020a8cb01027a018c2058a66828706740cc8088827f002c1974033870e0dd44368032827b01ac1f9408f863e023a09dc45301730ebc2398618812b00b405c809514a5049e11d81f881e3155433f40b9805a06740cc805115c6003c3e1409780121ce40bb84e6801f003c334409580c62b52038c4f3122501be2ef8634806b15b47714033883e0912018c56d00620f1c0008f470aae154405e8099092100c62b6802d0aae152401a402f80663d2401880331e8e01c4037802d005e005c3d2887f082215842f38b6316da2d7c5b388ed08ea05d2019c07100de00bc00b87a5006206740cb87b3005a0e0c1be83750abe15ac05c82e50006002c04a8033054d0256016838707060dd41be84b7098e00b41c1819706fa066c158828515be2db45908abb052a03c2038c02f002e00c401685570a92179404c80b90ad6000c25e881480df00b41c1819d032e1ecc1ba826705ba00bc00b87a5006202bc110887f0822155c1be8387033612dc04a855f0ad602e400582a700de01742c2868700e2025a037c02f002e00c43d280950abe02e41c1837d04ce002c153856b033a065c057822110fe10443d985570796160c343809700de0ad408888b6812f00b404b40b9833a066c2e2409584ce00b407080311e8e06740cb802f10fe10443d9802d012a025e56d8b471686199c29b8b4a812b00c40178803005a099c1be8f4707060aac1c38375096e06740cb87b305ba) (ReplayFast.packedGroup 6 0x34ba082cc5f01b630f203fc06700ae0594001807f0da2041406f8dfd1bfe014c2b4856b0ade380c7038ded07ba332407d84d6820b01fc368806700ae05940018e171c1a014c2b4856b0ade38847128df307ba333c04380fb974205f437983d909aa0336212810080ff015c03f80f9019a15bc6f940f98ade37ba066c0cd00fe019c2b780d180c6317203fc06700ae059403f8e171c160334061c06318c501fe033805701860adc03f8e0d0d563c74043817d0de60f2c392407f80fe030c033805701a21c342b48e0f113e051c66540d18abe000c02980d1074e0e94200824d08d213bc17840d1800605a41a940c38ad6019c02b8e251c260334054407f80ce015c3838eb700fe15ac06140cd9742101422e83f28187389470980dd1a5e35e403182b518d61dfc5d084891c5d01fe0338057056e01fc3838eb70e123c7438686ef00c61dfc06183cb0cb20eba061c00302fa0e94632848918d101fe3838eb71df20adc384839f094218c2033c05702ca000c03387111b4a15a42b5856f01be369c6d58d9d1b3e368c6d08d11057601fc38487071e3a3adc061826d079618fc1da407f8576128402d85af0e3a3a843c886b50079019e02b8165000a000c6d18da10ad615bc6d58d9d0936198c07883d51e2a016c688842905760cbc31786d5024207542228be080b70adc0e081051df1015e0b2809d00ce369404e856b0ade1c4407780df1b46367c6ce80e70d56027438885691b4e15ac6d5856f1b3a0f7465a84a1000a000c78e839f007a030c240832f08220f2c5f0812107ea016c02b846308ba13ac277858501a21384080406782ca15a42b5856f00ce01fc054c06318d501fe2b5809d1c4a03746bc856f1bf2037c13a8e0680cf02740338e171c4237cc03f82b700c61dac632407f813a01fc043c06318c901fe04e8e010da20f7466780870dad019e06f807f1bfe380c6f680df013a1b441ee8cc90006135c03380f90dc6086420580a9011501fe06e807f1ad60adc031876b187901fe17382b90abe01fc6f884a100ca331c06687230f3209c44738623061605ac6fd40cd89423c741cf80630186120407d8c5d079609e45f7407f85720014001827b094203340a38763021a3c741cf8063007a030c240832f182e10441e58bcb02420fc403f805684f7018c13d416b8d1e0ffa0a3c4a1057200143b18f1d073e00f407e841102d6051c1a480b685cf037470c866f1bea019466887631e3a0e7c03180c309020cbc63383cb17ee09e609082788093026c0208411061601220b2c165060a15b417380050ac2119c23283f511de0fcc1e3841d07c20c3e203810085cf15b4706807d1c022514156c5631c4505961828165036702746d04165813a05941828e110a3e15b47a38e1509d206cc208842119961b2470989451bfa0c440f28221045605246f741b38ada00140a9416582ca15b40d982ad060a027428f85f9061e385477182e71bf90c3e27480451e5a196a156c1b302ca15b404e800500060af47098f491c2a13a415685f90a310ab6188897d1bf906ce2fe81658ada0594182895482cb17b404e844d060a05946fe83251c2a3d2470988cd1ade0c3c69282ad066206cc1a08c6082cb027406d8ee31ade349470a80450eae270c2d68bf302ca10842a4c065199514f615a82b91bf114ee21181008a6f127c15c80fc8a3f001428f45279b26036c73144bf800a033c25f852386b202ba28fc7771c1d026e1fa809b0ede010226fc3bf03f50a26275810083a7074c1444353890e0d4a135c0dd04d5039e28f84de81c7038c07340a1884202821a3c55f068d147e077878e86eb087c1ba443d804e10f2216c569085907362b781cc841f0c5410741278aea049a199c5e106650c1e26a830683bb143c0ee451d8bb21ea21fcc22f0e610c160028003057b15b415e41cf89a2040207fc00301fd049e00283f90476049c0e7861b060a07f212ec25d0e76091228bce290ac6383a282c5671cc913f632484e089db311c15a8c8889cf366c15b8d8a89bf357415b8d6689b3051c138436b8aca3a1a19dc36506ae19c218dc6750a5219c2180c4f107e9077e2ec868503be1824180836b0676083406a831b0ce207f41b28038823b1d4426f811d123214ac080436b8d0a168c2ec86090afa3d1a14ac52709da105c080410f821e0a541b544cd804e240a14fc29d053e0352116c4031ec203fa04ac12b012a02f448981690ea6023c3bb850b045913262b38d7c898320ac6be40b3848207e402880b2897f005c0678532897b00a4351444988920e8a0dfc2b7037d0f7625082bb01990af61ee82bc897302c428e80b2896f388c1498e008313062408c42ab855606ba259cd291ab20a446a144b180f60e8a255c0010a4e14ac05b42118bb2084224ac4150a6d123627783d286db15a41b640bd882e02f223fc169033a106c3a941d38dbe074c4918382811302243b6808a88fb16042d1447b8abe18321e2c41b07e10af61e382bd078911d600f8ed482c3009c2bd87bf02c10fb622183ec88df126c228400b80161b6a235c41507a11186295846109ea02b431b44618a561b3221ac5e70869116e24c811e8667000c0008577095611c423683c91206149c2858915020109ce19982728227003417785cf0ce6059426685130a5a044c080444587d2016a21ec4b1083a0f0a21dc26d0d5a)) (q (ReplayFast.packedGroup 6 0x9e402982f101460c3c64e81b10006093a187c2b700e230d417c81d70a262f1a178c4bf092e3c7418784f3036203741fa8411007a159c6204053894e018c13c80530a750956001810f0459014e2a786c301de195c00180a3049e320c2f3825500a60bc2127c4f30e96093c28e453b80c609e4051853b193a043c644453b894e018c13c854f01461b0c077865705620aec250853b070b179c79a825504420e141f8454f836210d4641451d880203341fa427980c6129c15882790a3a051c05185650676327a28ec4bf028f03ec24d82b7092e0f5c1388a0b028d12fe0518567192509e603182b104f212fc051851b191112fe15884a700c609e4226851c84f314ec771843504f20c7479a809d1882088424e80a3097e324a29dc56718fd147e2b38e5e8627159c189413b8806244c3a984e3082204ea28ec4f10869146e48987530a1b138c2088f0489e3000c11644a7856206dc14184a700c6028c0328c1b184e01c4610850d09e2075c0068bbc89e3125c78e8a0b09e1129e2b384a68627159474042838bce3b8c18e86271e6a0a0c189859f0b7a19c2286c1bf1e2a03ea278c46f0a9e19fa158c4130562117c2b382b1069e129e032806318390d3e2b68094852b0d1c14a4131803a129c098818482b3159c2b28cf681430814278834f0842244401180a102b20f0a1d1c00d04590a0e2f3828285e30fcc17083a309e20bc2158c5670562104c0318c8b0aca325c19dc47f03bd0ac6209850c85070c743138f3504b209141b783710f720cec14186850561144e20180828a1b018c0328c1e860310741804255863a189c79a859f04a911a62b384031ced09361fa856b0ad20842083c107049a11a2280c5670aca39ea270c0190c85134e12081f8897f0aec2d787070abe1d742d4442d8456080218dc59f09bd0556090842d02a9053611d85c712ce226c3bc4123829a048a12ac33b0ce20c6c12a413981d217442d1405f804208e402f83350f7204e225cc5671b99095e12b84b3804a08e416a8335027105ee0f5817a89630da422244898ace373a243c28f04d9042e0e4810a871b37041c68d188903075c68e838d1b8d11961d68d1a88c71c242d7445d8bb622d2224c5671b6111162b28dd2887b127c16843238fde1d22168c32311cd03e62f182d101f110c624d8480857b009c15e442d807207f2090c0c906320482214c019000d107e2f48f3e839f14940e744198ace398a1aac52506a910260eb8bde87ff174421543ef8ace39721f4c54509ea23ba1f0c5671b7d0f7e2b28dc687b715946a24185830a045a108c2110a6214721ecc44107e10f1e1bd8244873f106429d434b88821d4a03dc489069601ec1d04253862209ba03acedd122601d42d2408984a6062c224808884a7121c12984b107dd033620d80cc868716942d08075868601d21a8c39f06a1056e26a84cf02b5034e06984430ea50ed627583f2873f120c1ed83a086a302f414483f2806300c408f43498a260d4218ac5e901be10ca0c5c483051103c62f4843301e20c5418c818b03190c8e3cc839f0da9028605e8023040a1084488832301421494379834907be0dce25c80d90d760dcc357429587e20a541f943a7868e019c1f8841705110e9673386911cc104d62b6809881ef03dc269813484ef023c05e82771225013e02783a086a70f5c358434f922214341024349804e108421e83fb0786129c0804203840612b42af8f6c851313bc1444347880e0ff40804341857616bc34c8622865f01840328c2a861f159c64640c7883e171c1b685d1061e031c1db83471e71031e20f836d061e0fd41f88f39018e1894216430f883e14a41fa42618c8e07cc0a2422d880608b448983a71eb211fc24840e584c20392173c31901a909ee4858951084e143405b818109e909e606d8434843b037c6468c9501b6310413c8c8f043a1e640ed8c610aca32443648c93093e10c210ecc4f01be323464a84e91862036c6208005141600ec38b8499093a127c6488c8b043a324a13ccc4f01be323406d8c41000a09e4505803b093a1ddc645427981be323406d8c410e121e644a08c930ba215a424f82bb0b5e188c11086e883a717b414984b2807308c411e8039070607ea0b2c06518310536117831501a9048618a80ff8e62035207dc49b0cc503e60e9828481d30d5c07440b7803e02da078c2f705fa102205ac6f3083603ea03fc9511216109c48382410ede01460fc8051016901ae0818da480cf23bc18783f280af05942af805700ce01fc0788e0b01f215a42b58e0f1c26126c33183d51e2a01ac07f810580c63182035c49b000a104420a83f51996138c03584551ade282c06d84971bf903fe24d8f23076638543a48f1d0eba0b3424b8dfd01b635bc69283dd057616bc66585010daa088425f8bf281e3000c078817d080a0d3c37940f182ca019c03f80ff0242030c1e5856b0ade0fa4078849d0a36018c3a48c6b18ba2efc37082bb0da903c60b2806700fe03fc061856f0ad60f2c054849b01e219fc031874918ba04143ae8ef9028f053422a412182ca349c001814708e60e9c20080ff0796014c03f856b0ade0f9c08082791a4217040908d2f0cfe3c7435542798a361d2437080ef1e02138c1fa84251a4234bc3fb8682828f019c0b280c301fe0f2c03f814702d7126c29f414780ce15ac0544121856e) (ReplayFast.packedGroup 6 0xe821e3c49b11cd0f0e20a822b04490ede20a842c835306a46d643b5882a141a1d3c00306cd01ee20183b500f50e362f48485053a192c306436986d2020207fc47702d5003e00780fe86d3102c320821903bb07742d34365815236aa03dc07b0ea50cf63718c628353018c6364089880a02245d040cb819a0d1c1f840a787a613ac06f85e90dae102c06684a306be032c08d8117058a029c0d4808d1ed213c419e828685730ae421e43638d920ab2199c5671c7d0c9e23b8d2e860f0bbc07a862b02f50b8606a823705a90b4622b84e71b010afe0318c7e85230aec1684229856a0432101c5651cb506162b1856718d105ce2e383b706d90546148828f0719027e22f809e828714542d1409f82a2027a09ac691064d027e04f84ad01ba009c0b9409f826a031c04f8143040505ce003849302e606142af835f074d080e10981e383f207ec1ab83c7077d050e04f81e30666027c014821a813f0b840a880c708b2080c04f814319a1080e04f853b013e050e2b3856506d23a1a04fc57d02860ccc001809f06c606c410182bf060e08a46bc43078456000c00082b7113e1c1438381ad059a0804473841109320f0c1e4855f052e0fc423684ef060d080e10182291ad50d8e00181b106c60afc2d6859e86c70ccc1b18df91c2615ec2b185610bb638ba1b1c2b900ca367400181b1057e1a44000857b0292054c2b082210822176c2dc89390f061df41eb82cd00c209b430f85f518d10afe70a856306d238c204fc143013e155c114c56d02e5027e224822b0286014c0db833301de1cfc15a82e30e0a01840d6856708ba3b44185810d03fa0964122836306ca027c3b58c92813f1a44100809f125d080e2bd855702e7000c00084ad099a05cc15f841d040608a4144444989ba0194224445d8ace15941b48e8c8287050c22cc36905d1050e22e81350962050c1d4853b0aa9050e2be84590a4a16a40a180dd0b5a155e1b4830c828708ac2d681430aae356a0a1c3111da20adc2ab81431af116b611582b51da20c442b183691b5116a60328d9c8b3f08ac15a8ed10b1b0c446d044b1896215f61b4826a8963159c03284b08aaf009c003445d88ba3d142ed826a88bb137422e453b80ca369a22ec52500ca11747a2452580ca368226ec5670af615842ed84b980ca111222cc0651b590fee0328dd6871b0a4c6fb42919a420a4469d430d871a159c186438d9aee158c6b742e987460ba2135c159071908a626e81848067116401941f1897238520f1c0290f1a15b40f18228801707c400541318a8604c20e9c26703a50226008808880eb100c03a420384d6080a0d9c1b30e21013e1fd804e81a7066c06942d38a4a0b4a07cc57901f1100620185a681e3037c07843b588020ed229ac0df1a2913c628887fa89db067c029411d839e047226bc60f1bdd13262648d6a82f715b40bd44b98aca3a32240c56719b511961c48c6488c737f406d8d6e85630ac461844199aaa01f46a543c5856e13b21ddcf1903490dae2b3836a8747159420c43518aca33b21a4c8e508c50c362b28d9280b73c541eb805a85b3159c6a442cb8aca3662141c16d0d51095615b876a84170acc16582d9021a082c06a400980121b6a127c56519f9028629a8e0a80a70284029810f03620282126c52d077610aa087c5e5097d028620980530142041e0438da480a7041c14180530ace06c404c800309e6093c1268444820f014c05082830ace373c08380a31bc211941d18be8820f0a0c029825509e6179408781b10e960fd447784250ace36fc1a4810684ab0a0c02980a11b86159c12a8dce85070a0c18680a100a60a0c2b3819b1b9d0b8620183508507159c02980a1050613cc170891319750b86029856701420a0c03084f31226313a141cc5300c232fa0a3c6c91b51028620980a0820337340638dd08143040417080a1028e0a0c12a83c48507051c05082e105060f166cf82ed014636aa1c6c86119950e162b18e2885c3051c050810108be368a141c53b1b4104060a380a10167234c65a40a1828e12e4050838505061134278810080ff01fc00f80b2820300dc051838d0902028c2018169078a0b8408083e70aca0e8423f8de68903159419d8480871b2f941768bec8143051c1418385014212e4226838d07462f9a1c6c1d7071a028c6ed44b9850609541c2c4b9028e0e142b38dbf05da028c6ea43858972028c1338283028e159c26b85571baa195c389849b05760e1225cc283028e117c25c455d8ace3072141c2830aba051c0db857d05da028c62c45858ace313a141c2830aba051c17680610146330a2c1c565198116062b38ce68507051c0db828300c232e22bbc567197515760a3855d069e15da2bec283189915de6288061197915ce673857180c231fa2aec1470ace32ec2adc061189d155e077871309af10d46df40b3884e02cc48544298c9e3bfc2df4147882610a426b80530146051c05444298aae014c22f80c2801b003421445578826014c2a74555999a031c668454f80c6019460b44d78826014c2a784d684ab095421a455194163c7424d838a8a9f014c2f384bf086914ee04e84348a6b158c70d451d9c0e0d863648360897f015c2b040538826014a253cd990d92366a24bcc0f0d923042187c06519cd0bc62e9842a84f3104413c42b18b0e2f5213cc5350b0d014e15884a700c6)))) (q (q (q (ReplayFast.packedGroup 6 0x6440b381e3043205b20c8cd7b1af2167c6ad4167832210540ab8147045e059c0a5419199ae32d42cf8cd482cf088410b81fb01d2168c2e58167093633540328daa8307086420586e304ba1ff20b6c16d0aae0bb4283416d998e0bb466a414782ae15bc16a81910ded01e6208841507e20fd466b8cd509c6126c22a83450eb20c2c2b78ea10f2207ec218861d0b3a2f2c31d8f9e805b00b403c811780a607a46f94079805a01e4006405b9ae61284024871b00b637ca03cce271c020ca46f98da5062204941b18e2480873a9c00f83f109f602c4223811700f2010c1524125856e3b44083c06308c9034621f805c805b003401680d10a3a1544083805303d237b2083c7990652074a068c02d001a0b24068812509610346006802d02e203bc25680491b5500b6006802d06c2381c1948ded00a638246cf8f2300c60922016c00d065200b4278838f017f1b24186402d805a014c6ce80bf00a612c205fc053071e02fc22c8d210eae11dc4e18ec90516131c0a840bf9bf2024414f8bef08623bfc22c402d805a007c0688107017e13a41888563028e126408f82b304e21c74391871f09263a8450587b11da2011433083930b660eba0a3c4e906563c0c159841109f6047a05fc01f012202fc0a3845b056604340318c6d042a082a0a3c01f00c631b43218bfd1a620f3c23b853e81a300b4026c563028d00b6016801f1bf236ac026849901a20acc08f8107830205fc31e83f481a3018c3b58c6a809b38cc6d584e9003e02447818063082213341ea402d85da37ec2cf8d9c801b00b400683a71c1d00b6006802d008314ec668402d801a383c710802d012e35d2016c00d1c1e11d463380631b4d0036006802d074e38346fe846301b636842a48dfd009a385418e8053008237ba026c0d1020d00b6006802d1bfa383421a8e15009a35bc08380d1199610541968788820f37f46f780f912fa384a07cc2bb0aa21e641e340d1824a026c70984111e463682026c02d001a37f421a8e1501a2332c20a804d1bde08ac4be8448809b10d401280f900990346016800d1bfa10d400f897d009b38547068da11c263c8c08284110c860f52016c00d005a10d4006802d1b3e19b40298ded0042367c029843d1bd900f625082bb064600f2016c0d11c02041c0268ccf005a37cc1ee897d1c4900b635c802d199e10540778e270752389425d822709421a44238822103fa060c6d2816d1299013608380d11c4e380401b8bf5009a37cc4be8e25052234a2026c56f0099041e06884b701a235cc23a8106838f010411c84b30242072c17e81c683a738246f682bb078d034606886c90d8a15ac793893918be018c6cf40d19226066c3a984e308223c141b240b99bda0f0c664400d801a02e40688e1509ce014c7098def03a603bc0248ccb09b236820e9c0531bde074c6b740d19c1a0b8424e86631e2a0ecc70980d11996125439f8def12120b921d9c49d0b590b860d984e906220d146928e13046a1b2470841d3862e0fe40a5c1570ade0b8205fcd7b1bf602fc66b40b9874e0032043c46b199d0036043800d0172074c7068ccb082a12741d9874d1e2a1cfc6f785790e923adc3708f0309c60ea41fa88ef085614b4298832d1c2a177c31c8da10566052a196c4e91b41074e05c84b7012e003205cc00d010e02e470680d1893a198c0928f1507ae37bc15a832c8173025c01b8bf5024a37cc15a86ab1e3a02e43648e228173100c3a98d2903a6104405c843a812f1d4c20880970f11022e008840d02fa086437183cd0115003604380a3010e03447068d73001a12de667819b0d7d00360068e2704ce049423a8df31a5216bc208841b02fe0a9402c82210ad61b2408584b70e3a094c6d245af803e00341ea40d1810e03446b785af199615ac36485610b8324e42dc45bd887216e60308c608b5f16bc2c38c6100c636822d7c0871d4e15ac364856112720052068c0d107521b2429bc75302d20dee03a834b08550dbe1b7837b048a0cd207ec6c919a503460688d7b1ab61b2407e40d1806e099c00f83d5082205fc21280d1093200c42a584f512250f561fa84fb0c7a150c295803081fb35dc11a8d0881a3025c781408781a203bc04380530a7a127433180fd07aa384c6f78da10a6e0124385453d81de38946f98da50092333c26cc415050503f6029849d0cc60f541eb85af0a7a367426c80fc8b5f146c6d5843d0042237a2d6c71b0aa21e6202dc05b0f3515f628d8df8865315bc12b40d1810e03446d0854900a607a46f740d1810e014c1948d9d1bf237cc24d82c101a10ca6194843d004a00840328cae887b3b540f4854e86530ca40128d5a86533b5462481e90651021e0438e0d087a384c70a888b1b41021e2be8087015300041b340879daa021c054806318da167e2748311068913c62788d728afb369428d8daa8aaf01846354507998e018462e44f19af20bb46b544e780a624346f74135894204d2060c89f01820eda1cac485072913766578cd719920f4466a447189420892154c2a908e11336635858719a90a7e663858718b906ee14f81ba8963158c24944ad9ab6367c1648d9c89271b246fb445d89360f0a22ccd211bf211dc2374457830a3182214cbfb085234ba224c43d044a384a21ece0d0936384a148c4a1052110b6038818b80f6100c489807506960a240c583c987ce) (ReplayFast.packedGroup 6 0x387402d80dd003e1d54257802f02fe1b5a035c09f0185016e13a8d7080af00b4004809f0652009e666801d80ca368a004c057004e00740048e010a2637f404e845f0c860492004c057004e002405c851300ca0074665807d00c6190c60b400980ae009c22f85131b4201f400480b2804f02e40138cc900ca367a013c0b900d602e402b805b004e023406c81e300ca018c10c8c1681b30c442748149038a088420881e500ca332c66a817100de32ba046c0b9033602ca013c0570172016c06c8da100fa02340f184ad004e001c10c8014811b34446d080290292071425e8221046e08bc1f68411083a005432084e303b213d42df85110eb202340e48215040203540d38daa81b332d40cd88d28173015c011c02308420814169863c816b01946664057805a37fc6938e1f1c2e368c05a8e0b014e33340318c6302fa1bcc02b8011026d02d611a8e1b09d20c4423b85bf064a14643ad828b0cf21ec421785d71c39029e0168da300c602d46314091802a12f42dc8cca81133334030843918c5015e1f9840500c2318a024c3271c25010e13b85f6805b010c010800d005a369c031807718cd0086006802d01be10d40108043801a00b41e984eb0086060c059404186e20242010c02d12fa0034016831506160f4c27180430082012402b8063004231ac03bc09b06d1008618a830b07a6138c03b8691085e1eb43c880890ac6026c1b4802081370f4c27784eb01960e340aa40899ade1a046f7407781be38546bd8dfb18da128415d858717fa0f3c1c4872080930124031807718c2021c0c24077803e029a02bcd5b1b5636746d684a1057610bc36988e6809336842b180871b51010e006841f0059010607c802d001a0224059402d801a00b42f284bf036100b60218041008600b46fa8e031b4e01246ba82b500c60b5a024c043005a37d4006809b003e012406c8e2a8093380c6d38e2d06220adc762810d00c6088463381fd066a01dc291831e805b00b4021c043001a043c00681b10087003408380491c12367c02180570cd9010e22686d11bda12fc2f081750086381a02bc05704ad0126006810701ba012405c805b030205b408b810282db02e40b680b90165060620881748173003408380dd009203f408180b902ea104408b40b9801a040c00680dd01721dac6fd4103897e176c081417587ea059e23384be824b059c6644107820e0494371808106ae05b4122825f066d05b61d48438824b041c059411781020c2c37182210432045c0758d79045237e208bc3d11d8a35aa083c049001a041c1b48102820f176c062829709d613bc0658553090a11b41aa81cf08f6182425482a705fa0dc42cb831f0b3607ea082c4a10e35040e2b1802081fb15bc02f40f980f2003204dc0dd1d4d0126006809b01f237f46d0844d09e606c402983f501ba1c346f7841109ce384c0248283199503e604d807100190366075800c81370034075809a817337ec15a8d7a813700341d4809b017237f470a8e13199603042de8dee817301ec29b409b801a01e46fe8e151c26026c6b7858d0269026e6d0808706d20412043c0dd0bb6031414b84eb09de0e540654079922605a420184eb0196120c1e4405b91ba36b2021c4110079008663480631b5100360108043001a25f4715400d80423884006809d008610d4716849b1b4e00ec03280630eb233446338ea10b0e10c45fb4043804200341c2802100861b2471540438042380c71082ed1bea00b66d3832911c500860068021005a016c4be804280b7179c25f4043813a099c3688e2509420ea406d84bb1b4a0e3c713869100f2104402b83f5128a18f417283310a5227e2016c00d004200b404e8362805b02747008e25005a389c0218d7300b6021a021c09d071e03bc0d98103013a3804712802d1c4e0e3c07781b3062204946f98239028d00b604e8e0100a600b429e8d72805b02741c780ef0366040c04e8116804300b44be8043013635cc01684351c4e0ea471284bb0942369403c802d008610d471384a10d22104420a83f107ea333c31e80210a5237cc1a082210b6207e42ce8a008137010c016800d1b4a040c15685dd08660c64090809187020b140dd4079820e0892021c02d008625f421a807900ca36b46ce845d1b5501e604883a90171010e016800d008601e407e8cd480f310d466b856319a61774219830b196a13a41a24043805a25f4016800d0086104421a80791c6636ac2748063099a10a203cc49b1e0a05d427184770c821b62021c02d004210d400683f509c6010c04d85dd0ac601e204dc43508660c2c04d8f01079e03642c38365038606a206ccbfd068a2fea04dcd7b068a35e203ccd771c5e38c407c8df680870fd421a8043030218f2010c6b9038e00847e38239013607e419a85330836098c03b80d903ce0352016c02d00f201aa05cc439016501e601680b900f1059e0308c5e8173104c0594079805a003403c8e09199210540b38c5f017235b4184878882cf018466440b98a3a332420a849b01720894110814680f300b4006816705920ea42b18079092610e41648563092624240b6806118d101e616480791bf20ecc6fd4079875201e421c81ca80f303bc030807909b9072e63583b318d9059e016800d02ce072c364836883971b240b6819180c206120b6c38f04d502ce2a780b281fb158c07e4167805a)) (q (ReplayFast.packedGroup 6 0x107c2b38043003600941be8312804b010c00d8025004d01260318cba804f0df40ac40258086006c0128575128a12e2012c0270086006c2b78025128a019430b8089092a357a021c027003615bc77183a90091009e0138043003615941be8cfc8087009c021801b0af625140ac404d803615d411d8f07043e07f418c827d039a02d2024c94500dd009e2b78049004e006c4a28092804b1ae42b780db004a0b3c0a3815702460742024c04300360d342ee836901f1009e0a0801b80ee009c00d802d1e1600b478385e10299006e03b80491c02009c07d8025003635b45f880a91bfa1ffc1344049804e036403b80fb00362f2c0548ccb079e0094657802d047607f4185804d19aa01241238cce8093036403b80a9199603ec0128caf0092009a07dc02700ee0dd401640d9804e01dc016823b01b207f410f831f1152259a026c4a10a121ac2024c02d047607f41858375003605c407d804d17f6012413440fb86a603ea06cc02700ee00b406c802700ee02a42928101102e0ab2080c817005a0dd401288b502e220e2054c02700ee00b4054837481f301942ad40b5898a0352053c6d70a1a1902010c3e7004102460308c90811b169439982f080ef01dc0468091014e03e46e140a7812201dc046802719720f844848dc909360b040308c4c812301dc1ef808d80ca02340138077012201ec081409199d616044848cef09360b043e0408d80ee0d42044cde30ac6374203bc08900ee15dc01383a900c610e42ae4089804e01dc03283a900c210e42c240778152009c1d480770112328421c832e81130ea40328063021101de03b80270752022404685650ace33040488cba811b15bc089806306ea009c1d485650ace158408089090bb6023421c87c4811b009c1d484391842167c613408980c201942b783a906ea15942b385610112023405a81170d92029c0cd8c56816b10e462a408d8e861d2475f8eb70f9e1b9c05a40898ac202342ed8088811b15946ef818b0119045e1d4844d076a17ac0488dd4822701dc01383a90226331403184391851044e1d4806100ca10e462d410988723052083ccbf00c6308203bc077020e15bc7a38582820f15bc031856500ee159c7a3810199ee066c61240778ade019403b802701320ea403080898872314a03bc02700ca15bc1d485670aca3d247a380771ba5009e0138089004e00a404ac0090aa900a606380090a75009e0148095004e159c6788565012233f207ac5db055217ca061c419013a352204ac02908720252059c06119150256014802700c2159c04980911915024e037850081231b242b78561029a05a43a9842b009e0f941a585ff0b1d01be03a81690ea60d2c1ff4029805201bc021858080df01bc014819b0ace01946df406f8052010c2b385708053009c0498567018e00a40218cf4805315ec04f8029012a33ca014c0290af6027c061804319f6024467c806f07221b246588ca90ee633dc1988437016502462bd802902a610440a48221012232ea061c57b018602545e740938126030e04f830705de07ac07a83e3089e0584084805d121e138413240938086009c049856700ca0402049c567005215ec0a4815302f201841fd85650af600a40a9814907da1dcc06180931a9e06ac070c68911c1024e2bd802902a610740a486cd07da0a3c04980651baa1b2405340938d222094049892a8187019462740b388f204ca048c31109d2079202ac0090a2d009e01380550122205c73540918aca37fa02ac027069e02ca013c02700aa024409380b88123000c04f84bd060a049c02b4055804e015406183a7004d01560a4822f013e041c070402780aa009c1a782070012015c2b182431c51022e0048d2a80ab01541a780550122022a087c0610d8d022e01480070826005202ac0c3021e01542b78f470aca022c64b410f80c215bc7a3824e820f0c5c0a54103874603e62ed8f3e81b315d404c40c3902e140205cc0091c3102d61478547090d029e2b2808d8ace374a03bc5651bce146c6ec405b8012388202bc0091c1d01161d28e64801b003470b40359d4210c2017c28f04a5008624583a0801300bc04f85ab0042009c017809f0b5600840048da3013e16ac010806300ee318a017c5ab001200bc01a80570b560114017800900b601941de826a80b7015c2d5802f001236842b183bd1b51015e2d58056808b008c017403b8576127c022803a80af0d3c01740458ece239a017c02d005e014c6f88141001100be0168027001200b470b8e1f1a4e029c705809d08ee368c27480450ac61d6c70d87b10bba25f470e8433061610ba004c02d00ae027c004815f005d015e004805700b6014c046845f060202446f68def1be601f46ce81711ad604c414a409182f60bbc40b815d01e9023602b811300b70024016808d1c16014c02d8df0811b015c016800900a601546f840578012015c04680b91bfa0ee4322408d811a015c00480b9012202d402985a88123104c04840b9869e015a05ac053198d02ce1dc82e8811b117c02b406b80a637ca02bc057005a009a02dc56309f1015e016800903d200be0298df0801300b4004809f1b4600bc04f80b4805f00b4004809f1bfe387c6d18311005e21ec6f8805701ba35c415a8ed100c6088419e4057813e161c061402f805a002404f8027005a002404f8dff00ae37c46d1806b04aa) (ReplayFast.packedGroup 6 0x1d42d085a508e618040ff820d08a61d5c2cb8ebf03aa07d418181a506e20bdc14781891a7e34f469b83b31a1500de0cf8029028e00dc725851b1cb100de0cf80290132051c01b833b026604b201bc19f005200dc0a4cc7b00c636ea01bc44d045a00041d3803708061d4c0b4819f0052146c69b8e4f180204b415c847f1afe0e840bf83e709fe00c20a3c099019e051c2b285671c8638f46388d351c8a36c40ef828f029e11cc1d5846e828f159c71e8e471c8a167c6d841418ace04fe638806119b5033e2b38e4081331b8c470840b0c821b5c28787fd0306033c1f64033806601c409d40338276026427983f511de0844215824d006504ee63a80631b6904ce28d8202825b159472641198806154c1a5804f0cca1242070c36906fe03840c1408f82d206740474101820232dc0308c4a8203018c0b240e99e0e177403b40cb8aca0072053c0a71d11029678e8a0b0275019e06584eb00cd01a60c78069020206dc09b813d016e01a4364821303f207ec0528139020206dc1ab82df026604fc0bb819903b608a4074836f048a04340c685d5056e06bc46d85a307fa180c2cb83eb0e9e32cc03083c481d306dc0808069026e1b24109813303f207ec052835705be04fc0bb81db0462065c01c80e9025a210c2d1858b080e0e6c2478503128e150c0c38119021a039c03183c4816f084c22f80b6826701a40808137026604f6109817703f607e426184c704be0a8c1c14133836e0404034821303f207ec052813303c604e61198138826704040db821303f207ec1ab813300d2029416f8137044204fc0bb819903b601fc1188197007203a409688430b4607542c5840707fa172c1cd8947091e140c2a1811b06e610440de8705035a16dc64280631b8904de10981fb03b6176c06281b1077e12a43458715025904ce3648068826332341768c92822f31fc0318dbe82270f3c07f41099b8602746df41078426029441381f90462065c074847d025903ee3c187b50b6a19742e5881281db018c6e040a585460422034c18f00d2029405ccc3900c63472052c56301f201a4051cc3100c6345a034c18f020206dc03480c70426117c040c1f903f60d5c122825b055501a60348081012b325c0318dd8810303e42b1806d9916018c6e64069842607e408b81b7020202540fd8357048a04fc0cc81db01f203ec034806d05da0a6425282b30102018c05180a508ee185a051c0a31bcd02960808299042607ec0da813f01f2040c1df8beb1aca12a419c83cf035e210c0ea83f7020d02066488bc9193e311423b83cf0a7e126433b811f0ea20294319406d8426040409f80f9190e398c6028477079e05ac03180b880d3084c0fc8117036e040404a81fb06ae091418580fb089a03e419884790102044c149826f1dde1c8c271839d07ea03b4459806900da203a089c10101f2018c2b18dbe810311e410981fb061606640ed80f90202044c149852105da12942b1826f1dde31041598c930e46138c051808107ea05fc22d40fb81f604c464d80631bbd04c608080eb0426076c0fc81fb036208841ab830b063e12a40d781d5037a1c1c75b813100c6371c77c8de68263321c77c8c9e81f703e407d8563024f32340318dce81f7084c08b81db01f203ac0d8856303f60c2c0fc822101f60a4c16181259926048e0318dd481f707ec0fc8357044e040407d804502c636fc26f814f09520ce448085f911a9045e78385d103c1044e2b18c7e820313dc080410f8f720f02080c10f0542040410981db0d26064c07981ef05cd043e10981f903f6083c07e81af03de063207ec29b01fa0cfa084c1ef035d041e1bb873d072d040e0318dd2820308240f6869281fb097c1c140fb98fe03e6201813c81b3109c0b940b99b8e1b246e440b7818e078a02cc0b700b2110c152400b80161bb436b88e903da105c06b40a181f201260248c1c812b08240f682aa80fb043c083406b8b2a094402e405f8b8e14c44b34023813e008a02ac26705a1006e02f801a809b00a46f94043813e01f2014c0fd0035007600e8029199e01342f28042809b013400e8029199e176c021c09f00863332014c01d0036331c029801b003a331c0048cd1009a00a400e8094809b0074135801d001201dc668402992ca02d466a82ed1991007600d8029003a37c400480c71be900a600e804d005202e405a8dff12ca387415b828c809b014c026801d0142031c02a404d80ee0d3c05c801d803a006c026806b1be600b406c80b51c01036601689651c4a0adc3a0810c816b15a44a2406b80d602d406c802c816b006c28340a98ad23b8a035c04d016a01ac0168569128a018406c8c5e812702a4049406b805a01ac06cc5d1066d02d60168965009902065058f1d071501ae1768556809b020400d84d7009a02d400e801b00d502d600d80810afa00b43a2804c8103014c026c02d0102013403084568103174404082190e66168c19c85148153108c2e881450896136c190834710b2019a049c3f502e614a41b6404d80ee00b200ec01d009a01c4016804d011301ec03bc5d100e901ce2ed8f06809b013400ec09f003901be2e38967084622a4125404d809a010c2ed85c0809b010c2ed802d032217440408219081e01ca021cf070059009e6b9809f1ae1006e026801b004e00246684027803614ec00d8008804b00b405c401b8036))) (q (q (ReplayFast.packedGroup 6 0x67c0148dbf00ae0afa006c0090a5e000e00183a7001a1c0c01380dd02ba00be03180571919003601780690006009c06e80090ace3804021800c805f0e9c001815d004e037471f81db01950036054800c8007009c001802f057a016c04e802f08be0282017c09d02ba00f401780a680a702b423083f4805f00bc01380dd00d2014c05ec01d017600b205bcd510d92353a029c053005e00f404e802701ba0e9c176805b0aca02dc3648123026102de0318c9080b7057402bc6e3066e1b5c2dd809880a70e9c276802f007a02740048e670aca149c3648e651e46018c20886d718fd00f6017803d00d2009c06e800900ae014c17683a70211015e054805680a7027402986c9074e1112029c3a71ba900f604e8138805f027401783a71b9900be04e815d004e037400483a71cba030c71e806901a6382c2748311005e1c7c3d880630cbe322c33c88e08077007405d8024804f0e9c01d815d1afa01a401380bf1b29009e01d80271a1a00246c3815d1afa01a46b7828f0232365c38182b7075a1a7c5ed871d0e461e4401e85511b1900f606382ef0f76364201dc027000a000c2b381b300d2086c6ae4027801200ec0ae8053013a00f405b80690ace009a029c03b1b1a117c0328cb0807b362c04f8d88807700ec0ae803d1b1e35f4034830d0bb63c1c02d403d82ba00ec2b381db1ad600b400e8d7300a602f201dc009013a361c00280030076057c6be403b80d2014c1868d970d9213a41888ef31b29002613380db02ba00ec01e8009013a0e9c389805b80c602646204009801200ec1338567074e1a9201ec0090076036c06f8f070bba0b2c04e803b04ce00f41d38712807b002478385dd025a159403281448013076c01d80db001200740968d748077037c01d815900d200f402d80a98176007201ec97d0ace056403480530076037c001816d025a117c05483f107e600c42088f591d063a1473f803d1ced02a601d80df08d204b42b3815900d2014c054803b01b6037c13383a71d061ca47428e7f052200f4603806302d505b61d38567015200ec06f806519e5059615d84a111cd05660ae80df0076076c02683a7066502a601d80df02ba36d40348da5074e122201dc03b013a02a409cc15d074e36c2054c03b013a0574053c3a702b100ee1d3803a80af00246d3403b80d204e42ee8f07013a05b40b2803b09da37546e88dd7093e0aec4738799069a15446e6403b827217741a680570ca202740b681390bba3c1c0ae80a9007639e403180a7043902a603180991925015e034809d02e6015c0548e1482e705b404e84ed1d1e0d2411086e300c608720b6c6c9027105ae13c821c827302741d3816d027225f4745413982d601a41d3816d013a38442768e8d1ba600ec0328e87025a04e20b6c16b00d20e9c04e856502cb059402b416b874e02740ae800300e215940da8dee82cb04b400e416182b236c20afc21b00510576434802882b305640318c7082b3019400586dd0131055e031818f18e1055613982f482a71a2c18d404181b601020a8c567191d053e2b28070829b158c038c36900e100ce04f8032829701fc30440fd805a37c2065c5670099002e0058cdb01fa337c06581450296337428d86c919c5052e06581450016023c66d40cb8016336c07c80ca806b1b240a2400b806a33742b3801d001630640318cb6806b053407e8cdf0d92338c24d8ca508ee11440a58759006a2f320a6c5630289052e2b388c50039051e06a85390375051609c819b184a018c660413984d601a40378ce081fb03f400e818f020103f62b28ce100f6120206bcc6f00c23362049c35704b60912042c1fd0e620b9a03fc4d5091d004603f839905d6101400880d7010900661b8801901b60b14097811b10760452037c21303f206540fd405d835e1a4c07e403f87a600fc02e8288801f01bc130800f03fa0cd402f406f80de003c0f98092801f08fc0078217027207ea02ec5e901e2037c0ad835f00b9050606386d708160864211808c826712a4153412184ce01e202fc96706b6003c0f981450c8e017a064c0c90242085c0cb81fc819307e406481fa807304840fe8039050d04b6483856904fe158208cc06900a503660048df4817b091c4a884ef01b1017e02f8968811f02f404740d380d2382c2768e7c8177090448380bb00fe109c4a8827b002e194a05dc90b084e254412084d30cd616742e440b79afe0d3c6bf84c90176099c05b40bb9afe0ee4260408387e623ac1f8403189ca0fca00dc03100f215e40cf801a80f3026401886c90aca01c663c80631b7100c6038834f0062067c0148e3b00e238dc019851b1c7101c60cf802900620b6a01bcce300c231ea018c19f005200dc018809f0ace0d3c71f4031806e067c01481190066392472a80311ca100ce3a9816900e201ec03c837a8063067c0148099023200dc096856508061d4c0b48c751ca6020c6018031006610ac66f80d30446395c1a5804f01761a4448b88248063100c04183a70ea610440b4833b08fe08b472b83a100020f441f384ff1b0205fc018412d833e0a3c0a8807b1a7104660cf80290132159c067cc7100c636c201bc037069e00dc0cf80290132067c014845f028100de0cf8029006e04647258e590a36033a08cc44d0132067c0a081690ea6244c20185130856138c2a68553069610fc0278119096a) (ReplayFast.packedGroup 6 0x15ca02fc49b0ace08947334051800a0464019875302d20064215402b800a028c01f81b706de0024034828f005600cc289875302d2100c1b3842b0002154c1a5804f087e12d42d085a50c0207fc106859703aa0c0c08781a505f2014437f80a500a901060308c92807f1b24051400d816e021c0068013005700140db806e803315341f4400d8bba01c40418005036e0dbc04c806900f612340068015000e00ac020808503ee16941a3805f02b6128c24284fc801b00140db8099007e00140db836f07fa023c1f8808d0032003404240b7810e028e00281190a6e025e00280690aca159c13580651ba5023e00281190a9a15142a988ef07fa13d41f880f101ee110c068408381060ff41ec4083800a06dc041859d0baa07e40fd83190489022e0028119058a021406a82af04b2050c0144087800a06dc1a7806f8132159c050406b83e601aa006c20d000a01a40db81f7048a1ee4037800c80b3117c01240398c9a165a00fc00500d202a400f8039025e0052004c00500d2022c0db80990012159c0514009800a06dc04c80690116159405c808f0012021c364801300b2146c6a340598ea6023c00480970a2600140db809900d2022c27682ed014a2f5c6878c3b0e12075c03081bd195a08840bf805880130014034808b0ace06dc04c80090a263524618845f016d002600281b70132002461980631a3100260028069036e02640458567069e00546188009016f0184654408f810e00140db8099186a018c68d4087800a01a40458567010e02fc061809f000a01a404584ed1a9235346a98d4f1a820274364831509c63544185842f0f5a07241db809b1951021e05f808701860014034808b09da02dc0658d4d1aa6353c3648d511a2e0304031808f1951032e0658004816f027c16c4087800a01a40458565000a01a404580c3013e0b6400280c3019e01a404581d7036e159c6a780b7010e350404d80991952018461840b781860014034808b0ace02da043c00509da354c0df80c10e0e32a41668165010e3432067cd4d019701a42b3808a81870014034808b09da062a05fc00500d2159404540038006051a054c0031d4d029e0018676813b000c07a4093800606ea047c00305610206001843480f3000c08e4071800610ca037c00306b9017e001835e80bb000c0c340078006001a02dc0031d490146001811a809b000c23640398006045200dc003023d002e0018284800b000c002800b0072014471c8435003601342b2856700e238fc074801280a3001400580390036013409080bb0282040201cc09f0072159c0058057085a033a021c0030bb6121430684d108d900e600d800b003a0b1c07e403787fa174c1a188ee80530fcc0ee81fa8037002c07c818f003600a401b813700e2158c0674037842607ec0fc80f100b900a6002800b031e04ea00dc00301f2001400581b11c7e04f40a64005800a002e0378028800b0014028800b0aca159c038801b1c6a023c3648e370a3638ea00dc00500a215940388567089a25142b481610027000c2ee8435069e100c48980310a9a142c34480830e6e00e2002c003000a004c2b18071128a0a8407985690426041c0fc80930d25004e0c780f9019d001607c8005001638dc71a856300e223143648bff1a66044c71d4005833e03e4002400b8036063c005819f01f2001463980631b65002e00d800b01f2010a005c0370026002a01bc8c50035002e00586c90299002e00d818f001600dc030805a8027000c00d818f1006004c021805f0d92052402d806317c6044c689405b985e044c5e040138006006c0bb801303fe3a9c02d405f80e2158c021405b8006006c401844d0752016c021805f093a05c42b180710d9212ec13386c905c6084c073897680bf2f641e7856300e21b246c280ff1a15016e07c801a8087006c0ab8db0803701442b3805100861134133801b0176050409f4043889a099c00d80bb001601840214051889a007405d80d88087010c133801b033e00a40cd805b12ca146c63d404384ce006c063819f0052066c639402780a20fc2006c003050100260018eaa800b001422f801d0426007400480c703f207ec049800d0d260532006c0c7001a0ee4040400d83f2031c0fd80930616088400684cb035e0a2c06b800b04de018401b83d718fa31dc34880fa801b031c0404009831e0072002c0c701c215b4095813e8007000c226800c80070014034800d013e000c01380248007017c004800d000603bc32b80430a6a01946534043800a01a400180ef0cae010c00e4027801a017c0048567004e1ca403d83da80bf0014034800d013e017c012801d02ce254202fc567004e159402f800500f213b400182b5001a062c6a98d4f016e0c443b585db1e0e018c09a8c3680bf00342b28567004e017a03cc043000a06dc006809f1a32018c02b8c3280bf347403d8d16800b003400281db003a027c012800301de195a002c05f001200141ba801a80bf003400480790aca01cc03840438ace009e0068027074e010a02dc19f0052053a021c043033e00a40b04043851e027c00182b5007a0be40eb84ed00060ad413685650e3a3a6c3c881c10442010c6eb8dd301d6176c6ea8f07020a3742021c06300060ad42b284ed0ed60cd40fe8bc3192a3244185805f0d92054409a8c92807b06dc6e6806300ae322a013c3a70012)) (q (ReplayFast.packedGroup 6 0x145e9876b00c22f1a00bc007000a003c0348da4801f006400b851b001d006e002801705da003a00cc019000e004c6e74019801600140098003002e003c00c82ed1b7d00660038017001e000400280130006399467c814100c204c2001c007000a01a4005801d000602d400c800500d2002c04b801c8033002c00c808100ed0066003800500d2000c00e4017818e0002009c567000a004c007806908be0072009c007000a01a42b380bc801f00040078013002b00543a9840305ba0e7a009c005002613b403b800e8027001c00280690075003e0078007000a01a42b3803a801f00f4002400b800e02ec0004007800a01a4003800b003a0b1c016400b800a04640008089001e00040058569018a0e8a007c5e9001d002e00585db001f3c1c000400b800a002c000800d823201da005c567001600140008565048e30246a783ad1d15002e00080050232003a003c001000a01a4163801d0232027c04480730a01000600280690002016400e4001801a117c00d802b000e004c000800b0762159473a851b1ce1002e000800a802b100c0104001800a006c0038013036e026400a80011dba159c08b4015800a04643448153006100060028119002600642ea85cb002a001c006845f003600ac0db809900d2005c289875302d2100c116847f08020a9420884b5074200040ff83cb0b121844145813302aa0bfc1b8805d014e02bc110801f01da320200fc005036e04441d787430e8e1d243a68ebf035a1b843ae82cd1e2a06942db81d71ce639bc5ee816f070d005e0038013001a117c00d802b0a0a005c2ce83f107e6104427183ef1e0a147a00bc0050232004c00c8015000e06dc04c81630012003400d802b03f2169c26f823d080e0de42548227019a123c16f83f50736162c03c80e30ace068c0d0804512c5005600281190026003422f801b0056001c49883f512261044282801503f208842b38e5d1cc2017c72f4015800a04642a5803102a624c4489859d0a96192400a80170c1618442af807f0b1d005e002806905fa04ca00ac5910b2e157c0a54013800e0014006811900d2004c2ed809d09de019c32484850086182402684a902660bf426784df0b36165a009c0330017001c00d83a2800f001400681b70132004c001809b0ace159401f400380260034064837907020dc40028119000e17744a2829d0126000c00582fb0d1211ec018848f00fe166401c400b86f20e0408782fd0015001e009800d000a117c0158119000e0fd420880690aca159c189850103e23a2c7918dd2800f00340028119000e005431e84ab0a56016c0134015800a0464003893103fa0c2c2718013001a03241bc837108be00ac0db809900d2109425a803701520054097808b014d001e00281b70132003422f802b0026005c27180c900d2007c03880290abe0fc405588b3000e01ac00a401f80260034064837906e200140db809902320c2c02980370116007a01bc565000a00ac08c80690ace0c4c1b581f1061a070c745402983f601c42ce855f06f20dc42c980e50b1d005e002811900d200a40fe8017002a001c01b80ab07d6150c31e401780b6011c00b8005023215940fe84e300a602c420885671d1639ec7828e80805303241bc8371000a046400c893107d6005c02d8047009601042a0840709fe00a40fb80af0a66022c32a4041926213d4066855880270034002845f005606dc04c81190066244c3a984030026138c20880750aca025402083a10afe15840248ddf1e0a379a024c0631e523c1464d40419226001408c82f28057006c00281b701321b244be8565190e018c6e3401b803603ac004800d0036159c00281b70132159401586c9007f040c648402b851e001422f85650c26099c0db80990232144c3a98403045a104420d8001054a1b24014802b0ad607fc24b8e911d2e075c17c81a5056a1bf4253810b02fe04a2015c7530822100c289828f0aca117c00281b70132046403a80290b9607fc01580a50dfe1e0435581a503ae06e42db8c128057159404a401b8ace00140db8099003600cc0928009051e00ac00282b704da1c7474d803304ce06dc04c811900d207040868221042e07f40b1831f007e0dc43dc835902661d7a01fc005023201a418f8dd706e222a43dc8691026626a2015c033000a06dc04c8c8f00c6374200dc0050012003422f81b701320a3c00285650056144c3a9841100360adc1d6826d0e3a3a8401f82ed178a018c5f3403f8806303c605847f0c320eba00dc22d0002100c0b487530a26001408c82670aca06dc01f8e99182211fc0eb83a105f213fc159805502fe006a01fc28f007e32640318dda807f1d4c208891309c6144c00282991e06029424c86ff0e461aac13782b3061607ec0fe81ff015a069400d840880570494093800505da01b2006c005036e0264006802b069e01bc015803f0d92159c02085650289010600281b701320d3c2b28090807f0024002802b069e06dc04c8567051e00fc38e8e9b0082012444f8061191d01060208cf8807f1a7c092402b801a002401f80a3005601442b38005009e33c467f8513075a2f42027c28f000a06dc04c80b30a26013c60683ad1d25013e3a98169080610ac21f8441009e16842d2860103fe165c0ea83bb0dc9014600281b7013232040308ce8805700340158051000a06dc04c806f8ace) (ReplayFast.packedGroup 3 0x7000a01a4000801d023202ec01180248003002c0008013000a06dc02b80a08003003400180090a26002c2b28001003600440328063006a309a001c00f00160024001806500c6066c60d400f801600240018013061d0036003800d001601f2006c19b000e00240098005036e00ba004c00f0aca00240098dd300120004006800480131b24004400f800a01a4005801c8013001c002800909da0064001801500010026004800500d236aa004c0070006003c6e18019002e007c0038009000a13b400180159e0e00542f5401f800a005c15b800f00320eb40058513000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29841 : (runProg 6 (evenMask 217) (s29841,get4 s29841 0) p29841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h74 h77 h85 h101 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s29841 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4783,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1116 u21 21),Z5859,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u101 Z1955 101),Z6809,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2984,Z7515,Z2984,Z2984⟩⟩,⟨⟨Z290,Z4984,Z290,Z290⟩,⟨(R Z1301 u81 81),Z6100,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2162,Z6983,Z2162,Z2162⟩,⟨(R Z3182 u54 54),Z7751,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z541,Z5192,Z541,Z541⟩,⟨(R u96 Z1452 96),(R Z6310 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2361 48),Z7144,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3498⟩,⟨⟨Z768,Z5511,Z768,Z768⟩,⟨(R u96 Z1652 96),Z6556,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 Z2661 116),Z7325,(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z5964 u74 74),Z1148,Z1148⟩,⟨(R u101 Z2016 101),Z6894,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7548,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z320,Z5062,Z320,Z320⟩,⟨Z1342,Z6158,Z1342,Z1342⟩,⟨Z2209,(R (R Z7038 u74 74) u77 77),Z2209,Z2209⟩,Z3261⟩,⟨⟨Z565,Z5237,Z565,Z565⟩,⟨(R u32 Z1520 32),Z6358,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2409 48),(R Z7202 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3559⟩,⟨⟨(R u50 Z896 50),Z5585,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6644,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7401 u77 77),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3860⟩⟩,⟨⟨⟨Z177,Z4881,Z177,Z177⟩,⟨(R u85 Z1190 85),Z6018,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 Z2064 112),Z6922,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3077 u52 52),Z7593,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z365,Z5095,Z365,Z365⟩,⟨Z1385,(R Z6198 u74 74),Z1385,Z1385⟩,⟨(R u48 Z2248 48),(R Z7079 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3328⟩,⟨⟨(R u5 Z626 5),Z5285,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1559 96),Z6408,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2472 112),(R Z7238 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3641⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5697,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1812 u97 97),Z6718,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2833,(R Z7435 u77 77),Z2833,Z2833⟩,Z3880⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4926,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1238 96),Z6052,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2121,Z6949,Z2121,Z2121⟩,⟨(R (R Z3131 u53 53) u57 57),Z7693,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5141,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1409,Z6252,Z1409,Z1409⟩,⟨Z2292,Z7104,Z2292,Z2292⟩,Z3427⟩,⟨⟨Z697,Z5342,Z697,Z697⟩,⟨(R u96 Z1605 96),Z6496,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R Z7298 u77 77),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3706⟩,⟨⟨Z1018,Z5749,Z1018,Z1018⟩,⟨(R u116 Z1852 116),(R Z6779 u77 77),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2933 113),(R Z7472 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1122 85),Z5868,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1959 101),Z6845,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R Z2993 u114 114),Z7521,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z295 u69 69),Z5001,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1306 u81 81),(R Z6110 u77 77),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2170,Z6990,Z2170,Z2170⟩,⟨(R u118 Z3201 118),Z7764,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z548,Z5203,Z548,Z548⟩,⟨Z1463,(R Z6322 u77 77),Z1463,Z1463⟩,⟨Z2373,(R Z7174 u74 74),Z2373,Z2373⟩,Z3505⟩,⟨⟨(R Z774 u77 77),Z5529,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1656 96),Z6566,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 Z2671 116),Z7344,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4843,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1166,Z5974,Z1166,Z1166⟩,⟨Z2022,Z6900,Z2022,Z2022⟩,⟨Z3032,Z7561,Z3032,Z3032⟩⟩,⟨⟨Z336,Z5067,Z336,Z336⟩,⟨Z1355,Z6168,Z1355,Z1355⟩,⟨Z2226,(R Z7043 u74 74),Z2226,Z2226⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z588,Z5242,Z588,Z588⟩,⟨(R u32 Z1531 32),Z6368,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2430 112),(R Z7208 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3572⟩,⟨⟨Z921,Z5597,Z921,Z921⟩,⟨Z1765,Z6652,Z1765,Z1765⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7408 u77 77),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3864⟩⟩,⟨⟨⟨Z181,Z4904,Z181,Z181⟩,⟨(R u32 Z1206 32),Z6026,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2074 112),(R Z6932 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z3092 116),Z7598,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z377,Z5108,Z377,Z377⟩,⟨Z1395,(R Z6218 u74 74),Z1395,Z1395⟩,⟨(R u48 Z2260 48),Z7084,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3337⟩,⟨⟨(R u5 Z633 5),Z5291,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1575 32),Z6416,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2476 112),(R Z7248 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3647⟩,⟨⟨Z979,Z5706,Z979,Z979⟩,⟨(R Z1817 u97 97),Z6728,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2837 u117 117),(R Z7442 u77 77),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z4733⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4932,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1255,Z6064,Z1255,Z1255⟩,⟨(R Z2130 u97 97),Z6956,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3144,Z7701,Z3144,Z3144⟩⟩,⟨⟨Z478,Z5146,Z478,Z478⟩,⟨(R u32 Z1420 32),Z6266,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2314,Z7119,Z2314,Z2314⟩,Z3434⟩,⟨⟨(R Z723 u74 74),Z5363,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1629 32),Z6508,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7306 u77 77),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3742⟩,⟨⟨(R u116 Z1024 116),Z5788,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1860 116),(R Z6786 u77 77),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2939 113),(R Z7487 u77 77),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1127 85),Z5872,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1977,Z6867,Z1977,Z1977⟩,⟨(R Z2998 u114 114),Z7528,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z300,Z5016,Z300,Z300⟩,⟨Z1316,Z6120,Z1316,Z1316⟩,⟨(R Z2185 u74 74),Z6998,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3222,Z7779,Z3222,Z3222⟩⟩,⟨⟨Z557,Z5227,Z557,Z557⟩,⟨Z1485,(R Z6338 u77 77),Z1485,Z1485⟩,⟨(R u112 Z2378 112),(R (R Z7188 u74 74) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3514⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5563,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u50 Z1724 50),Z6588,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7358,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3852⟩⟩,⟨⟨⟨Z159,Z4859,Z159,Z159⟩,⟨(R u85 Z1177 85),Z5988,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2039 48),(R Z6907 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3047,Z7565,Z3047,Z3047⟩⟩,⟨⟨(R Z348 u69 69),Z5071,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1359 u74 74),(R (R Z6176 u74 74) u77 77),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2233,Z7058,Z2233,Z2233⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z600,Z5259,Z600,Z600⟩,⟨(R u32 Z1535 32),Z6388,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2435 112),(R Z7214 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3615⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5649,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6700,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2797,(R Z7413 u77 77),Z2797,Z2797⟩,Z3869⟩⟩,⟨⟨⟨Z186,Z4909,Z186,Z186⟩,⟨(R u32 Z1216 32),(R Z6036 u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6937 u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3105,Z7614,Z3105,Z3105⟩⟩,⟨⟨Z386,Z5120,Z386,Z386⟩,⟨Z1401,(R Z6226 u74 74),Z1401,Z1401⟩,⟨(R u112 Z2274 112),Z7091,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3352⟩,⟨⟨Z677,Z5304,Z677,Z677⟩,⟨(R u32 Z1579 32),Z6436,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2480 112),(R Z7255 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3658⟩,⟨⟨(R Z986 u81 81),Z5723,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1825,Z6739,Z1825,Z1825⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z7449 u77 77),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z4743⟩⟩,⟨⟨⟨Z261,Z4946,Z261,Z261⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6076,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2135 u97 97),Z6961,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3153 u117 117),Z7715,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z518,Z5160,Z518,Z518⟩,⟨(R u32 Z1431 32),Z6286,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u101 Z2335 101),Z7128,(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3452⟩,⟨⟨Z737,Z5416,Z737,Z737⟩,⟨(R u96 Z1644 96),Z6526,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2612 113),Z7311,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3761⟩,⟨⟨(R u116 Z1031 116),Z5827,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6795,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2958,Z7492,Z2958,Z2958⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5956,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u101 Z2006 101),Z6888,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z3009,Z7535,Z3009,Z3009⟩⟩,⟨⟨Z309,Z5057,Z309,Z309⟩,⟨Z1333,Z6134,Z1333,Z1333⟩,⟨Z2189,Z7007,Z2189,Z2189⟩,⟨Z3235,Z7830,Z3235,Z3235⟩⟩,⟨⟨Z561,Z5233,Z561,Z561⟩,⟨(R u85 Z1503 85),(R Z6346 u77 77),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2403 48),(R (R Z7193 u74 74) u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3540⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5574,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1749,Z6596,Z1749,Z1749⟩,⟨(R u118 Z2774 118),Z7380,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3856⟩⟩,⟨⟨⟨Z173,Z4863,Z173,Z173⟩,⟨(R u85 Z1186 85),Z5996,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2048 48),(R Z6914 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3051,Z7581,Z3051,Z3051⟩⟩,⟨⟨Z353,Z5083,Z353,Z353⟩,⟨Z1376,(R Z6184 u74 74),Z1376,Z1376⟩,⟨Z2238,(R Z7071 u77 77),Z2238,Z2238⟩,Z3320⟩,⟨⟨(R Z617 u74 74),Z5265,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1549 96),Z6396,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2458 48),(R Z7220 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3619⟩,⟨⟨Z941,Z5684,Z941,Z941⟩,⟨Z1800,Z6708,Z1800,Z1800⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7420 u77 77),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3874⟩⟩,⟨⟨⟨Z190,Z4916,Z190,Z190⟩,⟨(R u96 Z1229 96),(R Z6044 u77 77),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2113,(R Z6944 u77 77),Z2113,Z2113⟩,⟨Z3121,Z7628,Z3121,Z3121⟩⟩,⟨⟨Z405,Z5132,Z405,Z405⟩,⟨Z1405,Z6240,Z1405,Z1405⟩,⟨(R u112 Z2281 112),Z7096,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3412⟩,⟨⟨Z681,Z5312,Z681,Z681⟩,⟨(R u96 Z1601 96),Z6444,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2484 112),(R Z7275 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3699⟩,⟨⟨Z995,Z5743,Z995,Z995⟩,⟨Z1845,Z6766,Z1845,Z1845⟩,⟨(R u113 Z2924 113),(R Z7458 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4750⟩⟩,⟨⟨⟨Z286,Z4971,Z286,Z286⟩,⟨Z1290,Z6092,Z1290,Z1290⟩,⟨Z2146,Z6968,Z2146,Z2146⟩,⟨Z3158,Z7737,Z3158,Z3158⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5184,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),(R Z6298 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2350 48),Z7135,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3467⟩,⟨⟨Z742,Z5459,Z742,Z742⟩,⟨(R u96 Z1648 96),Z6536,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2616 113),Z7318,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3820⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5842,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1948 u37 37) u54 54),Z6803,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u50 Z2964 50),Z7499,(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4785,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5862,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u118 (R u101 Z1956 101) 118),Z6811,(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨Z2985,Z7518,Z2985,Z2985⟩⟩,⟨⟨Z291,Z4985,Z291,Z291⟩,⟨(R Z1302 u81 81),(R Z6102 u74 74),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2164,Z6985,Z2164,Z2164⟩,⟨(R Z3184 u54 54),Z7752,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z542,Z5194,Z542,Z542⟩,⟨(R u96 Z1456 96),(R Z6312 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2362 48),Z7170,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3500⟩,⟨⟨(R Z771 u77 77),Z5513,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1653 96),Z6558,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 Z2662 116),Z7329,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4831,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,Z5966,Z1154,Z1154⟩,⟨(R u101 Z2017 101),Z6897,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7549,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z332,Z5063,Z332,Z332⟩,⟨Z1348,Z6162,Z1348,Z1348⟩,⟨Z2219,(R Z7039 u74 74),Z2219,Z2219⟩,Z3262⟩,⟨⟨Z567,Z5239,Z567,Z567⟩,⟨(R u32 Z1521 32),Z6362,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2411 48),(R Z7204 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3560⟩,⟨⟨(R u50 Z901 50),Z5586,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6646,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7402 u77 77),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3861⟩⟩,⟨⟨⟨Z178,Z4882,Z178,Z178⟩,⟨Z1191,Z6020,Z1191,Z1191⟩,⟨(R u112 Z2065 112),Z6925,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3078 u52 52),Z7594,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z366,Z5097,Z366,Z366⟩,⟨Z1388,(R Z6200 u74 74),Z1388,Z1388⟩,⟨(R u48 Z2254 48),(R Z7080 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3331⟩,⟨⟨(R u5 Z627 5),Z5286,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1560 96),Z6410,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2473 112),(R Z7241 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3642⟩,⟨⟨Z967,Z5702,Z967,Z967⟩,⟨(R Z1813 u97 97),Z6721,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2834 u117 117),(R Z7437 u77 77),(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4927,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1241 96),Z6058,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2122,Z6950,Z2122,Z2122⟩,⟨Z3138,Z7694,Z3138,Z3138⟩⟩,⟨⟨Z471,Z5143,Z471,Z471⟩,⟨Z1410,Z6254,Z1410,Z1410⟩,⟨Z2295,Z7105,Z2295,Z2295⟩,Z3428⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5351,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1606 96),Z6498,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7303 u77 77),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3708⟩,⟨⟨(R u116 Z1019 116),Z5751,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1854 116),(R Z6780 u77 77),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2934 113),(R Z7483 u77 77),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4796,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1124 85),Z5869,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z6849,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R Z2994 u114 114),Z7522,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z296 u69 69),Z5007,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1307,Z6114,Z1307,Z1307⟩,⟨Z2176,Z6992,Z2176,Z2176⟩,⟨(R u118 Z3202 118),Z7766,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z550,Z5211,Z550,Z550⟩,⟨Z1466,(R Z6324 u77 77),Z1466,Z1466⟩,⟨(R u112 Z2375 112),(R Z7175 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3506⟩,⟨⟨Z775,Z5534,Z775,Z775⟩,⟨(R u96 Z1657 96),Z6568,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2672 116),Z7346,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3830⟩⟩,⟨⟨⟨Z139,Z4848,Z139,Z139⟩,⟨Z1167,Z5978,Z1167,Z1167⟩,⟨Z2028,(R (R Z6902 u74 74) u77 77),Z2028,Z2028⟩,⟨Z3035,Z7562,Z3035,Z3035⟩⟩,⟨⟨Z345,Z5068,Z345,Z345⟩,⟨(R Z1356 u74 74),(R Z6170 u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2229,(R Z7050 u74 74),Z2229,Z2229⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z590,Z5246,Z590,Z590⟩,⟨(R u32 Z1532 32),Z6374,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2431 112),(R Z7211 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3579⟩,⟨⟨Z923,Z5601,Z923,Z923⟩,⟨Z1770,Z6690,Z1770,Z1770⟩,⟨Z2787,(R Z7409 u77 77),Z2787,Z2787⟩,Z3866⟩⟩,⟨⟨⟨Z182,Z4905,Z182,Z182⟩,⟨(R u32 Z1209 32),Z6030,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),(R Z6933 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3094,Z7601,Z3094,Z3094⟩⟩,⟨⟨Z378,Z5115,Z378,Z378⟩,⟨Z1396,(R Z6220 u74 74),Z1396,Z1396⟩,⟨(R u48 Z2261 48),Z7085,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3339⟩,⟨⟨Z634,Z5292,Z634,Z634⟩,⟨(R u32 Z1576 32),Z6422,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2477 112),(R Z7250 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3649⟩,⟨⟨(R Z983 u81 81),Z5707,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1818,Z6734,Z1818,Z1818⟩,⟨Z2840,(R Z7443 u77 77),Z2840,Z2840⟩,Z4734⟩⟩,⟨⟨⟨(R u5 Z251 5),Z4941,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z6066,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2131 u97 97),Z6957,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3147,Z7702,Z3147,Z3147⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5147,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z6280,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u101 Z2326 101),Z7121,(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3436⟩,⟨⟨Z724,Z5368,Z724,Z724⟩,⟨(R u32 Z1636 32),Z6520,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7307,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3756⟩,⟨⟨(R u116 Z1025 116),Z5816,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1866,(R Z6790 u77 77),Z1866,Z1866⟩,⟨Z2942,(R Z7488 u77 77),Z2942,Z2942⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4819,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5938,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1984,Z6878,Z1984,Z1984⟩,⟨Z2999,Z7529,Z2999,Z2999⟩⟩,⟨⟨(R u5 Z302 5),Z5046,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1317,Z6128,Z1317,Z1317⟩,⟨(R Z2186 u74 74),Z6999,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3223,Z7792,Z3223,Z3223⟩⟩,⟨⟨Z558,Z5228,Z558,Z558⟩,⟨(R Z1490 u21 21),(R Z6340 u77 77),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2385 112),(R (R Z7189 u74 74) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3515⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5564,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u50 Z1726 50),Z6590,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7359,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3853⟩⟩,⟨⟨⟨Z160,Z4860,Z160,Z160⟩,⟨(R u85 Z1178 85),Z5990,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2044 48),(R Z6908 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3048,Z7566,Z3048,Z3048⟩⟩,⟨⟨(R Z349 u69 69),Z5072,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1360,(R Z6178 u74 74),Z1360,Z1360⟩,⟨Z2235,Z7066,Z2235,Z2235⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z613 u74 74),Z5261,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1546 96),Z6390,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2436 112),(R Z7216 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3616⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5652,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6702,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2807,(R Z7414 u77 77),Z2807,Z2807⟩,Z3870⟩⟩,⟨⟨⟨Z187,Z4910,Z187,Z187⟩,⟨(R u32 Z1218 32),Z6038,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6939 u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3108,Z7615,Z3108,Z3108⟩⟩,⟨⟨Z401,Z5122,Z401,Z401⟩,⟨Z1402,(R Z6230 u74 74),Z1402,Z1402⟩,⟨(R u112 Z2275 112),Z7092,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3394⟩,⟨⟨Z678,Z5305,Z678,Z678⟩,⟨(R u32 Z1582 32),Z6438,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2481 112),(R Z7256 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3660⟩,⟨⟨(R Z988 u81 81),Z5732,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1827,Z6741,Z1827,Z1827⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z7450 u77 77),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,Z4744⟩⟩,⟨⟨⟨Z262,Z4947,Z262,Z262⟩,⟨Z1281,Z6086,Z1281,Z1281⟩,⟨Z2136,Z6962,Z2136,Z2136⟩,⟨(R Z3155 u117 117),Z7728,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z519,Z5172,Z519,Z519⟩,⟨(R u32 Z1432 32),Z6288,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u101 Z2338 101),Z7130,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3456⟩,⟨⟨Z738,Z5417,Z738,Z738⟩,⟨(R u96 Z1645 96),Z6528,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2613 113),Z7313,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3762⟩,⟨⟨(R u116 Z1035 116),Z5834,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6796,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2959,Z7494,Z2959,Z2959⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4824,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u118 Z1137 118),Z5958,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u101 Z2007 101),Z6890,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3018,Z7536,Z3018,Z3018⟩⟩,⟨⟨Z310,Z5058,Z310,Z310⟩,⟨Z1335,Z6136,Z1335,Z1335⟩,⟨Z2203,Z7019,Z2203,Z2203⟩,Z3258⟩,⟨⟨Z562,Z5234,Z562,Z562⟩,⟨(R u85 Z1507 85),(R Z6348 u77 77),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2404 48),(R (R Z7195 u74 74) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3553⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5576,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1751,Z6600,Z1751,Z1751⟩,⟨(R u118 Z2775 118),Z7381,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3857⟩⟩,⟨⟨⟨Z174,Z4876,Z174,Z174⟩,⟨(R u85 Z1187 85),Z6002,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u48 Z2050 48),(R Z6915 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3052,Z7586,Z3052,Z3052⟩⟩,⟨⟨Z354,Z5087,Z354,Z354⟩,⟨Z1380,(R Z6190 u74 74),Z1380,Z1380⟩,⟨Z2239,(R Z7072 u77 77),Z2239,Z2239⟩,Z3322⟩,⟨⟨(R u5 Z620 5),Z5266,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1556 96),Z6398,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2462 48),(R Z7224 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3620⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5687,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1808,Z6712,Z1808,Z1808⟩,⟨Z2823,(R Z7421 u77 77),Z2823,Z2823⟩,Z3875⟩⟩,⟨⟨⟨Z191,Z4921,Z191,Z191⟩,⟨(R u96 Z1232 96),Z6046,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2115,(R Z6945 u77 77),Z2115,Z2115⟩,⟨(R (R Z3126 u53 53) u57 57),Z7630,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u65 Z446 65),Z5134,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,Z6242,Z1406,Z1406⟩,⟨(R u112 Z2285 112),Z7097,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3418⟩,⟨⟨Z689,Z5332,Z689,Z689⟩,⟨(R u96 Z1602 96),Z6446,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2485 112),(R Z7293 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3701⟩,⟨⟨Z997,Z5744,Z997,Z997⟩,⟨Z1846,Z6769,Z1846,Z1846⟩,⟨(R u113 Z2927 113),(R Z7459 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4751⟩⟩,⟨⟨⟨Z287,Z4972,Z287,Z287⟩,⟨Z1292,Z6094,Z1292,Z1292⟩,⟨Z2155,Z6969,Z2155,Z2155⟩,⟨(R Z3179 u54 54),Z7738,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5185,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),(R Z6300 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2351 48),Z7136,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3488⟩,⟨⟨Z748,Z5501,Z748,Z748⟩,⟨(R u96 Z1649 96),Z6542,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2617 113),Z7319,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3821⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5849,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u101 Z1951 101),Z6804,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2965,Z7500,Z2965,Z2965⟩,Z4780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1120 u21 21) u54 54),Z5865,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u101 Z1957 101),Z6836,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2988,Z7519,Z2988,Z2988⟩⟩,⟨⟨Z293,Z4992,Z293,Z293⟩,⟨(R Z1304 u81 81),(R Z6104 u74 74),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2165,Z6988,Z2165,Z2165⟩,⟨(R u118 Z3189 118),Z7753,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z545,Z5198,Z545,Z545⟩,⟨(R u96 Z1457 96),(R Z6314 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2363 48),Z7172,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3501⟩,⟨⟨(R Z772 u77 77),Z5524,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1654 96),Z6560,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 Z2663 116),Z7330,(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4837,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1155,Z5968,Z1155,Z1155⟩,⟨(R u101 Z2018 101),Z6898,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3026,Z7550,Z3026,Z3026⟩⟩,⟨⟨Z333,Z5064,Z333,Z333⟩,⟨Z1351,Z6164,Z1351,Z1351⟩,⟨Z2223,(R Z7040 u74 74),Z2223,Z2223⟩,Z3264⟩,⟨⟨Z568,Z5240,Z568,Z568⟩,⟨(R u32 Z1522 32),Z6364,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2428 112),(R Z7205 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3561⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5591,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1762 u97 97) u114 114),Z6648,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7404 u77 77),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3862⟩⟩,⟨⟨⟨Z179,Z4900,Z179,Z179⟩,⟨Z1199,Z6022,Z1199,Z1199⟩,⟨(R u112 Z2067 112),Z6929,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u116 Z3080 116),Z7595,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z374,Z5100,Z374,Z374⟩,⟨Z1389,(R Z6206 u74 74),Z1389,Z1389⟩,⟨(R u48 Z2255 48),(R Z7081 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3333⟩,⟨⟨Z628,Z5288,Z628,Z628⟩,⟨(R u32 Z1573 32),Z6412,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2474 112),(R Z7245 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3644⟩,⟨⟨Z968,Z5704,Z968,Z968⟩,⟨(R Z1814 u97 97),Z6722,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2835 u117 117),(R Z7440 u77 77),(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4929,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1247 96),Z6060,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2125,Z6952,Z2125,Z2125⟩,⟨Z3141,Z7695,Z3141,Z3141⟩⟩,⟨⟨Z472,Z5144,Z472,Z472⟩,⟨Z1411,Z6258,Z1411,Z1411⟩,⟨Z2305,Z7106,Z2305,Z2305⟩,Z3430⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5353,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1607 96),Z6500,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7304 u77 77),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3710⟩,⟨⟨(R u116 Z1022 116),Z5752,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1856 116),(R Z6782 u77 77),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2936 113),(R Z7484 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4797,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5870,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u118 Z1969 118),Z6852,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2996 u114 114),Z7524,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z297 u69 69),Z5014,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1313,Z6116,Z1313,Z1313⟩,⟨Z2179,Z6994,Z2179,Z2179⟩,⟨Z3207,Z7767,Z3207,Z3207⟩⟩,⟨⟨Z551,Z5217,Z551,Z551⟩,⟨Z1476,(R Z6334 u77 77),Z1476,Z1476⟩,⟨(R u112 Z2376 112),(R Z7178 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3510⟩,⟨⟨Z777,Z5559,Z777,Z777⟩,⟨(R u96 Z1658 96),Z6574,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2674 116),Z7353,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3831⟩⟩,⟨⟨⟨Z141,Z4849,Z141,Z141⟩,⟨(R Z1172 u21 21),Z5980,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2035 48),(R Z6903 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3041,Z7563,Z3041,Z3041⟩⟩,⟨⟨Z346,Z5069,Z346,Z346⟩,⟨(R Z1357 u74 74),(R Z6172 u74 74),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2230,(R Z7051 u74 74),Z2230,Z2230⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z591,Z5252,Z591,Z591⟩,⟨(R u32 Z1533 32),Z6376,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2432 112),(R Z7212 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3595⟩,⟨⟨Z926,Z5603,Z926,Z926⟩,⟨(R (R Z1786 u33 33) u51 51),Z6692,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2795,(R Z7410 u77 77),Z2795,Z2795⟩,Z3867⟩⟩,⟨⟨⟨Z184,Z4906,Z184,Z184⟩,⟨(R u32 Z1210 32),Z6032,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2083,(R Z6935 u77 77),Z2083,Z2083⟩,⟨(R u116 Z3098 116),Z7602,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z379,Z5116,Z379,Z379⟩,⟨Z1398,(R Z6222 u74 74),Z1398,Z1398⟩,⟨(R u112 Z2269 112),Z7086,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3341⟩,⟨⟨(R u5 Z638 5),Z5302,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1577 32),Z6424,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2478 112),(R Z7253 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3651⟩,⟨⟨(R Z984 u81 81),Z5712,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1820,Z6735,Z1820,Z1820⟩,⟨(R Z2865 u52 52),(R Z7444 u77 77),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4740⟩⟩,⟨⟨⟨(R u5 Z255 5),Z4942,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6068,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2133 u97 97),Z6958,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3150,Z7703,Z3150,Z3150⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5148,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z6282,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u101 Z2329 101),Z7125,(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3437⟩,⟨⟨Z735,Z5375,Z735,Z735⟩,⟨(R u32 Z1642 32),Z6522,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7309,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3759⟩,⟨⟨(R u116 Z1028 116),Z5824,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1899 101),(R Z6791 u77 77),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2946,Z7490,Z2946,Z2946⟩,Z4770⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4820,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1129 85),Z5943,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1996,(R Z6884 u74 74),Z1996,Z1996⟩,⟨Z3005,Z7530,Z3005,Z3005⟩⟩,⟨⟨(R u5 Z303 5),Z5053,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨Z1327,Z6130,Z1327,Z1327⟩,⟨(R Z2187 u74 74),Z7000,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3228,Z7794,Z3228,Z3228⟩⟩,⟨⟨Z559,Z5231,Z559,Z559⟩,⟨(R u85 Z1497 85),(R Z6342 u77 77),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2388 112),(R (R Z7191 u74 74) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3528⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5565,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u50 Z1729 50),Z6592,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7360,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3854⟩⟩,⟨⟨⟨Z161,Z4861,Z161,Z161⟩,⟨Z1181,Z5992,Z1181,Z1181⟩,⟨(R u48 Z2045 48),(R Z6910 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3049,Z7578,Z3049,Z3049⟩⟩,⟨⟨(R Z350 u69 69),Z5077,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1374,(R Z6180 u74 74),Z1374,Z1374⟩,⟨Z2236,(R Z7068 u77 77),Z2236,Z2236⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z614 u74 74),Z5263,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1547 96),Z6392,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2437 112),(R Z7217 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3617⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5658,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1796,Z6704,Z1796,Z1796⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7416 u77 77),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3872⟩⟩,⟨⟨⟨Z188,Z4911,Z188,Z188⟩,⟨(R u32 Z1219 32),Z6040,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6942 u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3109,Z7616,Z3109,Z3109⟩⟩,⟨⟨Z403,Z5126,Z403,Z403⟩,⟨Z1403,(R Z6234 u77 77),Z1403,Z1403⟩,⟨(R u112 Z2279 112),Z7093,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3397⟩,⟨⟨Z679,Z5306,Z679,Z679⟩,⟨(R u96 Z1599 96),Z6440,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2482 112),(R Z7258 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3672⟩,⟨⟨Z989,Z5733,Z989,Z989⟩,⟨(R Z1843 u52 52),(R Z6754 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z7451 u77 77),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z4745⟩⟩,⟨⟨⟨Z263,Z4953,Z263,Z263⟩,⟨Z1283,Z6088,Z1283,Z1283⟩,⟨Z2144,Z6964,Z2144,Z2144⟩,⟨(R Z3156 u117 117),Z7730,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z522,Z5173,Z522,Z522⟩,⟨(R u96 Z1440 96),(R Z6294 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2344 u77 77),Z7133,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3462⟩,⟨⟨Z739,Z5436,Z739,Z739⟩,⟨(R u96 Z1646 96),Z6532,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2614 113),Z7316,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3763⟩,⟨⟨Z1036,Z5836,Z1036,Z1036⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6799,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u50 Z2961 50),Z7497,(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4825,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 Z1140 118),Z5960,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u101 Z2014 101),Z6891,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7537,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u5 Z314 5),Z5059,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1337,Z6142,Z1337,Z1337⟩,⟨Z2204,Z7020,Z2204,Z2204⟩,Z3259⟩,⟨⟨Z563,Z5235,Z563,Z563⟩,⟨(R u85 Z1510 85),Z6350,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2405 48),(R (R Z7199 u74 74) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3555⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5583,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1753,Z6640,Z1753,Z1753⟩,⟨(R u118 Z2776 118),(R Z7398 u77 77),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3858⟩⟩,⟨⟨⟨Z175,Z4877,Z175,Z175⟩,⟨(R u85 Z1188 85),Z6014,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2058 112),Z6918,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3074 u52 52),Z7588,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z356,Z5089,Z356,Z356⟩,⟨Z1381,(R Z6194 u74 74),Z1381,Z1381⟩,⟨Z2240,(R Z7073 u77 77),Z2240,Z2240⟩,Z3324⟩,⟨⟨Z621,Z5267,Z621,Z621⟩,⟨(R u96 Z1557 96),Z6400,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2465 48),(R Z7225 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3633⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5692,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1809,Z6713,Z1809,Z1809⟩,⟨Z2831,(R Z7422 u77 77),Z2831,Z2831⟩,Z3877⟩⟩,⟨⟨⟨Z192,Z4924,Z192,Z192⟩,⟨(R u96 Z1235 96),Z6048,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2116,Z6946,Z2116,Z2116⟩,⟨(R (R Z3127 u53 53) u57 57),Z7688,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z5137,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z6244,Z1407,Z1407⟩,⟨(R u112 Z2286 112),Z7098,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3420⟩,⟨⟨Z694,Z5333,Z694,Z694⟩,⟨(R u96 Z1603 96),Z6448,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2487 112),(R Z7294 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3703⟩,⟨⟨(R Z1014 u52 52),Z5745,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1847 116),Z6775,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2928 113),(R Z7460 u77 77),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4752⟩⟩,⟨⟨⟨Z288,Z4979,Z288,Z288⟩,⟨Z1293,Z6096,Z1293,Z1293⟩,⟨Z2156,Z6970,Z2156,Z2156⟩,⟨(R Z3180 u54 54),Z7740,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5186,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),(R Z6306 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2352 48),Z7142,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3489⟩,⟨⟨Z749,Z5505,Z749,Z749⟩,⟨(R u96 Z1650 96),Z6544,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 Z2659 116),Z7322,(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3822⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5852,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u118 (R u101 Z1953 101) 118),Z6805,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u50 Z2966 50),Z7512,(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4792,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z1121 u54 54),Z5867,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z6841,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨Z2991,Z7520,Z2991,Z2991⟩⟩,⟨⟨(R Z294 u69 69),Z4996,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1305 u81 81),Z6108,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2167,Z6989,Z2167,Z2167⟩,⟨Z3190,Z7763,Z3190,Z3190⟩⟩,⟨⟨Z547,Z5201,Z547,Z547⟩,⟨(R u96 Z1458 96),(R Z6316 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2364 48),(R (R Z7173 u74 74) u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3503⟩,⟨⟨(R Z773 u77 77),Z5526,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1655 96),Z6564,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2664 116),Z7343,(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4839,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1165,(R Z5970 u77 77),Z1165,Z1165⟩,⟨(R u101 Z2019 101),Z6899,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z3030,Z7551,Z3030,Z3030⟩⟩,⟨⟨Z335,Z5066,Z335,Z335⟩,⟨(R Z1354 u74 74),Z6166,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2224,(R Z7042 u74 74),Z2224,Z2224⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z579,Z5241,Z579,Z579⟩,⟨(R u32 Z1523 32),Z6366,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2429 112),(R Z7206 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3564⟩,⟨⟨Z920,Z5592,Z920,Z920⟩,⟨(R (R Z1763 u97 97) u114 114),Z6650,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7407 u77 77),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3863⟩⟩,⟨⟨⟨Z180,Z4903,Z180,Z180⟩,⟨(R u32 Z1203 32),Z6024,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),Z6930,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z3087 116),Z7596,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z375,Z5105,Z375,Z375⟩,⟨Z1394,(R Z6208 u74 74),Z1394,Z1394⟩,⟨(R u48 Z2259 48),Z7082,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3335⟩,⟨⟨(R u5 Z632 5),Z5289,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1574 32),Z6414,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2475 112),(R Z7246 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3645⟩,⟨⟨Z971,Z5705,Z971,Z971⟩,⟨(R Z1815 u97 97),Z6724,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2836 u117 117),(R Z7441 u77 77),(R Z2836 u117 117),(R Z2836 u117 117)⟩,Z3884⟩⟩,⟨⟨⟨Z247,Z4931,Z247,Z247⟩,⟨Z1254,Z6062,Z1254,Z1254⟩,⟨Z2128,Z6955,Z2128,Z2128⟩,⟨Z3143,Z7696,Z3143,Z3143⟩⟩,⟨⟨Z475,Z5145,Z475,Z475⟩,⟨Z1412,Z6260,Z1412,Z1412⟩,⟨Z2311,Z7118,Z2311,Z2311⟩,Z3433⟩,⟨⟨(R Z721 u77 77),Z5362,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1608 96),Z6506,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7305 u77 77),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3715⟩,⟨⟨Z1023,Z5785,Z1023,Z1023⟩,⟨(R u116 Z1858 116),(R Z6784 u77 77),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2937 113),(R Z7486 u77 77),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4806,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1126 85),Z5871,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u118 Z1970 118),Z6866,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2997 u114 114),Z7527,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z298 u69 69),Z5015,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1315,Z6118,Z1315,Z1315⟩,⟨(R Z2184 u74 74),Z6997,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3211,Z7768,Z3211,Z3211⟩⟩,⟨⟨Z554,Z5225,Z554,Z554⟩,⟨Z1479,(R Z6336 u77 77),Z1479,Z1479⟩,⟨(R u112 Z2377 112),(R Z7186 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3512⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5560,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z6576,Z1712,Z1712⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7355,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3832⟩⟩,⟨⟨⟨Z158,Z4854,Z158,Z158⟩,⟨(R u85 Z1175 85),Z5986,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2038 48),(R Z6904 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3046,Z7564,Z3046,Z3046⟩⟩,⟨⟨(R Z347 u69 69),Z5070,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1358 u74 74),(R (R Z6174 u74 74) u77 77),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2231,Z7054,Z2231,Z2231⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z599,Z5257,Z599,Z599⟩,⟨(R u32 Z1534 32),Z6386,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2434 112),(R Z7213 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3613⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5610,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6696,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2796,(R Z7412 u77 77),Z2796,Z2796⟩,Z3868⟩⟩,⟨⟨⟨Z185,Z4908,Z185,Z185⟩,⟨(R u32 Z1215 32),(R Z6034 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6936 u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3101,Z7604,Z3101,Z3101⟩⟩,⟨⟨Z380,Z5117,Z380,Z380⟩,⟨Z1400,(R Z6224 u74 74),Z1400,Z1400⟩,⟨(R u112 Z2273 112),Z7088,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3351⟩,⟨⟨Z676,Z5303,Z676,Z676⟩,⟨(R u32 Z1578 32),Z6434,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2479 112),(R Z7254 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3656⟩,⟨⟨(R Z985 u81 81),Z5720,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1822,Z6738,Z1822,Z1822⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7446 u77 77),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z4741⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4945,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6074,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2134 u97 97),Z6960,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3152 u117 117),Z7714,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z512,Z5150,Z512,Z512⟩,⟨(R u32 Z1430 32),Z6284,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u101 Z2332 101),Z7126,(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3439⟩,⟨⟨Z736,Z5414,Z736,Z736⟩,⟨(R u96 Z1643 96),Z6524,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7310,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3760⟩,⟨⟨(R u116 Z1030 116),Z5825,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6793,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u50 Z2957 50),Z7491,(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4822,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5954,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u101 Z2004 101),Z6887,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3006,Z7532,Z3006,Z3006⟩⟩,⟨⟨Z308,Z5056,Z308,Z308⟩,⟨Z1330,Z6132,Z1330,Z1330⟩,⟨(R Z2188 u74 74),Z7006,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3234,Z7827,Z3234,Z3234⟩⟩,⟨⟨Z560,Z5232,Z560,Z560⟩,⟨(R u85 Z1501 85),(R Z6344 u77 77),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2389 112),(R (R Z7192 u74 74) u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3531⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5571,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6594,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7361,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3855⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4862,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1185 85),Z5994,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2047 48),(R Z6913 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3050,Z7579,Z3050,Z3050⟩⟩,⟨⟨(R Z352 u69 69),Z5078,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1375,(R Z6182 u74 74),Z1375,Z1375⟩,⟨Z2237,(R Z7069 u77 77),Z2237,Z2237⟩,Z3318⟩,⟨⟨Z616,Z5264,Z616,Z616⟩,⟨(R u96 Z1548 96),Z6394,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2457 48),(R Z7218 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3618⟩,⟨⟨Z936,Z5671,Z936,Z936⟩,⟨Z1798,Z6706,Z1798,Z1798⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7419 u77 77),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3873⟩⟩,⟨⟨⟨Z189,Z4915,Z189,Z189⟩,⟨(R u32 Z1221 32),(R Z6042 u77 77),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,(R Z6943 u77 77),Z2110,Z2110⟩,⟨Z3115,Z7617,Z3115,Z3115⟩⟩,⟨⟨Z404,Z5128,Z404,Z404⟩,⟨Z1404,Z6238,Z1404,Z1404⟩,⟨(R u112 Z2280 112),Z7094,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3399⟩,⟨⟨Z680,Z5309,Z680,Z680⟩,⟨(R u96 Z1600 96),Z6442,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2483 112),(R Z7262 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3697⟩,⟨⟨Z992,Z5737,Z992,Z992⟩,⟨(R Z1844 u52 52),(R Z6762 u74 74),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2921 113),(R Z7452 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4746⟩⟩,⟨⟨⟨Z285,Z4959,Z285,Z285⟩,⟨Z1286,Z6090,Z1286,Z1286⟩,⟨Z2145,Z6967,Z2145,Z2145⟩,⟨(R Z3157 u117 117),Z7734,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z531,Z5183,Z531,Z531⟩,⟨(R u96 Z1444 96),(R Z6296 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2349 48),Z7134,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3465⟩,⟨⟨Z740,Z5448,Z740,Z740⟩,⟨(R u96 Z1647 96),Z6534,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2615 113),Z7317,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3764⟩,⟨⟨(R u85 Z1070 85),Z5837,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1924,Z6802,Z1924,Z1924⟩,⟨Z2962,Z7498,Z2962,Z2962⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4828,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u118 Z1141 118),(R Z5962 u74 74),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u101 Z2015 101),Z6892,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7538,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u5 Z315 5),Z5060,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1340,Z6156,Z1340,Z1340⟩,⟨Z2205,Z7034,Z2205,Z2205⟩,Z3260⟩,⟨⟨Z564,Z5236,Z564,Z564⟩,⟨(R Z1515 u77 77),Z6352,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2408 48),(R (R Z7201 u74 74) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3557⟩,⟨⟨Z883,Z5584,Z883,Z883⟩,⟨Z1756,Z6642,Z1756,Z1756⟩,⟨(R u118 Z2780 118),(R Z7400 u77 77),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3859⟩⟩,⟨⟨⟨Z176,Z4880,Z176,Z176⟩,⟨(R u85 Z1189 85),Z6016,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2061 112),Z6921,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3075,Z7590,Z3075,Z3075⟩⟩,⟨⟨Z359,Z5091,Z359,Z359⟩,⟨Z1383,(R Z6196 u74 74),Z1383,Z1383⟩,⟨Z2241,(R Z7075 u77 77),Z2241,Z2241⟩,Z3326⟩,⟨⟨Z622,Z5280,Z622,Z622⟩,⟨(R u96 Z1558 96),Z6406,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2471 48),(R Z7226 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3639⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5696,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1810,Z6717,Z1810,Z1810⟩,⟨Z2832,(R Z7434 u77 77),Z2832,Z2832⟩,Z3878⟩⟩,⟨⟨⟨Z193,Z4925,Z193,Z193⟩,⟨(R u96 Z1236 96),Z6050,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2119,Z6948,Z2119,Z2119⟩,⟨(R (R Z3130 u53 53) u57 57),Z7690,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u65 Z452 65),Z5139,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1408,Z6250,Z1408,Z1408⟩,⟨(R u112 Z2287 112),Z7100,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3424⟩,⟨⟨Z695,Z5339,Z695,Z695⟩,⟨(R u96 Z1604 96),Z6494,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2512 113),(R Z7297 u77 77),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3704⟩,⟨⟨(R Z1015 u52 52),Z5746,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1848,Z6777,Z1848,Z1848⟩,⟨(R u113 Z2930 113),(R Z7471 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4755⟩⟩,⟨⟨⟨Z289,Z4981,Z289,Z289⟩,⟨Z1299,Z6098,Z1299,Z1299⟩,⟨Z2159,Z6982,Z2159,Z2159⟩,⟨Z3181,Z7750,Z3181,Z3181⟩⟩,⟨⟨Z539,Z5189,Z539,Z539⟩,⟨(R u96 Z1451 96),(R Z6308 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2359 48),Z7143,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3495⟩,⟨⟨Z767,Z5508,Z767,Z767⟩,⟨(R u96 Z1651 96),Z6554,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 Z2660 116),Z7323,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3823⟩,⟨⟨Z1095,Z5856,Z1095,Z1095⟩,⟨(R u101 Z1954 101),Z6807,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2975,Z7513,Z2975,Z2975⟩,Z4782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29841 ok29841)
