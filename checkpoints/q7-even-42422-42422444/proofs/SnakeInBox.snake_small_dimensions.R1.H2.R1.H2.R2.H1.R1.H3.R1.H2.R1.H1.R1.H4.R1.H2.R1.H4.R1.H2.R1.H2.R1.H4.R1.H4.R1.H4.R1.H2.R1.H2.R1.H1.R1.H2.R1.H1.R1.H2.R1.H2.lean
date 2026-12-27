import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s19415 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 1318986) (lf 1171593) (lf 1171593)) (node (lf 1499191) (lf 134151559610406) (lf 1499191) (lf 1499191)) (lf 8389369933) (lf 3211625)) (node (node (lf 7674638256168252850316) (lf 7305658325498614562824) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1564861) (lf 136904835670185) (lf 9371846795140289593372)) (node (node (lf 8117414157133615890572) (lf 108861181181966) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 59928551710789) (lf 136905775554793) (lf 9371864822732938641460)) (node (node (lf 6789194545579406164104) (lf 13288128534) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 134704738771155) (lf 3227941) (lf 17247862817))) (node (node (node (lf 13490069641) (lf 1157560357318737988) (lf 13490069641) (lf 13490069641)) (node (lf 3825639449) (lf 134153572876356) (lf 3825639449) (lf 3825639449)) (lf 8523603999) (lf 3277173)) (node (node (lf 117108525703317) (lf 8560235080896750436360) (lf 117108525703317) (lf 117108525703317)) (lf 1459212463857270853) (lf 8523472943) (lf 9372026940224896368670)) (node (node (lf 270365) (lf 693635708220522516) (lf 270365) (lf 270365)) (lf 43435743043599) (lf 114852675792889672658288700) (lf 9372080996614564446262)) (node (node (lf 12684992677) (lf 134148606820374) (lf 12684992677) (lf 12684992677)) (lf 8117540287063797563540) (lf 3424565) (lf 1157559254048997388))) (node (node (node (lf 112710479126669) (lf 141301338030162) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819325083) (lf 127557442535506) (lf 12819325083) (lf 12819325083)) (lf 2105567) (lf 3441021)) (node (node (lf 1253401) (lf 9395847180) (lf 1253401) (lf 1253401)) (lf 14430101703) (lf 64329148440629) (lf 9371864816135868874792)) (node (node (lf 12080971941) (lf 135249863294996) (lf 12080971941) (lf 12080971941)) (lf 5436448785) (lf 3187075) (lf 9371900864724097204300)) (node (node (lf 7583703087) (lf 115459056353306) (lf 7583703087) (lf 7583703087)) (lf 1108007568621101266) (lf 3293511) (lf 1157560354097512468))) (node (node (node (lf 11745353871) (lf 666607516607741960) (lf 11745353871) (lf 11745353871)) (node (lf 4228243487) (lf 1098987168514785350) (lf 4228243487) (lf 4228243487)) (lf 7047274535) (lf 7527046284777389129752)) (node (node (lf 120409073901723) (lf 666610815142625294) (lf 120409073901723) (lf 120409073901723)) (lf 128106595131529) (lf 66528440148023) (lf 7896026214343152943150)) (node (node (lf 57727112241161) (lf 1044916485598543892) (lf 57727112241161) (lf 57727112241161)) (lf 7718215763) (lf 3211535) (lf 9372081009808703979598)) (node (node (lf 11363716799950966136868) (lf 107763145932836) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 16711885001) (lf 3490133) (lf 141297579540506)))) (node (node (node (node (lf 1630351) (lf 14093918290) (lf 1630351) (lf 1630351)) (node (lf 65425170161703) (lf 891803990651093030) (lf 65425170161703) (lf 65425170161703)) (lf 16980353243) (lf 3195245)) (node (node (lf 221205) (lf 115457848393736) (lf 221205) (lf 221205)) (lf 2105535) (lf 136355079848104) (lf 9150666010240467468316)) (node (node (lf 34636696838159) (lf 9530343438) (lf 34636696838159) (lf 34636696838159)) (lf 100344827939109294114897932) (lf 9445854497302006923448) (lf 9150485880549023481910)) (node (node (lf 12550791341) (lf 884758) (lf 12550791341) (lf 12550791341)) (lf 121510330785941) (lf 3211559) (lf 1157506477221642248))) (node (node (node (lf 92919001391241) (lf 141300532609094) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639157) (lf 115462009143366) (lf 12416639157) (lf 12416639157)) (lf 14967070879) (lf 3375481)) (node (node (lf 116558702772373) (lf 81373255860236) (lf 116558702772373) (lf 116558702772373)) (lf 178126521466949) (lf 1974385) (lf 9150368779262130241576)) (node (node (lf 1319069) (lf 6051225691885624573972) (lf 1319069) (lf 1319069)) (lf 122609439662223) (lf 2089087) (lf 9150666026733141884986)) (node (node (lf 103915460010125) (lf 8560027925209495666714) (lf 103915460010125) (lf 103915460010125)) (lf 47834326425623) (lf 3408193) (lf 17248141326))) (node (node (node (lf 112160656195725) (lf 141303753916524) (lf 112160656195725) (lf 112160656195725)) (node (lf 8389107757) (lf 14093860946) (lf 8389107757) (lf 8389107757)) (lf 2105565) (lf 7600743184681767469072)) (node (node (lf 84628054252200188107194376) (lf 134149814779916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 40136939708425) (lf 13724936103172250681396) (lf 9150566937645734903848)) (node (node (lf 1324114368627277863) (lf 891794097328144404) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 14027448525) (lf 3416479) (lf 9372026965513663807564)) (node (node (lf 7583703081) (lf 135250265948186) (lf 7583703081) (lf 7583703081)) (lf 5973401625) (lf 3539273) (lf 2105366))) (node (node (node (lf 1187857) (lf 9076464691784659927048) (lf 1187857) (lf 1187857)) (node (lf 12819325087) (lf 9076843028238220197958) (lf 12819325087) (lf 12819325087)) (lf 7986798663) (lf 9371765728147973521432)) (node (node (lf 119859250970779) (lf 891790796242731022) (lf 119859250970779) (lf 119859250970779)) (lf 8560226109437932765320) (lf 113039213249465437307715638) (lf 9150485876150976970798)) (node (node (lf 97318121824421) (lf 1098959681127088148) (lf 97318121824421) (lf 97318121824421)) (lf 12470512453668972429395) (lf 3440913) (lf 9372026971011221946454)) (node (node (lf 134702591025317) (lf 11006738468) (lf 134702591025317) (lf 134702591025317)) (lf 1794139) (lf 3408225) (lf 17248337958)))) (node (node (node (node (lf 22541666230281) (lf 17248977012) (lf 22541666230281) (lf 22541666230281)) (node (lf 135802505322663) (lf 9076743931454231822374) (lf 135802505322663) (lf 135802505322663)) (lf 14832803997) (lf 3285391)) (node (node (lf 679963) (lf 135249057988616) (lf 679963) (lf 679963)) (lf 1515697) (lf 62129722466349) (lf 7527055295275178770462)) (node (node (lf 86441664369572614550765582) (lf 882783597256802318) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 990906280989720716) (lf 69827377979451) (lf 9150512902146787754038)) (node (node (lf 1417261) (lf 107757106135062) (lf 1417261) (lf 1417261)) (lf 134704738771141) (lf 3408169) (lf 1157552656710696968))) (node (node (node (lf 900812294652559497) (lf 141301337702474) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622761) (lf 135253218738246) (lf 12416622761) (lf 12416622761)) (lf 17114587295) (lf 3473785)) (node (node (lf 3691192343) (lf 666609718852222988) (lf 3691192343) (lf 3691192343)) (lf 14228750533) (lf 140753663295664) (lf 8855256902879259574312)) (node (node (lf 29140078370853) (lf 91269397528596) (lf 29140078370853) (lf 29140078370853)) (lf 122059751022734) (lf 2105473) (lf 9371873840927309676616)) (node (node (lf 4228243471) (lf 7748380193164053757978) (lf 4228243471) (lf 4228243471)) (lf 119311441748167) (lf 3195205) (lf 141296774512654))) (node (node (node (lf 1171471) (lf 76974940848136) (lf 1171471) (lf 1171471)) (node (lf 12685107357) (lf 16375513196) (lf 12685107357) (lf 12685107357)) (lf 2105553) (lf 7600977371862391160848)) (node (node (lf 972865490711117960) (lf 7748524300655548481548) (lf 972865490711117960) (lf 972865490711117960)) (lf 114912455614661) (lf 138555110105268) (lf 9372080988917983051816)) (node (node (lf 12282306727) (lf 945837291111792660) (lf 12282306727) (lf 12282306727)) (lf 16174948557) (lf 3547567) (lf 8855401038958056620110)) (node (node (lf 11879686313) (lf 891797396802551834) (lf 11879686313) (lf 11879686313)) (lf 8120901657) (lf 3260747) (lf 141302814277654))) (node (node (node (lf 82209907429036952849072136) (lf 74771756924936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 17114325175) (lf 1108019656671526986) (lf 17114325175) (lf 17114325175)) (lf 66527500755017) (lf 9150666008041444212760)) (node (node (lf 85837127663781805736280076) (lf 84671925010446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 50033081294923) (lf 136356019486902) (lf 9150512897748741242926)) (node (node (lf 128105521160359) (lf 10334978070) (lf 128105521160359) (lf 128105521160359)) (lf 14631469267) (lf 3490073) (lf 9372026973210245202010)) (node (node (lf 134702859460757) (lf 7305793448880598712356) (lf 134702859460757) (lf 134702859460757)) (lf 67626072629275) (lf 3514795) (lf 1157552658723962918)))) (node (node (node (node (lf 1188989886728896521) (lf 141300398112836) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1107989974287311014) (lf 13153943620) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6376054863) (lf 3441009)) (node (node (lf 29139004497941) (lf 7748524298456525225992) (lf 29139004497941) (lf 29139004497941)) (lf 2105505) (lf 1639378441399271468) (lf 7600977379558972555294)) (node (node (lf 999903581619609754) (lf 1044913185855455246) (lf 999903581619609754) (lf 999903581619609754)) (lf 990906280989720716) (lf 2072701) (lf 8855419040162426601526)) (node (node (lf 11068532865974057410572) (lf 1098993765584617494) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 121510330671253) (lf 3391789) (lf 141296639590412))) (node (node (node (lf 42334217707533) (lf 141303753916490) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622825) (lf 884810) (lf 16711622825) (lf 16711622825)) (lf 106390194915959185433296928) (lf 3244411)) (node (node (lf 47832447000599) (lf 76973061881868) (lf 47832447000599) (lf 47832447000599)) (lf 1468229559387750471) (lf 8255365235) (lf 8043681228427855724584)) (node (node (lf 160532187676709) (lf 115458653700116) (lf 160532187676709) (lf 160532187676709)) (lf 7583965263) (lf 2105599) (lf 9372062992111659581512)) (node (node (lf 12819226767) (lf 747682208726433818) (lf 12819226767) (lf 12819226767)) (lf 135804653068499) (lf 3162439) (lf 10805739540))) (node (node (node (lf 1216014783430770703) (lf 8559928836122088685576) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16980091053) (lf 16509780086) (lf 16980091053) (lf 16980091053)) (lf 23757471846) (lf 7526974227183351070744)) (node (node (lf 1269787) (lf 945832895749701644) (lf 1269787) (lf 1269787)) (lf 128107668906183) (lf 1135043461982617780) (lf 9150666019036560490540)) (node (node (lf 26940786663461) (lf 1107966880113049620) (lf 26940786663461) (lf 26940786663461)) (lf 8855378520966094717072) (lf 3293449) (lf 9150666037728258162766)) (node (node (lf 16174686377) (lf 1044919784133427226) (lf 16174686377) (lf 16174686377)) (lf 14564384921) (lf 3490125) (lf 10335035418))) (node (node (node (lf 114908697059469) (lf 693629116653715464) (lf 114908697059469) (lf 114908697059469)) (node (lf 9371806279240076607646) (lf 9076843034835289964626) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 66527500509225) (lf 7526983236581629083676)) (node (node (lf 103914386137229) (lf 738668409180684302) (lf 103914386137229) (lf 103914386137229)) (lf 181425459019851) (lf 113643749955258445950943288) (lf 9372026949020989390894)) (node (node (lf 101716168319113) (lf 84670582833174) (lf 101716168319113) (lf 101716168319113)) (lf 64327135043605) (lf 3490077) (lf 9372081032898448162936)) (node (node (lf 1098981675520925844) (lf 11140677670) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 999920078253867162) (lf 3260771) (lf 13154656324))))) (node (node (node (node (node (lf 1368201) (lf 2105418) (lf 1368201) (lf 1368201)) (node (lf 31339772698647) (lf 135251071254566) (lf 31339772698647) (lf 31339772698647)) (lf 8389369885) (lf 3228009)) (node (node (lf 7674638256168252850312) (lf 107761266884616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1564857) (lf 136355549880520) (lf 9371864809538799108124)) (node (node (lf 17044242358287) (lf 9530064910) (lf 17044242358287) (lf 17044242358287)) (lf 42336231399437) (lf 136905775554777) (lf 8855419039062914973748)) (node (node (lf 8560118009301034123428) (lf 606230) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 119311307530389) (lf 3309861) (lf 141303619682337))) (node (node (node (lf 11342651529) (lf 141300532330566) (lf 11342651529) (lf 11342651529)) (node (lf 8120639541) (lf 135253084520516) (lf 8120639541) (lf 8120639541)) (lf 14967070935) (lf 3211639)) (node (node (lf 117110136316053) (lf 9002956938666584981512) (lf 117110136316053) (lf 117110136316053)) (lf 1459212463857270853) (lf 1648386740367179854) (lf 9372080983420424912926)) (node (node (lf 270361) (lf 9932292116) (lf 270361) (lf 270361)) (lf 5302214671) (lf 114852675792886373586534460) (lf 8855392020763685584954)) (node (node (lf 11611185293) (lf 90170288537626) (lf 11611185293) (lf 11611185293)) (lf 9003002018649834291348) (lf 3506485) (lf 141296773808142))) (node (node (node (lf 112711552868493) (lf 141302814310504) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094074925) (lf 14093746258) (lf 4094074925) (lf 4094074925)) (lf 1826977) (lf 3506557)) (node (node (lf 13745439023113) (lf 115458116829196) (lf 13745439023113) (lf 13745439023113)) (lf 117661570236615) (lf 68727597867093) (lf 8855364989270316662824)) (node (node (lf 12081004709) (lf 9933111316) (lf 12081004709) (lf 12081004709)) (lf 7583965257) (lf 3219847) (lf 8855401037858544992332)) (node (node (lf 3288702993) (lf 127553684439066) (lf 3288702993) (lf 3288702993)) (lf 1108007568621101254) (lf 3342663) (lf 141297579147286))) (node (node (node (lf 13892837519) (lf 8559955857719852957704) (lf 13892837519) (lf 13892837519)) (node (lf 8523341855) (lf 8560235114981610897478) (lf 8523341855) (lf 8523341855)) (lf 974951) (lf 7527055291976643887128)) (node (node (lf 102265185861787) (lf 8559955861018387841038) (lf 102265185861787) (lf 102265185861787)) (lf 128107132035209) (lf 65428660084791) (lf 9150404811357684154414)) (node (node (lf 57727112224777) (lf 1098959680724369428) (lf 57727112224777) (lf 57727112224777)) (lf 6107619411) (lf 3244303) (lf 9372026969911710318676)) (node (node (lf 11363716799950966136852) (lf 108862657576996) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 14564270233) (lf 3490135) (lf 1157552657918656538)))) (node (node (node (node (lf 1630375) (lf 17248698450) (lf 1630375) (lf 1630375)) (node (lf 65424633159703) (lf 8560181054193896308774) (lf 65424633159703) (lf 65424633159703)) (lf 14832853149) (lf 3244397)) (node (node (lf 679957) (lf 127552476479496) (lf 679957) (lf 679957)) (lf 1548473) (lf 1117024664621220008) (lf 9372026939125384740892)) (node (node (lf 52231030431767) (lf 134149948997646) (lf 52231030431767) (lf 52231030431767)) (lf 114912724033677) (lf 9445854496202495295672) (lf 9371846809433940754486)) (node (node (lf 1433773) (lf 16375513110) (lf 1433773) (lf 1433773)) (lf 134704470319301) (lf 3227943) (lf 1157532865501102088))) (node (node (node (lf 110511187435657) (lf 1157559257941311558) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639145) (lf 127556637229126) (lf 12416639145) (lf 12416639145)) (lf 17114587351) (lf 3408249)) (node (node (lf 116560313385109) (lf 666609715630997516) (lf 116560313385109) (lf 116560313385109)) (lf 117111747322053) (lf 7584194665) (lf 7527082322370501181480)) (node (node (lf 1319065) (lf 84672327663636) (lf 1319065) (lf 1319065)) (lf 122059751022790) (lf 8523833463) (lf 9371864833728054919240)) (node (node (lf 846773498580074636) (lf 738675008532152346) (lf 846773498580074636) (lf 846773498580074636)) (lf 65426781003799) (lf 3440961) (lf 1157533965415399438))) (node (node (node (lf 112161729937549) (lf 1157560360539963508) (lf 112161729937549) (lf 112161729937549)) (node (lf 8389107741) (lf 134155988795496) (lf 8389107741) (lf 8389107741)) (lf 1810593) (lf 7526983229984559317008)) (node (node (lf 101715094446217) (lf 135249326424076) (lf 101715094446217) (lf 101715094446217)) (lf 57729259986953) (lf 13724918087124272185396) (lf 9298239969427482083368)) (node (node (lf 1324114369164148775) (lf 9002902902068126203924) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 14027448521) (lf 3449251) (lf 9372062994310682837068)) (node (node (lf 7583703057) (lf 10335764506) (lf 7583703057) (lf 7583703057)) (lf 8120901717) (lf 3162443) (lf 141300532297750))) (node (node (node (lf 9346855575561) (lf 666607519828967432) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325179) (lf 1044950569250865226) (lf 17114325179) (lf 17114325179)) (lf 7986798631) (lf 9371846792941266337816)) (node (node (lf 1286173) (lf 78070291808270) (lf 1286173) (lf 1286173)) (lf 8560262138234951729288) (lf 139654621749462) (lf 7600977388355065577518)) (node (node (lf 101716168335525) (lf 1107966880381845524) (lf 101716168335525) (lf 101716168335525)) (lf 120410953392339) (lf 3457297) (lf 9372081014206750490710)) (node (node (lf 134702591025301) (lf 134151425392676) (lf 134702591025301) (lf 134702591025301)) (lf 67626072694859) (lf 3440993) (lf 1157533967026012198)))) (node (node (node (node (lf 40133852274697) (lf 17248993398) (lf 40133852274697) (lf 40133852274697)) (node (lf 104465954168998) (lf 9076843010646034153510) (lf 104465954168998) (lf 104465954168998)) (lf 16980353229) (lf 3309935)) (node (node (lf 1220629) (lf 9127804936) (lf 1220629) (lf 1220629)) (lf 1515681) (lf 68726792233005) (lf 7527091324072197799966)) (node (node (lf 105014032031887) (lf 7748524301755060109326) (lf 105014032031887) (lf 105014032031887)) (lf 114362968211596) (lf 69827243696219) (lf 9371873831031705026614)) (node (node (lf 59927477723173) (lf 115454224449558) (lf 59927477723173) (lf 59927477723173)) (lf 119311307415701) (lf 3424553) (lf 141296371859464))) (node (node (node (lf 1155085) (lf 141302814277706) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 13288554566) (lf 12416622745) (lf 12416622745)) (lf 778321) (lf 3506553)) (node (node (lf 5838675991) (lf 9395421196) (lf 5838675991) (lf 5838675991)) (lf 1630279) (lf 7986913395) (lf 9150404808059149271080)) (node (node (lf 1315079681447624741) (lf 107762072190996) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 999913480378695822) (lf 1056893) (lf 8855419050058031251528)) (node (node (lf 11879702671) (lf 8560036932408750424090) (lf 11879702671) (lf 11879702671)) (lf 135804250415315) (lf 3227973) (lf 1157559254183215118))) (node (node (node (lf 25840603766799) (lf 5460875831733246869512) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058221) (lf 999532) (lf 12685058221) (lf 12685058221)) (lf 1712289) (lf 9371864802941729341456)) (node (node (lf 972878685320454292) (lf 8560181039900245147660) (lf 972878685320454292) (lf 972878685320454292)) (lf 119310502125765) (lf 1135043461982617780) (lf 9371765739143089799212)) (node (node (lf 12282355879) (lf 1044916484390338580) (lf 12282355879) (lf 12282355879)) (lf 14027432081) (lf 3383707) (lf 9150548944137946316878)) (node (node (lf 11879686289) (lf 9076743924857162055706) (lf 11879686289) (lf 11879686289)) (lf 14564384981) (lf 3293515) (lf 17247862806))) (node (node (node (lf 82209907429036952849055752) (lf 84671522357256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819226783) (lf 135248118464586) (lf 12819226783) (lf 12819226783)) (lf 66528037642313) (lf 9372026936926361485336)) (node (node (lf 85837127663781805736230924) (lf 7305604285601620901902) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1486237360290627659) (lf 139654554370230) (lf 9150548926545760272430)) (node (node (lf 128104447402121) (lf 945840589646282774) (lf 128104447402121) (lf 128104447402121)) (lf 14631485651) (lf 3375389) (lf 9298276037806919712880)) (node (node (lf 134702322458773) (lf 8560172045895129923620) (lf 134702322458773) (lf 134702322458773)) (lf 121510733439131) (lf 3162467) (lf 141298385125414)))) (node (node (node (node (lf 1188989886728962057) (lf 1157552660737228868) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825655861) (lf 115461874925636) (lf 3825655861) (lf 3825655861)) (lf 6376054815) (lf 3457393)) (node (node (lf 46731190542357) (lf 8560181037701221892104) (lf 46731190542357) (lf 46731190542357)) (lf 9445588753034933305504) (lf 8523751503) (lf 7896125284738862252062)) (node (node (lf 8191210140627843104910) (lf 1098956382189207566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1695823) (lf 68727732084845) (lf 9150666024534118629430)) (node (node (lf 90673421238059478307602444) (lf 115456908869654) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 134705007206549) (lf 3457325) (lf 10805673996))) (node (node (node (lf 1207006484530069517) (lf 141301337915474) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16711622809) (lf 16375513162) (lf 16711622809) (lf 16711622809)) (lf 1827037) (lf 3277179)) (node (node (lf 3691241495) (lf 7305604284502109274124) (lf 3691241495) (lf 3691241495)) (lf 1468229559387799623) (lf 7986896979) (lf 9371846801737359360040)) (node (node (lf 99517413531813) (lf 127553281785876) (lf 99517413531813) (lf 99517413531813)) (lf 5436465169) (lf 2105597) (lf 9372081006510169096264)) (node (node (lf 855780697969049742) (lf 107762474844186) (lf 855780697969049742) (lf 855780697969049742)) (lf 135804116164807) (lf 3211591) (lf 17248190484))) (node (node (node (lf 10671497359) (lf 666607513118081032) (lf 10671497359) (lf 10671497359)) (node (lf 16980091037) (lf 891820483325509700) (lf 16980091037) (lf 16980091037)) (lf 860263) (lf 7526983234382605828120)) (node (node (lf 50029859676187) (lf 666610811652964366) (lf 50029859676187) (lf 50029859676187)) (lf 128106595147913) (lf 2023543) (lf 9372026947921477763116)) (node (node (lf 31338833174565) (lf 81372048343060) (lf 31338833174565) (lf 31338833174565)) (lf 1728595) (lf 3326217) (lf 9298239990318203011150)) (node (node (lf 16174686353) (lf 1098962979661971482) (lf 16174686353) (lf 16174686353)) (lf 14564368585) (lf 3277139) (lf 10805788698))) (node (node (node (lf 97316510998665) (lf 90169080578056) (lf 97316510998665) (lf 97316510998665)) (node (lf 516145) (lf 9076897078030818508882) (lf 516145) (lf 516145)) (lf 13282196226605860044840) (lf 7527028272577902870556)) (node (node (lf 121506572181645) (lf 91268994875406) (lf 121506572181645) (lf 121506572181645)) (lf 1679437) (lf 113643749955258445950812216) (lf 9372062977818008420398)) (node (node (lf 128105521160357) (lf 11006148630) (lf 128105521160357) (lf 128105521160357)) (lf 102762974726248130400632852) (lf 3359007) (lf 141300398063649)) (node (node (lf 1098979476296204436) (lf 115459861659686) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 122060556427418) (lf 3309923) (lf 13288128545))))) (node (node (node (node (node (lf 1630345) (lf 14093533217) (lf 1630345) (lf 1630345)) (node (lf 65424767508519) (lf 11141070886) (lf 65424767508519) (lf 65424767508519)) (lf 14832853205) (lf 3309929)) (node (node (lf 7674638256168252833928) (lf 108860778528776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1564849) (lf 136355549880488) (lf 8855401011470265925660)) (node (node (lf 34636696870927) (lf 115458251046926) (lf 34636696870927) (lf 34636696870927)) (lf 59928551710733) (lf 136905775456441) (lf 9372026952319524274228)) (node (node (lf 8560118009301034123400) (lf 14093533206) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 121510330785989) (lf 3326245) (lf 1157502079175065608))) (node (node (node (lf 13490135177) (lf 1157540566243360838) (lf 13490135177) (lf 13490135177)) (node (lf 8120639529) (lf 13154336836) (lf 8120639529) (lf 8120639529)) (lf 14967070927) (lf 3252619)) (node (node (lf 117110136348821) (lf 78074720927756) (lf 117110136348821) (lf 117110136348821)) (lf 178125984563269) (lf 1648379043114500142) (lf 7379481348182792060968)) (node (node (lf 270353) (lf 81368826691604) (lf 270353) (lf 270353)) (lf 5302181903) (lf 140754468896956) (lf 8855401027962940342330)) (node (node (lf 12684992653) (lf 7305649328194964455450) (lf 12684992653) (lf 12684992653)) (lf 1761367) (lf 3522871) (lf 1157516373229092878))) (node (node (node (lf 112711552966797) (lf 1157559260223012968) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094074909) (lf 134154512400466) (lf 4094074909) (lf 4094074909)) (lf 1810649) (lf 3383707)) (node (node (lf 84628054252200188107210772) (lf 127552744914956) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1646665) (lf 68727597867061) (lf 9150512894450206359592)) (node (node (lf 1368103) (lf 891794095046443028) (lf 1368103) (lf 1368103)) (lf 5436416017) (lf 3318163) (lf 8855419052257054507084)) (node (node (lf 7583703085) (lf 10335649818) (lf 7583703085) (lf 7583703085)) (lf 5973401685) (lf 3424585) (lf 141298250317846))) (node (node (node (lf 13892968591) (lf 666607518889443336) (lf 13892968591) (lf 13892968591)) (node (lf 12819325111) (lf 945864780647383110) (lf 12819325111) (lf 12819325111)) (lf 843847) (lf 7600869289869380583448)) (node (node (lf 119857371906203) (lf 666610818363850766) (lf 119857371906203) (lf 119857371906203)) (lf 8560262142083443769540) (lf 69826975031351) (lf 9371765740242601426990)) (node (node (lf 89464347826477860678582280) (lf 81372048621588) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7718232147) (lf 3326223) (lf 8855419057754612645974)) (node (node (lf 93091568025198314593222676) (lf 11006459940) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16711884953) (lf 3539287) (lf 1157559254988521498)))) (node (node (node (node (lf 108862792384648) (lf 17248878696) (lf 108862792384648) (lf 108862792384648)) (node (lf 11437512784544570728470) (lf 9076689888258703278118) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 14832804045) (lf 3211631)) (node (node (lf 221207) (lf 9127690248) (lf 221207) (lf 221207)) (lf 1548465) (lf 68727060930637) (lf 7527028273677414498334)) (node (node (lf 86441664369572614550798358) (lf 135249460641806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 121509793800333) (lf 69827377979507) (lf 9371864823832450269238)) (node (node (lf 1532077) (lf 16509747222) (lf 1532077) (lf 1532077)) (lf 117112149942421) (lf 3309863) (lf 1157533965012746248))) (node (node (node (lf 110512261177481) (lf 1157560357452955718) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639129) (lf 13288439878) (lf 12416639129) (lf 12416639129)) (lf 14967038111) (lf 3424633)) (node (node (lf 116560313417877) (lf 8559955859918876213260) (lf 116560313417877) (lf 116560313417877)) (lf 13691846853) (lf 111225898279994892218925104) (lf 7379517376979811090472)) (node (node (lf 1319057) (lf 9002704743684521541652) (lf 1319057) (lf 1319057)) (lf 999913480378695822) (lf 140204310257855) (lf 8855365006862502707272)) (node (node (lf 1433647) (lf 738675009471676442) (lf 1433647) (lf 1433647)) (lf 65426780905495) (lf 3473729) (lf 141296774234126))) (node (node (node (lf 112161730035853) (lf 141303753949302) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685107381) (lf 135255500439656) (lf 12685107381) (lf 12685107381)) (lf 1777873) (lf 9371765723749927010320)) (node (node (lf 119309428007061) (lf 9396240396) (lf 119309428007061) (lf 119309428007061)) (lf 57729259970569) (lf 13724936101522781667380) (lf 9372026945722454507560)) (node (node (lf 1324114369164197927) (lf 9076689878363098628116) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 16174948559) (lf 3482023) (lf 9372081008709192351820)) (node (node (lf 11879702697) (lf 7748524308352129875994) (lf 11879702697) (lf 11879702697)) (lf 5973385241) (lf 3195211) (lf 17247584278))) (node (node (node (lf 82208726765350394861289480) (lf 9126985736) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12819292335) (lf 1099005860212703306) (lf 12819292335) (lf 12819292335)) (lf 6912794663) (lf 9371864807339775852568)) (node (node (lf 15944730714125) (lf 945833992576483342) (lf 15944730714125) (lf 15944730714125)) (lf 8560262142083443769480) (lf 139654621749430) (lf 9371864819434403758126)) (node (node (lf 92919941079177) (lf 738675003700232214) (lf 92919941079177) (lf 92919941079177)) (lf 119861130461395) (lf 3408153) (lf 9150666044325327929434)) (node (node (lf 103915996881045) (lf 135250937036836) (lf 103915996881045) (lf 103915996881045)) (lf 50033349713947) (lf 3473761) (lf 141298384846886)))) (node (node (node (node (lf 40134926082057) (lf 2105466) (lf 40134926082057) (lf 40134926082057)) (node (lf 1107989974287311014) (lf 1107976775986495526) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 14832738461) (lf 3342703)) (node (node (lf 5704491029) (lf 8560172030501967134728) (lf 5704491029) (lf 5704491029)) (lf 2105529) (lf 1639378441600868428) (lf 9371765731446508404766)) (node (node (lf 122606218076303) (lf 891790798793261070) (lf 122606218076303) (lf 122606218076303)) (lf 120960239378572) (lf 13946306041455445950522) (lf 9371900852629469298742)) (node (node (lf 59926403915789) (lf 127550328750102) (lf 59926403915789) (lf 59926403915789)) (lf 134704738771093) (lf 3457321) (lf 1157559253780561928))) (node (node (node (lf 24740957921293) (lf 17247862858) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622837) (lf 14093533258) (lf 16711622837) (lf 16711622837)) (lf 761945) (lf 3187075)) (node (node (lf 30238650343447) (lf 882782497342144524) (lf 30238650343447) (lf 30238650343447)) (lf 1468220762757857351) (lf 8255348851) (lf 9371765736944066543656)) (node (node (lf 160531650773029) (lf 108861583835156) (lf 160531650773029) (lf 160531650773029)) (lf 122059683840142) (lf 1056889) (lf 9298239987019668127816)) (node (node (lf 12819226791) (lf 747682207786909722) (lf 12819226791) (lf 12819226791)) (lf 135804250415303) (lf 3293509) (lf 1157560353694859278))) (node (node (node (lf 43432789811215) (lf 78074452492296) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058205) (lf 135256305746036) (lf 12685058205) (lf 12685058205)) (lf 9445732885817342951584) (lf 9372026932528314974224)) (node (node (lf 972878685320454280) (lf 891789699281633292) (lf 972878685320454280) (lf 972878685320454280)) (lf 128106595147973) (lf 136355885252788) (lf 9371864818334892130348)) (node (node (lf 100067236446375) (lf 81371108818964) (lf 100067236446375) (lf 100067236446375)) (lf 16174948553) (lf 3178761) (lf 9298122896727891165262)) (node (node (lf 16174686381) (lf 945840592331096090) (lf 16174686381) (lf 16174686381)) (lf 14564384969) (lf 3342667) (lf 141303619682326))) (node (node (node (lf 79724190736521) (lf 7305604282303086018568) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325167) (lf 1044950569519480914) (lf 17114325167) (lf 17114325167)) (lf 66528037642281) (lf 9372062965723380514840)) (node (node (lf 86322065875085) (lf 8559982882616152113166) (lf 86322065875085) (lf 86322065875085)) (lf 181424653697099) (lf 2039929) (lf 9371909855430677545006)) (node (node (lf 97318121808009) (lf 1044919782924828694) (lf 97318121808009) (lf 97318121808009)) (lf 1744981) (lf 3391773) (lf 9372063014101892137072)) (node (node (lf 846777897163456660) (lf 107763280150566) (lf 846777897163456660) (lf 846777897163456660)) (lf 122610245066907) (lf 3195235) (lf 1157559255793827878)))) (node (node (node (node (lf 10268844169) (lf 141300398391364) (lf 10268844169) (lf 10268844169)) (node (lf 3825655833) (lf 127556503011396) (lf 3825655833) (lf 3825655833)) (lf 8523604047) (lf 3482023)) (node (node (lf 46732801155093) (lf 891787500258377736) (lf 46732801155093) (lf 46732801155093)) (lf 1613893) (lf 8523751471) (lf 9371864810638310735902)) (node (node (lf 999903581619609742) (lf 1107963581578166286) (lf 999903581619609742) (lf 999903581619609742)) (lf 52232104534087) (lf 68727732019293) (lf 9372026953419035902006)) (node (node (lf 11879686309) (lf 1108013059601661974) (lf 11879686309) (lf 11879686309)) (lf 134704470204565) (lf 3506477) (lf 17248124940))) (node (node (node (lf 1207006484530167821) (lf 1157559258746617938) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1531963) (lf 16509747274) (lf 1531963) (lf 1531963)) (lf 1827033) (lf 3391869)) (node (node (lf 5838921751) (lf 107761535320076) (lf 5838921751) (lf 5838921751)) (lf 13893181639) (lf 8255332435) (lf 7896125290236420390952)) (node (node (lf 98967590600869) (lf 9932996628) (lf 98967590600869) (lf 98967590600869)) (lf 5436448841) (lf 2105593) (lf 8855365009061525962828)) (node (node (lf 3288719405) (lf 108861986488346) (lf 3288719405) (lf 3288719405)) (lf 9076798002144061571270) (lf 3227975) (lf 1157552657516003348))) (node (node (node (lf 11745239183) (lf 81372987424776) (lf 11745239183) (lf 11745239183)) (node (lf 4228309039) (lf 891820485607211076) (lf 4228309039) (lf 4228309039)) (lf 7986815079) (lf 7895918115857467949080)) (node (node (lf 102815008792731) (lf 81373390077966) (lf 102815008792731) (lf 102815008792731)) (lf 128107132035269) (lf 69827109511255) (lf 9372062976718496792620)) (node (node (lf 22542605918217) (lf 1044916484659019796) (lf 22542605918217) (lf 22542605918217)) (lf 5839167571) (lf 3178765) (lf 9372026966613175435342)) (node (node (lf 1482805) (lf 1107970178916728858) (lf 1482805) (lf 1482805)) (lf 16711885013) (lf 3391829) (lf 10335821850))) (node (node (node (lf 114908697043081) (lf 7231862342004387381256) (lf 114908697043081) (lf 114908697043081)) (node (lf 499761) (lf 1108019656939978868) (lf 499761) (lf 499761)) (lf 13282160193960348811304) (lf 9371702679952213475356)) (node (node (lf 8117414157133615939732) (lf 747675608435441678) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 44535388921925) (lf 113643749955258445145505848) (lf 9372080992216517935150)) (node (node (lf 128104447385737) (lf 11140382742) (lf 128104447385737) (lf 128104447385737)) (lf 102762974726248130400518164) (lf 3178789) (lf 17247584289)) (node (node (lf 1098981675319459988) (lf 127554489745446) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 6241820749) (lf 3342691) (lf 13288611910))))) (node (node (node (node (node (lf 1368207) (lf 14094180434) (lf 1368207) (lf 1368207)) (node (lf 34638307581975) (lf 8560172046994641551398) (lf 34638307581975) (lf 34638307581975)) (lf 14832853197) (lf 3178861)) (node (node (lf 188437) (lf 9127411720) (lf 188437) (lf 188437)) (lf 1564833) (lf 131957033337000) (lf 8855419025868775440412)) (node (node (lf 52228882915343) (lf 127552879132686) (lf 52228882915343) (lf 52228882915343)) (lf 59928551661581) (lf 9445854497302812229816) (lf 8855337975369133785142)) (node (node (lf 8560118009301034107016) (lf 15570108438) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 134705007206611) (lf 3162407) (lf 1157503178686709768))) (node (node (node (lf 13490266249) (lf 1157552660871446598) (lf 13490266249) (lf 13490266249)) (node (lf 8120639513) (lf 13288161350) (lf 8120639513) (lf 8120639513)) (lf 17114587355) (lf 3277175)) (node (node (lf 98966516727957) (lf 7305550241306580729868) (lf 98966516727957) (lf 98966516727957)) (lf 178126521434181) (lf 1648386739695894574) (lf 8855220874082240544808)) (node (node (lf 1319071) (lf 81372047917076) (lf 1319071) (lf 1319071)) (lf 114912858267791) (lf 140754468700348) (lf 8855419042361449857082)) (node (node (lf 97318390243469) (lf 7748371185964799000602) (lf 97318390243469) (lf 97318390243469)) (lf 65426781003847) (lf 3350935) (lf 10805690382))) (node (node (node (lf 94568470151309) (lf 141303619682412) (lf 94568470151309) (lf 94568470151309)) (node (lf 8389107765) (lf 135254024044626) (lf 8389107765) (lf 8389107765)) (lf 1810641) (lf 7526956208386795044880)) (node (node (lf 84628054252200188107210760) (lf 9396125708) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 57729259987013) (lf 66528305913909) (lf 8855419032465845207080)) (node (node (lf 1324087980348211239) (lf 8560181044298291658772) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 7583965201) (lf 3350935) (lf 9150666036628746534988)) (node (node (lf 3288670225) (lf 134150754304026) (lf 3288670225) (lf 3288670225)) (lf 8120901719) (lf 3457353) (lf 1318934))) (node (node (node (lf 927837191354318991) (lf 9002677715489687502856) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819325103) (lf 9002956972751445442630) (lf 12819325103) (lf 12819325103)) (lf 843815) (lf 7527091320773662916632)) (node (node (lf 119859250954395) (lf 9529638926) (lf 119859250954395) (lf 119859250954395)) (lf 7969930299079227113608) (lf 113038991888536552793096246) (lf 8855337970971087274030)) (node (node (lf 89464347826477860678565896) (lf 9076897043945958047764) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7718264915) (lf 3408145) (lf 9150666042126304673878)) (node (node (lf 101716973625493) (lf 115459727441956) (lf 101716973625493) (lf 101716973625493)) (lf 9150562459341049888920) (lf 3318163) (lf 1157552658589745188)))) (node (node (node (node (lf 1122313) (lf 2105452) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 8560235097389424853030) (lf 135802102669479) (lf 135802102669479)) (lf 16980353237) (lf 3244399)) (node (node (lf 679959) (lf 134149546344456) (lf 679959) (lf 679959)) (lf 2105533) (lf 68727060930605) (lf 7527046288075924013086)) (node (node (lf 86441664369572614550798350) (lf 9530458126) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 120960239378628) (lf 69827377979483) (lf 7896134305132256542774)) (node (node (lf 12483674284) (lf 999446) (lf 12483674284) (lf 12483674284)) (lf 134704470319253) (lf 3326247) (lf 141296371580936))) (node (node (node (lf 110512261243017) (lf 141300532723782) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622839) (lf 134153707094086) (lf 16711622839) (lf 16711622839)) (lf 17114587343) (lf 3449251)) (node (node (lf 2080579607) (lf 9002677717688710758412) (lf 2080579607) (lf 2080579607)) (lf 14228717765) (lf 140753663492272) (lf 7527091329569755938856)) (node (node (lf 1351717) (lf 90169885884436) (lf 1351717) (lf 1351717)) (lf 114363102445710) (lf 140754602934462) (lf 9150512912042392404040)) (node (node (lf 3154436111) (lf 91269800181786) (lf 3154436111) (lf 3154436111)) (lf 103367511432038939215151126) (lf 3178821) (lf 1157552657113350158))) (node (node (node (lf 918828892453732493) (lf 5460866824533992112136) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685107373) (lf 15570255976) (lf 12685107373) (lf 12685107373)) (lf 2105561) (lf 9150485859658302554128)) (node (node (lf 828750302635262088) (lf 7305793435686459179020) (lf 828750302635262088) (lf 828750302635262088)) (lf 99135754527527676485861384) (lf 138555110105300) (lf 9372062974519473537064)) (node (node (lf 11745435815) (lf 891794098267668500) (lf 11745435815) (lf 11745435815)) (lf 14027432137) (lf 3514795) (lf 8043744299713359953998)) (node (node (lf 16174686383) (lf 8560181047596826542106) (lf 16174686383) (lf 16174686383)) (lf 8120901705) (lf 3244363) (lf 115457378631702))) (node (node (node (lf 82209907429036952849072140) (lf 891787497707847688) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292319) (lf 1108013059601662026) (lf 12819292319) (lf 12819292319)) (lf 1908841) (lf 8855419023669752184856)) (node (node (lf 85837127663781805736280084) (lf 1098956382188781582) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8560262142083443753096) (lf 1144050661371592886) (lf 7896134300734210031662)) (node (node (lf 128104447402149) (lf 747682203089190934) (lf 128104447402149) (lf 128104447402149)) (lf 14363033811) (lf 3424537) (lf 9298239996915272777818)) (node (node (lf 134702859460773) (lf 11006853156) (lf 134702859460773) (lf 134702859460773)) (lf 67626072694811) (lf 3490145) (lf 1157540564095877158)))) (node (node (node (node (lf 1188972293469110281) (lf 1157533969039278148) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 135252682408119) (lf 108864805060676) (lf 135252682408119) (lf 135252682408119)) (lf 16980353181) (lf 3408241)) (node (node (lf 5704687637) (lf 882780301943144456) (lf 5704687637) (lf 5704687637)) (lf 2105521) (lf 1639371844329504812) (lf 9150485867354883948574)) (node (node (lf 122608365592731) (lf 891790799732785166) (lf 122608365592731) (lf 122608365592731)) (lf 120960037978252) (lf 13946297033705831219258) (lf 9371909859828724056118)) (node (node (lf 11068316686594672459788) (lf 134148203823126) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 134705007206597) (lf 3522857) (lf 1157506477490077708))) (node (node (node (lf 42333143965709) (lf 141303619682378) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416524441) (lf 15570108490) (lf 12416524441) (lf 12416524441)) (lf 761937) (lf 3219847)) (node (node (lf 47830836387863) (lf 76970780180492) (lf 47830836387863) (lf 47830836387863)) (lf 1468229558850879559) (lf 7852679251) (lf 7600959370658021179432)) (node (node (lf 160532187643941) (lf 9932718100) (lf 160532187643941) (lf 160532187643941)) (lf 5436465229) (lf 1056881) (lf 9372026963314640552008)) (node (node (lf 11745419407) (lf 9076545766473557393434) (lf 11745419407) (lf 11745419407)) (lf 122609976631495) (lf 3342661) (lf 9932382228))) (node (node (node (lf 43433863553039) (lf 639585918843469832) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091061) (lf 16375562356) (lf 16980091061) (lf 16980091061)) (lf 942183) (lf 9372080975723843518480)) (node (node (lf 7969822190145161560200) (lf 891789700221157388) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 128107132035271) (lf 138554908508340) (lf 8855419034664868462636)) (node (node (lf 1384489) (lf 1098959680724090900) (lf 1384489) (lf 1384489)) (lf 16174948497) (lf 3211529) (lf 9371909873022863589454)) (node (node (lf 11879653521) (lf 9003056027753991962650) (lf 11879653521) (lf 11879653521)) (lf 16711885015) (lf 3391821) (lf 141303753916438))) (node (node (node (lf 97316511015053) (lf 7748326140072920563720) (lf 97316511015053) (lf 97316511015053)) (node (lf 17114325151) (lf 9003056058540317540434) (lf 17114325151) (lf 17114325151)) (lf 62129453998121) (lf 9372080980121890029592)) (node (node (lf 121506572230805) (lf 90169483231246) (lf 121506572230805) (lf 121506572230805)) (lf 181425459003467) (lf 66528440393833) (lf 9150666020136072118318)) (node (node (lf 128104984289445) (lf 1098962979258581014) (lf 128104984289445) (lf 128104984289445)) (lf 64327135158341) (lf 3440925) (lf 9372081028500401651824)) (node (node (lf 1098981675520925860) (lf 108862791794726) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 122060556427474) (lf 3228003) (lf 1157560355305472038)))) (node (node (node (node (lf 11342585993) (lf 1157559257807093828) (lf 11342585993) (lf 11342585993)) (node (lf 8120639543) (lf 13154222148) (lf 8120639543) (lf 8120639543)) (lf 6375989279) (lf 3178869)) (node (node (lf 99516339658901) (lf 1098953083654324232) (lf 99516339658901) (lf 99516339658901)) (lf 46734412161093) (lf 7583948847) (lf 9150666011339979096094)) (node (node (lf 270367) (lf 78073513459726) (lf 270367) (lf 270367)) (lf 5302214727) (lf 68727732019261) (lf 9372062982216054931510)) (node (node (lf 11879686285) (lf 1108019656671526934) (lf 11879686285) (lf 11879686285)) (lf 9003002018649834406084) (lf 3391797) (lf 141296640294924))) (node (node (node (lf 95118293082253) (lf 1157560358258262098) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685107355) (lf 999498) (lf 12685107355) (lf 12685107355)) (lf 1827025) (lf 3416479)) (node (node (lf 47832447049751) (lf 108861046964236) (lf 47832447049751) (lf 47832447049751)) (lf 14430052551) (lf 2007157) (lf 9298077839840896450600)) (node (node (lf 11544101029) (lf 134150351650836) (lf 11544101029) (lf 11544101029)) (lf 7583965261) (lf 2105585) (lf 9298086866831360507980)) (node (node (lf 3288719377) (lf 10335371290) (lf 3288719377) (lf 3288719377)) (lf 999917878962176198) (lf 3260743) (lf 141297177165844))) (node (node (node (lf 13892722831) (lf 7305577260705321746440) (lf 13892722831) (lf 13892722831)) (node (lf 4228309023) (lf 1107993268392116292) (lf 4228309023) (lf 4228309023)) (lf 7047274567) (lf 9371702677753190219800)) (node (node (lf 120409073885339) (lf 7305577264003856629774) (lf 120409073885339) (lf 120409073885339)) (lf 128107668906181) (lf 69827109511223) (lf 9372080991117006307372)) (node (node (lf 57727112241189) (lf 9003056024455457079316) (lf 57727112241189) (lf 57727112241189)) (lf 6107603027) (lf 3326221) (lf 9372062995410194464846)) (node (node (lf 64324987297813) (lf 7231871364596804927524) (lf 64324987297813) (lf 64324987297813)) (lf 14564368537) (lf 3424597) (lf 1157532866709061658))) (node (node (node (lf 6493974569610265067656) (lf 7231871349203642138632) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96718788214909369626001440) (lf 13282196222757367775272) (lf 9371765730346996776988)) (node (node (lf 8117414157133615939724) (lf 107761669537806) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 51132458688581) (lf 113643749955257345633878072) (lf 9371765743541136310324)) (node (node (lf 128104984289417) (lf 13153894422) (lf 128104984289417) (lf 128104984289417)) (lf 119311307530437) (lf 3195173) (lf 141302814277665)) (node (node (lf 9002857885867424645268) (lf 11140956198) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8389369941) (lf 3178857) (lf 17248600134))))))
set_option maxRecDepth 524288 in
private def p19415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c56a864d00222ca21e3c53b0a721c8429e871f0e2a130c151884685b7002c0c2414785b60f1c4238147054714f429d84ce828f0b6c0ab82fb01da003c162844f06ea0aac1a5881d054616bc2d885410a86161c2ab81468e27030c3e9414781da0b1429c800900160af400c87b10fe61c4c02b8146878f03b400785390a7a1c7c29d872108a2113c2248299052e0a5425f84c3098a1c5437f82ab06960e8c05283190012002c0418b0d008d0b6e076800f0a7214f438f853f0e3a14ec3908451089e112414a848f165a1b4c56a864d05b60c6417782e700660114237867f078e041c26286ff00162c321e3c5390a7a1c7c1e382bf0e2d041e29d85390e42092c201853f0e3a0d1c0e581250a7a1c7c2988299020d136629d85390e42092c201853f0e3a0d1c0e581250a7a1c7c298829909860f2c083c4ff0c5618b42a4854b0aea15a42f580f100de10e406c810700a2046c34a42db8a7214fc38e853b0e42123c3698b2d01da003c29e871f0a62113c2248299052a0a3c14e82ab0e2a130c1e583ff05b611bc27f862b0a9217741be809301ae19a404d8b2685b714ec29c872105561c5429e871f098614fc38e80ed001e123c3698297052a061c09d84d909562112076c5390a7a1c7c29f871d0a761c84228844f052e0a54076846f08ea1ad416d879305de061c247848d0da61c3409d82ab0dfe1364262879485b714e429f871d0a7a1c7c0768475004e1ad2085c53b0a721c84298844105320a24201824b087203c413f810b01b2046434a40ed8a7214f438f853f0e3a14ec3908451089e112414c829505b6123c24686d30e1a2cb43c08b2b063200cc02180450c9a19fc09281cb0806092c19c85670a9215d407880f301262c8c0764b2d8a7214f438f844f052a089c5968b2995c619a23c0c5390a7a1c7c38a853b0e42130c3c084cf0f291e0629c853d0e3e1c541e5853b0e42130c29884ff0c6215342ca862d0a9615a429f871d05b61234386848f0da611442248297051e2cbc19c831903560b84097884502ce136409d86b4867300cc021864d024a2ca216dc5390a7a1c7c29f871d0a761c84298879310860b6c1708b2f067218642a5862d165a1e0438a84c3079613fa3c0c5390a7a1c7c3c98b2d10860b6c170853f0e3a2cbc19c86190a96164c40e8829058a0dd43c083c707a219a401786b502ca2cde2368b3585722cce1538b31952616e2596c225044e1ad401786688f031e4c42182db05c214e429f871d165e0ce430c854b0c5a15bc3c0853d0e3e14ec3908531089e112427f84fd097e131459683a30dfe031c0518668867314e429f871d0a6211442248441095a0cfc19c83470e1a1c4c326831900ea0cca597c1c903961ad4016864c965b136c29c844f0882210c16d882907860eb438b4b2b8a7214fc38e853b0e420aac386848d0f260b8442140ed81b214e429e871f0a7e1c7429d87210a621144227844905320a3c04983a301fa12fc33f84ff164a03b4316848f091a152c369870d0ad20c64021864d03962ca61a38072964f19fc0228100964b092c20184ff0a4618ac31f863c96470f44590c0d30cd12b562288299052e010c04241f5827607d22dacad5029516162c185478bce16d2099c7e7103604cc2c2854705512c7e0fa84d0963b12fc0fc4b1b88ea203258cc40301e52c5e2628810962b0a94589c4590b5e2c4631a85f2961f1b9424f8712959b113c14c829501a520ee41d808f0fa52a861818aa08aab18d42aa458f8b1e2b3415c4b0d83a204ec0c04b0b878e14d410f825d09c209fc27e8b030b550d2e1a7834a96032c040794b0988820cca08dc2890882046a583c59f03c92c16094825104ca0a6a1a5c2ab05cd0b4e21282d3080a101c15842d386961154169832c9607152c3164b01887215d431f85e895ff04a420a804501fd17be31f85dc8bb3153c2f784388b3b1004249819b061216742f885d895fb18fc2cf4afb830a002c1764af984fe167c31f85a895ef04ac571844f05352bd607981e50aee2bce31785a095e304ec577c25303ed033e09580ce95db079c575c16b02812b9e0538ae701592ba611b8ae787be2b8a572c12b07c60352571c12b01a915862b086370b992b0622c8ac102912b8653f85cc8a67092c29945638c4a158a299c533080609fc07985a915bf18fc2ba4add871a0dc256dc63f0c2d18e6312863895b3068c02346078c6a181a56bc1f302851bb629f853b0a721bf437c848d0dd917062f385c095ab2acc2c345478a8e16da569ca9b056d2b462a3858e959f163c15d8acd8a8e170a565c6370ac12b261908aa4958f17042f3858c8e3714fc29e847708f21c6a552caa508b1173e31285ce958b151c2c245db8c22176a561c4591583162431b85f4957f06bc0a64abd858e0ada55dc08d0f912ae629e8539052a0a2410984ec956f0c145574ab58716133a559c6350af9157631a855c95630e340564aaf8a8a0bda556ca810b9d2aae29e853b071e133a554c4e50df52a9e270875e954b17ec2e982f895470c04550c2f7153f2a5415245d38bce174a2a2c5d308b215142fd4a9d85762a6e54385cc95330c0454bc2f705522a562e58a938c6a16ba548c53d0a720eec2754a8f8416052a546c30105512a2e22c82bb151317d4543c6370b752a162fb845895070efc2754a818c4a17da53fc6370b11) (ReplayFast.packedGroup 6 0x1b040d886530a761d342248299051e131426187010e8204ec36a804f0d06029408041b188a20a6414b802d010901c629e85390e9614ec3a6853f0e92112414c828f086a1c0403881b10276150436a8683091e040442380a509861d020d8c80d0a7a14fc2424071901a13e429c84350e0204bc29e874b0a7e112414c828f097e07cc08086830a821b0424582250a7214ec3a6828f08920a6408086830496100c090844f052a150c3298071001e00440b3c0d70cd901c629f85390e920d1c0e4853b0e9a14c414b828902ce16442c985490a9618f42b485ab0a4601c413f8051036206ec37645438a7e14e43a481c90a7a1d2c298845105320a5c042800f0056059c336859507a2153431884fe8a8314e421a8701101a14ec3a6853f0e92114414c8297027605f436a8085009e194a27cc53f0a7a05bc24244358a7a14ec0ee84d10a7214ec3a6853d0e96088c12384c5101a04bc298858503c2167c2d085490a9618ac32084ff09f210d429084b908b217d42a185bb0b1217cc2a085af0a7a14e43a5853b0e9a13143c18247101a14fc3a4845105320a5c242848302ae05f40b782c5010a1fd432981490296072c1528b0b103e0ae416a882a8b0b14fc29e848502de119c3fa43c788b22ab417a433996361b02167c2a50b0a04d20e0c5750c7e15b20a3c007010503ae1e88b24809f03ac0c8848f006a013c3cf41338a7e14f429d85390ef21dd436e848d00861d2a085c78d0f160b1c3c84107852e0a54000818481db14fc29e853b0a7214c422784490e421c7438f80ed0e160d0c1e78473028e04cc08386690246089c0e086d3038a123c25686190a9615bc2e2810b0192165c167410b821600cc29c81070cd203b4385845105320a5c0078013010a1932085c5390a7e1c74076870b068614f438f84730a761c840e086d3091e14c40e284ad0c3615342f685ad0c32152c2b786170a9216642ba8133108e131437f8249020e19a41138123028e0f3c14a828f033604bc0ff8093014a0314085867e838314e408386690266051c29f871d0a7a1c7c076870b08e614ec390845105320a5c14a828f078e131437f83390e1a123442185c703fe06ac05281c10092003c00a80830d6a001c58645c78a7e14f409d848a838314e429f871d0a761c8424687930a7a1c7c076870b08e6210c20081070cd2089c0998147079e0d0c2988297051200cc2e384ad038207240e586e50d6a19340b980750375171e091844f0892185c30c85490a96175c2b783090192165e14e809307450ce629c853d0e3e041c3348227024603b438583cf0a7e1c741a187150b2e00cc02280430cfe19340e583390ace15a42b585490a9615342ba856f0b5a17b408580c68b2f1c5429c853d0e3e14ec39083c7098a1bfc0838669044e14fc38e80ed0e1611cc1e7834308a2112414b828f063206ac14e812f02760b3c35a85c90392059c2a88596878f14e429e871f020e19a411381330a7e1c74076870b08e60f3c1a1853b0e4214c42288449108e13fc24686310e1a15342e38715059e0f1c14e83188e2b14e4083866901da1c2c007801315aa1932083c1470a7214fc38e853d0e3e03b43858473079e14ec3908531052e0a3c38a8717159a024c05180a10dfe19fc123822309fe041c31581ab0a9204bc5834717828e14e429e871f0a761c8426284d90dfd1c5609981470a7214fc38e853d0e3e03b438584730a761c842278299052a0a3c369848f1086211c26286ff014607fc06b869582fa04fa099c1330a7a14fc076848289b3028c56643c7806614e429f871d0a7a1c7c076870b08e60f3c1a18531044e13fc316854b020e048c2b4867f007e19340e58072820f00cc29c853f0e3a14f438f80ed0e1611cc1e7853b0e4214c45928107091a1934021870c826712fc0a383750a7214fc38e853d0e3e03b43858473079e14ec39084510892210c247848d0da61c341e383190066010c022864d0cfe041c11282230d6a1bfc09d8132878f14e429f871d0a761c8429e871f01da1c2c2398843091a1c3424786d3097e051c1e7844f05320a541ce83c70066010c022864d0cfe041c1138b20878f14e429f871d0a7a1c7c076870b08e61ef429d87211086123c369844f08920a6414b8295051e06ac080867f164204bc29c853f0e3a14f438f80ed0e1611cc1e78531044e026427f86ff0c6204ec2a686b50b2a072400a8166828f03b4157853b0a721c8429e871f0e2a130c29f871d01da1c2c2398451089e112414a81470e1a0c6401982a3108e123c3698043008a193433f84d9044a089c35a866900462b8a0a3c48d053e2072076c5390a7a1c7c29f871d0a761c840a3870d091a03b438a84c3099e211a076c5390a7e1c740a3870d067e14ec390848d080203b4007853d0e3e14c4228844f08920a641478695053a0f1c176846f0e2e19340e584ad0c2e15242eb8309006600dc33f8101014a0e7437f84c5108d1c5e29c853f0e3a03b4007845105320a5c041805d00be2c3a34ac0ed001e113c22882e7078f14e429f871d0a761c840a3870d091a03b4007844105320a5c14a828f0512002415f811d15ee1f4c38b8695016e19a20a3c0ed001e14e4228844f05320a5c14a828f0512051c35a83c7069600240418af70c9a004433443c78a7214fc38e81470d6a03b4007853b0e42113c14a83c7091e)) (q (ReplayFast.packedGroup 6 0x1eca2d4c0930a7214f429f8775095a19cc11383d1024600cc29d87770a62112422087cd018a16542b684bf0a9215d431e83430a421a2c07a83fb0f860fc43b845a58a9e17822cbc53f0a72114414c82970582001415f875d01061cdc32a801300aa1e1a2cac0930a7214f429f8775095a19cc11383d1024600cc29d87770faa031426184c50ada1d8c3828549014a15d41a1868a8b2314e429f844105120a6408e86a108a2107c20d875d0ed20b0419645898a7214fc22882970532020c32a858588820cec196875c8aa314ec29c853f0eee14f43ba84c3098a1d8c05187048a6715442d244ad852e0a54147828915ee00cc29f85390a761ddc29e8775089e0a6414a80d30126008c01284ad003a0004366848b03961a8432a82250efe1f443d781c70212040c29987e301ea1a2a2a1c82b0faa14fc29c844f088220f41df83a90ed10d1e11384fb019218cc2f885708687092c079433f8a7e14e419f83370eb9042e1a1810b102e0b2c40d41cb8a7e14e40e58473068d072e29f853903961cda2a0c43900de17b427cc54d0ad512b6227844105320a541448ae300020472087c57b021d123e322857a891b18dc311434382160b341a140eb80d20062027c53f0a7614e402780eb0eed0d1e23c86cc83c320841808838839711d435d40a18a7a14ec050809f09a500e61518038828f13843b441058a7a14ec29c877909c21daa075c4910dbd00e601c8001000a000c29d853901d614fc3bb845108820a5c14481bb0666041201cc0eb052a00e40f98ae6807300b40a380490071051e29d85390a7e1ddc2288299052e020c02e805f020b1bf424f8760807314ec29c853f0eee114414c8297051e02140d586570dbe00e4248879e81d70a5c14a828f051203ac05480ad03e62bdc0168297051e0074024814681d703ac08241478356203c027c53f0a72013a099c297052a0a3c144800315ed03ae1c781e1097e00b429e8539089e110414b8295051207cc0518133028e002c1df84eb042e03b40758339030d03ae227845105ce14fc29e85390a62122c0e4848d0396087c1a386bb0d0203ac335434788e6042c40d83438592209a0e5c53f0a7a113c22882e7091614e439c86750d9e005408541478a7e14f4228844f052e0a540c08147090a0bba0a3c295052e060429f853d0a72122c0e4848d03961ce433a86cf08ee051a0e5c295052e06040e4853f0a7a122c29c853103961aec340866b044a03ae23a80ea83970a5414b81810a7214c41e784730fce1fc43c8815d0cfa197c1138b24839314fc29e848b0a721dd433986cd0e6e11e40a3c0150f2104ce0f0853f0a7a0a5c14a8003028e04cc24181828267000c14a8289042603b4002844f08820efc0008299023a00b42288297006202040268191101e14fc29e848b0a72123409987690d421b3439b80bf08f21f420a3c0050a7e14f4228844f004e1214172404f891a124c36d402d8a7e14f4016804f036207240e58485028e0124151c53d0a760a8c05284d0867314fc29e8451089e0b9c24141e1873a0a8a0e5c28f052a00b40e4853d0a762c7a0a3c45105320a5c14a801f028e06020e4c5390a761d34016853d0e960a5414781f7162e1c020e2c2e1055905ce29f853d02e612120d8c02d0a7214ec3a6853f0e920a5c14781ab0daa123c407419b800202020b3c21301d9013e29e85390e9614fc3a48339005a0a5c14a81870006060a016c02d027e068c027407195121162016c04f006604bc29c853d0e9614ec3a6853f0e9214c4016872b079e0d0c23980710daa04ec38084c5048e088c27f81b10c55041629e853b09a101c60e2848f0492066c2568adb0b3100b60278033025e14e429d874d0a7e1d24082800f005a194c09281cb068e01cc2b385490b3201c4380813b0daa123c124819a80e314e4082802f0cda14f43a5853b0e9a13140384105809e14e429e874b0a761d3429f8749089e0a6414a8105098a130c380874102761b542478793009a02940e44105809e00cc097853d0a721d2c29d874d089e0a6414a81050ca60784341804d0806092c09d8701044613e4049809902cd13e60908af483c30a6402785390a761d3429f8749089e0a5401f86d5091e211c3c9814303e6072606b87bf0e2619b2082c04f00d2041409d804a820b14fc29c8749068e072c092804f006604bc29e874b0a761d34298844f05320a543808247044601c433680d7012607942cf85a10a92152c2b385a90aee01bc13f810516321a0a082c0510a7a14ec29c829901ea028408d84d30d3a04143f240718a7a14e43a582230a761d34123812f07a201c40d8c5490b3e0782038c53d0a721d2c11185310c5613fc2378434809f04bc29e85390e9614ec3a6853f0e92113c2248299052a0a3c038847308ea1cac36081b10ca6013c09281c902761c0412384f902021a0c2a080d70cda026425587be8a83088c007802f0cda0f4404c80c903ca2bf42b644f98a7a14e43a582230a761d34123853f0e9211d436084730e56024c0f2859f0a9215b427c800f005e19b41e880c889f311bc228844f05de0ac41ce84ab108d10d6228844f052e0a540138afa8393013c29c853d0e9614fc3a4807108e61cac23a86c10362194c29d874d08920a6414786d5091e1e7c42380350d062b5c080404f8a7214f43a5853f0e9201c4239872b08ea) (q (ReplayFast.packedGroup 6 0x17742ba853b0eee100c090853d0eea112426183cb00c60d0c1be8037053a00aa031c53f0a72113c14c82950126026c031406d8a7214fc2288297053200fc04286550a761ddc12584030242113c14a80f30f0a024c009806381ae19ca02fc5390a7e114414b8299007e021432a80290a9215d429d87770496100c090805f055600b401b8abb01e1017e29c853f08a20a5c14c803f010a19542248799006e00ae18c81b0805314ec29c853f0eee092c090803f0a7a1dd42988451089e112414c82970ada18ac0158705005219cc1e88227018e03140078093013602143b186550022004c366873700c604bc09d86db006a01b4177805f074501b60e1829d055600b41a0859c80c714c414b8295051e07fc0c3805f897e11bc27f40298a7214fc01587050c5614f43ba844f05320a5c14a828f0512034c57b855101461f543b181f3079600a411280230d9900a614c8295089e034c2a8803f0f320a5c144828f15ee14e429e853f0eea14c427f80290caa00d40d586da805715b429c853f0a7a1dd4031867300be0f3c39b8297052a0a3c144802515ed00a6014802b0395017e29c853d0a7e1dd4111853b0eee1314298862b09f6136c2b680630ce6017c56640658ed21384076405f8a7614e429f87770a7a1dd426281dd052a0a243ea84d3071e017c07681330425018e111812107a2026406240618a7614e429f877708060ffc34580a50ec5017e29c853d0a7e1dd422784410fae0f040a340458a7a14ec55a40418b5609fa01fc5390a7e12b4339803f0082002402f875d008a1f2c18f87cc808b14e429f803f095a19cc020805b0d42001c14a82890169010629c853d0a7e1dd4228844105320a5c14a82890106000c010801f023a072c24586a1016a1f4201fc5390a7e0a5c1448655008a00fc0078001000a000c0138737068a0104237806103761be2030c5390a7e11041448299023a1a8429e8775095a19cc11383d1024600cc29881bf00a601cc3d18569067e152c26d862d09f9010629f8539007e000c14b8655001e01140138737068a0a540c1812f0a7214fc2568673024600cc29d877703461b6c12481c3032e01cc2cc863f0acd00fe02285390a7e19542568673023600fc39b801300821e1c3c6853f0a7211442208333064a1d72020c53f0a7a001c2418106807f011402085390a7e195401f853d0eea12b4339822707a2048c29d87770a62112414c8295051e10d423781c700a2001c031875d067601b437c80610d42107c032827b03861b6c5868705098a026427f868b0c5203f42a980d9021d019629c853d0a7e1dd42568673044e0f4409180330a620a54144806f0ad2091c2a5825f00c901b629c853d0a7e1dd42568673044e0f4409180330a620a5414481bf00de15a4123854b04ba019631680ed09fa136c10c4063838e001c0288045086a11bc29c853f095a19cc32a811b008214f43ba822707a2048c019853b0eee14c4227806300ca1a8437c8261037e091c037806d08660d04061802d02220d2c2bd87630aa6130c31484fe848f14e429e853f0eea089c1e881230a761ddc29882950ad215ac2a5854d0c5a16b427f827f098a09243828b0d0db5071e29c853f095a19cc32a80450236114458480450a7214fc32a875d02ca1be402b87ab02cf0c7c3d64165852e0a240a7c14f0375046e29f85390a7a110414c8297052a0a24004800b023a0614350859709061da415e80b70eba01543d140458a7214fc32a84ad0ce6048c01986cd0022071c02281c90236152c2b4807300da0cec028875d057a162208dc1c7002214e429e853f0eea089c1e881230a621144227856f0b2618b4063810905da11bc0b284fd028a136c19f41098a7e14e4220829905120af4004875d0f0e047402a86a0808b14e429f86550d9a071c2568673002214f43ba822707a2048c019844105320a541448001000a000c08e86a1008a01cc2b4854b0ade02d406340458a7214fc228858480831eec01fc5390a7a14fc3ba84ad0ce6089c1e880330a761ddc14a828f0126010413e824b048e092434587050db603d40528aff007e00b432a834105e2003c00980110e6e1b3421a8b0d0562002c19c4041812614e429e853f0eea12b4339822707a200cc29d87770a620a640b3843708060ffc200868b0ec600b407a80a5008a010438286db0caa13140e182a302361a8408484ff08de0bc400980110e6e10d436642f182460324039856f0c5e15a2084c1230c5a18cc2a5854f0ad216ac2b8806f04fe042406242a38a7614e429f87770a7a1dd40528705098a19cc227800900020d2c39b82a300261e520b3c5390a7a14fc3ba84ad0ce6089c1e8853105e2002400080070b2211bc0b384fd09fe136c25f833f0b29059e04985390a7a14fc3ba84ad0ce6089c1e88123006614ec3bb844105320a54144862b0c6615242a785750ae20d0c062868b01ea046435080b5816a059a2d4c763014a1c122c8c451089e0a5c14a818505da072219fc53f0a72113c220829505120f0c10c8769017203b2178c0930a7214f429f8775095a19cc1e88123006614c4228844f0892110414c8289023a1a842c885a9016e1da42cb832d077e1d7455585c506d60e343b8830f005a0bc419f88350f5a2c0402780550d1600fc32a45c5895a14ec29c853f0eee14f43ba87630152130c07a87e50206) (ReplayFast.packedGroup 6 0x128424f801080db074c0404069894a0bd42e9861280cb1b8c55486f28047008c06a406385d21134175406184b6149a02fc34f080e1152027c129020100fe21d843f062900e60ef8934804f0e3c1b840138026000401380130a7614e429f853d08a2113c00482e70e76120c085403788da163c0a540278a7214ec14c82950026113c00080d50cee001c013802d08820a2410987210f9202e43b58ab90785009e29d85390a7a1de40088451089e00dc0138037002614ec29c829908a2113c14b82950002001c3c882ed030a035439d86d1002a19da013c47308ea1cec368802705d900de0048012805b14fc29e802185aa120a009c4410512004c001800508a20a5c19981bb0059004e29d853900421cec14c8451089e110414b82950512020c32b80370016035408e86770d46004c3c3805303761bf201bc0110a7614e429e877900421cec2398451088200dc3d7882710660cb41908760806f114414b80210a7e14f4220828909160ccc0a7802d8a7614e43b0802d0021008601b853b0a721d8429d8539002214f42278441052e0a2424f86fd037604cc0a9800b0cee1c842768020806f114422082bd066500861e18020805b127c37e402988a2110419840218a7614e4082876b01721f5a008c011000a14e429e853f0eea0a3c01f8449053200843458101012600b401b80a10ce6048c008800f0a620f441a384db089e110414a8289000608641e18064802300dc014803f0a7214fc010868b051e112414c81010a7614f4228801109a60e7418c40118a7214fc010868b051e00fc22482990202028401c85390a7e19cc2288297053200fc042865502361b340e48011021100e629f8539051e00fc224829900421a2c08080a50ec6018429e8775014219cc11383d1005200b4049853108a2113c18c829d06fa0abc2ee82ed0a9211bc31584fe806f00b44084029851e00fc22482990a7214fc010868b020200e401687a108a20a5c04286550f2a01ac01487b2805b0a3c01f8449053214e429f80210d16040429d87770a7a1dd426184c50b5100a6224803f051e0a6429c853f00421a2c08080390f4200b44238307103e0ac41c680090a85008601f853b0a7214fc3bb853d0eea114414c8297052a0a3c14480290042021457b86550ce6017c01680370f0a030c00887970d9a00e43d084c50e0a018c027879e80c70a5c147813b0355017e228803f08920c52010c03f08a21124010831503610086090853b0a7214fc3bb84030496026c01080f1007e114414c8297006e01a2010c5390a7e003c039876300c619cc29d87770806092c04d853d0eea0f44113805f01321c140498295051e2c742bc854f0c8615d42a4862b0a7214fc00780730ec6018c339853b0eee100c125809b0a7a1dd41e8822700be0264382803f0a6211442248297051e13fc2918315005a013c0d5813b03961e7401f844908a20c54010802c80bf048402f4063813614ec29c853f0eee092c2018121007e14f43ba853108a2113c2248299052e0a5414780d30aa2028c049870501de15dc2bc854b0a9e168432180630a4604bc0d5806c813714fc29c844908820a64144809a80e714e429f844908820a6414480730137036408c86a101b60fec3b840738a7214f429f8775079614ec3bb84c30496100c090803f0a621144227844905320a54039867301a6024c07785770af2152c2a785df0c860df4291829d062200b401c83070f4101ce1e58121044e026c02fc0c9038203ba015c5af055100a601f87990fa614e429f803f051e0a5c01481ab0db606543e2402980be00a42a485dd0a7614e429f8777080600fc29e877508a2113c2248299052a00ac18c829d05561d8c26183cb06fa024c04d80d30ce500ae015805f005a00fc3cc80218a7e14e401b80210ca9017e01485490c7a14ec29c853f0eee092c201803f0a7a1dd4298845108921cdc02f87630986148c1578319005a0a7c027881f09a604ec039406d862a013c016405f8a7214fc02f809300e601b43828099159a19ca039c53f0a7214f43ba81cb09161f42036c02b025e00a42a485990a7214fc09d816d02fa1b6c083853b0a7214fc3bb824b007e114414c82970102195401a81c3032d017e015812f005215242cf85750a7614e429f87770496100c090803f0a7a1dd42288299052e0d0c031870500be01a60cd865480bf14fc29c8069006a017c36d4063898a088c0f2405f82761364018402b805215242ba853b0a7214fc3bb8403024200fc29e877508a20a6414b80850caa00ac3b18073097e1314382806d068600d436d813b00be1cdc0e480a300c5017e29c853f00521524015805f0ec501b629f853900561d8c2288297053200fc04286550bae15d429d87770806113c2248295012601b406b83a30ce60a74155802d006e0d0405a830880e714fc29c80290a9200ac3b1863d0aea14ec3bb824b080614c4290807300be01b205ac04f0f0a04ec00886cc80db14e429f8299052a113c04980d70ce602643828451052e00fc04286550e6e0724036813b006a1b6a039c5390a7e114414b8299007e021432a853b0eee092c2018121089211041a180ef006e03640d8831905561cdc031839d071a0fe441e83ef0ee1018e29c853f08a20a5c14c803f010a1954227829501ae1e240098672805714e429f8451052e0a6401f80850caa)))) (q (q (ReplayFast.packedGroup 6 0xddc2664579860a0c0445e41d583aa0cba2bbca85067e173c2e084368aeb0b3423e457186420bd22b7c3a7057115ae166809a8ad308c40c241e982f607a40a0406d86a601b2063c0c706dd0536105814c8acf0dd4546456585f20fa41b8455f870e0dc221bc321086e0ada2adc3010ab32a1419f85cf0a8e155e17b83e906e2154e1ba82a88aa30e2c157454f87120dc212dc3a504b5153611c82488a970b54156454987160dba1afca85067e173c2a3835e80ef01dc0234545811e25b22a1c31f078d14be1a6832e8a4f12ac23e4525811e25fa291c2e1055d148604789808a33057409a450b80e2141a284c3490559141e18f82ba89ff023c4be414d88d6053227ec071057113ee1ba82b089ef0c041e344e79626026a272c2af055a0f4c206845489b32a5417a44c582ba2b021afc2a906be0bda261c2cb057112c61908a9d05e912be0f48aea895b0d4c04144a187ca02aa24fc1ed028512760478974861b0c34158449584de047201dc30500d600ea246c1dd09a911de1808a9f05e911d6064848d09cd1166047896e887314642548494886f0bd416282fb055910d607a80e688670c1417a441f86420aea200c0f501590ffe1ce82b0826711840994023846e008a090c53509f903c609080f081df048407741238a6a13ea037c12500dd031609180c487f317c42f143d18b4e157a1e0c5a70ab50ef62f38558875718742cd43a38c2218821bec6250c150d2e31b8600868f18dc2ab43438c6a187a1a0c6350bfd0cfe2fd8458867717ac21c43398bd210e213fc5ad04fd047e2958463094d043608f810c80c314ec030406d825a01b219ac3db06950cce1188af0810b04b4042407f825a01fa041c12d010503f609480fc81ff04a407f411d824e0472197c53f09610c6629f84ae81af04ac06b40d182560342184c53d0a150bae29e8508849314f428341ff88ce2afa0e4c5390a5d05ce29d852682db14ec2924167811e25ea099c15f0295046608c8a59097a291a08cc4bb09722922085c4591502183a050c335087e0cba04dc3010549004e29e80130a7213b4085853f01360544242409b9572004e04d810b02da0284417882d0a56004c08c80451056146c414411982e60ce2050c2950512085c220845103920ccc04d844f078611940b380ed109a20e405082e480cb03b40398064820b2a1c2bf409b8ffe0bac0828815013604ca082c1c9023204120e4c00702d9042e08587fe830f17cc22c410b8a7a14e42288441021613ac1d2832b157211940038167057616ec31b85cd101a20544078187095607fa0c3c2f91005042e08588148307151417c83e903920dca076c0ed0a7a14e40c3410b85e2042c228844106560924003816703060e9405084651515060e178810b08a211041958249000e059c0c180a108ca0a54144821701da20e4172c54505f2096e1f483728307119429c87570a56060c41c416784b6059a124c53d0a72114422787f10fee1fb4295831f00221d7c27b84730fea1cc402282e483930e94545418383920aec1f481b682170bc4228844f089211041de810a8267113c22083bd08a2001c19981330a720c243ab410b86560fdc0c1809b021506de54d82f882171144220832b0392096c039831f0f5a20e40db852b0215060e224844107ee113c1de81830fda0c7c0e44105849204143d4402b8b7218d4015421596660ada0e0cb31054904661448295042a04640e0881286130c943d442f1828a2ae440a813300222034255880e85d714f429c844f08822a0a174c2c705570ddc15342a1858e0a82151c5a70ac9036e23680da85330eb415d40ed8a7a14e414c8aa701d90a6626e84e50e2109f6039810880ab1a5c02a864e821314fc084827d08f211d4396427d8a7e14f43ac84770e5d09ee308862684c3184431d4187830e1d5a0a3c53d028d042629f853d021104160288289052e06ec22084510666113c1de87ff064a0412124c82f049221320c1c2610fed053e29e8182828f051c0a786a908e61a920c1c1830d9211cc35c42618fd60e9c3f7425b86460c94411424b86022aba124c3a71081091e22c8b110af9089629f853b00221dbc288872683ff14fc29d80110a1e1d6a0f2c4b50a36116428b86390bed072e25584a4839314ec29c87550eae143c3a741c78c4a183a0e1ca7f0b61070629580ec83632c4c154419b87e20be20c1c53f0a7a1ccc3b684790d8d051e29f853d028d05b61448295042a204c08c80ed0a56205204dc09b030620b204dc09b02d9065e3af86f1093a1d62082c53f0a72041437741878e1e137c3a94183904a0eac3e5411982321fa205ac53f0a7a14ec05a416d907e0ea43eb41538b820aea083c53d0a7200440e5810708ee1ce20a7c47508ee1ba20a3c6f70d4e11e437341338a56204a08dc5f908b1044629f853d02221c6c38384750e110466409820b0f91044629f853d0d621acc23986ac821f2b0c0a5410b9072208c29c844f08821f341e183ad0de9042636186c508e61ada083c53d0a72072c36740658a7a14e403241058eae12743a8406580ca041426f84dd0dc1041629c853d00ca03b427086f48203173425380f38c6e183206dcacf02990356425883f008a2082069c5fd08b103262fa8458818f0e9415d40b58ee61b2c23c8734814312e4409409b874e202a04cc3010fbd020616382a480e7) (ReplayFast.packedGroup 6 0xb961d282e48b8b0b2415345bb8b7615ec47645bb811e24122d7c4f5099516ae18082f28b4f0b1c20b45a185922cda2cec0d304022b440a5459587760dba249c11b01a606c41d18ac5099a124c09c4593860206c22bdc08f11cd15ce1ed839e872f117c1cb41cf839e0cba2b7c4b70af5149e22d85268adb11842d7456188d215ba283c4650a0d14fe1ce82ae89bb0b7c26e453d88ce168220bc46d0571008e0958022835309dc0d44165847605920fac41303e9018620b806083fb07f423f440f859a0a9a12cc259081e05ca06dc325035e036a29dc2850522084a274c4b909d114e621381c88a6317bc2b6451f830e0d0c266451d87760dca274c4630a5613a2288c38b06e1143e28084828a1b140424244fd87d62aba272c46d0295138621183be872f0b1c27e40d78466028c1ef80d6810b074c042439187220e5c032428f864606bc14741b9871a0ac20d9c1b90366015226ec37f055d072e22d8a85038e072a24cc2d5090d123e0ca8134859f0b240ae82ce821b146c25a8593093103be077810d091e15ca24dc501091111e65498ab3054e027409b4473859200da19dc0e30816013a17fc45b064a2af217ec2fd05fe0cea0d4c4310239069e0d381a900a911c62a3860488a31144237c323064a289a22ac40902e51146480831f1205113e0b7823502810a5e211829688930c0c26c82a888831054027442f8822013a210c143046204fa20ec17902810f3e0d180450462050a19ec06b00310ce651582c914390cc609f825302810c5e0b7813e86270c5c223831285e3068456c825502850b6e27684f307ae0c22169c42f03910b061e085b6857b0b24152429b8186006a14cc21908fd0a5e1ea805e852b0c8c17c428f85f2158402c426984d20472144c16f091109f623482b88433170430241fd94fe2a1c15c84e1029507ee1eb82ea83eb09640b941e187ca08ec06b416587ca0c22091c04d0092074c04141118712042e05680a904662b8a008c01109c9017e008805e820f004416940ed80222c12032c01108a90156008829a806707f414581fa805b116c2ca402988c6042a009c16102910046009802d0a7e14f4005801103ea0b0415f848302461fc2008c02d001600243d28451052e001404184410512047429f853d052a08643fb802905820afc24182db0fe2004401981070222137c02a4029805a002c3fb82950512086400487a5100600a419180ec805b200c29f853d08a2112417884850906004c004802d057a0afc0b2830f03ea01943da884903c206bc19186ea80cb0a54144814503ea08640324037875a082c01b4123852e0a5400281850245098e53f81fe844f11b40a4422588d20a62111c4b9067d07d629e853909d5053e2308ac0828f0c0c1e341238b4e051a085c11f0972042a084c0f5009903c622f82b681c3119c54240d5958607fa015c02b057502de0ae8036816b0c8c1e3409f8642167204cc2fb0b3901ce1c6836e808b068c09f403388de0b6c0844011902a0b1429e853b00e6004419880b50a22143c286851d0a3e146c04c803308e2011404f8aaf099e20da04fc53f08a21124187818715261d14008853d0a720dd42d584eb0e8613741548820808b0abc05b809f0236176c1ba829d008a0e7406a83a506d22abc41840d5802214fc29e85390eca137427580d501161f0205bc44908820fdc022809f955e20da019c0110a7e14f4228844908821db4394874707ee0fec06f80e1062a0c3c06c86890d3e00cc1578263084203c41c685ab0ae62b343b3848f0ce202dc0864099866202d403980110a2214fc29e849301321ca40c686d8813302d4198849300e60044287853f0892110404c80d907f608940c686d681330b1403982fb016a0ab423880110132107404f80110936206204fc33108de0b1417d82ad03e9026619882c505f602d41568099029e0f3c19e851d0a620ce404f8adf0245053e3bd83010ef9026604c87e082470b140398331002202d4287851d0a3e048c28d846f029e07d616683010b7609f20a7c0110a7e14f429d85391032207c18284cf01e216ac275868509ba0782091c2fb0a7e1a1c15680f1060e0c1440c409f866202d428e83cf0a620cf42ec84790926146c03980110a1e0b1404f80b506620bec03980110a1e0b1429f844f08820a54144812301be0ab40f084df09ba1c643b2821900160f0a091c2fb066202d428d80730022143c28882c50a7e14f429d8225055a078426e87250b56133c391829f103d027e31984490882136c09182270446027c2e283f6813f14fc14a828f029e1b5c3378703013e07d205ac07308de0b1405a801305b70a5c14a82db000a004a198c0730022004c29585c680e711cc0098451088201cc00483308b8f2124548883a80e7169c03945c59522004a2ddc0050f1d16be0af81488b5b077c09b45ab889211041b583f68207040c02c45a98b820ada2d3c2970512002400581ba8b4306bc0a4419796260a9a039c0730a7e14f429c81968b3f0c7c232859d95a60bd224dc50d0a1e2a92039c0730a7e14f429c86f709361bea13ec83310460b1c40c414784fa051a2cdc2c70381166659882b68383070415b4597880a0fea1edc3db07a60b0a2cac4ab092e164e1be8a848b230b14243458f874e0aea2c4c31f05e90f461e885d48b0b0e942bec37506dd155e18085568af7)) (q (ReplayFast.packedGroup 6 0x1562341c37306de0fa41ba8a9889b30af419084d88c770c0431d467981ca09a407342b985720cfa333c3210305198e2308a68857317042a382b9054f0e942be82a68cc30dbc1f486b68cb70c0404f4611863e18442e080f08cb30b1c16688988b5f0dd42d7464b80f201222a7c3f30a9d191e54385068b2b0e342ca4645858e0204598868080af015c00c4637860a04320c0c23703010f561ea80648c4f12f44e5462188ae12c2015c4570055106e11c805487cb0e3c1b742df85be0aba077c23b07ca2b8a012c02515c902fe20d80bf01dd180e1dc837284cf0934133805489fb12f427e45c9897a0fac55244c3832a0c1425584c2892f02444df437d8956149c24b837d0c0502a62e480a88bf711a425d80710ac10a361c5829683770a3414081bb031d17c644182c7110917860af887f058e220219cc3390a130b2c1668a1689ff17ec49e432f89fe27ea0edc1db065d033e11980ce83670e3414b4107884a10141bf81b300ca041c2844277886209dc0e4451788ce0352229c34908970b74156444386de17c41b943a9855a0c2c00843938c6e12f43104231851608c407f439188be2b22113c46d159e089a196c465067d00d601a8392852f00d414b4327806a1a1a188c0350d050a4e01a85e0850f00d43224217806a189a0d9c035064d069e01a8390825b00d40d3412b806a06ca008c0350021017e01a805e820f00d40834065806a019202ac03500a9031e1ba80c680a70fd41b9403580a61a8c01a86b10f7104a603883a8824f0c7c0cd40af896a145a01ac44b08a600d4188869d0ff100c6199803080a7021c3e34035900200d4096812900921e6a01ac6970d4a1fe4149812d024e04a4143812b06061a4c3338217015e196432d8647006a19840c486b900a6198a057c7c7015e04b409383030d26001c35287c7088604a4229864b0cf200d434781890d221ae434c832d01661a841dd869a8d73001c3d346678ff20c0c333469385260a1c10986678f8e049c09586b90d2602bc33346b98f8e049c09580bb0162196a35bc375152d1a7609681290d3a0122014c1af00511ad655985ac8d67057409b469980a6015c34c46b1825204ac1c680a88d5b05740a446a985aa0aba353c16f02a91a96093812901c51a8e403808f0f8d1a8622181270252112c1fb80e48d3f0514006469d853a114c225830e83830b2423681c08d2f1f1c04687da87270e4c1cc80648d1708e42afc1d10309128e29584a289430f7425044c78006002c031416d82da11542af817287b30f641ef836e88ff04ec26b421f8346063a0bac19d02ea04fa04bc15f08c20b1c2cd82b7042a16e42e18a8707fa2acc1a08ad1026e11fc0a58243043e0f2c263809703c6168c2d2837b06c2032201bc161059600da2f0c2290bc103fe05380ab082203fa344c463030d1a1e202842700c905a60b4819d027d11e62aa815d08f2006a14bc29706dd1a160b781408d0710141e9842300c90a5e14b82ae89a3128426a422f845208bc268468188be0ae214bc2b1052e0dc233fc1f3028119f607a84ac816f0b2405b459b88be166a0e7c355039d19de0ec8231030119d657180aa8ce703d40714671846607da337c35503a903060ee80c1015519b6571844501fd193e0be81408c9b19342368a8714fe0adc3278226807b064401e466b89ea122232fc3510cbd19a6244865f83b20cba32bc501099d195623184671419194e2338a088107075c041464f82ae1642274c46309d1193625484a48c8b127c57680548c87055c0a5464188c62672129c25303f118fe11b8ae282f307740bc84d48c7b055c022463b860622e231bc9dd09761882261c4c3026910ae21581c88c6b119c23189b68bff17fc275448d89ea1232274c11b04f709ec274449f8342127a319c50109a918c60d18ad685830b340b0840f05820a6a317c1a302850fe61fc85a28c5b1404275462b8a02050c314c4d504b30964268462780aa06cc312c241031d188e48784b5121507ee26b84cf046a07ea310c9d30972275230fca470966291230ec90d0972243a30dca050972280a30cc4b91395185e0e484f28653082c4a0432786520c9c03246138646116c552461188b60cfa2fbc4710bed183e47e84611231183625e8a328c17116c23389b28c03116c23389fc80d30c8c03445ff89e209c41694537845e0c2220fc321036e107a29ac5370a6a11ea2fec43d0239124e22f84928bf7077c52844938926061a040c3070101124e549808086f30de40ef84928bf30de40ef84b509251666164859882f313d423f413d82f2079c09e456f8a3615ba2fbc15f0a4d16662cc82bc8beb057c2d6458185920ada261c581092d111e22f84c2865710ec223832a87530ea415d4491858e2acc5498341026a0204248847c87430f4c1d045f3887611141df40fd808e012c20a80fc8be310942cb45ef82be057442c45ed81ea02a22f5c25303ed178e223840d024512b602384ad0099172611983d915c5095616385c884a7095412985e3051a09541298083008d17a61a9830e8a2f146c28b45e786021194557458186fa1602128c30f0245037e06f825084eb09d427645e3809a0d4c02345e184ca015213ec2c904f9094612880fc89cf0b2427345438602150a2efc3f1155d1776139811c8bb3239c04688f08baf10fc1fd45c9859221622e3c2390611) (q (ReplayFast.packedGroup 6 0x26bc4e482051346030427d81fb08d612ec0648a7f093a057c368897083f726fc23586ed03f621cc37883c089f726fc376869908d6132e1ce86e7056107ee37381c48183268c10280c103f6132a266c9c3138e17d449544cb8e1a13321e0c70d08d6103a137c9cf0002199c47a41fb938208144d181fb018313ec4e080c104de0b84439426f939611ac30c811b07461a8c56284d104de148c1ba89c71256077c2d684cb02ae19aa060c46b001e057413784d1071a0b144e586a307822b1400d80c1026d13ee4e0838b0a4621cc30c846b0de2103a137c9cb10e611ac0ae89c70d462b142d6892a8043126401086cb0a9907ee1c585490a2207ec137445983661c121f7c371074f0dbc1c9c3e9074a06da1b4c92d010e25da0e1c1c30a91081610289ba853f0fa435c4205840a2722104c3eb049508161f7845907de08141ad8393137e08244de846b0236176c1f583a70bf60da414f84fc841326fc4e8835b07260e9c235850a840b15141f7846b06b60e4c4df86ed07d61a2c559808b000a08244e284fb040908261258878840b11ac0ae840f0d66146456082050412090c0f181bd0fba1f6457c45458a8a0fbe4e483ef0ab626c22dfc187067e2a4c2e98557137d156e4da89b90c6a26fc25c855a87f70dc41fd836e899b1bc42df89c287df26fc38784cd07261c444e6846b01922a1c1f789728e2311ac4b9820b081e001443b44cd8c3211ac4df8187067e2a4c2e984cc8e1f269c4df89ad135612e4235855a8e1b12cc25c89da8de3082c4b845bf88d61b7a2c9c8f3000221d227dc3770b2513362ab89c4891b23c40008872881f0574087427b84f616fa0bcc0d3030e065c562834106ea05e409b402f83e614fc01784b68663043428d82fb09f6133214cc1f3073a18cc26a4227864a06bc1134247848e1b720b8c1b302de05c40a08331051a07e2082c299091a04121d8c38705c601920e1c3bb076e0ec41c581fb0de20192009c40f0386004a20ec1e708391c2e22f82c70cb51c2619184f68e0f06bc560466186021982382c929010e25b21d0c36b07411c0e21384f2885713b421584f08e03021c4c543d588460f5231fc08b12810f8e1f1802f0c7d1bfe047898886530ca449146fd8606231a37dc9c10df3023c4b846f787d60fc44e04537939602344c740d187b20342275c4eb0a6e13ca12bca3f0a3628e20fac1f502e6095c0a142df85be1bba35dc955032a22aa1e9c3d30d751bd625588d283f707ec20485108de70194186c3850619128e25584a28de30b4415746ef85aa19a2373c2fb09f91b163628588839f17540e746618776198428e46d988ca16a619683250b510f5e0d483d68d931b6436486e702c6281a0a7c161029d1bb604789788dd702344c246e9930a02344e046e782ba1b2223ec16108c211f2372c889011e21b2371c1ef00a91b864d083771335106e0e8841a8b570c0454f85aa8dbf057c08746c7916a18ec45b46a38972034a133c20b09d104161338105088d0a6622f816305960a6422346818166006a32fc20b0b6917c61a58372883f0e941f4841e85570b24155453988da16020e7c5b70aad01b60d281ba8087010c036417182e2141424286a3039e0a2219ec2cd067912de1ce80aa844b0c9411243ef863e08921f6c3ed14920fc451a43ed87da0fbc51f41cb896e12f452b41219606048206bc1af0395033e06b80cf03ce2b9415744838912197c24140ad82c214f2054c0a9015910e61808a8d054a0dd416284388697140431684f104e214e2034c1af00d107f6165816108d20d2c0fe43558a021434244835505cd13461c682ae85430b1c15085850d01099e0b1813684bf0a1413340bf84be02fa1cac39509a103161e680c482030c8c08045098a1217c2248c45f09211a6e25b869a8d2f101c34b44e9897213a2143c169050d17ce28084cf04ae18ca188c6c706210f5e27984ed0be61b1c21683d700c9004e23080128dbb065428c46698cd2120a1a6c34d090d00e6517803913c514c623385308db7041409a4345913a12ac44d406f868a01ba36cc6c9112a057c43f44398cae10e428746d787760b0a36ac3f500c90fee21183c3088a0fea369c2c9082d083e108820f00a902a6054836e805b0c14016422388ba0b2c2d4822285bf0f7416f46d188d62a3a367c2c70a4d1b3607a80468d970b5424183dd0d51036e1d6820b01b514c6192853d035e162c0e384a48a27144c25342219152021c459403b832a00ea062c09d04420dec29880c48bc3058c2f046c990fa27cc0b089de86af104c0b941db86ae076a363c43f089a0efa362c6470b991ae635c83728d1712f40c3422388d2088a26ac1f315ae19fc34584d48d8713c4276826b08551b0607a80a68d770e1403246b9874a141a35bc2af069e0c522d3c4571669054e1968465064a054a0dbc31f036e141a153c2a70b4d00461a880108d630fd430146a588220e7a10cc21901e109ce25a833e84df108c1fd426584ca09bc071426784ce09cc07146a382d6083c0aa46a185e203f234ec177027d1a6e25e84bb14f91a66047808b124104060808294852709341494697884a0d2403243e187c20922083c2d507760b0c354810706e51a4e191830305e9015e02b81488d2308dc0c2461185961842347c31f0b3509f613e8b3105791a1e18381b08b6b16d409b45598606) (ReplayFast.packedGroup 6 0x15241ed80bb11ce23fc48388dd07760dbc00283750582215205dc3bb07ca051430080bb0d160eec1f2815f035e15b45608ad10a261bea05dc6db130d014e029890d121e23dc1db88e7097211ac105840f000a2152029c021076e119c0148059064606bc05d8a590a260a8c5688052817706bc25c814d0df616342df802681630a5414785cd0176098a02cc46701a60a8c5688323035e014e0ff80bb00b1008601083b700a6239c4c7898b096a119c19185931549014e01083b711ce00a64c7898d064600a2010c0210776014c060820109e213cc0b280b081830edc0a286010182188c48386df11ed03060a2860101aa030415f81330b1a174c2cb851c857f293c25a8a4a818327ac25a89ee80a700841dd800500a6080427884f301de02c60d480bb016202f432e4053800a0edc029862310aa0cf447b405380420eec1db8145011a147406083e907ea1c4c36b831b05f2098c2e64021800a1c541db80530042119c08780d315a207fc2f788f680a71c541db80530043082c23389ed121a1514448401185aa004416f80210a960b0c1a8852e80a71c541db80530a2e2432029c3b7028a11ac0878157011a030402984f508ea0e941b9836f07e60fd41ee80650e260d34161405389120b5c16c82bf00a5144e19185d50c2a144c14a43d5897225a2177c3d505dd1a2e497808712f5186e49e808713111236246892a8c27262c043893e859b1a2c499417982c60b340bc44a39446111e25c8a24876f002c1db8447077614741f486f113fa0f9447d8a05140212d4309444791f6111c4ff8a050c36280c22e8a85038e0c8c25147158e2a12d42598a588e2b295425c8a568df3294c25a8a508b7f0fa42df467583e607a41c783950ce9082625e82088b1f11b410a4111888a044223ec46508f90b7e22682de84bf0a0c12f4231846e08c2209c4690b1d0a66017829883eb104c0fa406988ce01a2145c0890515133623684cc8ddf024437c43a1880a0e82017c02f0cfd0c461b5831081bf102c06f4447876e002c4fe43b78016111c16a84d10de10046083828d00420edc16a80110a9514be01086ef0a5e0a44124471385ae0b6438644478016111c1dd837306de0fa41ba871193ea2a644ff444791f6186c4fa8a03088e27fa387c1950c6d044607b811080a7014c386c06507e60db420886788e13239c04388dc8e0b263404389408df7263c04389428de325f4043893084a310fc12846ed83d60092061c00110bd005e06180168dcf000444146db810e24ea365c08d05611ae60fe8886854f151c15346a580022212351c00111151a66235846114dd143624d866f0a191a4e2908a288d1f021c436468b810e25fa341c9350cd7021c4c046638c12260a330c67300b61b32329c14508da194a32bc5251435193627d86479272021c4c2436381922a945438363057517d62fa8993010e254231ac3011279189e0af8461021d1866429800511bd0cee19d80e88c17023c4c34609810e24da2fdca350bef023c4c145f5811624da2edc32305e915f61d2857d0b8909be164831f04dd16fe2e982948b5f14f4113858d074a174c1b9859787d20a522c9c3e90a3915961d285cb06de2a4c2a9455b860212c41d286828aa3022449a41fb864a06bc0fd454d840207fa2a2c1af0989150e05386a5015514c63498ae10a79149e34985cf01c114462cc887a89f7022c0478922867b119c207416182c20cf206bc32501ad13660af848e80af11b40ae85810592015a266c46b0cc51236044808d124511f618f8aa488f30b342fb856a87df0c7c1f7411f835e047a1c9c54907261442238c2c90a7211e42dc4459804e0e4c1f243ef88920dd41f743c1859209ba1c8c62713810ac637d83c1072102661ce853f05620b1404c444788c61c221c8c39113750ade25a82e484df085413782b6881311942a143918722002c4df89bd138a0c04001800710e6136447842e5864211941728152874f119418f85c88307119418f8182853f170414f4391818226ba1b4c38d074e2b72078c0f1042a09be2de83750b9e1592117c31f056d030637c80c0834f069c2674205895614c2060c3690c1627040608369040a102422389a3137a09bc00789bf138e08bc0c38ab3099a2b7424683e90721111e4d189c3137a271c439822f0192061c5438ab3088e13341d2807288130a3410240c193820da410280c107ab070c1dd851d06de0dfc2cb838b884e13aa137c9bf13b2275c25a826e84330c7c10c852686d31be41b4435787fe0e742f983570cad0da623382050182270422c81b307160da4117818715660d0c49581df0b5a055c0ae887305c2148c2d7848887170e2c2a8865705ba15241b8840907a9116622c89a6878306cc495828b810e25c2102c6f91376270410289bf01820a2c4e282ef0782025c4e143c18a8a273c18084ab00d2164c166856b08e211f2145c9bf13560c044d482ef09f508164e080c1137e0f042a689bd138a08144e3822f896a272a102c501040a191c1d2862d069613c4138836d04260e1c1458173045d15361e089c5137a11b42df43c187822712221c2c908f1025e0af82c7063e03c404b86da87b70eec1a5851c85df0eec1b9836f0886165c36b83db087e0014177454588da11844e744fb8d1e269224ec31f0b310f0633089be840b16c4304843883f711b4079864c8183))))) (q (q (q (ReplayFast.packedGroup 6 0x942137c23f00d90856301867883c301ec366411d850204720d3c429023903c622d86408077117c16380f0802b00ec00a82b682e7060c3314153811e262c17489868153232425a88cc81330a2c2464015800602a401d801510aa0acc22884650132054c1e088fe82a70264054801500760e4c31181828153005448140998b76005601d8015013202a40a9826f02e6078422c82cc82e7220c38583010812222c31083a506e60d2c2314153815205cc13781e11442054c51241739106223c446840902c712d444940a98642069c0548173148502a619081e102e6286a04cc01500760acc04c82d7110e02a422b8a1908de040416482b5042a18141ba84cf02c50b5e00a803b015207c651a84bd147d02a6232833f0b8202a204cc0150076221c04c8129947612d451f4099864a119419f85c10b022862019c1cb06fd005601d8033002a0e4c01d8033064200540948465130a02641b741a7911205ce0db831a80670054146801500760acc01985f50a7e0ffc1ab834f05da111421e8395034e07c40b940338566112c08c80330a7e0b142d44033864a0acc2258119067e170432384130c7d005600a803b00660da417286fb096a184a0a9c4b5030501ce347885c802b00cc4438a3f147612d401d82b308de02840a986d905ae0e941658ac500e60052019c0330a160dfc01d84650aed142e01d8033025306dc190831a806728d40e5803b056611bc2328129130500560198014883f0f9420f8026899f140426785f302d90ad616485c10a8e15f415a450381ea048a23bc4650a150b5e23280d283c30c8416484768153221c0548a18802b0b1451b893703be16b40ab80150912078433240a988ca0c942c0403b815200ec4f140a98022059c01dc50300162404513866b126a00ec0018a2d130202344de80f505ae02a450b403b917e000c4428a2708de00ec51645118bda19c4200450380161a4a1f9c0ef07e62b8a1e8c39d0a7e100437685ec81530c042ed85cb1526154c054403b88660f4401d44eb871e02a216bc0f5051a0b5a1aac3b306a90f4e19183d289d30ea452444d18aa226f2254c08f1315129e1818a5c82c728dc51c8a19110e12ac0b18574894b1bbc37444758646244a1f0c37307c20dc2137c88d04de287a234ca33097228c2231c71508c612e4448826f0726288a231c393112609bc512444b88c6119451843f3889a19a21f0c3a506ea169a080c10114790f7600882b713c50f6e18f843287ab117c2348a4c867b0cf40dbc36506ce06da1e9c4630b910eee2cd8a4086db04541fb432b86560db21cbc465072d0ede23184a482cb059424343a187420d2a1d4c08f131d0e5e231845b14d10dfe52484b5148902065208a1b14860204461436f810e24e2076c0e901da03921b6c42507ed013e02780e886bf102c1fb427b875a09ea196c4b508f90b5e1c682d715610ade0b3835f13ca27bc47b82b70d1611644f5429f8bce0a7c196435f86be279418f846513d20c04000851086c70c0c2cf435f93c2059c0d9868a85bf0a5c1bf82df06e60fd4379834d8616112a16fc3b905be0ea213dc27b0a0d0cf618f831b88ca0d8a133c3ad04cd0c26222843d07ed069e28181a685730b2415c426f88ca09ba177c0710b010b7e16e83d285b30c441e1842d01c90b5e2f682330bd50b562b18acb0b7a173421b42c38a021b0a08fc325023d059e0b389e685830b1c16042a1867e17042a382a085830e5c2c2819683fb07f4064404f847e013c07242a389521642147c23f031d098e1b383611531092e181835e83cb116c05a41c3895601a20a6c46308b629e2083c69b0c3d02ee22d8463142501d605d896680a7068c03a86a0802300240084021810e24ca009c2a90d0e1b1a008c021120600844c18021002206cc3044011820e092c0088013004228640a681af08ce014c51e83bb07b60dbc51d8a3906ea12d43438ac10c7a23020a6c021147d041e01089828027008412581e5143228f451b81af07760dbc1ba80050026221a080c4b9147d0046008814d004223e40808107000a0b54146891d10ae134448d88eb11c2077c00588fd08d6057432f410180420044005891f029a040448e84b911f2246447e815f0c1e034c56886d111d5004601089e504960534010810103ca00445398a6f0d32070c0af8a71096a1c1a0f2c24b004207944c14011851a0042125c021001627e20f2c053147d05961f08484829b00844f2800b004228644fc8a3f120606bc233814d147a014c4c1414d804227e451f83bb06de00141ba888702ba004c5608a37096a0f6c51d4133847a0792080c10705de0eec2a481070a3a0dbc1fa837f0e1a13ac16886d7039217fc141830881630e3c26a40218042239c01080b112120eec043851d06de23741f483750b2a2a6447f40b1876e00842338087121e243448488dd041602c40d988fe816312e4125818709d20fa454983a50ace0db202cc1410abe050a014c4b307a9008601083bb076e119c0d7851d07d20a5408085cd0a5229fc2a684f28043008401483b680430edc010851d07d202c2010c021076e119c02c8087035e04cc0a481ff02ae19fc1944133864616342c585d3038e0a5425383e9004e1c1429586fa80b30edc38a805881ab079c0a040c188ce1512029c20b00a502ee25a896a80a712e428b4021876e008402983bb07ca) (ReplayFast.packedGroup 6 0x40dd806100b2068c366813d00f6015412f862e80c300040028119006624140f9867f0c56055c52080c1145101660098037000a01d201bc03700ee018201bc013006e051402c88c3026628d201bc145006e016608c8259006500de00980a70226051419f8547006e050402c823701560dd40cb82a90cb229ac1808a74806f046c1d18a850c720cfc2a381131492127c017814503ba079c0f9830b0256290c01b80850a3604fc0c784c902ae08f4087851509be020451840a7802601d60f28a34802702b40a280050026046412c81ca802702b40048013000a1bbc030c1a30d9a19f40eb813e80271bbc05680050012004c06a81e7028208dc0558375025d004e0568005005e01d40f98ad70cfe2b9c030847f06ea023c009407580ea02b4004802f011e004c1bb86e1132e267c1e988ee8027061c5498013131101d6056849f000a00bc0a2825901ae0a0c21081e7028208ac20d82370156029c2a1841100ea0ed416984ee825f03240c383471526023c0b0863b0551035e0a280ad000a096406b82f500b103ce0ce813f039a063a06bc49f005e02b4002814504b203cc02a82f502860504573815701ee043c10082410012062c06b81a909e613b41da80ef0a85035e07482790a5a0fda056c0d70c1a12f408c81cb03e618c456b867f015a18ac466819102ae0c1c14c8a4e81af035c097846b08da28c207fc2d101fd04be09786ee80ef068c07a8077093e0f3c10b412f8386000429081c3022605140a98ad70cfe07cc097805882a7070c089833f0a8e054a089c49f01aa044a0ddc1a1047e06ea0e1c6ef01ae08e431781c284731a7c070823904bf090407a825f043d08e606b81c381922a1c22881e5038504be11c862881af035c09780010dde04bc070831b0c9e05040ab832b035a05242c685c1011e182c29082ff11cd0cae120859d04610c6e0f982f583ba061c1a1808f05ea262a118c3d704f203a4071852d06bd04be0a2869f063604ba0e8c43d08460e2a097c62f0282050c24f81d1065603fc097823107c60fca195c49f028605040428283047208ac215431b8d3e0514377830b84b2079c0f681130256021410b813f031e0a1429d86c305b6171c21e81c8810b04ac0ce81a3031a021402a4113825603cc0a78055042e0904042c11301d2038c195840b00ce0fdc21f8084806f299c451899914f600dc53b425983e619fc56b862b04b10bd64c7856f1311096602c84d50472096216bc4a914890b463368ae685430c7c18081c0836f0c7c18181b707750a66163837c852b0ae433382a10d46241a099c5270265079622883c709ee1bf20e1ca27082628f20c2c02f0a4905864ca88b710e20584475417b825a04fa097c2310309038624f8175083a0152060c0c105fd033e185864a816b17b406784008123229c48a88f3016a245a017c1b301c20244097802f148503ce0ce869c81c30244097802f0dfd024604885fa80e301c420b40c1958e14f2048c0c1051603840798091148205ec1ff82fb0a7e0b142cf8a2882f70ffc17d8a43038604ca048c4bd01e6293c0af8a530986024446683d107210386060839d07fe0bec070846702f614fc16280c9150e08bc514417b8d5229040f2813380122412070c3a908ce132a060c5fb00660a2c09980c1000204cc14580c1000a03842e7817b052903060608009130a119c4448a29081e02f423b40c1920a0304444429588ea0a6417a815f05f607145314133851604cc00283a905a22a142e7800107d60a5404783a711d10b461458133000a035a099c3a905ae0024047898b08ce0fac16881871566131428c81ad03222624099818e85af0fac07085cf052a15ea168c3a710dd0a6615a891283eb090436080cb00a905ee1bf8001120903ce0198357023102b625e8a52805f0514056816701e600bc0fa817a81e70a6407982d1146a00cc0048a2914821844000888881e70a641688a49146a002407980d5093e00245148a45130a09cc2e9808d1382053c1ed88c285a3241414cc0330af60ea42fb800907d611f4290414f808a068c0bb821681e711b451440d788da148205ac3050bbd02b614580b501ae02b40a7802f01e60464266836f06fe0cc20a7c14502f6046407984cd01920d3c5138a3d0d7228da079c393147d02b623380d7016a0a2c002814502f6046407980c914fe02b416b8a3e81e70464079814502f60b5c0a740f3823203240798a59149e0c8c0d784ab076d05ee56b867f02f6074434840d7816a0a2c168844b0636051414c803308be035c16b8a6088bf0b5c536444b828a0a640198a4f01ae28ca18dc145053200cc1c9831b069d0e4e0198a3306ff11b42bb42d185a217ea056ca6d015a227a0a7c88f149606bc0a742d18516051414c8033016a13a416882d714890b4602882d108c2182a168c3eb000a13f455b82fb0122023c156897105a2140c459436f820e0dbc51f40b5851607d401984e9016a0dbe51d82d788ce046c15a83a302ae050409f81dd03220b5a1b4c24100a902d627481f50066119c05a834f8aee0cc6514846f0b9102d62a582fb016907d61ce853f0cfe0ffc0f9848103ea134a18dc46108da28aa03ac0110ae500a6014807485db00444f340bb88ce02ea0bdc1f3096d03560bd80d485cb001c00a42d7896a0cc2092c1250a810ad6233870685170f740b342518876)) (q (ReplayFast.packedGroup 6 0xbec0238191000e044c1c7838d06ea00441f4836b034609dc27987150062119c0698ac5002206c402182b713e1010e28c86e6806327e400fc47d13ed007607a802307120e0c00a805d0092011c33980e50d2e0624033401580460e3c1c18389002203d400a8059003e0a2c0b181910062012400e807d0d8201940ee83f50c061c540714031802a008c1c4838d06ea03d4187843f0cf20fa4018871113f100c6011805901ea0e241c68163008600c4187843f0cf20dac00a8113035213cc1c782fb06ea004402f81290ca603240d88a871222264452f822514b5017e02c802302c6010c01881a9071a0e2400a82fb02260e3c07a830f087e19e41f4836b09e61c542338aae80630e3c1c180f50ce6039412783f500be067c0fa80a30061058e01183830712004407a807500ca0fd430182d906e5007e02c80f50346007c09f4059802a0162071c139156602a40c340ab88ce02aa06ec19f06d10056001801500460e0c1c4838d01ea094403281a300eb1b341a981088047037403a801501ba01d407180f50bda0f942758027003a012417d83d9004610041198025084600441e1849b025607740c883e9074a0a2c0b1846708a204e42bf8583150e174c15d82f3144d058e00889f911f602ac20f89f681bb100407a81a315b22b5c0f6810901ba153c2f4416181ea1b34095805b095a2b8c14285fc82b7111421e815387ee19e20a7c0f50092074c084412d81ea10d4339842907ee111420284070bda012400e810a80eb10042f6823300ea1444577824d0cc104ae00e86cc81c7144407a840105020934071411381ea0994109822d04521b02073c50109e209c431640e381ce069c07140fd864a0c8c504407188da01c2075c44d04920a2205ac33b01ce0fd42ee404b80960044480885511fe139c07586228097176402580fd016a1c2207ec70901e706e41c681110d6d012e00a804b11f502d61c680b481d701dc38440df82b6080c2da40dd879e18bc0d981f880f701ec45e40d780262792063c8d700222362061c897005e21aa056c38f099d02ae22d8465141502a62328654814f030c46f4095896a252a042c15d05921464167857f05f60d1c075804880f7232446182ab10a101d607a800109d501b61aa85f080bb016c03c86d501c9014e00982b6809700bc384403d8cae00bc326403b912212e44494013822600ec009893d00da012c03d8013007624d4029803d00ba068c34a405d92660c0442e827d075a248a01ec05d002600ec01e894080a7004c01d893508da24cc180893b0e162374000849d10b9012e009803b00da24cc02580851269012e00988a9127a11b4025894100a624e425d824a80a70c0418f812b0d89012e2368013115224f4025893904c6092a025c05d002624f4454804b1276029c056885c80970c0416384930c8a2a841d2836507d20dcc49c403d8c5e00f414285010096014c10f403b802601ec01d405384da09d2025c293058500ee01d8112807b07a4096817b028605dc371403b815200f402e80130c5e07bc025805308a201d4009805d0c5e07bc02981a30d2a01140ab8095010e00ec4c3409580ba02541468a1f040a287204ac28d11fd014e0ba83cf0346085c029404b8026193401e805d008a055c31781ef08da004c0a28095009602ac22883c10b5e2152025c29d008a18bc0d18569039a075c0798ad9009603f406f80dd05f610541b98295061e0e941f083490962019c12a409580ba01140ab809501560a342d788fe8157017431781ef079e004c0a78098812b01140ab828d143e220c50e8339043100f605481130116021c4c4806d01ae11b42bc80ab14360c7c20485890b3206dc22485cb111202542ae803d0d2902ae03680d708da02ac18f84330b9a112454380c6827b11b450e8a231106111c0fe412b8b0a1122036c075051a0176009807b0256004c0a2862f079e07e4178824d043e0174036412b802604f4095893e827b004c0958467126a004c095893d002604ac49b812b002622a4182831f025e0f1a099c62f079e094a095c0750e020044335812b002605ca097c4b51285007e00f80468257004c25a86fa8227004c33140fb860a129a06bc013044103560e88602818312d428d851e81630fc419640ad82fa143434a40ab80260b32054c0130d050216008807480f7004432640758c9a004e233801280d3289425a8a20802701a40098011005e285c03a8013005e01ec0178069144a004c50c8077015a2882034c075002600bc03d8075002600440178001093e01dc0348a33145e12d40554069802601dc24f8075000200bc05586f90152188c09483070e1614c432d8069010a0afa055c011062605b422881e5014228ec460825714720c1c39f407b83460384022862f003e097c56c804b01f6029418785d706e101de24f816d071e07cc26b407588ce01d4009802f028a01ec0558a21144a09cc2e98011142e28640568077024e26ea056ca1f04e6174c2bc858881570514009807b002202ac5178a33145a09cc2a385d30aae289a055c145002601ec05580370df20a8409440ab8572223414f8886814f0c0415e85b10b662a1c2e786d304b60bda042c1570545020618f82ee80f719d40584075828a01640094061863202841ac40598022003201bc163111d004e233802f0026286c0c2801380261ba40098145006e) (q (ReplayFast.packedGroup 6 0x1340b4801d0006068c004863100160c5c00384ad01f2007c0f380a500460fec252401f8c5e017200ec04d000e013402e80350d0a007401b800b003e2b5c257867f050e06d41208629072a0bac0a88230803f013402e8169006e000c03f800b006a1a1400e804b063216ec342839702860644083801f0aee1484016401f872e0284083833f0a8e114400f805e8097013402e800b02d2127c143820f036a0904118402d91a229940168a62806f00742524035809a001c02e81f3003a079c026803302d207b402a81b5001600d42288037154a090431283e9027603a40aa8117092900de2288aa50dee0fb44e5403580ba079c0f681f3003a013402e816900aa06d401a8015862e1a9c1088014806b008c078808f0299008e026805d02d201540da821105b605541358022803b013400e828700b90076026805d000e05a4001807f00220a041418077003a1a1407f80f30222018c030831900920e5c01b803480930354032838307b20ecc25083e6806b004451680110142012c191805e803b0174026828300ee06d40018007002205a4024803501e604ec0aa8211002a0e5c01b801c809301740268283036a01dc003801100ea0c5c09f818f0366054413582db009101d602e804d00ee06d40038011027606cc0aa8211002a01261cb8715030601d201bc1830c4601a4024803680c30c4c03f806300c101d600880770e2a01d4191809080bf0c4c02f8079068a03ec035865080f31bd446a4075950a173c008835b078e03ec45d819b018d017e189873d01f6235418088ce80bb0b940264015802a05bc0b2866f01d6075200ac015089e19bc1444035806a189402a405b863e11941e3404d865e004402689f680b315c42b28620809b27e40268a0108b21bc2026c9f9030612d4502401582d60052024c3210781011e22b8512808b1ad40c3404380260a2c48388a509b2242201ac1a1051d00c64c2802580222602011c13b031d007e08382d700f6007c1ea8187152603245438023143a092c51b40238566142417485611445007e50d8a3514820c0c249401d945628bc45f8a31142e289c28484b308ba0c0c58a4015889e1212006c3530629002600a80f5003a002400f8399004619cc072824107ee10fc012801d003e0e74011867301ea03941f4823d005e0b944fc8a01001a0bec17b85d104c227fc0578a04801b03d401180e5003a007c1cc801507ee109c211843f001a0132011c009002a03d4096824104d210fc011802595b2011407080828047002400a801d025a09a4216843f047e06a400f839d05ca044c006802303ee05843604023803e007408482fb00120e74017801505ca23ec096823f006603d414884ad000a07d411a84ef05ca27e407e80a9078d0036004828b003a007c1ce802f002a0b944fc88fb022604b4120823f006603d40c8819f00aa075419180230d8207d4574823b0246003427782fb093202ec1e3402383ba08d409c84ef0b062acc2e9868905f228441f58a14803f00742f684010466009415740098012005400e812d047e0f4407a80cf022a016c01a8ad90a21002600e83d1002a00cc003802f13f203d400480e507d2007a00ec01d0d8207742f6801501ea00c4023800700b208fc1208043088a1034202839b0212053c0728333006606440d18055046a008c0244043808600742f6804700b2090411f86c1002a03d40cf805503d60e7c2268309061e017c072404981a62b1409c8166808f00c400e85ed002a03d42f1825102a5010e0848075061d00c600e86c10bda005407a8001000609bc09682410062056c1cf81eb00aa067c0f040318876101433c401d802a007401880010256032c13780dd025900c600a80f50062094433c83f70612178c0854031806206940cf8015008603340244043808e0024021801d0062067c0c080ef0226005407a810b00b2062401180e509c210141fb843f084a109c03384ef00fa02ea011c0f50216002408a80230155016600a84350ce610141b64047806206940cf801501ea011c1ba8401021608cc024c30900aa090421a4047808e0024021801d0062067c0c0819101de044c00a80f500b20c2408584e1080a0fdc21f8427061e13bc024811900fa034c5628167032e04d42f0860b141e22840428a6280b3011c004801d0062067c0d280ef0226005407a843501ca090408a8055019a017c1df82fb039213bc08c81b08047002402d804900460cd403283510915011e0048043003a00c40cf818101ea016417d804900f2011c02e807d81de005418482e703b6122a023c0f500b20bec0248079002a002400e80ef022601f4184810b09c20c9c023407d81ea017602d80e480b30024021801d0062067c0c081a501de044c00a80f500b210d40728241022a015411980cd08020174032840d00bf016c024405d822a0efc03c8049066a0d4424581c9008f13bc0234059802a03d402c83090215016601881a508aa010c00e819f030203bc089801501ea036404980a307be101418883f7087e10a418782e703aa122c36486ab0cf61afc35786bd0d1a091420180be806303d408480750061011e4fa813d142d010e07a81a3021201d40958031861e008e222840d0215007607a82e5000e05a40d1812b0959005600a80f500460e241c1805d008e00740c68434803b03d401183890706005402e8049003a) (ReplayFast.packedGroup 6 0x23404382b1000e00bc0148559000600440038009119a22fc13388ca8053000c00e80111446285c512820b04f5008603685f1099e126c1dc83b30761007e001802d003a004401f801f004200a4022838f0002133c1fd8469007600241f7815d08e6232a014c021002200a401a8683005a000c04b801c806b1b6c014c021003e00fc00e800300260044013800107d200d4515888b05922a840468029118900d600f802707d200fc0008021006e0074008850915422a8c0018013006a231a010c011006e285c00f803f005a010c50e802107ca0e3c00083a5020a220a010c0370041010e01b84a3003e02b4166401f806e01a401f801d00861be41808011145e0074011831f0b32007a021c4b514a6000c01684b5006e01a401f801d010e073c4a18537158a000400488930dba233201fc037003a008c008803f097e12d403486231466156c529403f807e011c001861d006e23fc484801d039e17643848ac5001202b40214047800600b400e8011009228cc234804b1456057c0d7853d15a2011a025c011015a1a0a024c01d0046107c022c087001900fe01b801d004600440348623145e156c37c4037810e000c017800c805b000c00983dc803b000c01b8023147e28e40168a19005e0a3449b8a3b03be0074060815f02ba0dd40228a36805b008c02480c9000600b416082b9146e221c0fd803e809328e40018037005a04a4080828d1432012451b84cf0a0217c41ba838707020e941dc85a100ca221c171848902ae089c01f404982be0b1c24886cf0b720a9c30240458a46221a01fc001120500de06b8002806b0024365402d8022289a015c009117d00a600482b08047119c001401f8002223a00ec4b5008900565228a43149217e450d400d89f624e4003c01f002a0034008801d000e008c4a3894b129a2514267894906ea0c0454685b30b9e176c0534023803e250400e8015127624fc0038937063e17c426783a506ea11dc31a802a803f004449a8003004612e4133800d003e000a011c00d10d6008c00088e48047000c008894f01b6249a00ac011002a24d2003c0071265007e233885b124a000433388da802b000c233812f019229fc006885d126e11dc00088dd124602f40ff400d800e000c233800d025e004449b8933010224d2006c011126a0034001800708ce0ae4499400d9286004449a8007126612e4003801d05920f8449f893b12820e842674007803e0a34001801108ce008c003800f0002071417d800d05c207140018523081a0c541a8848702fe120c282803f051a00440098145002a00a4188802d0502090422081ab016a063a016c2130c2d00a610a804f023a10ba00ac01100260052006c029150a173c0e3800d0c32016c470400d8bb6256c4ac811f1289001e00f828d0006119c009868b000e21ac016884e800f000c009868b0022119c00f8023006a0a340148297070a13740ae80490c4600dc2bf8a8714fe05240a581ad0402001c032845305ba0ab4006806704ee13cc1d281290a0e24d201bc15d006e12d44b1848f115d00de01b88b0809305740d7853d0b1a161c56885c10ba62acc28c86bb086e011c4a740359152061c559829d000600d406180378dba259201ac18715660a34001802d02ba1b7427f8136805b219c432870f10c1008e146800308ce0074009868b12c2257c45684b5030e2acc011800110c61b744ae402380060074146895f0022119c4b084b5128e008c471401f851a000c0088467003a00b400f8961128e257c25a80238cce254a00fc02d051a000c009868b0022119c00e8035038a148c00f82fb06ea00dc1918023012a0f1a01bc95712aa12d408680c102620ad201ac003005a0144008869e805b23740018013003a004449d8001005a029c435885b04ce023443482df056100b618684dd069a0194146800300261a2c233802d00520b7c04c402d8006103c10080070651008e2ed81fb0b99007e0d78011002625844a7892709ba0d3419280db061a01944ad896b0d620b5408182b0803b007400180130d16250c25e84b5127224fc008828d126a24cc04b8936803b000c009868b02be11840c3862715822acc12e81ad026e04d40c881bd0f6e063c00e848f12790076121821b00061184009868b02be061c1a08535040209fc1d58199095611ec27a86c30651005626882b1011224fc49b80b11285002e4c58983131e26040588970800f180c1dc8702800700540268003003a002c00386630c9a01cc008828d0d0611441e082cc803b002c00e40158016005400ec64d002211943414015809a01740058015000605a4331864d00220344341861b000e1c2422880a10ab60b340b881330e121934008868300e60884182807f00d612c404f8649059602cc4c34015802a002c331401580161934008800b0d061c54005864d009a001c33387088017013402e800b002a2baa005c04d00ba00540058023000e1a1400e802d009a017400a8141050e06d424f801f004603fc0a882410016001c01a8077046100d602e804d093e007c011801501fe2b9c07b800b000e1a140b4804b0366131c03080488047000c0264015809a01740b481ed03ce01540da800703e6007400180150046002c016401f803a017402681690006068c318800b062e001c25680f9003e079c011802d944e114451f8887146e088c51e401d80ba)))) (q (q (ReplayFast.packedGroup 5 0x13041218006802f0004001815d004e0094164846500560a9400b857f01921acc09a84c10486006436980b70b72086c2aa844303c6006c0f88809100a2bcc1e6831d05f90066164802b054a0ff423280c90afe1acc00c815d017a052c2c683bd0d010066260815d08ca031400d83bd0aaa16342dc86ad09ca105c12e821b09c60f1420c8028802f0b240018025004e00ac15283fd066e05742328a87068e29fc20b80570036006435684e5078a106405c81bf005a04941818016805b00043e7402b82ba0b2423285b10b6e151c543834714fe2b1419f841700361394359813509820f1420c809d017208742718243075e0fe40f14027804a0b242328003004e16840ae81970b8a163c2d88419068e29fc00d86ad09ca0f2405c821d04ba138c014c3af041a14cc2f2402780a6000a012c2c908ca00940cb802505920d942d3402586c2000c164835d00e10086172849b0cee143a00fc465045d00761b38361152d005e0008a3480230004375400b80021a4a003c1e306f616942d1400180460074008801f0002199c005801713160a34003897e8003000400b88e68023005c4c4400786020162000c00b003e005c001801d0022001c0178001131625fc4368027063e0b241f485ab13110046008828d0006007c00b802d003a0c7c4bf8471000221b2008c00b002e262a005c021097e005c008800a804300940048021002e0074011898f116612d42ac4025804200b400b8023004a248c1bc8988804b005c0124021802e0084012c4b5131d0086010802d003e005c001801d0046061c559897f124616b40ae886d00020dfc4734021800600bc00b897e803f009400bc037002228b4001801f005a005c1008627145628cc01f8023021e04c40ab840f0026007404682b10052008428b8a2f007218dc01d4017805a00fc001801f0046005c08781310c4e004c00e808d056200dc0148011005628ca00bc03f0006004c00e8023003e02341588187156600dc014802d002228cc00b813502be00ae5158035145a28bc01c86370055005e008803700061fec3fe8203040e00fc0098023003e023415880c914fe0d1c016813104862b040de827f09f214f45168901032a1a9445f8009126a005c037829a807f000c0098023003e023415881871566046c1d180370052136c016801101be04dc09c815f02b200fc100820714661ff43fd8a2b006a28b451781930a36030402084c90796048201fc023003e061c559802d000604dc0ae80370022145c352890080770024452800110a100de00f8183003900d61468501015a133c16184ed074209dc0744021851a004401040298006007c00e80230026) (ReplayFast.packedGroup 3 0x5c0f880010006001c24b85f51472002412388c0800f008c00380310006004c3658001000600640ae8015001e16c42db854714fe2b1419f86ad029604d40f88119035a08040c88a43031e11e41618a40801f0004001800f0026005400d81f10232290c2b5809b151a29041628375004218ca00dc0010032000c20781870416181c51a8a4702f2290c21c8a40802b0004001801902ba0a740198187156604d45218015001a065400488c28033001c005800300260bb200bc00300260a2a003c00300260adc013802505921194001815d002e11c429c82ef038216e42e183fd0aaa2acc568801b0d6604d427283cd043a)) (q (ReplayFast.packedGroup 2 0x174c283801f024e0e9416289c1069613c431680e70a1e126c11581c908620764076401580020c7c19f81470ba6230c09380091381004e2fb8005067a002a007c0010c9900360018013056e21ec002800a800f008c003800f002e0054045800d00121bba00bc24b0606007200ac007119a0824463400f8002) (q (ReplayFast.packedGroup 1 0x2c0068013146a292404b8a41002a046401980170b1a0064461800900220e4200cc00106060d8c36282c5130a02f4321849a802f00042808a490b82) (ReplayFast.packedGroup 0 0x2001401e8002800b001c00086e50002003c001800508ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19415 : (runProg 6 (evenMask 217) (s19415,get4 s19415 0) p19415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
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
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h69 h75 h85 h89 h117 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have good : Claims4 f s19415 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R (R Z6502 u25 25) u89 89) u101 101),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1360,(R (R Z7585 u25 25) u89 89),Z1360,Z1360⟩,(R u48 Z2362 48),Z3794⟩,⟨⟨Z403,Z6809,Z403,Z403⟩,(R u96 Z1643 96),Z2674,Z5156⟩,⟨⟨Z723,(R (R Z7119 u25 25) u89 89),Z723,Z723⟩,Z1930,Z3080,Z5624⟩,⟨⟨Z1036,(R (R (R Z7344 u25 25) u75 75) u89 89),Z1036,Z1036⟩,Z2165,Z3491,(R Z5934 u118 118)⟩⟩,⟨⟨⟨(R u67 Z174 67),Z6564,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u32 Z1425 32),(R (R Z7694 u25 25) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2411 48),Z3847⟩,⟨⟨Z498,Z6863,Z498,Z498⟩,(R (R Z1733 u33 33) u50 50),(R u55 Z2807 55),Z5309⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7173 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1990,Z3181,Z5707⟩,⟨⟨(R u85 Z1126 85),(R (R Z7396 u75 75) u125 125),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2184,Z3566,Z6092⟩⟩,⟨⟨⟨Z288,(R Z6652 u125 125),Z288,Z288⟩,⟨(R u85 Z1506 85),(R (R Z7712 u25 25) u89 89),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u112 Z2475 112),Z3876⟩,⟨⟨Z565,(R (R (R Z6984 u25 25) u89 89) u101 101),Z565,Z565⟩,(R u67 Z1809 67),Z2956,Z5389⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7246 u25 25) u89 89),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u48 Z2045 48),Z3318,Z5801⟩,⟨⟨(R u32 Z1210 32),(R (R Z7437 u25 25) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2238 u75 75),Z3649,Z6228⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z6756 u101 101),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u32 Z1580 32),(R Z7773 u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u49 Z2579 49),Z4957⟩,⟨⟨Z660,(R Z7045 u101 101),Z660,Z660⟩,Z1860,Z3009,Z5526⟩,⟨⟨Z999,(R Z7282 u125 125),Z999,Z999⟩,(R u9 Z2093 9),Z3384,Z5837⟩,⟨⟨(R Z1329 u25 25),(R (R Z7512 u25 25) u89 89),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u112 Z2285 112),Z3713,(R Z6320 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z6507 u25 25) u89 89),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1378,(R Z7597 u101 101),Z1378,Z1378⟩,(R u112 Z2377 112),Z3811⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z6832 u25 25) u89 89),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R u96 Z1647 96),(R (R Z2678 u114 114) u115 115),Z5187⟩,⟨⟨Z741,(R (R (R Z7123 u25 25) u89 89) u118 118),Z741,Z741⟩,Z1950,Z3103,Z5669⟩,⟨⟨(R u85 Z1070 85),(R (R (R (R Z7348 u25 25) u75 75) u89 89) u118 118),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2169,Z3500,Z5964⟩⟩,⟨⟨⟨Z184,(R Z6584 u118 118),Z184,Z184⟩,⟨(R u96 Z1440 96),(R (R Z7698 u25 25) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2431 112),Z3858⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z6906 u25 25) u89 89),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2840,Z5337⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7188,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2021,Z3211,Z5747⟩,⟨⟨Z1138,Z7405,Z1138,Z1138⟩,Z2204,Z3615,(R (R Z6128 u25 25) u89 89)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6684 u118 118),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1534 32),(R (R (R Z7717 u25 25) u89 89) u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2479 112),Z4743⟩,⟨⟨Z591,(R (R Z6989 u25 25) u89 89),Z591,Z591⟩,Z1822,(R Z2968 u50 50),Z5409⟩,⟨⟨(R (R Z959 u3 3) u17 17),(R Z7260 u118 118),(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,(R u112 Z2058 112),Z3331,Z5813⟩,⟨⟨(R u32 Z1219 32),(R (R Z7442 u25 25) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2249 48),Z3660,(R (R (R Z6252 u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨Z353,Z6762,Z353,Z353⟩,⟨(R u96 Z1601 96),Z7785,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u49 Z2589 49),Z5001⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7059 u75 75),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1867,Z3025,Z5548⟩,⟨⟨Z1016,(R Z7291 u125 125),Z1016,Z1016⟩,(R Z2104 u33 33),Z3394,Z5859⟩,⟨⟨Z1348,(R (R (R Z7517 u25 25) u89 89) u118 118),Z1348,Z1348⟩,Z2295,Z3759,(R (R Z6408 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6524 u25 25) u89 89),Z158,Z158⟩,⟨Z1404,Z7616,Z1404,Z1404⟩,(R u112 Z2387 112),Z3823⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z6837 u25 25) u89 89),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R u96 Z1652 96),Z2750,Z5226⟩,⟨⟨Z749,(R Z7129 u101 101),Z749,Z749⟩,(R Z1972 u101 101),Z3109,Z5684⟩,⟨⟨Z1095,(R (R Z7354 u75 75) u101 101),Z1095,Z1095⟩,Z2176,Z3509,Z6008⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6604 u101 101),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1450 96),(R (R Z7703 u25 25) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2437 112),Z3862⟩,⟨⟨(R u9 Z515 9),(R Z6916 u125 125),(R u9 Z515 9),(R u9 Z515 9)⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z2890 u118 118) u119 119),Z5359⟩,⟨⟨Z894,(R (R Z7216 u25 25) u89 89),Z894,Z894⟩,(R (R Z2027 u101 101) u119 119),Z3264,Z5767⟩,⟨⟨(R u55 Z1168 55),Z7416,(R u55 Z1168 55),(R u55 Z1168 55)⟩,Z2217,Z3633,(R Z6152 u118 118)⟩⟩,⟨⟨⟨Z300,(R (R Z6720 u25 25) u89 89),Z300,Z300⟩,⟨(R u96 Z1548 96),(R (R (R Z7724 u25 25) u89 89) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2484 112),Z4868⟩,⟨⟨(R Z613 u75 75),Z7002,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1845,(R (R Z2994 u114 114) u121 121),Z5417⟩,⟨⟨(R u67 Z970 67),(R Z7265 u101 101),(R u67 Z970 67),(R u67 Z970 67)⟩,(R u112 Z2070 112),Z3339,Z5824⟩,⟨⟨(R u96 Z1238 96),(R Z7460 u125 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2261 48),Z3666,(R Z6272 u75 75)⟩⟩,⟨⟨⟨Z378,(R (R Z6771 u75 75) u101 101),Z378,Z378⟩,⟨(R u96 Z1605 96),(R Z7815 u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2636,Z5051⟩,⟨⟨Z695,(R (R Z7071 u25 25) u89 89),Z695,Z695⟩,Z1873,(R (R Z3049 u115 115) u121 121),Z5563⟩,⟨⟨Z1024,(R (R (R Z7296 u25 25) u75 75) u89 89),Z1024,Z1024⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3437,Z5865⟩,⟨⟨Z1352,Z7522,Z1352,Z1352⟩,Z2315,Z3763,Z6428⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6540 u101 101),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1411 u75 75),(R (R (R Z7689 u25 25) u89 89) u101 101),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u48 Z2406 48),Z3828⟩,⟨⟨Z471,Z6849,Z471,Z471⟩,(R u96 Z1657 96),(R (R Z2759 u50 50) u53 53),Z5277⟩,⟨⟨(R Z773 u75 75),(R Z7146 u101 101),(R Z773 u75 75),(R Z773 u75 75)⟩,(R Z1976 u118 118),Z3158,Z5698⟩,⟨⟨(R Z1119 u21 21),(R Z7380 u75 75),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2180,Z3528,(R Z6040 u75 75)⟩⟩,⟨⟨⟨Z263,(R Z6624 u101 101),Z263,Z263⟩,⟨(R u96 Z1457 96),(R (R (R (R Z7707 u25 25) u89 89) u101 101) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2471 48),Z3869⟩,⟨⟨Z522,(R (R Z6927 u75 75) u118 118),Z522,Z522⟩,(R (R Z1789 u3 3) u33 33),(R u49 Z2904 49),Z5377⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7241 u25 25) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u48 Z2038 48),(R u112 (R u96 Z3300 96) 112),Z5787⟩,⟨⟨(R u85 Z1188 85),(R Z7422 u125 125),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2227,Z3642,(R (R Z6190 u25 25) u89 89)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6742,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1560 96),(R (R (R Z7732 u25 25) u89 89) u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53),Z4912⟩,⟨⟨Z618,(R Z7021 u125 125),Z618,Z618⟩,Z1852,(R Z2998 u114 114),Z5503⟩,⟨⟨Z990,(R Z7270 u101 101),Z990,Z990⟩,Z2079,Z3357,Z5832⟩,⟨⟨(R u96 Z1245 96),(R Z7478 u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2275 112),Z3677,(R (R Z6305 u25 25) u89 89)⟩⟩,⟨⟨⟨Z383,(R Z6788 u118 118),Z383,Z383⟩,⟨Z1624,Z7821,Z1624,Z1624⟩,Z2648,Z5064⟩,⟨⟨Z714,(R Z7087 u101 101),Z714,Z714⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3074,Z5583⟩,⟨⟨Z1029,(R (R Z7306 u75 75) u125 125),Z1029,Z1029⟩,Z2156,Z3456,Z5872⟩,⟨⟨(R Z1356 u89 89),(R (R (R Z7580 u25 25) u89 89) u101 101),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R Z2344 u125 125),Z3771,(R (R Z6494 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R (R Z6504 u25 25) u89 89) u101 101),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1368,(R (R Z7586 u25 25) u89 89),Z1368,Z1368⟩,(R u48 Z2364 48),Z3795⟩,⟨⟨Z404,(R (R Z6829 u25 25) u89 89),Z404,Z404⟩,(R u96 Z1644 96),(R (R Z2675 u114 114) u115 115),Z5164⟩,⟨⟨Z735,(R (R (R Z7120 u25 25) u89 89) u101 101),Z735,Z735⟩,Z1931,Z3081,Z5643⟩,⟨⟨Z1037,(R (R (R (R Z7345 u25 25) u75 75) u89 89) u101 101),Z1037,Z1037⟩,Z2166,Z3495,Z5942⟩⟩,⟨⟨⟨(R u67 Z175 67),(R Z6572 u101 101),(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u32 Z1426 32),(R (R Z7695 u25 25) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2428 112),Z3852⟩,⟨⟨Z501,Z6866,Z501,Z501⟩,(R (R Z1734 u2 2) u33 33),(R u55 (R Z2808 u53 53) 55),Z5312⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7177 u25 25) u75 75) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u55 Z1993 55),Z3184,Z5734⟩,⟨⟨(R u85 Z1127 85),(R (R Z7400 u25 25) u89 89),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2188,Z3569,(R Z6108 u75 75)⟩⟩,⟨⟨⟨Z289,(R Z6656 u118 118),Z289,Z289⟩,⟨(R u32 Z1530 32),(R (R (R Z7713 u25 25) u89 89) u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2476 112),Z3878⟩,⟨⟨Z567,(R (R Z6985 u25 25) u89 89),Z567,Z567⟩,(R (R Z1812 u97 97) u115 115),Z2958,Z5393⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z7247 u25 25) u89 89) u125 125),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u48 Z2047 48),Z3320,Z5803⟩,⟨⟨(R u32 Z1215 32),(R (R Z7438 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2240 u75 75),Z3651,(R Z6236 u75 75)⟩⟩,⟨⟨⟨(R u67 Z344 67),Z6758,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1582 32),Z7776,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u55 (R u49 Z2586 49) 55),Z4970⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z7047,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1863,Z3015,Z5529⟩,⟨⟨Z1005,(R Z7284 u118 118),Z1005,Z1005⟩,(R u9 Z2096 9),Z3385,Z5849⟩,⟨⟨(R Z1330 u25 25),(R (R Z7513 u25 25) u89 89),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u112 Z2286 112),Z3722,Z6328⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z6508 u25 25) u89 89),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1380,Z7599,Z1380,Z1380⟩,(R u112 Z2378 112),Z3813⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R (R Z6833 u25 25) u89 89),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,(R u96 Z1648 96),(R Z2680 u114 114),Z5189⟩,⟨⟨Z743,(R (R Z7125 u25 25) u89 89),Z743,Z743⟩,Z1963,Z3104,Z5671⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),(R (R (R Z7350 u25 25) u75 75) u89 89),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,Z2170,Z3501,Z5992⟩⟩,⟨⟨⟨Z185,Z6592,Z185,Z185⟩,⟨(R u96 Z1444 96),(R (R Z7699 u25 25) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2433 112),Z3859⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z6909 u101 101),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1749,(R u55 Z2841 55),Z5343⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7191 u25 25) u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z2024 u101 101) u119 119),(R u55 Z3222 55),Z5760⟩,⟨⟨(R Z1147 u118 118),(R Z7406 u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2205,Z3616,Z6136⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6704,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1535 32),(R (R Z7720 u25 25) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2480 112),Z4775⟩,⟨⟨Z605,(R (R Z6990 u25 25) u89 89),Z605,Z605⟩,Z1828,(R Z2970 u50 50),Z5413⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z7262,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,(R u112 Z2061 112),Z3333,Z5815⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7443 u25 25) u89 89) u125 125),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2254 48),Z3661,(R Z6260 u75 75)⟩⟩,⟨⟨⟨Z354,(R Z6763 u125 125),Z354,Z354⟩,⟨(R u96 Z1602 96),(R Z7797 u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u49 Z2590 49),Z5020⟩,⟨⟨Z671,(R (R Z7060 u75 75) u101 101),Z671,Z671⟩,Z1868,(R (R Z3046 u115 115) u121 121),Z5551⟩,⟨⟨Z1017,(R Z7292 u125 125),Z1017,Z1017⟩,Z2110,Z3395,Z5862⟩,⟨⟨Z1349,(R (R Z7519 u25 25) u89 89),Z1349,Z1349⟩,Z2312,Z3760,Z6416⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6528 u25 25) u89 89),Z159,Z159⟩,⟨(R (R Z1407 u75 75) u89 89),Z7621,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u112 Z2388 112),Z3824⟩,⟨⟨Z459,(R (R (R Z6838 u25 25) u89 89) u125 125),Z459,Z459⟩,(R u96 Z1653 96),Z2754,Z5249⟩,⟨⟨Z764,Z7138,Z764,Z764⟩,(R (R Z1973 u101 101) u118 118),Z3117,Z5686⟩,⟨⟨Z1113,(R (R Z7370 u75 75) u101 101),Z1113,Z1113⟩,Z2177,Z3510,(R Z6012 u118 118)⟩⟩,⟨⟨⟨Z247,(R Z6608 u101 101),Z247,Z247⟩,⟨(R u96 Z1451 96),(R (R (R Z7704 u25 25) u89 89) u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2458 48),Z3863⟩,⟨⟨(R u9 Z516 9),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u9 Z516 9),(R u9 Z516 9)⟩,Z1765,(R u49 Z2895 49),Z5360⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z7238 u25 25) u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R Z2028 u119 119),(R u48 (R u32 Z3280 32) 48),Z5779⟩,⟨⟨(R u85 Z1177 85),Z7417,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2218,Z3635,Z6160⟩⟩,⟨⟨⟨Z308,Z6731,Z308,Z308⟩,⟨(R u96 Z1556 96),(R (R (R (R Z7726 u25 25) u89 89) u118 118) u125 125),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2485 112),Z4875⟩,⟨⟨(R Z614 u75 75),Z7003,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1846,(R Z2995 u121 121),Z5453⟩,⟨⟨(R u67 Z979 67),(R Z7266 u101 101),(R u67 Z979 67),(R u67 Z979 67)⟩,(R u112 Z2071 112),Z3341,Z5825⟩,⟨⟨(R u96 Z1241 96),Z7472,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2269 112),Z3668,(R (R Z6276 u75 75) u118 118)⟩⟩,⟨⟨⟨Z379,(R (R Z6782 u25 25) u89 89),Z379,Z379⟩,⟨(R u96 Z1606 96),(R (R Z7817 u101 101) u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2645,Z5053⟩,⟨⟨Z697,Z7073,Z697,Z697⟩,(R (R Z1892 u33 33) u53 53),(R (R Z3051 u115 115) u121 121),Z5574⟩,⟨⟨Z1025,(R Z7300 u75 75),Z1025,Z1025⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3451,Z5869⟩,⟨⟨Z1353,Z7525,Z1353,Z1353⟩,Z2328,Z3765,(R Z6432 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6548,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1414 32),(R (R Z7690 u25 25) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2408 48),Z3829⟩,⟨⟨Z472,Z6850,Z472,Z472⟩,(R u96 Z1658 96),(R u55 Z2795 55),Z5279⟩,⟨⟨Z774,(R Z7149 u101 101),Z774,Z774⟩,Z1977,Z3163,Z5702⟩,⟨⟨Z1121,(R (R Z7382 u75 75) u125 125),Z1121,Z1121⟩,Z2181,Z3531,(R (R Z6058 u25 25) u89 89)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6636 u118 118),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1458 96),(R (R (R Z7709 u25 25) u89 89) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2472 112),Z3870⟩,⟨⟨(R u9 Z524 9),Z6937,(R u9 Z524 9),(R u9 Z524 9)⟩,(R (R Z1791 u3 3) u33 33),(R u49 Z2907 49),Z5381⟩,⟨⟨Z920,(R (R Z7242 u25 25) u89 89),Z920,Z920⟩,(R u48 Z2039 48),(R u112 (R u96 Z3306 96) 112),Z5788⟩,⟨⟨(R Z1199 u119 119),(R (R Z7434 u25 25) u89 89),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2229,Z3644,(R (R Z6192 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z6748 u75 75),(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u96 Z1561 96),(R Z7733 u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u55 (R u49 Z2576 49) 55),Z4928⟩,⟨⟨Z622,(R Z7037 u75 75),Z622,Z622⟩,Z1854,Z2999,Z5505⟩,⟨⟨Z991,(R (R Z7271 u101 101) u125 125),Z991,Z991⟩,Z2083,Z3359,Z5833⟩,⟨⟨(R u96 Z1247 96),(R Z7487 u125 125),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2279 112),Z3703,(R (R Z6306 u25 25) u89 89)⟩⟩,⟨⟨⟨Z391,(R (R Z6795 u25 25) u89 89),Z391,Z391⟩,⟨(R u32 Z1629 32),Z7830,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2650 u50 50),Z5079⟩,⟨⟨Z715,(R (R Z7096 u25 25) u89 89),Z715,Z715⟩,Z1924,Z3075,Z5585⟩,⟨⟨Z1030,(R (R (R Z7309 u25 25) u75 75) u89 89),Z1030,Z1030⟩,Z2159,Z3460,Z5914⟩,⟨⟨(R Z1357 u89 89),(R (R Z7581 u25 25) u89 89),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R (R Z2345 u101 101) u125 125),Z3773,(R (R Z6497 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z6505 u25 25) u89 89),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1369,(R (R (R Z7587 u25 25) u89 89) u125 125),Z1369,Z1369⟩,(R u112 Z2375 112),Z3799⟩,⟨⟨Z405,(R (R Z6830 u25 25) u89 89),Z405,Z405⟩,(R u96 Z1645 96),(R (R Z2676 u114 114) u115 115),Z5179⟩,⟨⟨Z738,(R (R Z7121 u25 25) u89 89),Z738,Z738⟩,Z1934,Z3087,Z5649⟩,⟨⟨Z1040,(R (R (R Z7346 u25 25) u75 75) u89 89),Z1040,Z1040⟩,Z2167,Z3496,Z5956⟩⟩,⟨⟨⟨(R u67 Z176 67),Z6576,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u32 Z1431 32),(R (R (R Z7696 u25 25) u89 89) u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2429 112),Z3854⟩,⟨⟨Z504,(R (R Z6890 u25 25) u89 89),Z504,Z504⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u55 (R Z2810 u53 53) 55),Z5330⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7180 u75 75) u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u55 Z1996 55),(R (R Z3206 u118 118) u125 125),Z5739⟩,⟨⟨(R u85 Z1129 85),Z7402,(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2189,Z3579,Z6120⟩⟩,⟨⟨⟨Z293,Z6664,Z293,Z293⟩,⟨(R u32 Z1531 32),(R (R Z7715 u25 25) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2477 112),Z3881⟩,⟨⟨Z588,(R (R Z6986 u25 25) u89 89),Z588,Z588⟩,Z1818,Z2959,Z5394⟩,⟨⟨Z936,(R Z7257 u101 101),Z936,Z936⟩,(R u48 Z2048 48),Z3326,Z5807⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z7439 u25 25) u89 89) u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2243 48),Z3654,(R Z6240 u75 75)⟩⟩,⟨⟨⟨(R u67 Z345 67),(R Z6759 u118 118),(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1599 96),(R Z7777 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u55 (R u49 Z2587 49) 55),Z4983⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z7052 u125 125),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1865,Z3018,Z5531⟩,⟨⟨Z1014,(R (R Z7286 u118 118) u125 125),Z1014,Z1014⟩,(R u9 Z2099 9),Z3390,Z5853⟩,⟨⟨Z1333,(R (R (R Z7514 u25 25) u89 89) u101 101),Z1333,Z1333⟩,(R u112 Z2287 112),Z3724,Z6340⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u75 75),(R (R Z6512 u25 25) u89 89),(R (R u67 Z139 67) u75 75),(R (R u67 Z139 67) u75 75)⟩,⟨(R Z1383 u25 25),Z7603,(R Z1383 u25 25),(R Z1383 u25 25)⟩,(R u112 Z2385 112),Z3820⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R (R (R Z6834 u25 25) u89 89) u118 118),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,(R u96 Z1649 96),Z2748,Z5199⟩,⟨⟨Z747,(R (R Z7126 u25 25) u89 89),Z747,Z747⟩,Z1968,Z3106,Z5679⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R (R (R Z7351 u25 25) u75 75) u89 89),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,Z2171,Z3505,Z5996⟩⟩,⟨⟨⟨Z186,Z6596,Z186,Z186⟩,⟨(R u96 Z1445 96),(R (R (R Z7700 u25 25) u89 89) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2434 112),Z3860⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z6911,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2866,Z5353⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7199,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R Z2025 u101 101),Z3256,Z5764⟩,⟨⟨Z1148,(R Z7410 u125 125),Z1148,Z1148⟩,Z2209,Z3617,(R Z6140 u101 101)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6712 u125 125),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1546 96),(R (R Z7721 u25 25) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2481 112),Z4848⟩,⟨⟨Z607,(R (R (R Z6991 u25 25) u89 89) u125 125),Z607,Z607⟩,Z1834,(R Z2971 u50 50),Z5414⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z7263,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,(R u112 Z2064 112),Z3335,Z5816⟩,⟨⟨(R u96 Z1232 96),Z7454,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2255 48),Z3663,(R (R Z6264 u75 75) u101 101)⟩⟩,⟨⟨⟨Z374,(R (R (R Z6768 u25 25) u75 75) u89 89),Z374,Z374⟩,⟨(R u96 Z1603 96),(R Z7805 u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u49 Z2591 49),Z5028⟩,⟨⟨Z676,(R Z7061 u75 75),Z676,Z676⟩,Z1869,(R (R Z3047 u115 115) u121 121),Z5558⟩,⟨⟨Z1018,(R Z7293 u75 75),Z1018,Z1018⟩,(R (R Z2130 u97 97) u121 121),Z3433,Z5863⟩,⟨⟨Z1350,(R (R Z7520 u25 25) u89 89),Z1350,Z1350⟩,Z2313,Z3761,(R Z6420 u101 101)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z6532 u25 25) u89 89) u125 125),Z161,Z161⟩,⟨(R Z1408 u89 89),(R Z7632 u125 125),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 Z2389 112),Z3825⟩,⟨⟨(R u9 Z466 9),Z6842,(R u9 Z466 9),(R u9 Z466 9)⟩,(R u96 Z1654 96),(R (R Z2755 u50 50) u53 53),Z5257⟩,⟨⟨Z765,(R Z7140 u118 118),Z765,Z765⟩,(R (R Z1974 u101 101) u118 118),(R Z3127 u53 53),Z5692⟩,⟨⟨Z1114,(R (R Z7371 u75 75) u101 101),Z1114,Z1114⟩,Z2178,Z3512,Z6020⟩⟩,⟨⟨⟨Z261,(R (R Z6612 u101 101) u118 118),Z261,Z261⟩,⟨(R u96 Z1452 96),(R (R (R Z7705 u25 25) u89 89) u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2461 48),Z3866⟩,⟨⟨Z518,(R Z6922 u75 75),Z518,Z518⟩,(R (R Z1787 u3 3) u33 33),(R u49 Z2898 49),Z5362⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7239 u25 25) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R (R Z2029 u101 101) u119 119),(R u48 (R u32 Z3283 32) 48),Z5784⟩,⟨⟨(R u85 Z1185 85),(R Z7418 u118 118),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2223,Z3639,Z6164⟩⟩,⟨⟨⟨Z309,(R (R Z6737 u25 25) u89 89),Z309,Z309⟩,⟨(R u96 Z1557 96),(R (R Z7730 u25 25) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2487 112),Z4900⟩,⟨⟨(R Z616 u75 75),(R Z7004 u118 118),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1847,(R (R Z2996 u114 114) u121 121),Z5480⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7267 u101 101) u118 118),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u112 Z2073 112),Z3351,Z5826⟩,⟨⟨(R u96 Z1242 96),(R Z7473 u125 125),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2273 112),Z3670,(R Z6284 u75 75)⟩⟩,⟨⟨⟨Z380,Z6784,Z380,Z380⟩,⟨(R u96 Z1607 96),(R Z7818 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2646,Z5055⟩,⟨⟨Z702,Z7076,Z702,Z702⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3052,Z5576⟩,⟨⟨Z1027,(R Z7301 u75 75),Z1027,Z1027⟩,Z2136,Z3452,Z5870⟩,⟨⟨(R Z1354 u89 89),(R (R Z7578 u25 25) u89 89),(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2334,Z3767,Z6440⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z6552 u118 118),(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u32 Z1419 32),(R (R Z7691 u25 25) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2409 48),Z3830⟩,⟨⟨Z475,(R Z6851 u118 118),Z475,Z475⟩,Z1712,(R u55 Z2796 55),Z5284⟩,⟨⟨(R Z775 u75 75),(R Z7150 u101 101),(R Z775 u75 75),(R Z775 u75 75)⟩,Z1988,Z3166,Z5704⟩,⟨⟨(R u85 Z1122 85),(R Z7386 u75 75),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2182,Z3533,(R (R Z6060 u25 25) u89 89)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6644,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1466,(R (R (R Z7710 u25 25) u89 89) u101 101),Z1466,Z1466⟩,(R u112 Z2473 112),Z3874⟩,⟨⟨(R u9 Z528 9),(R (R Z6982 u25 25) u89 89),(R u9 Z528 9),(R u9 Z528 9)⟩,(R u67 Z1798 67),(R u49 Z2910 49),Z5384⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R Z7243 u25 25) u89 89) u118 118),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u48 Z2041 48),(R u112 (R u96 Z3309 96) 112),Z5792⟩,⟨⟨(R u32 Z1203 32),(R (R Z7435 u25 25) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2236,Z3645,Z6212⟩⟩,⟨⟨⟨(R u67 Z332 67),(R (R Z6753 u25 25) u89 89),(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1577 32),(R Z7736 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u49 Z2577 49),Z4931⟩,⟨⟨Z647,(R (R Z7042 u25 25) u89 89),Z647,Z647⟩,Z1856,Z3005,Z5507⟩,⟨⟨Z992,(R Z7278 u118 118),Z992,Z992⟩,(R u9 Z2087 9),Z3372,Z5834⟩,⟨⟨Z1307,(R Z7488 u125 125),Z1307,Z1307⟩,(R u112 Z2280 112),Z3708,(R (R Z6307 u25 25) u89 89)⟩⟩,⟨⟨⟨Z392,Z6796,Z392,Z392⟩,⟨(R u32 Z1633 32),(R Z7852 u125 125),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R Z2651 u50 50),Z5087⟩,⟨⟨Z720,(R Z7099 u101 101),Z720,Z720⟩,Z1925,Z3077,Z5586⟩,⟨⟨Z1031,(R (R (R Z7321 u25 25) u75 75) u89 89),Z1031,Z1031⟩,Z2162,Z3488,(R Z5922 u101 101)⟩,⟨⟨(R Z1358 u89 89),(R (R Z7582 u25 25) u89 89),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u48 Z2359 48),Z3774,(R (R Z6499 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z6506 u25 25) u89 89),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1377,Z7591,Z1377,Z1377⟩,(R u112 Z2376 112),Z3810⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R (R (R Z6831 u25 25) u89 89) u101 101),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,(R u96 Z1646 96),(R (R Z2677 u114 114) u115 115),Z5183⟩,⟨⟨Z739,(R (R Z7122 u25 25) u89 89),Z739,Z739⟩,Z1943,Z3101,Z5668⟩,⟨⟨Z1041,(R (R (R Z7347 u25 25) u75 75) u89 89),Z1041,Z1041⟩,Z2168,Z3498,Z5960⟩⟩,⟨⟨⟨(R u67 Z177 67),Z6580,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u32 Z1432 32),(R (R (R Z7697 u25 25) u89 89) u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2430 112),Z3855⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z6892,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u55 (R Z2813 u53 53) 55),Z5336⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7187 u75 75) u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2010,(R (R Z3208 u118 118) u125 125),Z5743⟩,⟨⟨Z1133,Z7404,Z1133,Z1133⟩,Z2203,Z3613,(R (R Z6126 u25 25) u89 89)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6680 u118 118),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1532 32),(R (R Z7716 u25 25) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2478 112),Z4742⟩,⟨⟨Z590,(R (R (R Z6987 u25 25) u89 89) u118 118),Z590,Z590⟩,Z1821,Z2962,Z5408⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z7259,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,(R u48 Z2050 48),Z3328,Z5811⟩,⟨⟨(R u32 Z1218 32),(R (R Z7441 u25 25) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2248 48),Z3656,(R (R (R Z6250 u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6761,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1600 96),Z7779,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u55 (R u49 Z2588 49) 55),Z4993⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R Z7057 u25 25) u75 75) u89 89),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1866,Z3023,Z5547⟩,⟨⟨Z1015,Z7290,Z1015,Z1015⟩,(R u9 Z2102 9),Z3393,Z5857⟩,⟨⟨Z1347,(R (R Z7515 u25 25) u89 89),Z1347,Z1347⟩,Z2292,Z3756,Z6380⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z6516 u25 25) u89 89) u118 118),Z141,Z141⟩,⟨Z1395,Z7612,Z1395,Z1395⟩,(R u112 Z2386 112),Z3821⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R (R Z6836 u25 25) u89 89),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,(R u96 Z1651 96),Z2749,Z5213⟩,⟨⟨Z748,(R (R (R Z7127 u25 25) u89 89) u125 125),Z748,Z748⟩,(R (R Z1971 u101 101) u118 118),Z3108,Z5681⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R (R (R Z7352 u25 25) u75 75) u89 89) u125 125),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2172,Z3506,(R Z6000 u101 101)⟩⟩,⟨⟨⟨Z187,(R Z6600 u125 125),Z187,Z187⟩,⟨(R u96 Z1446 96),(R (R Z7702 u25 25) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2435 112),Z3861⟩,⟨⟨(R u9 Z513 9),Z6914,(R u9 Z513 9),(R u9 Z513 9)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z2888 u118 118) u119 119),Z5354⟩,⟨⟨Z883,(R (R Z7204 u25 25) u89 89),Z883,Z883⟩,(R (R Z2026 u101 101) u119 119),(R (R Z3261 u119 119) u125 125),Z5765⟩,⟨⟨(R u55 Z1167 55),(R (R Z7412 u25 25) u89 89),(R u55 Z1167 55),(R u55 Z1167 55)⟩,Z2212,Z3632,Z6148⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6714,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1547 96),(R (R (R Z7722 u25 25) u89 89) u125 125),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2482 112),Z4865⟩,⟨⟨(R Z612 u75 75),Z6992,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1844,(R (R Z2993 u114 114) u121 121),Z5416⟩,⟨⟨(R u67 Z968 67),(R Z7264 u125 125),(R u67 Z968 67),(R u67 Z968 67)⟩,(R u112 Z2067 112),Z3337,Z5823⟩,⟨⟨(R u96 Z1236 96),Z7455,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2259 48),Z3665,(R Z6267 u75 75)⟩⟩,⟨⟨⟨Z377,(R Z6770 u75 75),Z377,Z377⟩,⟨(R u96 Z1604 96),(R Z7806 u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2628,Z5047⟩,⟨⟨Z694,(R Z7065 u75 75),Z694,Z694⟩,Z1870,(R Z3048 u121 121),Z5560⟩,⟨⟨Z1019,(R Z7294 u75 75),Z1019,Z1019⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3434,Z5864⟩,⟨⟨Z1351,(R (R (R Z7521 u25 25) u89 89) u125 125),Z1351,Z1351⟩,Z2314,Z3762,Z6424⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z6536,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R Z7688 u25 25) u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u112 Z2390 112),Z3827⟩,⟨⟨(R u9 Z469 9),(R Z6847 u125 125),(R u9 Z469 9),(R u9 Z469 9)⟩,(R u96 Z1656 96),(R (R Z2757 u50 50) u53 53),Z5274⟩,⟨⟨Z766,(R Z7144 u125 125),Z766,Z766⟩,(R (R Z1975 u101 101) u118 118),(R Z3130 u53 53),Z5697⟩,⟨⟨(R Z1116 u21 21),(R (R Z7374 u75 75) u101 101),(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2179,Z3515,Z6036⟩⟩,⟨⟨⟨Z262,(R Z6620 u101 101),Z262,Z262⟩,⟨(R u96 Z1456 96),(R (R (R Z7706 u25 25) u89 89) u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2462 48),Z3868⟩,⟨⟨Z519,(R (R Z6924 u75 75) u101 101),Z519,Z519⟩,(R (R Z1788 u3 3) u33 33),(R u49 Z2901 49),Z5374⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z7240 u25 25) u89 89) u101 101),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u48 Z2032 48),(R u48 (R u32 Z3284 32) 48),Z5785⟩,⟨⟨(R u85 Z1186 85),Z7421,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2226,Z3641,(R (R Z6189 u25 25) u89 89)⟩⟩,⟨⟨⟨Z310,(R Z6740 u101 101),Z310,Z310⟩,⟨(R u96 Z1558 96),(R (R (R Z7731 u25 25) u89 89) u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u49 Z2496 49),Z4903⟩,⟨⟨Z617,(R Z7008 u125 125),Z617,Z617⟩,Z1850,(R (R Z2997 u114 114) u121 121),Z5499⟩,⟨⟨Z989,(R Z7269 u101 101),Z989,Z989⟩,(R u112 Z2076 112),Z3352,Z5827⟩,⟨⟨(R u96 Z1244 96),Z7476,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2274 112),Z3672,(R Z6288 u75 75)⟩⟩,⟨⟨⟨Z382,Z6786,Z382,Z382⟩,⟨(R u96 Z1608 96),Z7820,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2647,Z5056⟩,⟨⟨Z704,(R (R Z7084 u25 25) u89 89),Z704,Z704⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3054,Z5581⟩,⟨⟨Z1028,(R Z7304 u75 75),Z1028,Z1028⟩,Z2144,Z3454,Z5871⟩,⟨⟨(R Z1355 u89 89),(R (R Z7579 u25 25) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R (R Z2342 u101 101) u125 125),Z3769,Z6444⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z6560,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u32 Z1420 32),(R (R (R Z7692 u25 25) u89 89) u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2410 48),Z3842⟩,⟨⟨Z497,(R Z6860 u101 101),Z497,Z497⟩,Z1723,(R u55 Z2797 55),Z5307⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7151 u101 101) u125 125),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u55 Z1989 55),Z3167,Z5706⟩,⟨⟨(R u85 Z1124 85),(R Z7395 u75 75),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2183,Z3564,(R Z6084 u118 118)⟩⟩,⟨⟨⟨Z287,Z6648,Z287,Z287⟩,⟨(R u85 Z1500 85),(R (R (R (R Z7711 u25 25) u89 89) u101 101) u125 125),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u112 Z2474 112),Z3875⟩,⟨⟨Z531,(R (R Z6983 u25 25) u89 89),Z531,Z531⟩,(R u67 Z1800 67),Z2946,Z5388⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7245 u25 25) u89 89),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u48 Z2044 48),(R u112 (R u96 Z3310 96) 112),Z5794⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z7436 u25 25) u89 89) u101 101),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2237 u75 75),Z3647,(R Z6216 u118 118)⟩⟩,⟨⟨⟨(R u67 Z333 67),Z6755,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1578 32),(R Z7746 u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u49 Z2578 49),Z4951⟩,⟨⟨Z654,Z7044,Z654,Z654⟩,Z1858,Z3006,Z5508⟩,⟨⟨Z993,Z7280,Z993,Z993⟩,(R u9 Z2090 9),Z3380,Z5836⟩,⟨⟨Z1327,Z7491,Z1327,Z1327⟩,(R u112 Z2281 112),Z3710,Z6312⟩⟩,⟨⟨⟨Z400,Z6808,Z400,Z400⟩,(R u32 Z1642 32),(R Z2652 u50 50),Z5137⟩,⟨⟨Z721,(R (R Z7118 u25 25) u89 89),Z721,Z721⟩,Z1929,Z3078,Z5597⟩,⟨⟨Z1034,(R (R (R Z7343 u25 25) u75 75) u89 89),Z1034,Z1034⟩,Z2164,Z3489,Z5930⟩,⟨⟨Z1359,(R (R (R Z7583 u25 25) u89 89) u118 118),Z1359,Z1359⟩,(R u48 Z2360 48),Z3793,(R (R Z6500 u25 25) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19415 ok19415)
