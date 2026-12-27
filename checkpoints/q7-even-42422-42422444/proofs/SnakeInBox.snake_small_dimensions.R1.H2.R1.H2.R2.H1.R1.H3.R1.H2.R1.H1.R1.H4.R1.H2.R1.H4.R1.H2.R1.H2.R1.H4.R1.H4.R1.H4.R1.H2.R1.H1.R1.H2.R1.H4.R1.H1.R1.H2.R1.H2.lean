import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s21531 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 801717704183922700) (lf 1171593) (lf 1171593)) (node (lf 8120639543) (lf 9076680879959936892964) (lf 8120639543) (lf 8120639543)) (lf 138003542139091) (lf 8043600154838469885976)) (node (node (lf 12282224791) (lf 9224137726864941989902) (lf 12282224791) (lf 12282224791)) (node (lf 4228341807) (lf 9076707904856236048426) (lf 4228341807) (lf 4228341807)) (lf 1876133) (lf 7379535397975390371892)) (node (node (lf 26940786663461) (lf 9002812830075578630164) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 135247849914438) (lf 1679437) (lf 1679437)) (lf 8523800663) (lf 141299190120498)) (node (node (lf 3288670225) (lf 9002920917566147346454) (lf 3288670225) (lf 3288670225)) (lf 102762974726248130400518164) (lf 3514795) (lf 747672309632122888))) (node (node (node (lf 110512261177481) (lf 9002920912068589207564) (lf 110512261177481) (lf 110512261177481)) (node (lf 33539064487979) (lf 765703200816054310) (lf 33539064487979) (lf 33539064487979)) (lf 6241869901) (lf 6863008542915004121128)) (node (node (lf 6040043547) (lf 1098956382189174798) (lf 6040043547) (lf 6040043547)) (node (lf 499769) (lf 9076680887656518287410) (lf 499769) (lf 499769)) (lf 16174915757) (lf 7822320307239519846454)) (node (node (lf 3087368235) (lf 9002956945263654748180) (lf 3087368235) (lf 3087368235)) (node (lf 13758931085) (lf 1126015363751673938) (lf 13758931085) (lf 13758931085)) (lf 1153058410315284696) (lf 135247849635873)) (node (node (lf 102266796671155) (lf 765696603746287642) (lf 102266796671155) (lf 102266796671155)) (lf 9002984002601856041108) (lf 3473729) (lf 9076599799773481287688))) (node (node (node (lf 42884040622095) (lf 9076464695083194810382) (lf 42884040622095) (lf 42884040622095)) (node (lf 103916399583387) (lf 1098969576328708134) (lf 103916399583387) (lf 103916399583387)) (lf 8523604059) (lf 8043744278822639026216)) (node (node (lf 1302559) (lf 9224470993237368012814) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 1098976173398753330) (lf 117111747322053) (lf 117111747322053)) (lf 1974481) (lf 9371927876426256826426)) (node (node (lf 11879686315) (lf 7453223278585886048278) (lf 11879686315) (lf 11879686315)) (lf 5436448841) (lf 140204578857179) (lf 6272532570977943535624)) (node (node (lf 103915996995733) (lf 1125984577425817626) (lf 103915996995733) (lf 103915996995733)) (lf 1108004270019068054) (lf 3424615) (lf 1098953083654569992))) (node (node (node (lf 46182978224149) (lf 738668408912248846) (lf 46182978224149) (lf 46182978224149)) (node (lf 4094124085) (lf 9224173771055123808298) (lf 4094124085) (lf 4094124085)) (lf 663585) (lf 7896107278036934131756)) (node (node (lf 99517413531813) (lf 6272640663966070390804) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166948361) (lf 1098986069003403332) (lf 48933166948361) (lf 48933166948361)) (lf 65978550091828) (lf 945846087204503585)) (node (node (lf 34637770743823) (lf 801723204023762966) (lf 34637770743823) (lf 34637770743823)) (lf 119861130461395) (lf 17114816759) (lf 675614715594063880)) (node (node (lf 65424633258023) (lf 9002758795676143108132) (lf 65424633258023) (lf 65424633258023)) (lf 16711885013) (lf 6715371531134182948888) (lf 693631313126834188)))) (node (node (node (node (lf 1368207) (lf 9076599801972504543244) (lf 1368207) (lf 1368207)) (node (lf 3825541145) (lf 1098968476817080356) (lf 3825541145) (lf 3825541145)) (lf 122610245001371) (lf 7822320290746845429784)) (node (node (lf 1253401) (lf 801718805977251854) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 9224317886243199926314) (lf 4228243487) (lf 4228243487)) (lf 974953) (lf 9371846808334429126708)) (node (node (lf 31338833158153) (lf 9002893894868871446548) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249052440094493409292) (lf 1126035154961088582) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 136905775308983) (lf 945863682545041476)) (node (node (lf 11879686313) (lf 1107967979624923158) (lf 11879686313) (lf 11879686313)) (lf 121510330785989) (lf 3424537) (lf 765686708141637640))) (node (node (node (lf 41784394776589) (lf 9076743917160580661260) (lf 41784394776589) (lf 41784394776589)) (node (lf 34638576115755) (lf 9224137740059081523238) (lf 34638576115755) (lf 34638576115755)) (lf 14832853205) (lf 7822320299542938452008)) (node (node (lf 120409073901723) (lf 909805197034340366) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 1098976173398474802) (lf 1564849) (lf 1564849)) (lf 138554573095084) (lf 9371864823832450269238)) (node (node (lf 11678351531) (lf 1125981278891212820) (lf 11678351531) (lf 11678351531)) (node (lf 52232104534087) (lf 1108019656671527016) (lf 52232104534087) (lf 52232104534087)) (lf 1153058410180837560) (lf 141304022384710)) (node (node (lf 1482805) (lf 7748434236359582302234) (lf 1482805) (lf 1482805)) (lf 48934106587159) (lf 3457357) (lf 9002893888271801679880))) (node (node (node (lf 13892968591) (lf 6272568603073497448462) (lf 13892968591) (lf 13892968591)) (node (lf 138001528610995) (lf 945847188192903206) (lf 138001528610995) (lf 138001528610995)) (lf 8523604047) (lf 7527082324569524437036)) (node (node (lf 855771350710796430) (lf 7748308132271480815636) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125358554284229) (lf 909834881834991684) (lf 125358554284229) (lf 125358554284229)) (lf 16443662547) (lf 909801900177178632)) (node (node (lf 11611234445) (lf 747680006213517334) (lf 11611234445) (lf 11611234445)) (lf 14027432137) (lf 1144052860663316666) (lf 7748272096877392019464)) (node (node (lf 134702322573461) (lf 9076743924857162055706) (lf 134702322573461) (lf 134702322573461)) (lf 5973401685) (lf 3424633) (lf 9224470989938833129480))) (node (node (node (lf 14295670933) (lf 9002749776382260445198) (lf 14295670933) (lf 14295670933)) (node (lf 8389107765) (lf 882798992432857130) (lf 8389107765) (lf 8389107765)) (lf 1827025) (lf 7896125292435443646508)) (node (node (lf 125356406538405) (lf 747678908983590932) (lf 125356406538405) (lf 125356406538405)) (node (lf 118760746287240) (lf 9224471022924181962820) (lf 118760746287240) (lf 118760746287240)) (lf 139104664576213) (lf 141298384814118)) (node (node (lf 11879702695) (lf 882787995034877974) (lf 11879702695) (lf 11879702695)) (lf 1744981) (lf 17114783967) (lf 7231817306008113594376)) (node (node (lf 135802102669491) (lf 7453250307880231714852) (lf 135802102669491) (lf 135802102669491)) (lf 16711884953) (lf 7822194189957278826520) (lf 738667311682322444)))) (node (node (node (node (lf 22541666230281) (lf 9076680866765797359628) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639129) (lf 9076707901557701165092) (lf 12416639129) (lf 12416639129)) (lf 138003407855771) (lf 9150503881753393463326)) (node (node (lf 84628054252200188107194376) (lf 7748515294555805351950) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 9076897056040585953322) (lf 12819325087) (lf 12819325087)) (lf 974887) (lf 8043744285419708792884)) (node (node (lf 101716168335525) (lf 81370840350740) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793849541) (lf 1098989367538286666) (lf 121509793849541) (lf 121509793849541)) (lf 1117028513516011702) (lf 111055641034785)) (node (node (lf 16174686377) (lf 7231862351899992031258) (lf 16174686377) (lf 16174686377)) (lf 134704470319253) (lf 3391789) (lf 9002776794681489833992))) (node (node (node (lf 112161729937549) (lf 9224479999337111142412) (lf 112161729937549) (lf 112161729937549)) (node (lf 32439015923739) (lf 882796791127900198) (lf 32439015923739) (lf 32439015923739)) (lf 14832804045) (lf 7600977385056530694184)) (node (node (lf 14832328845) (lf 945833994053369870) (lf 14832328845) (lf 14832328845)) (node (lf 2105533) (lf 909824988243640370) (lf 2105533) (lf 2105533)) (lf 17114734799) (lf 9371927874227233570870)) (node (node (lf 26941055131685) (lf 6051225692985136201750) (lf 26941055131685) (lf 26941055131685)) (lf 14027448523) (lf 69277555056730) (lf 141304022384744)) (node (node (lf 64324987412517) (lf 882790194058133530) (lf 64324987412517) (lf 64324987412517)) (lf 65426781003799) (lf 3359063) (lf 1098953083654291464))) (node (node (node (lf 79724190736521) (lf 9076473702282449567758) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001260109995) (lf 1107976775717945382) (lf 138001260109995) (lf 138001260109995)) (lf 14967070879) (lf 7527091331768779194412)) (node (node (lf 270367) (lf 9224047658170929299476) (lf 270367) (lf 270367)) (node (lf 5839118407) (lf 1107993268392083524) (lf 5839118407) (lf 5839118407)) (lf 16577880243) (lf 945837291111456788)) (node (node (lf 103915460010125) (lf 7748398205363540017174) (lf 103915460010125) (lf 103915460010125)) (lf 14027399313) (lf 14020102025499227422780) (lf 9224011622776840503304)) (node (node (lf 134702859460773) (lf 9076897047244492931098) (lf 134702859460773) (lf 134702859460773)) (lf 5973385241) (lf 3391869) (lf 639588119879991308))) (node (node (node (lf 47830836387863) (lf 747675610448707598) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 945849385739665450) (lf 16980091067) (lf 16980091067)) (lf 1777873) (lf 8043735273822407524396)) (node (node (lf 3691323431) (lf 765693305211404308) (lf 3691323431) (lf 3691323431)) (node (lf 5235114059) (lf 1098989367538040902) (lf 5235114059) (lf 5235114059)) (lf 136905641074869) (lf 93463186325537)) (node (node (lf 11745452199) (lf 9076680872263355498518) (lf 11745452199) (lf 11745452199)) (lf 51132995624981) (lf 1056895) (lf 9076491713382424199176)) (node (node (lf 100617327796375) (lf 7231925407792333471780) (lf 100617327796375) (lf 100617327796375)) (lf 52232909905995) (lf 7379508360984463310872) (lf 7748380185467472363532)))) (node (node (node (node (lf 39584029343753) (lf 1098955282677547020) (lf 39584029343753) (lf 39584029343753)) (node (lf 16711622837) (lf 1107975676206317604) (lf 16711622837) (lf 16711622837)) (lf 9224371956933029609626) (lf 7379508369780556333096)) (node (node (lf 972878684850651272) (lf 9224254820455253835790) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325175) (lf 7453367409167124955186) (lf 17114325175) (lf 17114325175)) (lf 16980517093) (lf 7527109351664846848054)) (node (node (lf 828759099802157192) (lf 909808495569223700) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 121509793849485) (lf 9224471026222716846154) (lf 121509793849485) (lf 121509793849485)) (lf 66528440393833) (lf 8657895494)) (node (node (lf 3624304691) (lf 9076536759274302636058) (lf 3624304691) (lf 3624304691)) (lf 121510330671253) (lf 3391803) (lf 7453286321284087955464))) (node (node (node (lf 43433863553039) (lf 7453151216593801478158) (lf 43433863553039) (lf 43433863553039)) (node (lf 94905178124558541550665754) (lf 9224254833649393369126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1810637) (lf 9371864816135868874792)) (node (node (lf 120956615032972) (lf 1098956382189453326) (lf 120956615032972) (lf 120956615032972)) (node (lf 46734412161093) (lf 945853785262669874) (lf 46734412161093) (lf 46734412161093)) (lf 17047617742) (lf 9371864826031473524794)) (node (node (lf 33538124849165) (lf 9076491721079005593622) (lf 33538124849165) (lf 33538124849165)) (lf 13893197967) (lf 140204713140467) (lf 630578719320277000)) (node (node (lf 101716973740197) (lf 945840589646643226) (lf 101716973740197) (lf 101716973740197)) (lf 119311441748119) (lf 3440993) (lf 9076707886164538376200))) (node (node (node (lf 1220629) (lf 693632414920163342) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 801734196858339370) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 17114587343) (lf 7379535393577343860780)) (node (node (lf 29140078370853) (lf 9076491719979493965844) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 9076707919149887209540) (lf 57729259987013) (lf 57729259987013)) (lf 9224480056519836713138) (lf 801730902282879012)) (node (node (lf 6936768500368374268044) (lf 7231925400095752077334) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5772050515) (lf 9445872513900345000124) (lf 9002677715489687502856)) (node (node (lf 1499191) (lf 7231871364596804927524) (lf 1499191) (lf 1499191)) (lf 14564384969) (lf 3383707) (lf 666609715362562060))) (node (node (node (lf 47281013456919) (lf 7748398200965493506062) (lf 47281013456919) (lf 47281013456919)) (node (lf 1548461) (lf 1125993373518839850) (lf 1548461) (lf 1548461)) (lf 1990885) (lf 9371927868729675431980)) (node (node (lf 11745435815) (lf 7231925398996240449556) (lf 11745435815) (lf 11745435815)) (node (lf 119860593524939) (lf 1098993765584617542) (lf 119860593524939) (lf 119860593524939)) (lf 9298276040563618382004) (lf 93465468026913)) (node (node (lf 7010555477762724118670) (lf 82470351978518) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 64327403610181) (lf 2105597) (lf 7748371176069194350600)) (node (node (lf 135801968320663) (lf 9002812838871671652388) (lf 135801968320663) (lf 135801968320663)) (lf 67626072694811) (lf 9371756720948718764056) (lf 765688907164893196))))) (node (node (node (node (node (lf 1237129) (lf 7748434228663000907788) (lf 1237129) (lf 1237129)) (node (lf 3825639465) (lf 909817289648947236) (lf 3825639465) (lf 3825639465)) (lf 121510733439131) (lf 9371765728147973521432)) (node (node (lf 14429708439) (lf 7231925395697705566222) (lf 14429708439) (lf 14429708439)) (node (lf 8523341883) (lf 9224281857446180896810) (lf 8523341883) (lf 8523341883)) (lf 16443547845) (lf 7896044232040197341236)) (node (node (lf 31338833174565) (lf 9076599806370551054356) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921925) (lf 137447141605446) (lf 44535388921925) (lf 44535388921925)) (lf 69826975031351) (lf 141299190399026)) (node (node (lf 11879702701) (lf 9076707893861119770646) (lf 11879702701) (lf 11879702701)) (lf 119311307530437) (lf 3547567) (lf 747672311913824264))) (node (node (node (lf 1155085) (lf 9076707888363561631756) (lf 1155085) (lf 1155085)) (node (lf 33539064487963) (lf 7748398214159633039398) (lf 33539064487963) (lf 33539064487963)) (lf 6241820749) (lf 7379517376979811090472)) (node (node (lf 6040272923) (lf 1107963581578133518) (lf 6040272923) (lf 6040272923)) (node (lf 96718788214909369626001440) (lf 909824986230341682) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16980418765) (lf 7896107283534492270646)) (node (node (lf 3892674603) (lf 9076743921558627172372) (lf 3892674603) (lf 3892674603)) (node (lf 8117504253868195217548) (lf 9076897078030818508882) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1153058410315284664) (lf 141303753916486)) (node (node (lf 133053122248883) (lf 765696606027989018) (lf 133053122248883) (lf 133053122248883)) (lf 9003002017000365523092) (lf 3522881) (lf 882780298453483528))) (node (node (node (lf 42884040736783) (lf 9224038647673139658766) (lf 42884040736783) (lf 42884040736783)) (node (lf 138001394393243) (lf 1107976775717666854) (lf 138001394393243) (lf 138001394393243)) (lf 6376054863) (lf 9371909852132142661672)) (node (node (lf 17044242358287) (lf 9224480000436622770190) (lf 17044242358287) (lf 17044242358287)) (node (lf 1026937276964864197) (lf 1107983372787712050) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1974449) (lf 7896161336625625464904)) (node (node (lf 103915460059301) (lf 738672809240461334) (lf 103915460059301) (lf 103915460059301)) (lf 14027448525) (lf 140204578857147) (lf 6567680476157833232392)) (node (node (lf 134702859460787) (lf 909811794104107034) (lf 134702859460787) (lf 134702859460787)) (lf 1108007568621101206) (lf 3457383) (lf 1107960283043528712))) (node (node (node (lf 5637570581) (lf 7453223274187839537166) (lf 5637570581) (lf 5637570581)) (node (lf 4094124077) (lf 882798990151155754) (lf 4094124077) (lf 4094124077)) (lf 106390194915959185433296928) (lf 8043681230626878980140)) (node (node (lf 98967590600869) (lf 7231871355800711905300) (lf 98967590600869) (lf 98967590600869)) (node (lf 57729259970569) (lf 1107993268392362052) (lf 57729259970569) (lf 57729259970569)) (lf 68177573347380) (lf 1107975676205760545)) (node (node (lf 11142112670088899641358) (lf 9002812831175090257942) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 133055269994707) (lf 17114816735) (lf 7748308125674411048968)) (node (node (lf 65424633258007) (lf 6567806592340562624548) (lf 65424633258007) (lf 65424633258007)) (lf 14564368537) (lf 7895963151853741735960) (lf 693631315408535564)))) (node (node (node (node (lf 1368215) (lf 882782497476739084) (lf 1368215) (lf 1368215)) (node (lf 8120639513) (lf 1107975676206039076) (lf 8120639513) (lf 8120639513)) (lf 138003676356763) (lf 7896107267041817853976)) (node (node (lf 13745439023113) (lf 9002812826777043746830) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 1098971775352242218) (lf 8523341871) (lf 8523341871)) (lf 860231) (lf 7896125296833490157620)) (node (node (lf 57727112224777) (lf 9076680871163843870740) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 945866979402203210) (lf 114912724082885) (lf 114912724082885)) (lf 140204310421687) (lf 1098986069003108385)) (node (node (lf 11879686289) (lf 1125982378402840598) (lf 11879686289) (lf 11879686289)) (lf 121510330785941) (lf 3359007) (lf 7453250292487068925960))) (node (node (node (lf 5100634125) (lf 1098955282677825548) (lf 5100634125) (lf 5100634125)) (node (lf 34638576115739) (lf 801731997835083814) (lf 34638576115739) (lf 34638576115739)) (lf 14832853197) (lf 7896107275837910876200)) (node (node (lf 119859250970779) (lf 9002920913168100835342) (lf 119859250970779) (lf 119859250970779)) (node (lf 2105535) (lf 1107983372787433522) (lf 2105535) (lf 2105535)) (lf 131956697825452) (lf 9371900852629469298742)) (node (node (lf 12483657899) (lf 9076897043945958047764) (lf 12483657899) (lf 12483657899)) (node (lf 43435743043599) (lf 1126034055449444456) (lf 43435743043599) (lf 43435743043599)) (lf 2056315) (lf 1098993765584617505)) (node (node (lf 31339638579237) (lf 801725403047018522) (lf 31339638579237) (lf 31339638579237)) (lf 52232641470487) (lf 3359055) (lf 909801896486158344))) (node (node (node (lf 927837191354318991) (lf 675618014128947214) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015911211163) (lf 9002956955159259398182) (lf 105015911211163) (lf 105015911211163)) (lf 14967070935) (lf 7896017206044386557996)) (node (node (lf 999903581552459926) (lf 675621314945531924) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125358554316997) (lf 945863679390826564) (lf 125358554316997) (lf 125358554316997)) (lf 16443662515) (lf 76972793536524)) (node (node (lf 97318390243469) (lf 747680008495218710) (lf 97318390243469) (lf 97318390243469)) (lf 16174948557) (lf 1135045111048782010) (lf 639585920856735752)) (node (node (lf 101716973625493) (lf 1098962979259219994) (lf 101716973625493) (lf 101716973625493)) (lf 5973401673) (lf 3449251) (lf 9224479997138087886856))) (node (node (node (lf 116560313385109) (lf 9076536752677232869390) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685107381) (lf 9002893906963499352106) (lf 12685107381) (lf 12685107381)) (lf 2105567) (lf 8043699245025388494892)) (node (node (lf 125356406571173) (lf 9002758786880050085908) (lf 125356406571173) (lf 125356406571173)) (node (lf 118761216090248) (lf 9224480030123436720196) (lf 118761216090248) (lf 118761216090248)) (lf 139104933028069) (lf 91266444738593)) (node (node (lf 11879702671) (lf 7748515298953851863062) (lf 11879702671) (lf 11879702671)) (lf 48933972369477) (lf 17114783935) (lf 693629114103578632)) (node (node (lf 135802102669479) (lf 765702103586127908) (lf 135802102669479) (lf 135802102669479)) (lf 9150562459341049888920) (lf 7895981166252251250712) (lf 6567788564747913576460)))) (node (node (node (node (lf 40134926016521) (lf 909804095509413900) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622839) (lf 9224281854147646013476) (lf 16711622839) (lf 16711622839)) (lf 138003407790235) (lf 8043744273325080887326)) (node (node (lf 119307280507029) (lf 882783599270068238) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325179) (lf 9224471008630530801706) (lf 17114325179) (lf 17114325179)) (lf 581671) (lf 9371909858729212428340)) (node (node (lf 92919941079177) (lf 1098959680724058132) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980293) (lf 1107996566927245386) (lf 13758980293) (lf 13758980293)) (lf 1144050661371592886) (lf 111059332055110)) (node (node (lf 16174686353) (lf 738675005982015514) (lf 16174686353) (lf 16174686353)) (lf 134704738771141) (lf 3522863) (lf 9224137723566407106568))) (node (node (node (lf 1171471) (lf 6051198666989325418510) (lf 1171471) (lf 1171471)) (node (lf 67623924949035) (lf 7748515307749944885286) (lf 67623924949035) (lf 67623924949035)) (lf 16980353237) (lf 7822338313941447966760)) (node (node (lf 14832607387) (lf 9002956941965119864846) (lf 14832607387) (lf 14832607387)) (node (lf 1515697) (lf 9002920932959310135346) (lf 1515697) (lf 1515697)) (lf 17114734767) (lf 7896107285733515526202)) (node (node (lf 33538124898341) (lf 693636810684973078) (lf 33538124898341) (lf 33538124898341)) (lf 114912858300559) (lf 69277555056698) (lf 1108019656671526945)) (node (node (lf 64324987412501) (lf 882790196339834906) (lf 64324987412501) (lf 64324987412501)) (lf 65426780905495) (lf 3539291) (lf 1107960283043250184))) (node (node (node (lf 114908697059469) (lf 6051225688587089690638) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001260109979) (lf 1125991174495862822) (lf 138001260109979) (lf 138001260109979)) (lf 14967038159) (lf 7822239236948668891180)) (node (node (lf 270361) (lf 6051225691885624573972) (lf 270361) (lf 270361)) (node (lf 47284235075655) (lf 1126007667170000964) (lf 47284235075655) (lf 47284235075655)) (lf 16846315731) (lf 1098959680723755028)) (node (node (lf 12684992677) (lf 765694407004733462) (lf 12684992677) (lf 12684992677)) (lf 16174948497) (lf 14020102025498824769596) (lf 6567707497755597504520)) (node (node (lf 134702322458773) (lf 9224470999834437779482) (lf 134702322458773) (lf 134702322458773)) (lf 8120901705) (lf 3416479) (lf 9002650696090946486284))) (node (node (node (lf 47832447000599) (lf 7231889366900686536718) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 93465468256298) (lf 12685058221) (lf 12685058221)) (lf 2105561) (lf 9371900847131911159852)) (node (node (lf 3691372583) (lf 7748398204264028389396) (lf 3691372583) (lf 3691372583)) (node (lf 6040420427) (lf 1107996566926999622) (lf 6040420427) (lf 6040420427)) (lf 139104664461525) (lf 93467145977898)) (node (node (lf 12819226795) (lf 9224254824853300346902) (lf 12819226795) (lf 12819226795)) (lf 64327135158341) (lf 1056893) (lf 6272631650169745866760)) (node (node (lf 135801968418983) (lf 801730898323456036) (lf 135801968418983) (lf 135801968418983)) (lf 52232909905947) (lf 7527082313574408159256) (lf 747674510937079820)))) (node (node (node (node (lf 39585103085577) (lf 1107962482066505740) (lf 39585103085577) (lf 39585103085577)) (node (lf 16711622825) (lf 1125990074984235044) (lf 16711622825) (lf 16711622825)) (lf 9224362949183415074970) (lf 7527082322370501181480)) (node (node (lf 1269787) (lf 909805195021041678) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 7748515314347014651954) (lf 12819226783) (lf 12819226783)) (lf 16175112365) (lf 7822257256844736544822)) (node (node (lf 1400875) (lf 9002920916466635718676) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 9224480033421971603530) (lf 13758980237) (lf 13758980237)) (lf 113643749955258445145505848) (lf 17247830086)) (node (node (lf 3892740147) (lf 6272640667264605274138) (lf 3892740147) (lf 3892740147)) (lf 134704470204565) (lf 3375425) (lf 7748434226463977652232))) (node (node (node (lf 43433863667727) (lf 7748299121773691174926) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916399648939) (lf 909818389160575014) (lf 103916399648939) (lf 103916399648939)) (lf 2072797) (lf 7896161319033439420456)) (node (node (lf 120958896783508) (lf 1107963581578412046) (lf 120958896783508) (lf 120958896783508)) (node (lf 5100863557) (lf 9002956961756329164850) (lf 5100863557) (lf 5100863557)) (lf 17047617710) (lf 9371900854828492554298)) (node (node (lf 11068316686594672508940) (lf 9224065673668950442006) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 999913480378728590) (lf 139105067229403) (lf 630578721601978376)) (node (node (lf 101716973740181) (lf 84669375234074) (lf 101716973740181) (lf 101716973740181)) (lf 122609976631447) (lf 3473761) (lf 945830695518486536))) (node (node (node (lf 46732801155093) (lf 9076491716680959082510) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 7453286339975785627690) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14966972575) (lf 7527109346167288709164)) (node (node (lf 2953117733) (lf 6125057704176870785044) (lf 2953117733) (lf 2953117733)) (node (lf 40136939708425) (lf 945863680867319876) (lf 40136939708425) (lf 40136939708425)) (lf 2007157) (lf 90164651393057)) (node (node (lf 1433647) (lf 801723201742061590) (lf 1433647) (lf 1433647)) (lf 6040485971) (lf 2089087) (lf 6272568599774962565128)) (node (node (lf 31339772796951) (lf 747687702794911780) (lf 31339772796951) (lf 31339772796951)) (lf 16711885015) (lf 3441023) (lf 675616914617319436))) (node (node (node (lf 47282624069655) (lf 765690008958222350) (lf 47282624069655) (lf 47282624069655)) (node (lf 16980091053) (lf 7748542331546732412970) (lf 16980091053) (lf 16980091053)) (lf 1982692) (lf 6863008549512073887796)) (node (node (lf 12282306727) (lf 801722102230433812) (lf 12282306727) (lf 12282306727)) (node (lf 13826097355) (lf 1108000964973576262) (lf 13826097355) (lf 13826097355)) (lf 9298262528114529304756) (lf 141298653528106)) (node (node (lf 3288719405) (lf 1098960780235685910) (lf 3288719405) (lf 3288719405)) (lf 64327135043605) (lf 2105593) (lf 738665112659066888)) (node (node (lf 1515577) (lf 882795691616272420) (lf 1515577) (lf 1515577)) (lf 67626072629275) (lf 6863008534118911098904) (lf 7748398199865981878284))))) (node (node (node (node (node (lf 1368201) (lf 801717706465624076) (lf 1368201) (lf 1368201)) (node (lf 3825639449) (lf 945846087204782116) (lf 3825639449) (lf 3825639449)) (lf 122610245066955) (lf 7896044216647034552344)) (node (node (lf 118209782210711) (lf 801718803695550478) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 945849387216158762) (lf 4228309039) (lf 4228309039)) (lf 16443547813) (lf 9371783757939645825076)) (node (node (lf 22542605918217) (lf 882786895523250196) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688581) (lf 1108019656671526982) (lf 51132458688581) (lf 51132458688581)) (lf 140204444672243) (lf 1107983372787269665)) (node (node (lf 11879702697) (lf 945838392099880982) (lf 11879702697) (lf 11879702697)) (lf 134704738771155) (lf 3375385) (lf 6567806576947399835656))) (node (node (node (lf 2952921101) (lf 945832894541742092) (lf 2952921101) (lf 2952921101)) (node (lf 67624059232307) (lf 765703203097755686) (lf 67624059232307) (lf 67624059232307)) (lf 8389369941) (lf 7896026211044618059816)) (node (node (lf 49481915809819) (lf 1125977980356050958) (lf 49481915809819) (lf 49481915809819)) (node (lf 1564861) (lf 945853783786176562) (lf 1564861) (lf 1564861)) (lf 16980222125) (lf 8043681236124437119030)) (node (node (lf 3892690987) (lf 1098959680724336660) (lf 3892690987) (lf 3892690987)) (node (lf 1695823) (lf 9224471030620763357266) (lf 1695823) (lf 1695823)) (lf 9445854497302812229816) (lf 137447141326881)) (node (node (lf 133053390684339) (lf 9076563780872066908186) (lf 133053390684339) (lf 133053390684339)) (lf 9003002018649834291348) (lf 3547567) (lf 7453367386077380771848))) (node (node (node (lf 11745353871) (lf 5682272792713718054926) (lf 11745353871) (lf 11745353871)) (node (lf 105015911276715) (lf 1125991174495584294) (lf 105015911276715) (lf 105015911276715)) (lf 8523604055) (lf 9371927866530652176424)) (node (node (lf 86441664369572614550798358) (lf 6272568606372032331796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 116561924391109) (lf 1125997771565629490) (lf 116561924391109) (lf 116561924391109)) (lf 16577896691) (lf 765686712101060616)) (node (node (lf 11611234469) (lf 9076536757075279380502) (lf 11611234469) (lf 11611234469)) (lf 14027448521) (lf 1144052860663513306) (lf 639585918575034376)) (node (node (lf 99517816152213) (lf 9076707896060143026202) (lf 99517816152213) (lf 99517816152213)) (lf 1108007568553951382) (lf 3506535) (lf 1125974681821446152))) (node (node (node (lf 12147957909) (lf 7748371179367729233934) (lf 12147957909) (lf 12147957909)) (node (lf 8389107771) (lf 7453367404769078444074) (lf 8389107771) (lf 8389107771)) (lf 1827037) (lf 9371846803936382615596)) (node (node (lf 1026919682631073957) (lf 747678906701889556) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485877768) (lf 1126007667170279492) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 139104933028083) (lf 91264163037217)) (node (node (lf 97318524510375) (lf 9076599807470062682134) (lf 97318524510375) (lf 97318524510375)) (lf 133055538430163) (lf 17114816703) (lf 9002686722688942260232)) (node (node (lf 93696104730989123407757334) (lf 7231889378995314442276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16711885001) (lf 9371702677753190219800) (lf 9002704739286475030540)))) (node (node (node (node (lf 91269532598408) (lf 882782499758440460) (lf 91269532598408) (lf 91269532598408)) (node (lf 12416639157) (lf 1125990074983956516) (lf 12416639157) (lf 12416639157)) (lf 138003407855819) (lf 8043681219631762702360)) (node (node (lf 84628054252200188107210772) (lf 9224173755661961019406) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 1107978974741200938) (lf 12819325111) (lf 12819325111)) (lf 860199) (lf 9371864822732938641460)) (node (node (lf 89464347826477860678582280) (lf 909808493555925012) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027432139) (lf 9002956974950468698186) (lf 14027432139) (lf 14027432139)) (lf 1144050661371822294) (lf 1107993268392067105)) (node (node (lf 16174686381) (lf 9076897045045469675542) (lf 16174686381) (lf 16174686381)) (lf 134704470319301) (lf 3424553) (lf 7748398197666958622728))) (node (node (node (lf 112711552868493) (lf 1107962482066784268) (lf 112711552868493) (lf 112711552868493)) (node (lf 67624193450035) (lf 801732000116785190) (lf 67624193450035) (lf 67624193450035)) (lf 16980353243) (lf 8043681228427855724584)) (node (node (lf 10403094669) (lf 9076707889463073259534) (lf 10403094669) (lf 10403094669)) (node (lf 1548473) (lf 1125997771565350962) (lf 1548473) (lf 1548473)) (lf 138554572898476) (lf 8043744286519220420662)) (node (node (lf 12483674283) (lf 9224470996535902896148) (lf 12483674283) (lf 12483674283)) (node (lf 52232104534031) (lf 1126035154961088616) (lf 52232104534031) (lf 52232104534031)) (lf 68727731871803) (lf 1098993766457311314)) (node (node (lf 33538661834789) (lf 9076599809669085937690) (lf 33538661834789) (lf 33538661834789)) (lf 65426781003847) (lf 3391829) (lf 945830694041993224))) (node (node (node (lf 1187857) (lf 675618016410648590) (lf 1187857) (lf 1187857)) (node (lf 138001528610971) (lf 9076743931454231822374) (lf 138001528610971) (lf 138001528610971)) (lf 14967070927) (lf 9371756731943835041836)) (node (node (lf 999903581552459918) (lf 9002686729286012026900) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302198343) (lf 107759119417412) (lf 5302198343) (lf 5302198343)) (lf 16846348531) (lf 76974471839756)) (node (node (lf 11879686309) (lf 765694404723032086) (lf 11879686309) (lf 11879686309)) (lf 14027432081) (lf 1144052310303523002) (lf 9002650693891923230728)) (node (node (lf 134702591025317) (lf 1107970178648178714) (lf 134702591025317) (lf 134702591025317)) (lf 5973401625) (lf 3473785) (lf 7231763265011608305676))) (node (node (node (lf 1237015) (lf 9224110705267177717774) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 9076680883258471776298) (lf 12685107373) (lf 12685107373)) (lf 1810649) (lf 9371864818334892130348)) (node (node (lf 1368103) (lf 9076545763175022510100) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 945866977925742662) (lf 1663051) (lf 1663051)) (lf 136905641205973) (lf 91268123000870)) (node (node (lf 105015105904807) (lf 882787997316579350) (lf 105015105904807) (lf 105015105904807)) (lf 48933972369429) (lf 17114587327) (lf 693629116385280008)) (node (node (lf 105015642841255) (lf 9076563786369625047076) (lf 105015642841255) (lf 105015642841255)) (lf 1794139) (lf 6715425574329711493144) (lf 7231871351402665394188)))) (node (node (node (node (lf 40134926082057) (lf 945832893065248780) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416622761) (lf 945846088681275428) (lf 12416622761) (lf 12416622761)) (lf 9224371956933029675210) (lf 7895981175048344272936)) (node (node (lf 828746454143238280) (lf 9002893891570336563214) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292335) (lf 9224480015829785559082) (lf 12819292335) (lf 12819292335)) (lf 1612353544764571686) (lf 9371927873127721943092)) (node (node (lf 828759099802173604) (lf 1107966880113016852) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 112713566560397) (lf 1126010965705162826) (lf 112713566560397) (lf 112713566560397)) (lf 1144050111280234678) (lf 115457378631750)) (node (node (lf 1466419) (lf 7748371185964799000602) (lf 1466419) (lf 1466419)) (lf 119311307415701) (lf 3391797) (lf 7231925392399170682888))) (node (node (node (lf 25840603766799) (lf 6567707501054132387854) (lf 25840603766799) (lf 25840603766799)) (node (lf 67623924949019) (lf 882796793409601574) (lf 67623924949019) (lf 67623924949019)) (lf 1810645) (lf 7896125290236420390952)) (node (node (lf 12684796045) (lf 9076743918260092289038) (lf 12684796045) (lf 12684796045)) (node (lf 1153025970829459632) (lf 9076707909254282559538) (lf 1153025970829459632) (lf 1153025970829459632)) (lf 16174932143) (lf 9371846811632964010042)) (node (node (lf 24741897609229) (lf 693636812966674454) (lf 24741897609229) (lf 24741897609229)) (lf 14966972619) (lf 68177976049722) (lf 6272523563778688778248)) (node (node (lf 64324987297813) (lf 9002893898167406329882) (lf 64324987297813) (lf 64324987297813)) (lf 103367511432038939215052822) (lf 3375457) (lf 1125974681821167624))) (node (node (node (lf 936845489248256136) (lf 693632412638461966) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 138001260044443) (lf 9224480013630762303526) (lf 138001260044443) (lf 138001260044443)) (lf 17114587351) (lf 8043600165833586163756)) (node (node (lf 270353) (lf 693635711173345300) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 909834883848290372) (lf 1646665) (lf 1646665)) (lf 16846315699) (lf 84667093229594)) (node (node (lf 11611185293) (lf 9002776802378071228438) (lf 11611185293) (lf 11611185293)) (lf 1728595) (lf 16980599029) (lf 666607516339306504)) (node (node (lf 9002857885867424759956) (lf 9224480007033692536858) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8120901657) (lf 3506557) (lf 9076437672385918910476))) (node (node (node (lf 47832447049751) (lf 765690006676520974) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548469) (lf 1098971775351963690) (lf 1548469) (lf 1548469)) (lf 2105553) (lf 8043744281021662281772)) (node (node (lf 29689901285415) (lf 765693307493105684) (lf 29689901285415) (lf 29689901285415)) (node (lf 6040436811) (lf 1126010965704917062) (lf 6040436811) (lf 6040436811)) (lf 139104664330421) (lf 141298653249578)) (node (node (lf 11745452175) (lf 909809593067552790) (lf 11745452175) (lf 11745452175)) (lf 46734814781461) (lf 1056889) (lf 738665110377365512)) (node (node (lf 135801968418967) (lf 7748434241857140441124) (lf 135801968418967) (lf 135801968418967)) (lf 67626072694859) (lf 7822230218754297856024) (lf 9076545758776975998988)))) (node (node (node (node (lf 39585103151113) (lf 1125976880844423180) (lf 39585103151113) (lf 39585103151113)) (node (lf 16711622809) (lf 9224480012531250675748) (lf 16711622809) (lf 16711622809)) (lf 9224371956382669815962) (lf 8043591156435308150824)) (node (node (lf 50031738740763) (lf 945833992576876558) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 882803390479368242) (lf 17114325167) (lf 17114325167)) (lf 16980517069) (lf 7896044233139708969014)) (node (node (lf 32438747504683) (lf 9076707892761608142868) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432133) (lf 1098993765584797778) (lf 14027432133) (lf 14027432133)) (lf 136905775554777) (lf 134148203790369)) (node (node (lf 3892756531) (lf 747682205236772890) (lf 3892756531) (lf 3892756531)) (lf 8117540287063797563540) (lf 3408193) (lf 801715507442368520))) (node (node (node (lf 25290780835855) (lf 666610817155891214) (lf 25290780835855) (lf 25290780835855)) (node (lf 103916399648923) (lf 945847186716409894) (lf 103916399648923) (lf 103916399648923)) (lf 6376087639) (lf 8043735271623384268840)) (node (node (lf 120958896783500) (lf 1125977980356329486) (lf 120958896783500) (lf 120958896783500)) (node (lf 5637734469) (lf 9076743938051301589042) (lf 5637734469) (lf 5637734469)) (lf 16107815086) (lf 8043744288718243676218)) (node (node (lf 97318390292645) (lf 7231862349700968775702) (lf 97318390292645) (lf 97318390292645)) (lf 5436465229) (lf 139105067229371) (lf 9002641686692668473352)) (node (node (lf 134702591025331) (lf 1098962979258941466) (lf 134702591025331) (lf 134702591025331)) (lf 135804116164759) (lf 3490145) (lf 9002956938666584981512))) (node (node (node (lf 3489857557) (lf 6272631653468280750094) (lf 3489857557) (lf 3489857557)) (node (lf 9224218816401005428890) (lf 7748434245155675324458) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 17114587295) (lf 9371783753541599313964)) (node (node (lf 3489988645) (lf 738671707447132180) (lf 3489988645) (lf 3489988645)) (node (lf 57729259986953) (lf 9002956971651933814852) (lf 57729259986953) (lf 57729259986953)) (lf 68727329169461) (lf 90168611094564)) (node (node (lf 26941189349391) (lf 7453286328980669349910) (lf 26941189349391) (lf 26941189349391)) (lf 6040502355) (lf 14093889002893577273406) (lf 6567716504954852261896)) (node (node (lf 34638307680279) (lf 7748380198661611896868) (lf 34638307680279) (lf 34638307680279)) (lf 14564384921) (lf 3506559) (lf 675616916899020812))) (node (node (node (lf 47282624118807) (lf 9002776797980024717326) (lf 47282624118807) (lf 47282624118807)) (node (lf 2072765) (lf 909820590197129258) (lf 2072765) (lf 2072765)) (lf 2007269) (lf 7379517383576880857140)) (node (node (lf 100067236446375) (lf 7748434233061047418900) (lf 100067236446375) (lf 100067236446375)) (node (lf 14631403723) (lf 1126015363751493702) (lf 14631403723) (lf 14631403723)) (lf 9298276040562678857908) (lf 97861232902177)) (node (node (lf 3288719401) (lf 1107967979624644630) (lf 3288719401) (lf 3288719401)) (lf 102762089264516544363790356) (lf 2105585) (lf 9076536749378697986056)) (node (node (lf 3825655861) (lf 7748515306650433257508) (lf 3825655861) (lf 3825655861)) (lf 104575551798932480008470554) (lf 7822239225953552613400) (lf 765688909446594572))))) (node (node (node (node (node (lf 1237135) (lf 9002812825677532119052) (lf 1237135) (lf 1237135)) (node (lf 8120639541) (lf 90166933372964) (lf 8120639541) (lf 8120639541)) (lf 138003676356819) (lf 9371783742546483036184)) (node (node (lf 963870386419859607) (lf 7748434229762512535566) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341879) (lf 9002956957358282653738) (lf 8523341879) (lf 8523341879)) (lf 15369543845) (lf 7896107282434980642868)) (node (node (lf 57727112241189) (lf 882786897804951572) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 1126034055449444422) (lf 42336231399437) (lf 42336231399437)) (lf 136905775538359) (lf 945863679390810145)) (node (node (lf 16174686383) (lf 1098960780235964438) (lf 16174686383) (lf 16174686383)) (lf 119311307530389) (lf 3408153) (lf 7231889363602151653384))) (node (node (node (lf 5100404749) (lf 9002956940865608237068) (lf 5100404749) (lf 5100404749)) (node (lf 67624059232283) (lf 9076563787469136674854) (lf 67624059232283) (lf 67624059232283)) (lf 8389369933) (lf 7379535391378320605224)) (node (node (lf 14698373275) (lf 7748542316153569624078) (lf 14698373275) (lf 14698373275)) (node (lf 1564857) (lf 97863514767410) (lf 1564857) (lf 1564857)) (lf 138554573095116) (lf 9371846809433940754486)) (node (node (lf 102266259734699) (lf 1107966880113295380) (lf 102266259734699) (lf 102266259734699)) (node (lf 44535523139599) (lf 9224480037820018114642) (lf 44535523139599) (lf 44535523139599)) (lf 1153058410315055288) (lf 137447611514950)) (node (node (lf 133053390700723) (lf 801725400765317146) (lf 133053390700723) (lf 133053390700723)) (lf 1761367) (lf 3457353) (lf 882780300735184904))) (node (node (node (lf 13892837519) (lf 6051207674188580175886) (lf 13892837519) (lf 13892837519)) (node (lf 105015911276699) (lf 909818391173873702) (lf 105015911276699) (lf 105015911276699)) (lf 6376054815) (lf 7379508371979579588652)) (node (node (lf 122608365592731) (lf 675621312663830548) (lf 122608365592731) (lf 122608365592731)) (node (lf 125358017413317) (lf 9224480020227832070194) (lf 125358017413317) (lf 125358017413317)) (lf 16846332147) (lf 909801896485855240)) (node (node (lf 12684992683) (lf 9224110709665224228886) (lf 12684992683) (lf 12684992683)) (lf 16174948559) (lf 1144052860663513274) (lf 7453124191697502322696)) (node (node (lf 134702322573477) (lf 945840591123136538) (lf 134702322573477) (lf 134702322573477)) (lf 1777753) (lf 3482023) (lf 9076897037348888281096))) (node (node (node (lf 117110136316053) (lf 738668411193950222) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074925) (lf 7748515309948968140842) (lf 4094074925) (lf 4094074925)) (lf 1827033) (lf 7822338316140471222316)) (node (node (lf 125355869667493) (lf 7748380189865518874644) (lf 125355869667493) (lf 125355869667493)) (node (lf 114362699776136) (lf 9076897070334237114436) (lf 114362699776136) (lf 114362699776136)) (lf 136905641320661) (lf 91268122722342)) (node (node (lf 11879702699) (lf 9224173760060007530518) (lf 11879702699) (lf 11879702699)) (lf 133055538446547) (lf 140204578693311) (lf 6051225685288554807304)) (node (node (lf 101717107957927) (lf 765702101304426532) (lf 101717107957927) (lf 101717107957927)) (lf 14564270233) (lf 6715389545532692463640) (lf 738667309400621068)))) (node (node (node (node (lf 1122313) (lf 9002893890470824935436) (lf 1122313) (lf 1122313)) (node (lf 12416639145) (lf 909817291662245924) (lf 12416639145) (lf 12416639145)) (lf 120410684874907) (lf 8043564129339985739806)) (node (node (lf 84628054252200188107210760) (lf 882783596988366862) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 1125993373519118378) (lf 12819325103) (lf 12819325103)) (lf 974919) (lf 9371900851529957670964)) (node (node (lf 97318121824421) (lf 945837291111759892) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082829) (lf 9076743951245441122378) (lf 114912724082829) (lf 114912724082829)) (lf 1144050661371822262) (lf 1126007667640188996)) (node (node (lf 11879653521) (lf 9224480004834669281302) (lf 11879653521) (lf 11879653521)) (lf 117112149942421) (lf 3457321) (lf 765686710423339016))) (node (node (node (lf 13758734477) (lf 1125976880844701708) (lf 13758734477) (lf 13758734477)) (node (lf 67624193450011) (lf 9076599816266155704358) (lf 67624193450011) (lf 67624193450011)) (lf 1810651) (lf 9371846801737359360040)) (node (node (lf 12684845197) (lf 9224281842053018107918) (lf 12684845197) (lf 12684845197)) (node (lf 1548465) (lf 7748542335944778924082) (lf 1548465) (lf 1548465)) (lf 138553767592108) (lf 9371909859828724056118)) (node (node (lf 1417261) (lf 9224480003735157653524) (lf 1417261) (lf 1417261)) (lf 12322848423588720590862) (lf 69827243499579) (lf 141303753916520)) (node (node (lf 29140480991253) (lf 9224173762259030786074) (lf 29140480991253) (lf 29140480991253)) (lf 47834326425623) (lf 3424597) (lf 74773770584072))) (node (node (node (lf 9346855575561) (lf 9002686725987477143566) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816351084699) (lf 1098969576328986662) (lf 102816351084699) (lf 102816351084699)) (lf 17114587355) (lf 7379517379178834346028)) (node (node (lf 999903581552427150) (lf 9076473705580984451092) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5839069255) (lf 1098986069003124804) (lf 5839069255) (lf 5839069255)) (lf 16577880275) (lf 882786895388745748)) (node (node (lf 11879686285) (lf 7453250300183650320406) (lf 11879686285) (lf 11879686285)) (lf 16174948553) (lf 2072701) (lf 9076437670186895654920)) (node (node (lf 103915996881045) (lf 1125984577426096154) (lf 103915996881045) (lf 103915996881045)) (lf 5973385289) (lf 3539321) (lf 639588117598289932))) (node (node (node (lf 30238650343447) (lf 747675608167006222) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548475) (lf 909820588183830570) (lf 1548475) (lf 1548475)) (lf 1810641) (lf 7896161321232462676012)) (node (node (lf 3154452519) (lf 7231889370199221420052) (lf 3154452519) (lf 3154452519)) (node (lf 50033081294923) (lf 111057654333510) (lf 50033081294923) (lf 50033081294923)) (lf 136905641205941) (lf 141298385092646)) (node (node (lf 96218744414351) (lf 9002893895968383074326) (lf 96218744414351) (lf 96218744414351)) (lf 51132995625029) (lf 9445881521099733975230) (lf 9002704737087451774984)) (node (node (lf 135802505322675) (lf 9224137738959569895460) (lf 135802505322675) (lf 135802505322675)) (lf 51133398278171) (lf 6862999526919656341528) (lf 747674508655378444)))) (node (node (node (node (lf 21991843299337) (lf 76972793839628) (lf 21991843299337) (lf 21991843299337)) (node (lf 12416622745) (lf 9076743930354720194596) (lf 12416622745) (lf 12416622745)) (lf 9224371956933029675162) (lf 7527055300772736909352)) (node (node (lf 972878684850667656) (lf 9076680867865308987406) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292319) (lf 882803388197666866) (lf 12819292319) (lf 12819292319)) (lf 66527500509225) (lf 7379535399074901999670)) (node (node (lf 828759099802173576) (lf 1125981278890934292) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14832738507) (lf 9076897073632771997770) (lf 14832738507) (lf 14832738507)) (lf 2039929) (lf 6979895329)) (node (node (lf 32439284441139) (lf 738675008263716890) (lf 32439284441139) (lf 32439284441139)) (lf 134705007206597) (lf 3522871) (lf 801715505160667144))) (node (node (node (lf 43432789811215) (lf 666610814874189838) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924883483) (lf 9002893904764476096550) (lf 67623924883483) (lf 67623924883483)) (lf 16980353229) (lf 8043699242826365239336)) (node (node (lf 14832279693) (lf 9224317870850037137422) (lf 14832279693) (lf 14832279693)) (node (lf 1613893) (lf 9224281861844227407922) (lf 1613893) (lf 1613893)) (lf 17114456239) (lf 7896125300132025040954)) (node (node (lf 26941055082509) (lf 9002704744784033169430) (lf 26941055082509) (lf 26941055082509)) (lf 122609439694991) (lf 69277487677498) (lf 6567671468958578475016)) (node (node (lf 93089501971846011145191444) (lf 909811792090808346) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 135804250415315) (lf 3408225) (lf 9002920909869565952008))) (node (node (node (lf 936845489248239752) (lf 7748326143371455447054) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7010609527555859234970) (lf 7231925411090868355114) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14967038111) (lf 9371765739143089799212)) (node (node (lf 1351717) (lf 9002704743684521541652) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 9002920942854914785348) (lf 48933166964805) (lf 48933166964805)) (lf 16309182643) (lf 801730896981164065)) (node (node (lf 12684992653) (lf 9076563778673043652630) (lf 12684992653) (lf 12684992653)) (lf 50033618231379) (lf 16980598973) (lf 666607518621007880)) (node (node (lf 9002857885867424645268) (lf 6567788577942053109796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14564384981) (lf 3359103) (lf 9224011624975863758860))) (node (node (node (lf 29688827412503) (lf 7453250295785603809294) (lf 29688827412503) (lf 29688827412503)) (node (lf 16980091061) (lf 1107978974740922410) (lf 16980091061) (lf 16980091061)) (lf 1153043565163249872) (lf 9371909854331165917228)) (node (node (lf 100617059377319) (lf 9002776801278559600660) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416455883) (lf 115455700910150) (lf 120410416455883) (lf 120410416455883)) (lf 134705544077493) (lf 945849388893880362)) (node (node (lf 12819226791) (lf 945838390623387670) (lf 12819226791) (lf 12819226791)) (lf 64327135158293) (lf 2105599) (lf 7453223270889304653832)) (node (node (lf 135802505322663) (lf 801730900605157412) (lf 135802505322663) (lf 135802505322663)) (lf 50033349713947) (lf 7896017195049270280216) (lf 7231889365801174908940)))) (node (node (node (node (lf 11342585993) (lf 909804097522712588) (lf 11342585993) (lf 11342585993)) (node (lf 1531963) (lf 7231889380094826070054) (lf 1531963) (lf 1531963)) (lf 6241869909) (lf 9371756729744811786280)) (node (node (lf 3892559899) (lf 78072305467406) (lf 3892559899) (lf 3892559899)) (node (lf 17114325151) (lf 9002893911361545863218) (lf 17114325151) (lf 17114325151)) (lf 16980517037) (lf 8043618185729653817398)) (node (node (lf 31888924573739) (lf 945837292588253204) (lf 31888924573739) (lf 31888924573739)) (node (lf 14832738501) (lf 1108000964973756498) (lf 14832738501) (lf 14832738501)) (lf 136905775325369) (lf 134149076582470)) (node (node (lf 133602945179827) (lf 747682207518474266) (lf 133602945179827) (lf 133602945179827)) (lf 9003002018649834406036) (lf 3440961) (lf 9002812823478508863496))) (node (node (node (lf 42882966880271) (lf 9002677718788222386190) (lf 42882966880271) (lf 42882966880271)) (node (lf 138001394393267) (lf 91266445000742) (lf 138001394393267) (lf 138001394393267)) (lf 6376087631) (lf 9371900844932887904296)) (node (node (lf 120958896734348) (lf 9076897040647423164430) (lf 120958896734348) (lf 120958896734348)) (node (lf 5637767237) (lf 9224317890641246437426) (lf 5637767237) (lf 5637767237)) (lf 17047339182) (lf 9371909862027747311674)) (node (node (lf 97318390292621) (lf 738672806958759958) (lf 97318390292621) (lf 97318390292621)) (lf 5436465225) (lf 139105067032763) (lf 6051171642093026263048)) (node (node (lf 103915996995749) (lf 1107970178647900186) (lf 103915996995749) (lf 103915996995749)) (lf 999917878962176150) (lf 3539297) (lf 9076743914961557405704))) (node (node (node (lf 5637341205) (lf 7231862345302922264590) (lf 5637341205) (lf 5637341205)) (node (lf 9224227823600260169882) (lf 801734199140040746) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 761889) (lf 7822320301741961707564)) (node (node (lf 3490021413) (lf 7748371182666264117268) (lf 3490021413) (lf 3490021413)) (node (lf 44535120437257) (lf 9076743947946906239044) (lf 44535120437257) (lf 44535120437257)) (lf 68177774944340) (lf 909817289648668705)) (node (node (lf 25841409253391) (lf 7748434234160559046678) (lf 25841409253391) (lf 25841409253391)) (lf 120410953392339) (lf 14093889002893308837950) (lf 7231799291609604079624)) (node (node (lf 30239992635415) (lf 747687705076613156) (lf 30239992635415) (lf 30239992635415)) (lf 14564368585) (lf 3539327) (lf 9002686724887965515788))) (node (node (node (lf 118209782161559) (lf 9076563774274997141518) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341815) (lf 9002920928561263624234) (lf 4228341815) (lf 4228341815)) (lf 1876165) (lf 9371765743541136310324)) (node (node (lf 1384489) (lf 801722104512135188) (lf 1384489) (lf 1384489)) (node (lf 14631420107) (lf 134148204068934) (lf 14631420107) (lf 14631420107)) (lf 2023543) (lf 97865192489010)) (node (node (lf 3288703017) (lf 1125982378402562070) (lf 3288703017) (lf 3288703017)) (lf 102762974726248130400632852) (lf 3449251) (lf 9224110701968642834440)) (node (node (lf 3825655849) (lf 882795693897973796) (lf 3825655849) (lf 3825655849)) (lf 121510733439179) (lf 7896026202248525037592) (lf 7231925394598193938444))))))
set_option maxRecDepth 524288 in
private def p21531 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1242ce42f780920bda15ac04908ed097e02482b484bb0974152825e82830504094471b874e0b4a381c4d706cd16562ca855c8e03095409546fb89ae0692377c23702491ba60ef81988c1f0e3c165459f87ee0d6a2cbc373057915f61f6853488eb0c5417d446b8226039a155c1b501b90126155857d08ea11ac5ca8049067511ce2628b6a856309545df42ab8b3e2cbc15882ab0b2e1c6c398848f0c1e1cbc2398bb31776095a2cbcb2f05620aac244848d09161c8c374872917662eec2cb82568b3f167c2be815b0e021c6c24784930e5e1bbc2cb86fb0e051c06244848d09161c8c37485970e021bee11981248b3f2cbc2cf848b0df5183e269860e985b131c5b54c2b829204a2614c48108f5309e1fa835c984b09540964c23849e04b2610c31b05f5307e1098526817302e405e827500d530762148418982f135460b4c1b89a610441b24c1987620d6260bc1c5034930562088bf2830709cc0c182b496cb05dc5b244f5898e13d42a54c1386e6138a0f0c1e1033130461b988ea981f220c16d8742981b0b6c3b645d78bae1572605c1c7034530261f6835a980f0ec40f18bd8980b123c601c489140d30060ad83528a4b084c2924bff83c606725fec48915ed2fee1f6836517f30da415f438b87160d925fbc401080e11da5fac38d06c52fce269836697e30b541614bef87ee0bd25f6c00b12d12fae0f18baa97d30b2c5f3c36906b52f9608280da97c70c041b482ca8b7f12442df4be183b2069a5efc15f0241171e2e3855c97bb0c041b48b9097b70b8c3b54bd9811601ea5ebc1e303312f4e1218bd2839b07340888ba497ab06cc0cc4bd3849a0ad20e7c1cf01d52f4621d827d017d2f3e14b80ce979b07242e24bcb81fe036a5e4c10b01b5169609180df043e16925e3c0050f5d2f161ba83589787013c0144bab836206620f8c1f117312dfe005897896f7131c5d54b478462174e0cd8123035204bc07545cb86e60d622e3c5810bb9171626a82530349170e26e819a8b83131c5a345bb818202aa2dcc3f706b916960d481a4811b034c046430988460c2228dc5750a3515762b8855c8123034c048408f81a6023a2a9c5730aa515462b985508b2716942c945b78b8e16da2d4c5c70b5116d62e585b48b5f172c2d745998ba6166224ac5c5092916de2e184948b6b170424a44638b76118a2d0c5b908c515ee2db84628af316d423142a38b420a8a062c0d1018915de2268b7e884b09a421245298af614a2293c57b0a4d14962bd85248a4715ec29145218af614822b7c5770add15662bc85588deb09e45bd459f965e1bd22c6c10d0546167c2e5858c8b7f123c2448a3e8b470a8c23185bf0b45166e2cd82a297830a8c2d285a280a301440184b31846a14da239c57b0aee11cc2358b30977f05240954bb38af215dc5d94041809e01025dec3ed05f92eee2bc8577082613342a24b2f965e2eec374848b0ddd2eee249848d0e352cc62688b310a1d13ce06184f28c27103c17f460f8af215dc206854489e70fe430944e987f60bd201bc0370072183a1a9c0c300850ba627484f308f5064e1a9819300a90b9e173847105d12dfe1a18b7e86930d242158476977311fc163459d87b2114c1a2847686130ae41a08308850b09a42b9817b050a167421243cd894a2e9a046c3cd00e20232212c573084a13742a94bb7836206d447d4bb589920e441b24bb3899a151a0b7c16f02592ec620782fc975f0e6c1644b3f890a2cfa5d6c4c508f516762e8859c9757120c23d4ba1846e048a5c8c4870595173e24382c88b2f15ec2bb81f31741163e2e3858e8b13172c2c445838b3e0a8a2bec57d172107962e781e50b06165a03fc07f012d2ea623e84a88bb3118c2c485cb0b71162e2ec858a974f11fc1654ba5890a03a25d1c39b173d173608c85a7800a045227ec5cd0b8e169a27cc4fd08f213e25d0c4d10a1d2e7e24182ca8ba3174c2e84b9d89ae11ea5cdc4d7034d2e6626a8253034d2e5e1fa835a972b15f42bb84b8850b0a140fe82a297270a8c28d857f0b3d2e462bb84ba971f13440d345bd88c616f41c04b8d88c62d342ca85b49717121c0744b8989aa068a5c0c3df073d0bde1a2844d170a2e0423b82f7170f0f7c1654b85885210ac1654b838b3a0a8a5c0c34506752dfe17b833a8baf175c1514b7d89a206925bac233033916fe2c185be8b930a1c5ba457f8afe17221bec41f06f916462e9859086fb10f41be41b784fe06da5bdc439005e02f21bec3c906ae118c1be85bd8b6e16b62e985ac8b0316042de846296f30d141754b7788ce0cea5bac1fd0a060a8c5a685d78b3616562ec85d6836f09840fe8197054606dc2ca85d30b392dce12481ed16e313540d34b6f890e03aa5b6c4cd08f52dae23e847a96d323d424588f096cf05dc2b284be96cb159425d4b638aca151a5b0c15b01f92d7e0e5811101d12d7623f847a96b70f9c04b40c9852203225a9c4d516a52d662668b5296af135423d4b5584a204b25a9c48708f52d462b08514969f158425c455f8ae211242af4b4d8ae2157a5a5c38f06c92d262678366968f121423d4b4589a211ea5a1c4d1034516c62ec85b08b5717642d54b41890e07140754b3f83a603aa59ec15f02492cee06180a49673134c23d4b37862a0b2a59ac3a70a192cce0d8819a966314340fa83be965f15f42bb81710975) (ReplayFast.packedGroup 6 0x249424189069ae3122c5164d6f85b60b643bd4d6d88fe27fa6b5c48b15c135a62458a9c9acf06cc0304897891e225a6b2c2db1879358e24589b29ac30ebc2dc4d5f85b6165a6aec2db1ab70dd415e4d5984a204aa6abc3730b3d355624589349aa7122c3b64d5186ee0d6a6a7c48b1285353624589969a97124c6a4c48b13bd351e245877a9a8b0dd46604d4386e60dd44894d418916224a1cec3d7073913c623c84f09a7f119423683be9a7b113460e4d3b88f209140d38295025934e611d8273025534de10c85289a6b08cc5994d3384d62e6a698c1e701f934be1eb83a49a5b07cc07e4d2b82e203f267bc47919ed34a614a80489a4f122c4264d25891622c2691c231024534861d78d1f85b6346e68d8d1d86020aea68dc2fd07da0d72166c2cd05e134664508cc986e6227218cc0a71a310c3e18783189077332441d4d1984de02ea68bc53f04e2156261ac2ff195e30d268ac46508ce0e92689c46f08e20e92688c5610a89343e23c84b909321512686c4c302d212f241fc29b019d20d641a883f035e222a685c0ff03b203f2684c0ff01f9341e1db82b49a0b122c4444d0382e2313a680cd011146122444f4d01891e122c45d415782ae053c12f4cff85b60af241ac1b1036a20d267ec21f177d125e06e82bd092e138267dc12f189533e6118819a99ef15842874cf5875e0d72679c3af0016213a678c837091620f2677c8a119db122c45c4ceb87da0822674c1f303450b3e1ac82cf0579339e1288bbe886310a421882fc83c306c40f04ce5811201aa671c3dd00d53386198830f05f5337e044801c87730ee41b14cdd84a21bea61bc40d165e30dc17f4cdb87ee0bca66cc1b10dd10e8e12781a487430e8c23683a099af156c29b4cd58b2204ea669c2311665145e1d381d90a2e1442668c1d916a114b629684e2999f056c25f431986320ad2666c235033520ee41d837b1165332e663887099930dcc1ba883e998f124c650c48d113d04fe09f8167025121c643785c9891621c20c0c5710b910356069818080230354008441d890a32820fec26103f90d0e1a1841c97eb13245fa4c9d86263272397c00b0e5d16b610d85ac975f120c5d74185828a06125a8c4cd16a130ce2668c32998b05c425f45878902161a0c5c3e103150f1624083c481930a7c0644bbb87ca2eea5cac21d172914261ed85088e6311fc3984cc3890e0b1a605c4cb1815330617182bc997f122c433441d88de11c41a282c7058a120c1cf441b883a119420d4cbd89a207d40d145ad87c214a229ec2710a7a15622c3c15501cd0e0604883810b5a161a65dc49908f532e6266854a996f11fc59c4cb58ac21532648c4b70a912e4e19c82fe84130c6c17e401184120042105c12f0255060610583d51725004600881811922024262ec1f309a2068c26881f30ac2143c5a8821907b611ec2778528985f15842878c5d16a11c1621780ba8dc710bc617423d847a0692278c23b0349026609a80da80cf085c03383e301310e5e38281b10dc5062e10c84f10a51015e0c5805687270e4c1cb82b499670c4c17e4cb182ea04b2657c2fd06860bfa656c4c70aaa152a307c4870c1d32ae0d2820d034d0be618a82f8995306bc653c0df033632960978ca3843e04aa0c2c4810309328614680eb188e2e9261bc34309a61ca42698bf3186e0d9264fc37506b5092612481ef034d32765d9844d05f9326e10f819a993305c425e4bc587622f1264bc3b106b913b61b184ed0a1932560d7819a9927133c23d4c918b12160a647c4cb0345323615e805b01b9117623c827304ee12ba1e2c15501d50f061fc835c877710bc05f429786560bc2148c3c508ce0f02066c303060a1682064c45d019d021626b8085034e032414880cd07763232042c4d7052e02140668c8d88a20d9a645c3f906b53226217841682a3054c0a6825e8297052c0a8825e89f315542a343cd879a13e2643c33905f532161d7835899070c6c0aa8030990312d40a2812898ff12145d64c7d85b20aea63dc29d052604b263cc3e507c2173a63bc295051a04b263ac2990add31ce17d848717220bf416383df089a10a41a282b48693112c1a44c71860e0aea0c2c12b0252039c0758c6b04d60612637c12b02520616147818504bd10e621c80be98db10d405f4c6b81d608540734c6985c60aea633c3d70785006e027801a98cb2a9c16d8a9c98c710c415a4c6181ce09cc0744c5f8a1e145462ec3db0a51316e16d82ba98b3086c08c4c578116007262ac3f505e9314e226845306cd314616c82bc989f04b41368128989b05940c68128989705c4094434987b20d22624c1711849307e1098c1f0a52141c5b5442b88560c8a623c20f0311311609681890251021614b80851887115c0674c4182e230fc61c82910016033a61fc45b08ba12fa0c4c18904da097a61ec37b057930ee26b8362886f12a42558277086e156261cc171025930de1eb8c3588a60ad2619c5610a1930c626a81a481970a4422880a9019530be13c80ba8a4b084c29445098a1214925fbc3db0a4d2f4e1de84cf06c52eee10d852883fb09fc0fe8b8297670c4c17d4b9587d214a2597c40d05f9257e0b88c2a8e630c84163472f88da11941e183bf099e10bc21a83648e5310ac21883648307257c1b98958809301240c1472380922fda2cec04917a50d26024834888ef)) (q (ReplayFast.packedGroup 6 0x1403a83af1b06346c16d8d6f19021d5a6c1c075075e347c3a54a4f80ea122c03a84931c66294438f8473149d32066cf8d83194d1c7600287aa89f3001439c44eb9ba2205a12bc4bf02df320425d416782ce097a080c48d0f5d01d6080825709d601d410f823102de30e474c416f960229cc1d881e31c3605bc44f44eb820213ac14acaef09122bca12bc10104ae38cc2468a4284af38cc58041018202386414a825700ea355c10f82310e3a29e427c8a748e3b087c13884cd02e2158425d8127093e151a138c473160d095e14a81011c3213ac04d806d032a0d5457a84cd0e3a29bc1188b3b033a0fb40ec85610a9a151428a850f04e20f6c12b83bf02ee114c25f471d89d6040470c8af515de0a5438e800515e2389c3d5471d899a158461c821f16760fb42aa8544852b13ac14a8dd707ee355c64f871d1b5e12344ed8a411cfa23926d7ca0715fe39f4488471d820236bc2758dd700ea087c38e84f9899a158427c4daf9c3239d42468a44820304046d78e2b00ea08c47344e2b820213ac7204daf820213ac7208e6d00e90406080829589d60a5403a82311bf6288214aca3b1c0a29ba080c4eb1d2204047158daf140612145b6410189d6040414a8daf999636bc03ac3f700ea16e2080c4eb15de1c5c38c8101147d38ae6658daf09d638f47154e9782ea30ac3f74e759cea28fa748ce9109d60dcc74b859f05293a5e2cf8aee9d2329044508daf1c053a167198d19151913ae74b8e3309d63a1468c8a769d0b3a5c7488e849d3712245054e99891229da74bc4eb1d0a00246804d8386d2030c04f81a9032e360a74ac2e31d1b042c00d4e8b95163466118809e917311cc45c44eb89d63a341aa8e8b0462367c04f8d1910c13a2e74584eb1d1a21d44f38e1914f22cd62668c2889d73a2c7468e951bca13ac118809f08e62282275c87514ea38642628bad013e29e410f85610a9a151c1f684eb166a0d7274aca7319a63a4e2398afe9d1b00247424e8b9d0a3a2c7468e9182e204b4747c21f013d3a36004835510c2367c68ccc7f1a313a2e7428e8982e204b4094821f025e067468580da9d0b3a146f0cde11d0f28fc2448a429d0b37847198e809b07360c0354e83891a2cb2740c48d160139fe1b98c8a9cfb051459f4e759c6a2c0a04fc0c3013d378673a847d1bc139ee1f68b3a9cf300043d74e77891a21ea73acbad1bc31c7c6f04e7386562fba738c48f14211df6247877c9cdf066c736c21f1871082e10f820b01bd39460ef83af06ba39447014e6b83523392734c00910e9399e00287b29c83002444d4e17800a1d1238fc3731b3d1c766ab806d1482390438e871f0203077c70186e90b72087c115822303560eac080815b025904062cf80f50202336c1818e169ccb025c23680bc8a2f0dcc0d884e106b2145c0cc4e63866a0bfa730c0050ee9397e00287b09cbb00143da4e5b8aaa12ba72cc48f105b122c4164e57891e122c5464e55891229ca4f6c48f13d9394e37a82fc9ca3027403e4e4f89122a9a726c4891609392e1eb85109c9303a407581110295391e104881a9c8b2454721c4891221390653a897b1c0a2902709c19b1c2614d271fc1e30762386a71ec3f907ee2bd271dc3f915e938e61ba8d9e9c6f105c17e4241828e0904095418f82aa2cfa02ac18f00a938d611a8e029c670ec40f1835d00fa02745ff4e3182920c6c2554e2f84662ffa716c48d13d538ae03a835c9c5309d40ea4e2786e63302712c30705e5388e2d883b49c4303cc0ce4e1f84662cf270ec23517fd386e061807c9c330fe470a4e1786de0dac2d14e15846a2cea709c54f1c2527be118823513dd384e0d484fa9c230c9418082fa9c1f281c2428afe9c1b06cc5044e0b825e1c02704c48d1509381e24689109c0b08c4701c1df033913f62468ab085cb146c27e82e49c0308c40924dff89122bea6fec1b506f6018a6fdc48d14e523ce1bd88f29bf30dec6fbc08b00c1315e1718c569beb11f445c4df388fa29d26f8c47d15fd37be2468af69bdb104c1044deb93b637a62468a069bcf104c17e4de586e606c424b4de388fa350a6f0ca411bbf123457f4ddd88fa2aa26edc47d137937662468aa69baf28ec6eac48d15dd374e2448aaa80eb029403a819c852b123451d4179852a05e26e8c48d0fdd373e030807306b1373611a8a789b970dec15f4dc989162ac26e3c1b3033516a62458a0e88c716a42314dc58916267a6e1c48b1295370624589529387122c4e14d7988fe35e26dfc32b06a536f65078485162136ee23e89869b73034c02e45af88fa293a1bfc5af06fd36de23e8b1c9b6b11f45884db38916291a6d8c48b14f90b3616682ba93ef122c4fb4daf843e32c26c2c0c31b0936b658e8485142936ae1bd84969b5304d406f4da788fa11fc56e49ab891626aa0bec17d0b1936961b98c849b4706d403148f786ea23da6d0c37506e624926b6c4811ad9367e15f830118120bf26cec4811285219e43384871125366e4f5848714d136661bb8c8498a30dcc62848f786e623da6cbc375059d36562458a689b27122c55c4d918916268a6c7c48b1515363624589c69b17122c5424bf986022fe26c4c48b11d1361e2458a4e9b0b0ecc03e4d83811201da6c0c48b13fd35fe20982fe9afb06bc06e4d7b891628526bcc47d15c135de249848b146935d62478ae29ae7) (q (ReplayFast.packedGroup 6 0x6e40b4825f037e03a277ec48b1399392e2448b028373079c0dc4b7788e22dda309c04f007d166626a861284730b4c1ab82f483fb09840cb81fd0b3208e209ec13d18f6097a623c28d01d6311c0744e3187c2392a6e2c7ef1a0f122c3f94c0d9b8a26725edcd8911c9184e1288049834a01240d3445b985638c425a8c208873133c1b2836307fe341a160c38f169611e417e82c105910ee61c383b88693116c309426f815609bc21c42c185820d241b0434384123084226831b177211fc1a18ba707be2e1415a4049841a04b40958c770091024e236809301710b665ed82d918192f6e5ed89ba8107020c0554a37940a06c457c436788f2103c51b83669df32c0c2448b08971f0e3c60d4b558722306a51bc479081e28dc1b24577889a15dc16282cb068a11e419d836307fe11da5a6cc3307c238ca2c5c703146e292a2c2c2fd099e1ca45c7408580ae021404343a389aa2e645aa83a2818b16142c580c48b27158425d452f8ae2098429785d682c72d342c9816287130e2416583891df13bee24689789df311e41b245c789920e441b1433f88920cfc2c045bd879e0ae42de434d95a608cc53142058882171a016c34d00590246102809097772eec29384c508fa13ea77bc26b051e097a26ec19b06b6137429a4c3581ba0af40d48c3485ef2ecc23f8cb305ee2ee277acd7f184a104c12a8c909de70bec17b82fc87cf0e0c1f383dd08f20b22734c38d1cd1333e29b81250ab6333a778c35f09f53bbe3ca82d90f2d3bb663287950f2e0b643ce4c6598ca3bae16e82e3152d3ba64b4897905c61d8231dc63b084618d2773c49315f53b961a382b491e70d5c384837c894f23cc533837711dd0dfe47b8a6a8123016c048418d887a0d5c1e4837f0b410566253818d02b10ace10f854a855f0abc15981d4812b085c04a4d39871e383a054c4111a72171202bc087077a015c054870288af0fd4712445188a2115c38140bb887609f405d47539dca1e7c0da87529dcb06c40d78758996b133465a4d3d86c634f41b34ee386563152707ce0f06c53b861b982be9dbf0dcc1ad4b8f899e0bfc6578367066a341a02bc1f5171d00b601680569dbb05340c886d294a7122c5294edb89062eb201dc03b05e93b660d48b6e9daf11fc5b64be399b62f8c2cf4eb788fa3ada02ec08b00b93b5618082f09da706c406f4ed1826a2f0a72dc47d1cb53b3e1fa82f29d9b0fec59d4ecb87ea325a01dc03b02493b262408b449d8f04bc0914ec581860282761c32505e93b061f682f49d7f06a467c4ebd825e2e825f8c36917e13aee09a81209d730c941784eb7899611ea75ac4d504a2069a759c36918753ac6192871a9d5f04d40914bb986262ee2756c1b11d57041406e4061802a0182754c2ef06b93a9e2698c289d4b13546144d11899a3442751c375057d3a861ca8399056907960f2851a9d3f10ec05f4e9d8526096a0dcc111037203a423c81a29d330c1c15f4d3383e634cc6534bf78a4e2fdc749c3e106c50f8e07e800502310f761ee83e306c53a46268850f146634de1ed8d3699d31344674443387ae10cc15a4e3b84ee15626acc23f18611c2e38589b71c762bb2385c70715fa0fec4dc470787ee0fd44e046d3890e039a368c3f701411b3e36787070da20dec39546cf8da61b3c1bb870a8da70dcc1ba86d28df3122c37c4d3980d2292a03fc21100fd34a61bb806296ab08346ac8d2916a913c669c84f0837707a40dd81a2986b0da403540bd80d610d405e4c118996069203fc3dd00fd215e26b8bd903b2068c0d48df682e7215c45383fb116d059e0b9816682db09140b6812c9497135c1b24a37886230d2043cbd3077a07d465e800300ce021a519c4d103e61452471ca4b146628dc1bb88e29497292c60888e694970dec1ba8a4a8b3709842cd4e8b89ae068a742c4350175166e101859a8b27164c2ef4e75827a05940944e6b8996071c0d1841d034939a626483630906383a728c4c906c939061f2852084f712ac253827b08661562719cc330a4a2d4261ac3d71869383e70782c8869f0d3c253453187ea14c2715c48b14490d261a4831108ee0bfa707c2cb06920d92514c2351451375e512848b1441318e16482c707ae318a6e8c315058d23ce1b988f29b5f0fe459d4d83826a2f7a6b7c23303352e960e98ba4813f1234249809e808f011c055409f89221c7c04f80d71c1e2bfc5d68b009a3712145454c8183be320204fc0ed0926027a0c0c4450301329e2678ce8813f027c51f4c818dd2057c07a80d917bd027e04f871f1c1e28245d684911415027e04f83b116023364749409f80ea027a527c4911035291e1f680aa83bb076c0ee858c917301ec7358198813f367c1b4837503be1ba4701835d00f606a410f83ed011201f403580c10156235203ac0750916291c45c80751ac2027c00488a8813f01d46b0809f11720ebc0618c8506d20dd41b9807912322c4404481d300d5291e45c80751ac239446d9409f80ea122c52388b900ea0ebc6b08a0f001222a470d809f0462065c6538a7c948f01d424988b91ac2291a45cc0750916293c00280751c6622e41d78c851a360dcc16d87c118fe1f0a45cca4f190201d40048c8506e638cc08d88b91d0a11cc74548b9917222ea68fc0050ef532065278075075e00146408d1f0f1d320603a8c8106ea3212640ca4f0012) (ReplayFast.packedGroup 6 0xf641df40cb88fa13ec5fc84ae80970c6c643402d9726321c19c8cb102ea032c094802d0095085e2408a04842311e41088217034515c6171801a8abb1204503453d825a0bfc29dc21f1cf5143e2ab84a885170a2c287452f9ab22e240f3825e8a4f32bc17e831705690cde19b82b48a430c546434509836a118a283c505157e0fec557450587ee0fe455b450389122b4227ac48113f513be2468a3083970fdc6a840959b9e0662033c48700ce02540e58b5b0591139e1ff82b489cb06c423144a7834a311c5a1449b860e31a2231c10b01b90a2e2778d3682c70a2c0b143e989b60fa2022c4110089050e2678510827b050c09e44619dd63bba22fc1f31d21115623e8508885b346c4f5441d83a610721a8c42d1a2d05960048c4080ab05940a0402186a2008402a44458926298a220c49314e510f624589ea8877114c22a84be883f0d1c25f40d58aea035220cc3d719c50fa6048837706f62a6a1edc37f15522edc4f943c78916290a1cbca43091629421bfc37f035e06c4489437f9c1a23721bec1af03310d167118578831b107c0c6433f88da11c419143098ac23a7211cc44b078611b420c41eb84720b3a0e1c1f703d6097a0dec1bd0386097a14dc4111836171412984f4850f0c4c23f8b87177109f623f83131766327416582c7068a3a8200fc587003e320a10ec3071dc108662688213849e0122102c01d011230d20fec5551751011612a8c2501560114072c29b188502fe46381fd119d02ee05d80e50436148c1028191017e141c61485a718b102fe10d852318be11e405f42058322086c2828c290b99039610d80bb08fa064405fc0eb0b9902ee0c8849b0436005407280bb09ce11ea05dc4fb098a02ec293846d04f202fa0fec3ad119102fe03580bf078a17320fdc90b1246240c467807511b1039610d8b950a5216b4236819103f603940aa815300d602fa0fdc00500d604640aa8153017d04562228114836f124c56641158ae22e32072c1910229034e1a084230b7902ee1f4821d0a4d023e253837f150d0056047801509322db2047c0151976131413e808e812323f4480837311f1023e21d855880b7237c49081b111f9005624c80150a46139423d401589320ab40fd821d0432086c109849d093e11ec07284e51c82148423683c707b60f842ac853d058614ac29c84d309aa14ec0488015011e016c342861f0d121a3434a867f0d1e1a4c131827f02fe0d0421082b9087a0d5c38485a280b7034c05d86a70d521ac4355860300b61aba069c6390c8a18fc31786430bca016e1a082b900b623ca05dc17f01b202ec35d86b50d821afc35c8357057227f205dc19704fe1b640fe81b70136016405d408f81a6180c2fc85e50c0e03640cb86d6802b0c241028015011e0a1c28183970e650a1e06985e10bfa180406c83570dc1023e13384450ae2023c0bf8181050e1a7c34c869b0bf60d0415c805b06f90a1e2b882830b2a166a047c571011e15742ee85df178205ec143833f0842108c31e433f8c6e107c31942878ae2160419f83410c6212d430b408f85060a1c3104015888a15c4220855d0bba023c00a861d0c3610841a08580811f034c22f84610bda17cc2fa82b90ca100560bf8445088215742ef85711782098c2f78015011d110614182870cf5023e22285710aba176c2ef85891782023c13180730cf508162b8820502fe118c348868b0bee1a0c22084210682034c14182630b4508162b886250c6a18ec2f18641050e0d04069820488c7099c0bf80d908c61a7435685ff05061104069852e88c715c414384630d7a1adc302844108420d0406985a288c7065c4f889f90b9627d2184c57106121a8c34386c30c161acc31580d300b605fc06c81b6861315c422283090cfa1a0430c85f1050e098c0bf80d30bad0c2618486270c4618a42f4862c8613099c0bf80d90bb20c2435084630c111766352860d08c7034c0c04309888a0d5c50b86e10a061a5c141852e8123024432b864d0cf219dc336865d0cca19cc0cb835705722a6a048c0910c9e197c32386610cb217a433140918ae20c242f5866f0c2a19a433a864b01a6005421183410882176404843098ae2111432483410612016423183410ae20ae421186510bce1954069837c8ca311142b882870a061c345c643099d3e008c18446498cce19ac328865b0c9217a61ab8503032e2af2184c4450ae20d0418484638ca617a433882870a06034c2108b8c86130d0436783090846118a749c46908e20efa185c30b0569307e619847308f614245a84393993a0e4c1998bb28a1311e42848e93183d07060e08d589de3121c0e28c4703451b8e37180308a7f132429f8ef087a306bc031438187a20e022e1c54f099a1584688854707da087c2e1835a9e17076470d436185b60b4c17a83a707da0af41b483609e1311e41b146f9881e2e4a378c6f90de11b4606886d0991f034c06883af00f1061e0e48c8e82f32d3c25f818702f12df60e28b7c9e0f071465e4f058ad607dc62f4f03839233a2780c1c519d13bfe18d84ae9def122c3ce429d8466048a136c11103d603f20c9c7b309121eba0b4c48b0f1d03de2408c21063605546418339032612aa071c0f7053a06e40b4825f04da3bdc07c80e2834325446df8a7a81ef0a740dc816904be06fc0d2829d037205a412f81bf08f23bfc07b81a09dff)))) (q (q (ReplayFast.packedGroup 6 0x215c30f45f588020b6430585f3071b0e342fb44018c1617fc20085f5185a18a431b81b10016123c5eb89328c73123c3b54637891e26f2314c48f134d17fe16c851789aa2d7216cc6290bd617fc16c85170c16002424589cf1dc6216231ac48b10b117fe28b82d90c1630b4005848b0bfd145e16c861b0a2e17ac3838edf08e626f2319c5b50b41145e30582d90c36264c31984cd08e6145a319c1f3168600140d4876b08c626ea318c48f1df918be16d81ea8c5b18644df42d985b218ae4e3848b13710b6616c86288c4f07cc6998b9b0233001408c825a85b30b64305861b0bd618ac31685e90c4e133c23d80090916257c42c80d1060e0a5a313c4cf0c4e11ea316c61b05b218ac2f4862d099e26ac5b5848b139e268c69a89ca8c5b133c2e689a716d62ccc4de462b8c1607cc6998b9b000a046410a825a82330a9c154828f023234b216cc61b05b218a64d9848b13610b663058c5d0bd2133c5b68629183e09a41d3832505a6001416c462996da189e4dd89a71bb606c42318625800a1daa311c1b119f6037a310c3691bed187e00287668bef002c2fb461d926617345ff461b8c3210064e6848b137d0e2e200838a8c33123c24489ba8c2f00143b84615891e2662306c4cf16b9182e2a28c0c8c130edc24c85928c0f0c845d34605843e335a301c44f0a4913c6268839d187504fe09f84f11a76097a300c1b101e117fe4e589bb1b4a24d2078c0dd01e2066228bc9a70a2e26f22fec15b0b25151624685fc893312641a387230a8917f624989ba84d313341344087877a021a2fdc9cb091626f22fcce6913a117de52582391875049e10f812f024d17d624789928be7123c4dc45f186d20fb452545e98bd2265a1e6c1d3167e0e6c1e645ef86d222e22f6c0ff19bd0ce6749833918c50b5e5b982d688a313447788b7c83eb072403540878e0630ec0fa808716a211422f5c9c3136d17a62458992870b0e1421c439d8ac230cc1f0852486bf0d7c1ce45e7835e35ba2f2c85b065627122f1c3f507f626a2285c4590a15178619582d28bbb013c012445188a23072292c50d0a4a145225ac4b5095910e62678439080a0d9223bc3ed1c250cde1a38bb28587120c1c68bf508ee0b0a162c5dd071e11dc162433386660cda2eec38f1e120b2a232c46508ce0e7a1c4c3ff0711176e17d82fd06620c5a2ecc4d70091175e1c183168b9b173452c8dcd134117362e685bd046e2ab22e6c9a7046627022dec235046229e20c4c4d70312012215ac2b5086210e20c4c20f047609140c48c6e86170c4418545af89922daa2d6c4cf1a71142e2858c748b37123444944e7846e36ba135c1a704d6068a18bc40509cd0c3618b830d056916561198e028b231234571458f821e044412f41d1821e04442428e4903a2097a1c9c313050e32cc1658b8507260e7a2bfc97b06e625da2bac1c9182115ce23c8c528aa312ec25e84df88b215ba103c2070926293a103c7f5091e1fba086c54f18250346086848b01a2137c40a847d08fe20644058373000a330439c40d181a2081c416881a8a370e9c759420789120432068c0d10a36137c6538d33040e14be0348c6c840f11e41b2847d09be14bc0f98ca71a66069c22f8207014e0c22297c0d10a37201424588008283050412f44df821a123424587ee81a3137c068847d0916206226fc51b01a2137c2978107021613e43f7452f89be06c406e451b8916034226fc0d108f230a424587e686f306c427d4353891613ea16bc1bd0a5d0b3626a854a842b2d14103c17108f207cc6968b43034e08541228c4482770d9c5a2410d902e11fc40684fb09261fcc00587dd001200143e8873b1abe20941668207103d034627d810d175606c40cd827f0d9a1b2c06f80dd02fe098c0ff8b830b2204ec06887d101e200243f940d1821a11fc40684fb0362066406e80f10fe6002c40b87dd01a20b5c40f43298926205a166cc37105e0d9c3f182cd06d20afc18082fb05fa0c941f683531676056c10f8237025a1ff2166c47906ca0d8c1f683a71676386c10f823505990b5e40b84fb021a369441283670fc6334c40283670fc630dc2c5882f07da08dc59d42cd97c22012150c4130155081e23f8207101909a660f8561169e0edc68784c10e45081e27d84930fe6002c3ee80091b4a1f44002882506560d8439d410d88f230a43f440d1859a0c1418184fb08f2080441282070d961b3461487e917562ccc0d880df01ba076413f826303fe05fc2d182a30652163c068836119b20432100c373059d03461b0873b04d213ec10380d116660802134c47906d20ae438d836281a311e410f81a709f6124c24780d103ca06c4100c0031b3907960cc84e104fe08040f2420786f20b5c15e40d1800a1faa066c573060603342bd857f0ba209a4103851a8143034405042078542081c2a884e284d3138426f82690aa115ce2b9857509bd13ee2ca8db50b1237d46f8832b1af2166c27d8db70b4f07ac15c82ce89f716546da85891bea37c41958d7909f616bc1b085a68b3716546da8589052e37d22cacdf10926165400285ae8b2b35e42ca84fb0b5e16b46db8df118b60c0417e83ed19ea166a2d6cd791be211e416d8c5b057a0c041b482fb1d620d8a2d3c0050b29166e0058dba8b2b11f43e04589801216bc27dc4931be10f661d885ca841f083c10a8e8a8673) (q (ReplayFast.packedGroup 6 0xbcc19e859f06ba108c1d583a9065e16ac38c857887d3034423d43bb8926178c577434589261234194c093000e25e2048c09107d20dd455d4107891e1e82082c105020e3aaa158ce990be2389212ac30717f638920cbc2311c423802049c493068a024a07acb7b15fd03be75d80ef0131024e66381970125033624985e88127178c049825d01ea033407881af015a0ac424688f48183030452340f5819a03d412a4197819a03d60af8bdf024a03c406c819701e909561dd848d0651011612a8411008a30521ddc0cd0bc6024c12e850307761c04246820b025e11146168ae0888b0c1c01543bb8bc6024c28184450bc6097418382bf06d2306c2498e09060e0afc1b98c2d14e90ee60978be4859b0eec055429b891a05e2066c48d019a05e62498aa6819b033424985e3012609745cc8253074603b430d8561196a05e41f68ec2819b178c27e85e3012609740e4825309aa12345858b5716ba36d456a837309222c4c6048cb481070c140664045810601120e4c411053617145cc825301520b34106855703ad024e249809282032ed42e3847d0aea072429f40938126328204ec47f1a71024e249809d0202024c248848d09a62c04276856107720ef42e385248203124c0808105091a186c5b68911055613ea080c5e5020117d61f0850c883f158420f85928bcb027404984930bc917ce0d786e88bcb12440018e81091a13b626989790c7233642b08b6d074e13b457f4503892637520f0c49303c10276249809c8317140c566409d8bc6024c04e8dd919ba3ad40ec848d09a6026c2cd89791c360e9c1b1818b1866186a2cdc0870c3502762f180931baa1234539809d064a186c2c8c26916d902760af8637024a027417a438b89a60e2a1f9c34706750d1676b861a847f12342488ac283c3178c6ea41cb891a1f0a08fc30117d1043624885908127124c04940cb891e2ad2049cdef198e178c0498dd501960c8408640cb9baa047c0e58149177e12342f4821f154e355c0cd8ddf0352131c06541cb9bb230b46ef8d570c39047e6ea83f701da13546738dfb02be0bd409283250c36087c314410d868a2e9a083c5f301e9024e049810d0a2e08fa049c10d0bc611fc04d811f07ee145c61683f303960d741d3859b03c233640d880dd020e24444bc80931601166e553855196da374a1f9cb6d0be9047e5b68af316ae2a8c0f0811e821b04341f980d1185a2d5c5b6880f0ffe078440843f3821a166c0868d8314c6166454b8c2d071b2b3c0d88cd91d560e321a0c1b51a5105661ba8373123504360ac85e3021a0d0440a8e2515d90d061a088131aae182a1a2c3690b3d0d06712835b04a30dcc08fcc2d15e104362f1810d023e08fe5528c2d15f228dc66c85e4823f20542cc855114e104361f683f707e60fbc44d87130e22204c0868aa300ea30b457883730b9607842cb82bf06820f2c1a2410d821a29bc09a8da902be047a086c4d504a206942ba854b0352043457841598bc618f4322864107da0fdc1ba82bf1b46018c1808af1035e32b423e8e5b0aaa2a8c11f825102b1191648683f7121d190e0d780f08c7b18f464f86419bfa18fe6168af88c7b24344878d570c7730b4489463983be386a016c0010059128e2498dee85ab0aec15f82d506d20faa22cc4a31a2100b6003802c808f104c6bf8253008d02062098d7f010211622a6c3131bcd116626a82530c7211642a646399732094c5e780aa8c6f057c021462b9bce18ac380408188262e641298081015518ae2528ef4873b27ec03a893e81271334719839d012506f60de81fd898607f21abc3570145092626a82488c5315840bc81a6841706c41058b328c4f123c5504625881a134c5a545e38926178a2f9c1a90be5032e2aa80ca8bf70c547798dd08bc7178c312847f0bf617a2312cb6d0c3518766698a628c371244740460b985a20621c6c96900061e8a08fc38d023d0e4e13e83928bf71c7c2fd45ff8aaa075a2fdc48d0bf330b457f45f589222c122f9c1d9171117a62468acc8bcb3aac4bb80030f59178e2468c3715ed04a60ba81288aa304d409180df071b087c0d48c3085b304d42d2425d8c160b6412e861b0bd2085476d838c880331342a8438d8802188c2fd425d85b2182c2f5825d0bca17a42fa85f30bc617e42ff838d0c3a0ebc613461d871a26ec36a862507ea08cc2318b7506ba048c0d68537026206022ffc93b12660fd417a8009065621122fcc60d0c550e361c689c08bc717ac2fa85e504ba0b642fc83550bfe185c4d789a70bc633d230bc4d116b917fe6aa89328bf310042fa825d0c16189c3154051864201422fbc0ff1a5917d612e8ed705b117ce6c889a0880326ac4d3438d8916273a12ec2d90bd610041c6825d0bca17cc4cc89a5135a275449c85f706aa106c14889bf075e17d22fbc9ad13aa27241198b330bf117d611983f50d7917ce200838d0bca18a4247861c8bcb002c305438d8802182c2f5838d0be626fc4ea8c55001217922f9c5eb0c16002c247893307621c1c1ae438d88020b6430585f31332272400585f7071a24e41b4838f13a223640da8df70c2d17ce20082d90c1617d42ff85f30bee0da41c7800b000a18dc4de876f126e235c1d988568c6f18e431b861f091e235231bc48f1265187e0da8df68bff100416c860b132a264c00585f712620da41c783b311a6) (ReplayFast.packedGroup 6 0x1e2474a8a72802301fc0088028807b0da40358089004e0ae400c4029824e00a44478ac90c5600144d887a30186013c309803d064a056c29e4029800a00a444e889b00ea18ac42a4029865218ac01480750ed63a544dd432995da1eac03a804f04ba1c04097802483c71d844bc8ee91d19049e105800b0c4900a63d68e9515ed004603f83290d360044565849915a100461768011113a01d43514011860e0bb402c801104ba1c04097844480230aec15f83cf00ea030c38a8afb03c62f5c5ff8171024e01dc0d6822b01b20044014469b8d362fb2351cc4904b91a8661688a08d37002c4bb821d0c4b30b44bd4573800a1d82194c573065230b4002869e86530bb4183832900ea22740618561198a0c9430980050f5917ce005884a8ae72fb45b6800b12ee087423e897a80ff01fc2b986250be62bc457786958362118c38e457380fe30dc56480050f56130c5774045808a101e61b825c8717002c4ba407f8d2a008c1c584d300fe15cc5c7838f16960d8c05c840700160f741e145738d2a01fc34e84d3167215cc0b88005025a1a6c10f8bff15a115ce59c84d30016001434d896880ff134c03f857304aa298a2b9c2ed167215840b88cc50b2615cc1f9469f8f462b342728ace80ff008c1c584d3171e16b41c785f306c602e45ca8cf7000a01fa34ac69509a62d74176838b0d3a2ce42b08171198a12ec5bb85731dc91a760028a630f12130c539469b84162dac27d84c30f611a5634a869980161a5e32c897c8d2b2ce40688b3912be29dc5eb81b11be51a4e50584890ab91a46247848b1431142e7278aaa897b2d7425d850b09791a3e2458b2c87270fec1c9468d9636123c57a468b8ca20a52344cdff15ed1a1e247848b163d1a1672a8a768bff0ebc2ff468387da3542340cc2d155119fe2478b228cfb123c561467b891e122c56146798afe25a233bc48f152119d62478b168ce716e41688bee8ce313ec5b6466f86422e8a336c48b16410e4e1c98cce8cd7123c4d2466984663aba333c0050f1119962478aea8cc71e246348a728cc32c0c63487b48cbf123c55e465d860e316a32dcaf107ea2c1a32cc48912f1195e2458a5e8cab123c4ab4653891e2c3a328c48f0c9f122c589464d891e17fa325c48b1435105e23f84168bff122c4c4439f88de11c41cf40c19d0a292a03ec3b100fa030464b427784ee17fa324cb6d1d35191e0ad80428c8b06cc6fb439d80160e72320cc2d141118f61bb8d668a37002c49f407b811601ec28d8df68aef0fb42c2430b881e1612160c38f01020b042bb840508ea0c2a31cc1e31b0918de19583608c53292c63387028c3b08dc29b45bb97fe078c1d9821f0b7601f2021c5bb0085186e2478a0084df379c209826e8c17367423d460986022e9a2fcc3bd16910d0e13e83428be7120c2648d388be30e3c5d345ef891e285a0d1c1a3034d176e2478a1c85870c4c04082c2896b12d45df414182ce0502218c30d0bb5105e1898cb3193a105c21882ca8bcb352c6f545ab800e021225acc21063630ac104814906a212d21f3ca1d046e2662185c2fb01720f9c185438599c216141c283168b370c5c1c3c38708710b0e1618bb28b132ecc1438b79177114fe3a9819a8a5f05c443f449983c60ec42f78358885f257c40141ed837207b4217447788ee06bc24c44fd86f6187a278c40f0b15049e06d8127033913b64f48e2f1421130e08582e30409129e0d78ccc8347068c13581d7054e096a24cc1b313c111de46d81b111d5072e24881ca889312447414447891a1f12220c48715c510d6248848d143110be73a825f037e08ec37d414f86020c1c256814f01a110a60568d2e880702c469743d3864a333a1e8c2330246066c0978ed8872313245da839108fa11da1c9c32509d10e2611985d286fb0e9c785435f89a61262172c3d305c9024615b809082c711240b14319836a36aa188c4d1094d09a623f839281ef124c30d408788520d7a02bc057010d02061888388803f007c07b4047808e02020ddc2750a5d03162178318811b13440dd405d81ae0172038c44700e20314046421b84362eea0f0c2a71e09065e2678c1e82f3078c1be416b880610d45254101846e3b3207ac47f17c5024e12f816b0986164a02ec4930126123402e8a73041617e2049c493020205e4049848d00ba03d457b8b551cf23ab457f417980ba178c0cb825c8203024c003805d091a05e404985e303c20974134810118360d161b483d084d330541d3897903be2f6448841e1846233e40d78e03119505e6246805d01ea26142f9891e82eb30b454341058116005a080c0010ead0176249848d154e05d4049817900ba040426a8e7916ae0414248815b16021584278860904d10176049800112222d5c2c481b500ba1eba0bcc0f515ed05d624981751bb205e477d41b78912206a0bcc1c90bc6166a0bacdef01eb124c246809302ea05e400087af1d5606c407a417589261234566848d0926024c0db81e102ea30aa0f0c17903c21ebc75685f883c3078440b8307036e05e42f1800312f201d4194c02b1c1609720dbc48d036e124c1a281790bc60ca403a825d0c86205c1ddc0ad12210d16249848d01de29ca19ec493091a11fc5a2849116010cbe246844082f312340bc8345091a124c1dd80930bc60cbc12e85c50352000475587ae865f0fdc01986d105ea))) (q (ReplayFast.packedGroup 6 0x139406f80dd0b6a07fc0bf8582816f02dc0f180ed035e002c06f80dd033205fc0ff8c951b7208cc112822d0de61e244a682a308c605e42db41e391e234d42d789128267078c09940b78f6a245c0d780b686e32ccc1b6c5af160d0a0e1c78b4b08f20b2a062c005018900860108030818b0db4008802f1d12031414187ad121e29c42fe823315f23abc40a866f15ee130c565428386da00440178e89018a04cc1fa837105ea0c941418233199d0a0e5cb83f505e6108c1ae83c905ea0cb419380ed0de21bcc478857b0b42174408a800b129a12642da842508c504561fa85310a6a0a0c280811486e30fd43c4823307a60bd21b6c011005e3a240628afd122e1ed4005897f09322c2458184e504e104ce0768af50e221c4c3d5890d14de08cc69a81231d5e049457881310266204c0b0819b0cde06ac56482a30986002c2db8e2f12e903160f180c506da179c538436d835e0fd40cc80df01ba0bd40ff817f064e0cb464a8b971b7208cc112822d06da0dc437985a283c72bd42f38a6e805f11bc2d7802e818b06bc3da80b788c62c0a017c005005e11bc0f18011016e031424b8c21041211f45d6844d09f202b464444f991e22454717800b118d125e56987b5122e130c58140c5835e08241f680c5092e327c6b78a70892f06bc1a6819a818b2bf464f8ad2816f120c2fd402f8022078c01780ad02e2312c681812d04b231ec66283350dea02dc71b402f82e2312c09680c5005e0bf2237c01103c6125c27c846f0aa20c6c5d885bd137918ee18a8bb08aa3001400881e309f211bc1a184970aa216f40568b3304660d343c4808f198229ca2fecd3514e116f669a89a08aa326f457c8acf015a350c6cf446f89f200440f185bd04120fb423744f992be078a24bcb07160606c42318e5c85872ec40178c4a83c7078c008800505862c0c1efc669102d0b0e16184890cd21ce440d84730d450b0e40e869d0f69078e24b81e314e2199c53983df08c606c41618a74892f078c002849715ee082c2d78afe892f312c105812f17921eb422dc5af0f61078e354800503c60f7c625812f08b62f2440b445b82e204b410f8c4b025e066c0d781a9009e2f245668911007a367a1efc7f914e63a5453141e38f461ce438f87b11c721d54239800b0f6612640f143cf80ea23321afcc8b06ae0f0200ec45b08fa12d2008c01113e6004400e863a84a32f8c4d3401d80222a9c23f8550802330b400e801104a228142698a0716722d7427a835f1326306c1b486aa86bf2ce434981970b2215841db835f0bfa3802128c01d04a227ec50483730d56281a128ca0708fe192200ecc2d003a228444f81b108c6385a00ec4970d3e00441288c2d000a00741e783df15ee02b460a8c1b0e5e34ba1efc3df015a306c1bf8d151a26118c19d84890b221eca1e7ccb7079d0f7e3d68a3708c50076616825d07be001400e43df800a08c41ef8b3315fd0f7e23f8b390f5a139457c42518d3e125c12883df000a1a7c00884f904ba30b4005869515fe25e40d88c1307b2170c58046959bca1114056837e87bf1a7c008849704a20f7c27c825d000a2b343d1810b1afa02b448244f9846230b41fb846f96762ccc35243df8d3e125c12883550e620c845d3836907be2dec2cf825d000a0bac23780ad1701094657784f915920944660871c89f32bbc5bd869515e1125e24b84f9102a18fe0688b3889f3004424b80450c7e16bc350449780221a7c27c8c2d0d5a20640d884968d5b04d435680df03622b3c1838bc31cbd1ab67698af089f32dec00886ad102e004435688190362118c27c46ad826a3b4c350c0050d411a7e34f8c2d0d5a30dc50246ad940e282435489fb06e61aae6608e608d5300142c446a7899a30ba34fcc2d0d3e001461b83cf946e0f3a34fcc2d000a1a7a24bc81710160dcc24b469f8d3e0042352c00b12f51a7e17b801d0d4a1a7c38f8d9f137a02b46a146a58d421a8c0d88da90e71007611886a519a62b3c57f84451982042c17181a9003a0dfa352cb330f611a8e35081b108c636a440b46a195fe1ec440c869d82160262022c1b11b5100761b48ce500390046008804513e618ee553800508c32a5c3cb84610216007464684c311f501160088a590c762a94022869b800a1e5a022c4d3154e39a45548885008a27cc005895b08c62edc5a5864187da3b1231dc01114b20bdc31d8c49134d18ee55183f71dae18965558c970016256a29ec5b906b22acc1b98a98873b258c38f895886532a7438f8ac0802300444f3832913f60e745018625140a00143ba853d1671189619489fb073a280c0b88c251326355c320453d8aba257c24d80d0873b30dc3158a05073a264a194c329196e2812194c3291406002c49f8171184a264c1fb8c971dae282a194c27d0a790046194801111e206bc002802980521e2229ecb7b07b639ba222c7b108c62bfa1e7c7ad08c62bda194c0111952082c31d407f9bee0e2a014c46314e50046014801100fe29c4005894d09323b5c53b4029802201fc01483290416002c13e897515e2126476d8af28653004403f802904161a8400582ed0d460ca41fb8e6d16750ca65bd897a8053082c31f401180fe004434e800500520ca44af880a86530ca403a86a30c56257c3f0432980161d842618978824f002c3ed402995961eb42618af6802300445318875000a) (q (ReplayFast.packedGroup 6 0x2d2c1b28345007505e65ae8ad6817f363c0d880dd01fe2eac0ec80bf01fa002c0ad8dbf1b8101e6008804d04ba3a2403c82b702f2334c11881a100722c342f08017091e06741d38b2519a22c8a0d0c25d19a601d4739800b130105e6378813303622ccc5d580df01ba08ac111817f03fe05e453d878d0dee0b6c5c18c7119a905e66ab859705b61e2a099ca7f150e00c43c840798022013412e8e8900f2334c0bc813303422c3400b8b24834339cc1188cd306be2c620bccad71ce62b72099ccd30266369c5b6867e826739cc23f848f16da2c5a08ace73151101e603c81b1175603740ec800b01fe03f40ad81a11ce602fe3c584e514f901e653f8e73150d013602685af017e01e40268011022a04cc5998233091630dc4e741338ede316c67f830106d22cbc4e98669091e1f944e88ce10871045608a82f7136a13944d9411585ee1da205fc07900223a246c84079809a004403c8cd3017e04cc08a82db0462334c245819b1a4613ec0d780d9091e324c102892a826716bc669848f091613ec64982f715cd02fe66980bf022b13241a9847a817f334c005848b0eca13ec31c8c930f8d01e6008804d1d1205a403c8cff18b60da41808b2f017e39441f6848b151e002c70a8952817f05a462d8301165e02fa03cc01100f230dc05fc00b017e06c42728ccd151d02fe61b8955152618e470a8577152101e67348d94809b00440268d8d009a0bdc0088d530016358c2458d211269013617b80111d12002c03c811519a608c4099817905b6316c180804d033606bc24582fd05f6348c27d83ed064a03645d68b3b05a6081405f404d99a605e4026816082f32b746d3896b175a18e456f41338f7a1d8c23986390f7d04563c68a6712a2316c180864105f901e6005813319a608c40cd81af022a01e403a82db091e01342458d2309f603645d68205119d013616d81af19a6013410280d91a4501e6118817900f2123c239897080f308c40cd81a9018638fc1d78c8500f20da4044806b08e607ea0bcc35f091e2ba4573848b0ce104560cd81af035605e408a807506be11cc2478c2d131d045608a875e82f31ea403a87648267002c0bc8d9500ea33fc1ba81330986254a0bcc75b00ea1e1a0b0c463163904ce4778075118904560618cf5190a0ebc1f7838100f1041624588a880e722544598075109d01be1d7835d07da394a030c2db18b63844169404d92120f3c490403b9236005c245892d1ae62ce201cc7bd05b62b7201ac48f0e9d00c6195862e805f2ba45d68664804f1f1416d8ae4802f0cac2744011800a00bc4f9800b127e018404d8011141a00ec4f3823310c21dd471781250246282c0ad812f16ea066c0ec80fd01fe005c05688dd06fe022c08284c5009a00e401a803100f20c041d382f10a2a144450185690a3a0c3a00bc9e7046604940b086dd16ea076c36d815d0246066c1338bc10b66177c0d48e2f14161f9c0278473002e0dfc044807300de01ac3098369064a157c1ac8027199e14cc21382ef087e0ff2030c02f002200ec4f388611326002c49f89f3141a08cc0808e2f1c322cec5018a0b0aee281201dc02f007628144f988610eea018408a8c4b025e02b42ee87e6822b002c49f88dd02e204b410f819d033607641bf80fd1cd203fc4fd8c57140d00ee01780110076280c0998a0c80c300bc0088a0d0076280c4f98861132608d41fd800b167624fa01dc02f0eea21844f9803b140a01841858bb10586282c18087e7001624fc5e18ca517fd0186017803b140a21840088a0d13e6264c005893f046a387459d8577141500ee01789f3001624fc17b89fb00c200ea062c1c301f9018624c871f141611cc504403b9c722372017c11500c202b40178225154605e44428011155a269c1fd803a80c300bc06288fb000a1e5c1148a970b5e2aa41ed8c3d06f601841554229805e031400287971cd20f6c2318aa6822b00bc0bc8a59100204d400281150f2d0896017888502f2004411482250016256c05689a70b9a33ac59d4229805e031447d82f70b5e2a5c5548319154d0896017801102f229640628885100204d41128bb106022f0c34d422594b220042e68eae82f300bc0028797189604bc08acbc9154d0316008802f154a2214556817914b2031455183f50dfa1bfc17a835d064a0c9c1968b9705e60da41e48423060216042ea8ba7152e0dcc08a855304ca333a01dca59134e173401d4179805e00440628aa3154a04cc55640c5818a0014017827d08c22a9a062c011005e2a9455688fb018a05e455183f5172e327c6a882f306d22a5c5548301173d05e652c869b154a05e4110ce39152d05e64428343100200960278135004903160178011154a2ab40628aa302670fd417a832502e23314302812c818b00bc47d8aa5018a0fb464f8d51152e2aa476d8624818b00bc55288fb05fa0c047518cb3152d00ee01d80a4816f05ec0b1402f802200bc4528e8910ea08cc005884b016e11cc5ff88a2816f00bc0088e8910ea22941198b33114100be002802f002203147448179016e04cc1198d351d5e0e4405688188267031474481330b5e29d42728a72826700440628e8902f21e241198b3308b500be008802f018a3a240bc81330b9a09741fd8ecd014a00ec0f1c00b129905e653c87b50e4e1c94076800b12fe16bc1b88b07045208840d88beb1756) (ReplayFast.packedGroup 6 0x133c5a48365016210a202dc1b100b6188c085832505fd01ce03980a5011f316c1808bb080e7103c1858ae70b7606b2020c2f7002e00440208073011e05746a08d251abe34d43a8415d9182225433487d31166367c056883a811f01cc6f38301011e06c40ae871f18b61d220aec4131b5208243e6408f9bce0c043a68c5b112901ce74488790e8221f46af887280830bdc00881ab008201cc599823309162b941008b2080e7010400880730402060a039c2f7008201cc3118a6680e7004400b82f7008201cc3118209015a0fb4047835a80e705740ed8d5f0c461fec0398a8483b70804105878c82bb016c31187f700e629a202dc20b0f0d010602081ab00220bdc00b809b02ba35ac0ed8cff03f22c94119819b192a02b402d41f986ea3484056800b1199076e3e48233015a14fa0aec071021205745928669104d057600d8d2100161f7a084c73d0cd21f22038cae90cd2203a020c0710022005c17b80410212004400b82f703b63a2467f80ad11ed04263de87a91c7202b43ac4041808201c67448a868083029404d81db02ba006e16d804f0036316c0848d970602006417d83250c260104169828900e1076e7448a6a835b002c4b741ab85ee005c00881ab035a37b40d88da901a22db424788110e3e20a20d6cded1bce0c046bf83250c5606c40d68c5b0217042c3fb41ad8f0e1c7c3c641ab802e379c18082f7002206ac6f681ad1da2316c40741ad8f52123c63e86710f8d06ae6f383010c561e4462d8a6a809b188c02641838c46362a0c0c48b151d05ee2048e6282bb122c415410b8082066406e815b1a150296744879080df1e4c10587c88077166c2c2401780760574008803b00de00ec00880171a090186168835c802f018401d8011002e029477b81811b91005e05280610076004465b848f0c1a2b1c00b8ab4814b018401d801109162ac47398ab880c3018401d8011014a05ec3a182f71106316c1808b2f111a2e840c1810a82f70294030803b00220bdc0bd41a1801625820bdcef702f6060e610833109162a7433d8cff06d210e20bdc10b17920094402410b826a042a08ac3130be1042e40280d10912324c40440a58076004417b810b11160294443410b80760bdc0088d9302f6045410483ed19ea042a08acc650306165c08a418395822a7c74a880682f71e7c100879482e709ec19b82ea80c300ec030815d93560042030c061007603166828010814b303c2cb888280c300ec0088061014a031452d832b02ba295c3c282db03d616bc52e415d802e2dec53040c5818a05740bd8dc882bb372400b815d02e6002c0c18967157e141c67a418382e2131c2b08593198a0d1c19d844d0876344400a850c82e70cac31382db03d6197a0aece730f3503167348dc9002e2dec7398abe814b00ec03080c5002200ec0ae8173014a05ee0bd81818656122c1b08a9c82f71e5414b830712be1cda052c799153233fc1b480cb0016133c4ae836501860fb473680a482e7057401d801102c7122c306867c82bb00ec008816302e6057454d8aaf05b631c4217415d82ba14f41d7800b0306167c4ae41738f321e7c3cd8d570f29058e01d80111b26004401d867b00163b5c2828cf512ba005c4b3415d9ce62aca030c0610076031632b801080c30184008803b00df136c33d835317590186062803b00220bdc037815d00c2122c67f83a7091e0da41b184cf158505764af81158ffe01cc54e40c5802200ec17b806f022a2a6c4af805505b6200c00d848f01fe2af40b88d030189045603781150e3e257c3ff80730651045654f8061075e042e005839c8123024467f407385ba3a32037c79f00de1e5438f879b091e1e84005858502e21d741f6812d043e2cea037c06f0f360b0467d875301bd01be625800b00de1d7201dc011007618d401d8e89002201cc08581150b5e042c08a823101da30b47008d2302f6057445b88a702e613a424781630a6d0576118867306be22ba08accd319d9042e3a0810b10fa04542d78878822b21dc2dc8d6107ee0e9c1d6884910fe13140fc8b510a2a22042ad8b3080e701cc2d7807300763a240088115185a05740c0847d175a123c45a418180ea11f45d6848f02f3002c428415d82ba0bdc448415d8462066c0d7815d06be22620aec313091e2e8c76d8840822b21e408a8483091e2eb443f407380763a24008807302ba05e4669874d05b6316c1808b2f118233345d081ab106905e61188b3305ee22520aece8900761d0443e810b83620374085887a80e701340ae82b719a6002c039415d84622ccc0ae88b3118233cc1e0415d99a6225423f848f16da22fa08ac87300ea02860058848809b122c43d403b807616bc026407996f63652026c0111d12013412e803b00f230b405080171ce619b2050cc2d014211cc32940a18462066c0ce81ad022a0fe437783c1014214dc0ae8180822b123c2398b1a80f3097403c81a1022a05e20d0c25d00f2136c0d08e7302e9068612e817994f601d4005894e80f301e40bc8115802e04520bcca7b150602fe11a835e80f301e41958b7b17de299a03ccb7b14c900ee008804d04ba3a2403c80bf19a600ec0bc81a119a61edc58c82db094e33345d0891b03570364102417986a62ce201dc0bf19a600ec0bc81a1802e122c595417995ae11fc64986748077334c6b58cd309a605e419582f507da))))) (q (q (q (ReplayFast.packedGroup 6 0x422099c011002e0284065830b0062176a065c011002e01cc05080310196002c6a684cf13de16141f6848b1676182a039c0730022005c050808f000a36042d4811d8656039624583610ef5032e00b80ca80e705c40508031025a340c03980e504b101ce5d8830b00e5042649e848f14020c2c2c28e7b1321028600880171af6004400b810901a600c40058005014204cc08e894082670b6c1d785e10b51047677189468217123c00589448213004400b80d3001635ec6a78005020f34846a340e5854e0aa463b83e281a7004400b808f1b0100c604780310022005c06980e50b520cac24583611a3d039600880171b01034e61b8031800a034c0088017011e36046bd848b141e00c43bd40a38462028a069c005011e004400b80d31bce0c0424589ff18b61dea069c08f0022005c24589ff142a265c03a800b1285032e3488010818b1304175408f811e004400b847f19261a42052ca1309da2502050c77f1dc61dda048c1730595023e04780910142004400b8d7a81430044195801718aa192a048c011002e11fc5b68690811f004400b82f70b5101e6247848b15c5005e002801680df0cac2d3829680ab324c680401b96da1f0a00bc01b018a006c008806f002e0cac02a8d6906c23bda02ac0550022005c195801b1dee0b6c24581eb15710156037801b1ad2004200bc06f0022006c00b805500f202440478dc881232a64185862680f301e43cc405580de004400d80d300aa024405084730195028600d801108e6197c239801100360282048c4730c4d0156008801b00de034c6b48055155e357c55940558022006c00b8055015a024202ac011002e006c33d848b00aa0294401802514b9015602a8241189605c40e1812f179603f206cc45916d9034e3ca80d308e6041a069c79b04021e7a052c00b1a422582050c48f1a42029203cc30b020d01ce6258171094204b425d8c990496137a037c01b0022058c00d806f00f20044039801b0141029600589648143122c1958c55158901e623f8b6d0022006c33d40738036004417b8dc880df364c008404d85b607ac62d82d11d5100d603788bc8037006c01a84731a01010e07f8b6080832eb4680401b806a16bc00d403986ce11ea00dc011002e00d401c801b0082123c2458473163d0106026832b05ea0fd41f882f10602136c02185a700e61c3c020800b12e501ce2418ba3005e002c468404d86560bc418082f507da32b472d821f1d8d01061d78c8f190a034c2f0402f875e32145f885e0803700e40088035002e013400d8c2d08fa2eb42478b270cd208cc4148c95015a248a00dcc2d003611f4247802f0466066c64a812301b22eb456c891d0f720b6c102402f89162c5200dcc2d09b611f45d6848f0916006c3348233192a002c6ba89891a42010200dc48f013600bc3e5801b1b2e20c4056892e80e30fb467a404d802200e401a8b7b08e60bdc247868d0cd208cc4118c950cde247201cc011006a00e4744804d1b16016e19582f507ea0602026c4db02ea0cac17885a700f100e600880391d1236c201cc011002e00d47448d8b0136123c24581690072395c76d8a691c721ff405688f48073006c01c8a6880831cec056875680733b6c5464035806a00e400b801119da0134020848b1a6a22f2020c52b182a306c247804500e602b465b8402806b004401a801700e2004400b8039006a0104195804305ea0bc41f683010916016c245832b1ad60d843e0405b85062492021c1af05ea037c1f6819b043e04740214041802200d400b80710022122c7448a8a806b010401c8035002e004402d81b116662eac06e821f0466076407f848b01fa002c58a8c1508220394055405b806a02940084041806a010408481b108c63a2453e4041806a016a01cc011002e00d401c80411a4a041467681b10402122c6d4806f091e01cc44980ad1a52210c76b884080e71f5c3ea80d116d901be1fa8c2705a20bd2020c039008201bc311887880df00e4020806f0c460282037c039002200d40208105091e06c406e8199166633d407f81d9043e0fb41fa80fd1872220465a852e80833a2443e40398082004400b8073065601bc17a82f11ad60c0c2d380390f7a1cb439581610bc20af40d7818c80e7004400b8035008201cc085848b15aa0804585410b95ae2c343db8cff02b20094056882080e701cc195806f1d1204cc53541098c461e2a039c0ed00b606c406f80dd033205fc0ff8b3304fe098c08480730c4629ea039cd5f00e504263118a6480e71e9436486c718a21632020c041002200d400b8073166608cc2458071162a11fc5b6865080e7004401a80a50656122c17a8073163a0fd45954073891e122c27d8072814b122c588407396da2ca2020c0410022005c0388035002236c4311804080e30cac037cb33043e06c40cc81d901ba03fc17a83ed0c8e03f202dce8914fd010600b8011006a01047448a8714fe3b8c54940419dae312433b4035802e004417b804100b601bc207803505b6029201ac30b006901be185889680b702c402d81b1081e03740cc80ff03b22ccc07e800b043e02ac1a4883e80b7016c61b8109011e01c202dc07300b601bc058c40f041101be61b808f00dd029668e82fc80df06c4076806f04161bc439a86c501be03740cc8137027207fc599848b045a163202dc073081e016c161848f14da) (q (ReplayFast.packedGroup 6 0x36c05082b1006a040412e8489102e16bc0028aff0f5e13f41dd4035806a392a050c2ed006a13fc05080a5020b0fec76240a1856e0bb427f800b09ae29e4050816502e200bc4af808f04ba20745818bf701860c1c28c82bf0c220da419f8729064630ec23483c281b7004c00884d709122d7456640cb84ea08f2052c25d005e1a12044c011002600d427f80890d15023e1078d308113135c01c86190112392c11b8b3b07da162a044c4ff0d0a00fe0c4803f1a5500d60e48c3704ba00d4021c08903b23a2c5cd81a9043e037402181248113386c1d386410e0500d62cc8e548063329c0f981a901962e6a012ca770033329c69981f303522e6c00bc0dd04b603fc1478d2c8027005c0098011003213440f98ce9034e06a410f808f042a362a00cc0130d0e005e0098011002e2bec26881f3042a0424538401797fa004e00c80250026002c69340138026009400c801700220ebc24780310402122c61384fb168a230a018c017004a123c00c801109aa00c410085a5006a22fc09781fd05ad00c6012848f0032004462e859910fd004e0128019002e004c0088031115a00143a38d5d1abe20e478188aa8063123c012c025003217ca012c0250022006409b8d00804b00640088025042a21d2012c0191146004c00c802510ea0044017825d07ee325a012c0190026226a00cc017006201bc0088025026e004c00c864f006100960098031004a0044039c2151b610096018801900262a0401281331636004403683af05220594017825d083613ca018c019002e004c00880730112029406d8031001600143b084730afe33044bc40318022005c009801900e60224052803101b704dc58483f509ce389464f825d1036034e0568914814b004462e8011002e004c00c8073011200c426a852b05b200d440d8c2d0e422c141b98d570b960afc12e83ab075202b40418319122902260398019002e004c00880890062002c10a894c811301f4076808903e608540028b430de206a43798a790f1231546138b9708c60c9c19683a906de18ca044ca77005e09746ab8eb7160901f62cc8c5d14ed01ce00c8013002201cc57984d1020a2bca039c0190026004402dca6f042a2bca01bc03716360854541403798ba16645404019891e006400b8013002200dc02d800b0cb1016e1d88073192e016c1ac870b09960dd416c807d07ea245c056881c80fb2434056881280e729bc7658a78806f002c32c8011006e2e6412981d900f900de008801702722d5a012c599002100662478017002600440b281710b32002c017825d083600944ba870b0ae62fbc2cf8cdb006e0da42bf837505720064463808903e900960128c971d6a38f202dc3d90cb6325a012c3b103b2386c12e824f00f9004e00880250026227402d887900e604dc45a4073891e2272009c011004a004c03981370d0d01ce0098025002201cc09b8afa80e700945fe40138022005c01280131b16016e10a8686807f05c4681816d03ce100412f401394e205c4005802f189604b40028977137204bc10f87ad01862cec1f682ff05fa036c1928301007e004c15d403583e62dc40698b88804b009400b8011040200d46cb800b0916232c4c38f03023900d66d2848f006a134426580051a421f1a01ac15d08f500a6247898e804b005c012801100521c7c4504029913e00143a28d451a023c0c41b4025814a005c0148011004a1c7c75b86a4804b00d409b8eb70e3e139c58289bd1832350c00280ad0f62009440c40358e3e0282014c0a5002e00a40f1800b1896001409780728053004401a81f3042a00145a181a9005100d601a8a77161200bc02d89be806b00d40b08c9707da0bf400281638602198a0b0c02f18960014097876b179226ea052c017002202945ab815d091e002c62e8eb7131231444c6415d8916369427d40a5801631740ae88a310960f64052415d8016057415b8eb70cf2367a0aec04716ae057409cc3d90272376a0aecc5d1d6e1c7c582413987620f6460c8e1b1bc607640c38b8903520014222413789a204160f9810880b7322c6d7871f06ea087c5828575122900d61d88e1b06ba0f641ac81d907f20dd45838187122d00c6005897c805f05c46114017802200c40f984d1002e00bc10a8b43034e06a410f808f1b2900c60178079002d00be0088617002e1a1c00b801100620bdc0178c5d00b60414245803480b7004426881f30212004462e805b1b6100be00b82f7002200bc5ae84d5091e22b446183f519ea05e2017c01705ee11fc328811d052e0c0401741338016260a091c61700210476005864c82132d0c0d380d38352032e10f808e8063004410a8017002205c42cc803118460974247800b0b3217fc24583c11659029675b88a0802f004400b8acb0c2e1a2200bc0170022134410a81f3000a2d0c0d381a9043e00a4047c12501ba056c2fb4017802e023c0c540a19d6e2c1a047c0050b123be43458b9707ea0da430482f280e725e45e48760806300440b88c23082d005e0088c5d0a2e062a008c017006227dc00840318022005c65f8017006201cc04780a10022002c00280d3023a032c08482330dbe1ddc05282db099e048c09282bd033a066c1b482850afa0d92084c9e90c6e1dca065ca130c6e1dfa047c011002e02840658bb106020c2c039808f0266002c002810918b61df2084c9e50466) (ReplayFast.packedGroup 6 0x5b61c4891682d70e2440e41698ff60c1c53d40b7890202da0b2c4931c0d058611b839282bb2e1420a40c18e0a0302043c0870bea0e920a7c4811739052e2e184e282770fd46a8409186260a1c0488bb8827308cc1fa83d318a904de1898c728077338401d411f8bf22f4c08f8c1c8267324c07b4123992625f205ece650179047e233844b0c0503ce1198b7501e6049208ece79113d04660e28310822f0c1c068410b8296039a084cb3501ed041e24980730bd103fe2b084cd083e12fc5bb833b08a61492039c07300ba022407f80f6820b121c19081550b0e31ac2558edd022d03fe5ac807281cb183c24386f501d5034e0408315058a11d2039c0f700e611fc2d6407381a6061403940db8876144a06ac4bb097e0d2c19d40d384fa140c24980d309062eb407b40d39bde0224069833d0006123457f8aa719b225e2069c0d3011211fc06a8031088d0356018848d158a3ab459540d38c2e072c044807308920fd4069825d0b3e2f8c755835d08f206a405081a481a7093c1dc812a8143087c1ab4073865e01cc24980a080e70cbc039826905ed01ce251833d0112034c2498073091a0f7c55340d389263754249860706d22e5c03940c381da03bc10340b7968a03da053cb451035028605080a71df6123402d8595154d029e05b80a7065d02de01b848706260a1c5dc8ba704f60cdc00182ea814f00dc05084931bde3754246805b154e029c57f403787362cfc5d78ba51746074c1e684a5006d029e11983f509b9029600380168143114407b408f89223b9a044c48d0926281a03ecc790a5101ce2468b0280b712342498b028087395c342403f93ba00e60048010806f0f9410d402f88fe00ba018c3f5023e0bca017c31f07320b2a00cc3350619005e0088deb1a9600460088123002d004e21e89e68023004c01b8011003221aa012c58b0a761762008c011006e004c6018a0a802300dc009861b002600dc0858013006e00440188039005e010c0128c37007e27b2012c02513d1010e01c802f05da00944f6402f805e27b201cc0390086016c61b85a880b701b430a848f143a0f9c3778b3b02b60fb402d4043865600140214039800a135c01c832b00870d843be4039807239c2018c013006e00c42f740378062004c00880ed09fe00dc432885f18ba085403e886d10ba218c021885307f613a45d086ef016e1872021c01103e62e6c12380130022218410a885d00fa218c0f98b9b043e0014699812501ca056c192808f1a1a097a01bc00b002600dc49f89fb006e004c008821513ce004410a8c5d006e00c40098043140a01f450689930202280a021c01103e613440188013034e091c502816b042a01f45018c5d03e613440d3821f000a1dd4135812502b634b4047847b08e6097c2ae85590322053c6344037802636040088013006200dc195800501ca35ea01bc073000a16a409d877905b607cc26881a705760c0405382fc8063004c0088017001600c442f8847000a1cfc4308d5f190a21a41ba8f03106500c60188d81006e00c4037848b008501ce0f984d104d6069c10a8c5d0231010e0028107141d00de018800b168a00d62458d9c8063146c4fd821518ba07cc2688005034e1dd410f8a0d13ce139c4c9812502b634b407f8a070ae2315c3f380ad11b900662478860802f005c00986911415005e6028013802e004c0088ca7003207cc5cd80a108e6029c05240198022005c62e82150032004a00bc0171a0100962cc8088802f004400980250062005a012c00b004a19340508011002600d401284d708f600e4247848b00f21a2c27d82b101a200dc27e80ad124d00de245848f000a1f0a01ac0350016193401240358022004c00b8025006a010c12e4035986e00d41d383b30e060fb477e8b3b046e1a3a01acc370c62046c01a4017814200440098037002e0094653821500fa01cc19585af1d8202960b58703149601a469740a1802201dc00940178022004c01b821503e62e6c65381a918ba34cc00b4037802200dc0178e570049022600584d702e2016c11c8c3b1a7a30742278cc480b71c0c21d8628806f016c01b80110026002c012803f0ca901de26b8b5c80b700dc01280110026135c23d803f00b60e9c1d98c3b0e06269454a836907da030c59d821f044e08bc5cd86fb03b206a427b807701ba037c548817f09c2122c06a405b8022004c01b803f004a00d43354037802200942cc8e56806b135c70d81d91d162e6c13581a904b603741478d08804b004400984d70016009401a80371a6607cc62e800500fa0e2c5cd87610b5e2d744bd896903c225e4158825b19821f6c056837b118d00de00580250d2d00d600582150d2d00960088013006a016c0128031006d01f60f98b9b1a66329c26b803908f60c241458a32806f00dc17682b1103616bc582804304ba00143d984fd01a500de26b8af3011200e44df823716760b641f68e46804b016c01a8011002600dc03e80a1000a08543c480250b5e29d453984fd1d2a23c405687f8814329dc0b88c2b0562206a02dc0130022028401a803100b502860088013006a135c5ae8ad081130224579405b89ae00dc02d821516ba298a02dc05b05da29dc017810504b9016e03e8a79042a2c2201bc0370a56016c26b8039004a085401f4037806e022462e821514f1022661b8b08806b0044009808905da))) (q (ReplayFast.packedGroup 6 0x2d9c0dd80e881ab2d9c07e84bf0b1e150c00580d508b90386005847f05960c74164800505d606f408781110b3a11fc1658b5d0a9a119c06ac00901f203542a080e0837b11fc165831d0c0e0b240028b5d0a9a002463080e709420bac5b2846716ee00bc06784b90a860b32061c02f049a0c74750840b0ace01a42a484a516dd02a65808979180e2442023c4d516ba0e8c12981950186305c023803100ba38b2023c0c304a6305c01c80ad0b8a06a41d181d70186094c60b8039015a011c05d80a9022e2d5a054c0c30152094c60b8039015a2f3407d83a30b8a06a40de803903af276450f8da90fd906f601c83a3008e02ec2e281a909aa094c17983ed0a96153c609803f0fe2304c16c8a22818717145cc820d037a11f424080c2837b17145cc820d008e3a940f38277037a07ac1398c2d03ad07ae25784a9069610aa0decb9904a613542e2820d1d4a09dc2a382990b8a2e641068157037a030a0f4c58f01cd079e2e28b99041a13541298cad0a96155c75281d683cb12045b68e868233046452280471bce104c515871f01f6121459f84c70ba61294159411989020e2451581191d0d076e4ef848b13b5074605d803114dd017e045805e839b00c451541c78916123c52841bf83362a5a0d3cd771461067e039827d0175059e0f2819a82a306bc04a83770219018e1ba8062822b0fdc71240fb9b0e2902071c0e308fe324c24483c681c711fc64985bf14a1014e08a847f00a60bda070c0c9015502ee6d98a3a810706540414091812233a46804091839a00446808055837e071c268845f01c6069a020c1110902163c0a8850e802b00442408055002200140488745002a20dc44f804119de074444e83770176330444740bb914a06745cb889a812301046778011002a12046808c930016122c41e88b11b322132020c041002100560088015005f12045af815102ce039a00ac177002a03f40fb8d00802b004424080550022002c00a80e11a0205dc0fb856b097602ec06d851308320efa00ac0110902002c0e880eb167e10dc6808c9303ee15ac00a802f095d005600a8e3b1a7e144a017c30100222cfc0178cef00160244458889f1126369442640918122122c44740918916332415f402f802212045af81d116ba00dc0488177033e00bc07d82c70b9e0c741c78ea1072a10ec2b685290a2612ec26c84a1168102462408b5f02a2059c369402f8022120400281d1006e024401782a50ab2076c18e834e833f05dc01b8b5d17161b4c07e819f03ee12f426c84a10be1076e0bb82eb16ee12fc2b58d0083a334040e7cb350021072e1bb8c188323135c66388710022072c0e78e8b173609ac680819108be0a4c2c741cf998e21c40e6c1f31a01072e00881cb03da302a0e5c1cb10e206540188e76839739ac0084041890a0102079c0f30061038e07182930b1e34b20e4c40f196506466538d2d1cd6038c22f418383063a9c008418390e205ee05b805d002d03a624080e901d6054c2c74171846228a20b3c4810321051e09e817b039104f601c81711896340c0b7812d18f604f40dc8258821712140e681d1021504ae0c1812b025a051c0b3416f807205c40b78cc4830321bc4728a4108e63adc52181811455072601c8c4b02e2095c63d813d04da15ba0a1c58b062e032c28f81e9028507063418cb282f3150c2a0853902f106b626981a51a260d920d5ca2d091628aa0d2c4d306ca2fcc68a8432833b120404841918b1e05440e7418d80ba02220c4c1950061060e11d8245028106065188a3f003a39f43f789db1d2a1e040018499129105fe2478a2e82f304b464882fe82bf28f4092c48b1491047606b803882370dcc086ca41185a2912084c8e51aa22902065c3b70569024e712881881070cbc018c29b092600c40418093014f123405384db0211029e24684910e3e040c5824093810602242498031014e12340498af709b6123427d81328127123457b848d0126047459e821f0df62e6c065803b01ed032e10680b7018709d40eb409389ae017408d800f1d5606a40d28e8b051a03dc06180ad0125030e2468cbd019613ec64940a7892203bc06880a6810700c424980891d6e140c246849100ba030c57f85cb0b2e0dcc1e58b9706b60afc39283f10105030e25180c3091a042607b810389f62d12061c0c300ae03da061c5030186040c02e80b7015a09740b0805a8207140c24684910196003c0b282ab036a0dec6e58c3d0206042427040cb891a05d448884fd0f5d030e26b82d907d1024e05a825a811f02dc6f4407783820234124809280630a6c0668031016e01dc00b8cc702be023c249848d06863aec40b408f82be02dc00b805d092612342788b030dde26ea018c0cd00ee124c0478dd500e6059405b8017091a01746f7805b006204ec27d408f998e02dc00b805d00b602dc734815f09ae01cc092821f046e2e6c37d825d041a032c0eb40778536033403b8617021a030c047852100ba124c248807316122bcc48a83f5006235442418b04821b02dc30b843480ef05e411f817900ee04320bcc4cf16ba0332044c0b7011105d6246849312f105ce2028e62816f061405b410986060b92082c38915f9014e59b83830c76020418a833305f2175c02986e280a30144010c58702aa0c84010873080a305540288104816f0cbc08480b7091a124c02d80f3154d) (q (ReplayFast.packedGroup 6 0x540a340af81c200e2016c02d02b22d142cc80d902de093c057817902b6060475b812b01f602341a088e48303122c4cf8e7f09f505be0c0802c82b700b40d3815b02dd060602484d102b105be057817902de23940ac83411db603ea0b7c48f08fe11ec5a284cb11da070407d40af805a3b240ac402d835606140b7802d015e069a016c17902de082c02c818d005a06020c6c179041603ec24584fb175a05620bcc02d002d05be01682f682b70bb40cf40af815e38e447241598b7e0e5a06dc56901b50556640803082a7381401841519c3e00c20a6c493038d014e0298342827b15d40c3841d00710046004801119d207cc02a41218066005a08dc4cb01f5043e2478c9314a9043600a899c8217123c6498a26821318843c440f9992a23b2074c4930175039e1b480fb11c60dec60d819b143e08cc51c40e1827a120423d817902dd03665298a4481ab000c6608780819f0614240899d1442033c5a38a2a819f071475e80ea80830c1c5228041133a0bc466d8325147a16fc2c88a42818f133c743404785da0304472807f008d030603f80bb015a267403d8a311aae03ea03dc0c1147a0d0c03d80ba818b26740208a44818311fc6498e8680f7030403d899d015a010408483f514890306190847f0c0e2dec1748eb7148a12bc515812f02920a7451040a18176028403d8a3081430fdc66d8bef06060c146ab8a410dca1b9c1ad835d193e0dac22188e50af216c42df83b500ea28ac0508574813b027451e83431bc228c204ec20907da007c4ed840d148a16bc07d84b51442334c11b8a2b00da21bc59d8949010a3a1a03fc4731d0d01ee1aa834308fe2f8c05d406d80da3adc520406d800201ec05688e5018a1e0426b806d0c3e13f41b4807f146101ee000878109ae027447280c1036a09ac0ec807b018b001c4a4409d80021e0426b809d016728c42618a3e80ff01fc707409781f606144ed820b145501fe3c08a3f090e276c23c8e6901f614244728463035206c40358a2b07ba084404b4065899e383a023cd5101f5006605b803113c5005600a8019031a010602380c51455006600c8015008e35c400c80150082379c20980d9038d006602e8015016e179200ac0150826379c01c848100ca00645af802f0b3a0a8414f8549093a2d9200cc015007230b459a80ed001630dc070801900f2122c034c48f0d0e0804594401981c2011c00c8aa512b623ec5558bc5152d0056086800901c22db403480ed00fe0054345807900de1a1a034cb6d182a002c034407f808e0064285406996720a42032c14d021e039a020c04100d230b40708019015a01fc05780fb018e306c059806508ee326a063c0ad11ce371c247821f196a2932057cd971b1101fe00c83ed082230b407d8edf024901961d08d1309a606942a54041808200640328069040203e2034c01901c235da032c0191d4e0492020c0191a0e02ec07080190082019461680fb00d208042458b39149101a6022820b143d01966a480188083038400c847d01f611e46bb820109160954524401981c2031405780650072120459c8c2d0032379c5648aed121a2bc40ac81b3000a01fc3d5401980ca0104250803902aa04bc0578005060203840058b6500120054034801910262f0c3d54019803235fa034c00908ce0cfc067826e8083019401c848100d201042098d7f02362f4425484b10a910106032804100d300e42408b39015e038400f80e9159205445764065807202bc24080d5166a042c59c802f049a30b42408b5f166a148c07580e108d60b9c34582a10016031c148806500d20fac293410b88261a2a06ac02f01aa0484209810a824309342a4829f0155035624f8b64815f02bc01c82ed01aa00bc085c24d0aca2d9c5b2849f09821524205800906750356057810d007205540a28153025e0bb459a8043001600242e9821f02420b340ad8c3f019212fc1f984ba815f00e417680af0046042c1838041005e3ae45b34041821a00e408d810d007230a40708c2d008e03ac63580e7035207541528557008207ac2a48563096612c406a81d90331046e121824d03d10436240803882170384057802305da00e4616810b005e2b342448ad1099a0782085c0e1007230b4240804701d631ac15781d5159a16742ab848903d632e456840af81c2011c086880b007212042c383c518d6043c2ce810b015a02bc0ea410d821a046c0a88039090202cc57b848916da2bea0a8c301007212042c38c6b021e16740a8810b898e15545b1810a82a302b46a182be8237205c244881b0012073a086ce5b01d22064068863f0072205423583730e72330440b40e9808e02b401c8e5b09020f142578c6b0aae0752062c0e9018a276a059cc1b182a0f5c24080e1008e02b40aa83c5185a31ac1d280b303a903a60708a3101d228f42698c371836104405d83691d321fbc0568c2d01f606b41598b3281d30384518852b01d202ec6f3830102360afa07ccc2d01f503a6295810d01c228c429583731d321fbc05688e501d21e046a28a3e81d302b4472800302a22522070c0f901c200e40748ed71d0d03f601c89da81f33b5c02e80e1086903a624980e100723b5c0e340e19d4e02dc23f80c301c2122c2478b6d14a1038606180c5816e0792061c0e1000a03a4017839501862d940628cc281d303845bd839f001200842a684650676) (ReplayFast.packedGroup 6 0x2443a8ea7010202b405c88f08103009453c89a10b9a3b3201ac2b70096008c01480811d4e034405680b108f20e242e9836d122e06cc01a40d18096065401285cd0902174a040c3e908f2134c0b5402380462ce4033c481009700e400640238096003401480250046279c03380811cd2121c53a80d111e206cc5eb8a77099e383c002810881a3012c012802313ce00a400680670102121c2d68b5f071e29dc2e7800516b601ac0d48bd6810300945378a6304aa133c0214067804a008c0338a63001a020400281631761020601280230096279c01481950b9a2ffc04d8a7680cf0094011804b13ce00340ca8e69039229d42e6800500ce371c478402380960654012802301a2283404080dd15a60724071c5cd0ba50376014800d004603440258a0d032a009406e85cd17fe026c58440dd9762001418086608103012c06884811419008e040802301a3003401c80b108f20e22058c00d00c330a401c4023809600340148a0d1c962c2426780231cd2121c00280611c1e2c1c3da891706d21912011c023000a0492040c04b1406026c345404b823a003201ac0250f6a0d346fc8916801b003401a80dd00520204006803501a2054c0aa804b01de1f8437c87ce809705540a980b100962152068c0b7004a279c00b8b93081e054c4c940358926003604080e3001a039c0948d49006a08cc75780d11926081a073c0e70252038a073c0e309023a9c1c4810e801b0204006803b02b100360068001010200a407180e7002e30dc01280f911c232540b8899b06ce042a07ccc3701b208cc717819b01f20e1423b40e7803e0202006c08100960032071c025144202040718c3701b208cc07389db192a2394086c0ad01d302744ce40e78102007c071c08100521fbc0128a2101c608cc07389db17fe026c52140e7804a2884757823301c730dc52240818102039c07480bb0242276c08680e3133a120400a813281c71fbc09180e31461048e2438b46821b0204074812113b6039c2408389148a043475f83c48243039c07480810052048452285af01f62fac5998cd31486087c4ce84111969048607380e9023f08cc599812c81d3039c0408029016e077c074811f02a609740568b7500ba190c48b411f8102023a074c02903be02dc073808116ea03a45ea8cd911ba280c3f38a0d0282134c12a40e9816e0db402e85af1411039e040802501cb288406ec0251bf5020608f8493010200a42d780d301f6122c4ef86ed0dd606c406f80dd0332066c131813103b9034e0a6809b899e30a2040c5af0136020405b8128817306cc6fc409b805203a404080b7004a122c05c80d30136039451a865d012d039607d80590366039c6fb40d381a635dc62d82ef06c1034e24580b70146267a05cc0b7090e0f4409040819a96124c07d81b11666118c0408cd3046600b412e4081804a2892033c081071e03940698067017100d661b80d88053048c01281450caa051401a814302460e2459c8028828b324c01ac1430246035c01a4143824600e46e18493024700944a68123129202dc49f805d01e625fa091c039090225e424481228283276c03989fa827f00945318189146104ce1c480d882530094715412595a62c0c3da849b1039048659c80d8823f00942498e2a81eb0094063c1cd14b1021e4ec818913c902164ed806d14620ac43f7403381060096012802b01da332c094812f091a02dc2498a0717ca39e2012c02b091a02dc090802502660de4078402580561234249849116020094176802b006605ec05b848d0926133c042808702ea016c109825d16ba2b341588ecd19fa205a043c29b005502160158033010a0a6a012c03300560094043829b01ee02140ba4087805600cc0bd805b005602dc090807f004a123424980f702ea0c2c1de89bb046a082c64a8aff0b8e2442012c02b0a06021c0158025053600ac019817b1c6a016a043c07f005604cc015848d09260d9c4dd407f8a0600ae0c2802a80c3121c69c402b807200aa016c01501b100ae043802d024a00aa016c07f005a352c015402d8056018401680bb028a04a4665832b09162fbc4cf40a196da036204bc0af11d101fe06b802b005a02ec030867304b9018600a802b005a02ec06c83f500c200b405d8c5501b100ae03f8087147a00b405d80fb012e1fbc10e8a3100560c04050801501b20fd45f38ba68143021c51e899d005a02ec07d80970fde087407a8a30805700b405d8087147a00ac76780d88057021c51e802d0176336c4ce80970fde1c04097802a812f021c51e802d017602844ce8047002a0fd406c4087810e031c5ae809681c30ef45e98b4d023d025e04380e10b5e025a096c5af01f5038601680e100ae0562070c4d7010e28c401680bb01c2332c4a48213133a0ac43f78e8f177d038e71283fb008103860438a31010e00b405d8e97060e00043c08c69147d02be3f980ad133d021e2458159099e11ec27d848b010e28b40ac84cf1852082c6a5408789ae038c245802d0176056423d8d7700ae084c4a5899f04aa1fcc09f8599195603640a4821f02523b342e4402d805a02bc0af85af01c202bc61b80e3028e11e41b3815902e610c42c283b708da11c41c383dd06c638c41f0808718ee056c17d84b7025a313c12c81430281056e18082d4828f02bc23d84cf02b1038605780e3034d00b601680af815e)))) (q (q (ReplayFast.packedGroup 6 0x13ec5d64049807e1234249801f159a00fc246849300522a9c020803f0092027c0254051815a2c1c05f89bc809700fc246849302ea000c5f287ae8093010401f848d09262bbc02e805b07ea12342498be50f5e389440b80ad000626ec03a81748083001c251803f806600fc00f8d77007e00d41008036807f00fc3f780ad133a0274024403f800e28f400f8a31007e010405d403f800e00fc4ed802b144228f400f8a310232033c06c8b35006900fe0158a210052073409a8ed301f600ee23980348053001c00f8029007602ec01f8a31147a01243f7804188ae0102024c007018228f201fc059007600fc2ba8187083a00a401a802b0176008c024848b015e19cc019404989a20b640ed403f807600ac02c801f004600d4268804b00a200fc16c8086807f001c028804b007600ac02c8023006a134402482d9007d0126014803b003e03ec100804880a3007c014803b01f6012424580351e0e35dc0198da51295012e00f8029007603ec0248033091602ec02c8673012d012600380bb146228f410e80c10fdd00ee01a80590312008c046812a805300d4025803b0092276c0148781003e02ca024c01f0076012c51880290f0201247358a3f1c4e03ea025c03b003e069c24580490402040a024c0330077001c249848d15ee134423d8107091a1c7c27d4029800e00a4246849315ee00a4041802901ee134400085e304320124001821f0a8a016c6658daf02e900a60128029003e069c0198035168a00ec245820109f500ee08687ee8053000401480171d9200d2014c1350b4a134401a401f803e0014014403788e603ea00fc029001600a401c801f02ee00ba00fc007007600a45ae8039005e012c01b84870b12014425f8b67019215b414984d902ba02ac00f4051807600a42c4868b0072012c1928b7716f23b54661404b801200a201dc029007200dc014800b000e012c0148039090e2d7c03e803b0672144c2b5802f0071012e014803903ee00ba022c889117a0f4443d403b8052119c23482eb175e00e42438b5f00fa00bc0fb817701b500a60398029006a0094022801303b6121c01d4045806a01cc22881da80770f440504029806a00a40398dc500e6009401d807300263b6c02280fa807700ec03980248077134416c402980e602b40148039181a014c05d8039006619cc01c807a8067001c0af402980420142012c02b1bad008e011803916d23c040214023865e375a00fc039090e00140dc800b038a03ac13c80210179006673580fa802735c40e6400d9c9a2bfa003c5af000e00cc0c484d7001a0094014802300ae004c05d801904120c6c610801f00aa10141ff804b0076068c0f781571dfe12b422a83470962032c286403b800e00a401180330312004c05d803b00ad004e0038033031200a4649847f00c2035c01182ed00ce097402b80ad01f6004c0328d7680cf00a400380330312008c006816101b1018601480070046004c26b8c291a95015e0038029004600cc0c480570bca004c26b82d91a0d015e0a7800680ab0a9c156825b195500a60148034806700cc00980251c56009400980070046395a009c013006700cc00340138052004a025c007001a38ec1a886fa8053001c26b8060804707cc65380550071006627880068027001c26b80251442004c4ed801905b21fba00cc013000e006447280350b5625244ed802514420034522819500da008c056819103a204044ce40198026276c01a800700321fbc03d813f08e628fc18c80fa804700d418580e88033004c4ed80251442001c26b82d88027026c01a4007803200a401280e5003200a4009800709de2b32003c029006a006401480f500462f4c1b4800701aa28fa003c00d00b6006401480f5004605442468007113d00a601c80290032026c2854019803200a402580d31a95006602580250032015c0bf804b004a006402b809b13ad015e03084cf0cf5012e249800d01ae00e406c804b0916047c516404b81ae00e4094401388fe324c025867b0052004a025c013005211fc649850a80272d742678034801b134c5ae84d31852004c02e8039001a069a009c00d1b0227ea006c0390096015c00681db004a00c40094057814a012e01c8035002a101c2398c370096017401c80fb00ae01966fe8bda80af00e402e8057011a0194245894b0b2201dc19280ff1802060a032c057007202ec04289490306065c1be86a6809700e400a805d00ca00340258a2c80cb30dc26980e08097003424580f4806b03dc0ac40298016008e00680350046123c033800d004600e4012848b00522a3201ac09b007100a659c83891659008e0068009004601943e78023004a01943fc8035009600a41b38c3702d500a6011802500ca1fe43f08231005200d45ff8b3b0aee206a032c035003e012a01ac04b001a00a401280350102298c0028789004a39a453a848700ca23c42d6804280cb00940d98df706d201940214081801a008c0258035005202c440580051cd22064243873902461f8405c87d9036637dc1c48369010102e640b84870b5a06da058c0b100960034010c009004102c6025803500ce0e2459c8ad28103306c40e40358046003401485af006a204c57880050f5602042f580ad01722432040c029006a0034004889b004a34645374035801a00142d7804b004600340148195004a00d43fc8a750f12) (q (ReplayFast.packedGroup 6 0x6e01c848f003e122c49380131b2e01e422083d1168e2cb400a89cc802f002401c80d70026124c015848b091e007c00b809119e222ec6cb889310ce2db40224017802e00e4009848b003e24643288d9700222b5455883d1090e2db458a40178072004c001848b091e007c00b8927002223fc0268907090e0f445b68928802f0cac01c80130916123c6cb8ee305e20c0400d80170016262200bc0390016005a00dc0131b2e122c6cc8c8506d22e4457285c115c1005e4b68b591315004e003848b092600cc3438011157200e40158a8500262b6c24383d116da2c82009c0070006007c245891f092600cc3438011157200e406b802b150a35946d685d3071208c45908015138d000e003848b0006004c00287ba8027122c0098003091e1f0c008879d092600ac3c7801f0eae00e46cb87a7090e006c1c487c480270014001c49309161e0c000849309161e0c0158a25003e23a40198d971aee1bb4375814d00061fcc0118017090e2db406c8389168a004a001c4931996000c05d848b00663b8c33980d9002a267a001c48b0926007c47480331b2e35dc18a800305fa01c44a54023813236a47578ebb04060984140817c803f001c014801f0046122c01c8049003e00bc0208022803f00bc011848b003e015a017c023091600f401480ed0056007c0178a690462016a017c0230916123c01a8029007201b4014803d0046122c01c80d701da00ac16d802f0ce600fc2cb8dbd168e29f201fc03d005e008c16d8029091600e406b80ed0056316c2cb8301007e10b405f804316da2a3a017c007004600a401e848b005e00e4076802b18b60c04025804f168e045c585404f800e05a2025c0070052008c24580ed00562a1401fc03d177a028a011c007007a00a401c80d7003e00fc0258029007a008c02980510a1600e42408b6d08e62ab473f8aa8804700f401f80290072035c00f823100ca001c01e8075005200fc11880230072174c242800b0afe367a01fc007005200f4076802b003e29c45318051009e2962011c007007a00a4076802b003e016401f802314b229c4531804f80ea078a01fc007007a00a401c80d7003e00fc025cacb00a22a9410b8b46807f00fc01e802f07ee012c02980511c4a2002025c03d005e00a400f804b101601d4093404b807a08c401f80290072035c00f8065022a00f201fc007007a007c5648aed00a22a8c03a803f12e900f6003804f091200f402a8afb009600a401c80d7042e03b40158a7100bb2db40824055809e122401e80350052017401c805500c20b8c033862d18fe165c4de406780ba013c014803901da00ac01a803d0912012c02a806105c6165c15d83011982379c1b4806703a62e942f6806a80cf29d45838481071101863d98c7f0e3e1ec202ac03d00ba00bc01a80550ed61ce43d58e2507ea00543da4055809e01741718597091201746348055007a01842398af080c30174171803d005e31c440c84c507d1015601e805d005e206c183868a809f00f402e802f1376013c577800715ee205c71283f5002a2c0a027c007009600f457b802900ba00e4005897909322c040038af718fe015201ec007006a00a402e804b007203b4015848f0916019c036803d138e2a145858c5b0602379c2408389164100f60148039006a0174247848b005e019c036806104020b3c027806f000e017401a80290072123c245802f00da0b3c03088bb00d200f472c404f9152207c588803d809e074c01e406f805200e401a804b00ba123c245806d18b60c0410080ed005631fc54589cb1bce13ec1c48b2a80db001c3e187bb040231fc3e04067800e0184245803500ba019c32e87bb00de1d2a033c007005e122c02e80350e7601344124061801200a202ec04b003e01744d8801f005203b40158a630072035c030806589ea174a030c01506990176025802901da00ac00f848b136629a402d8233002a2b9202dc03901ae35b42e9404b803e012c029848b00af2a740148039003e3c0403c4053805200e400f8a971e02062a025c035009601443cb850b154e001c5528cc106e637745d68aa880a3001c01480391e02002c34b8689005200e4780813d001a0dcc01a8051091233043d9405187b22c02025c007005200e42458041009304f478080688083001c01a848b0cf61e7455c8d5f00962b02017c029001600ba01fc00b005100be05a8029007200bc0148041015a00e415382a9009206a40e28481007d012601483c5007101060c78038807f001c00f802901da00ac01a8041009200fc0298cf900a229c2029c029007203b401589a10c5a070c35380e280a301d467c894c807f001c01f4049800e00d401480ed0056007c24580491dda2ae42cb8ac0809301244a98cf9126901260038049138e1db46af89ca8093001c03a8cf9150901060038029003e0104245807915b626cc4b681c30d4e0ebc1e08ae48083007c014803901da00ac5318a97168e26c201fceed154a165c5544035800a00a601f8089007e124c020803500ba00a453a80f3160d00a6014803f0926010430080c6808300fc246849300522a9c01a803f00ba124c0208601160d0106024812f006a010401f848d0926007c0288053159a015638f8afe80a3017424983f500aa015c028809280af328c59940558926007c1c64053892618045784035806a00fc24684db0097) (ReplayFast.packedGroup 5 0x3c015829b002611fc0158491091a2d145804013800e004c251802a802700ac07b8013005602dc00b807f003a09741fb802b004a0d6a00ec0090056086414d4017803a005a012c01f06ea059200bc013002e0094015800f1002166440e80ed003e081c3ec84d106ea084c64587e0804b00ac00f802500fe0c1c7518164804b00ac00780a70535006e55184571559005e0038def0055004e066802a801f00ac076800e8013004c00780ed005600e400180090086005c01286970116009c603863d003600345688b7b07a23be2013c00700061a2200dc0130012005c0018025003e35140544017801e000c00b8489178d005e00780031ccd0026007800b0012005c00d8013004e0dd415b84ff001e03b40018d5b193e3a8c1718ee905be0b8421087170e3212541ac83ab0b01002600b801b0026009c1ba80030ec200243d881b30129002600b80030012003c01c848507122db43da4027800e000c004800f0072035c10b805c804b002c007401b800e002400780390006006c565848700b9006e004800f01da00ac01c8003003600941a68027159e12142e940278006006c00b87a3001e004c0d983771bee2fb2012c0030036004c0128acf03660ddc0a54025801e170401c401b801e00e42438b6d001e002400d800f000a004c00187b5001625fc045863d04e1006e1e880388013001c009800f01da00ac01c800314e229cc00b87890036298c2438b6d14f2002401182f714dd008e5cb8bdd1d9d006e00380ed005635145384017800a003a009c017000e007c00780ed0056000c4788013121a243c09c8916802f003c00f800301da00ac4788039002a12045a388d48027001c00780ed005600e4001801f11e2004c482848707a22d1c48b80c311a9004e003801f0006004c489871f121d004e001801f001e00e42e0848502d9003e001801f001e12344888013035e004c078800e8027000c047800f800600ec07d801f11ca06cc0158a2119f226746b7802c8007124c015848b003e004c0018025008623d401c80111b2e035c52f8d9b16da2a3c5d68a8b06ee06cc6e3852d1aa1000e2498003029a00dc249848b0006004c0a6801f11d2365c6bb8617145a123c0114003891600e400b801118fe006c001800f1539000e2458039002e31fc06b80031ada003e009848b003e368416740038026000c007848b003e006c00b803916da0e2401389291ab62b9200dc039002e31fc009848b091e124c00f848716da006c1c489291656008e6cc8377036618f40b383d509c1006e00888ff158236640d04017802e00e40098003001e122c247801f124e365c03c8441003619ec7358b570339))) (q (ReplayFast.packedGroup 4 0x8c0158b0316020fd464b8b7e80472d4c7358023160d00ae0068b530022007c77c84890276245200dc00900022a8c000801105290056003802b00022a9454b801b000e00045518aa5002a269c6ab86808057001c240800100122a945518251000e00045518aa5002a008c556402180560084006c0070019008600f802d005600bc1e28021035230b40188063004d00c60078a97069a06fa017c02d0056161c1e281111c5100b60158011003e3914016802b0022161c0898192805b00ac00883c5004206a401683751bee1a62016c0250057001c00080b7017600a651e804707ea0fdc0624017816e003c510800914b200440214001801200047358029002e04dc11040298012007c0008e6b11f5005e00380168003001c0008017816e28f4006c0090025000600b800d05da0004004802715521e5c1bb800b00be256a013c01f004d005e00b800d801a00a40088b050056007c48a402b80220bb400087b306ee002c02f897c8053003405b8ec9148500362df802909fe002c00681cb0d2d00a600f8e42804f002447d40258022062a00bc0b7002d004e5528011004d0016076800f0012004c0634001801e0004197800900610006000800501750006002801d1462000417b401d803a007c472401d800e38e451e4017801228aa009c083001f) (q (ReplayFast.packedGroup 3 0x1e0028007000200e4014800a8013007c00488e5039a037c2d281b50235002e0008039000a002c51880bb000200e400e400b800200e4002807a80030084000800b00122002005c021016e00043f780111036122440b4001800e002400a8013002a00340048001002e0064551890d0022002c09e8af312ea0f645784019803239ac00d8015003200440068307002e007c4898917122a336c1ec88d503e2231a00dc457001900660138017801a005c1ba8e990019005e00d8015800e00340048017000202dc05d8a3d039a087400c400d816e00340048017039a28c430b80b702b100360048015003600945a98011001a) (ReplayFast.packedGroup 0 0x18001000a03f401c800709d6003c51081350011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21531 : (runProg 6 (evenMask 217) (s21531,get4 s21531 0) p21531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h78 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u14 := (R u78 Z671 78)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u80 := (R u112 (R u96 (R u78 Z819 78) 96) 112)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s21531 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z6983 u99 99),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1420 32),Z7529,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2327,Z4997⟩,⟨⟨(R u67 Z555 67),Z7117,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1574 32),Z7665,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u118 (R u113 Z2555 113) 118),Z5598⟩,⟨⟨Z990,Z7245,Z990,Z990⟩,⟨Z1924,(R (R Z7785 u99 99) u116 116),Z1924,Z1924⟩,(R u51 Z3016 51),(R Z6500 u99 99)⟩,⟨⟨(R u32 Z1218 32),Z7374,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2162,Z3337,(R Z6809 u99 99)⟩⟩,⟨⟨⟨Z186,Z7013,Z186,Z186⟩,⟨Z1471,(R Z7569 u99 99),Z1471,Z1471⟩,(R u48 Z2350 48),Z5352⟩,⟨⟨(R (R (R (R Z640 u5 5) u9 9) u14 14) u141 141),(R Z7142 u99 99),(R (R (R (R Z640 u5 5) u9 9) u14 14) u141 141),(R (R (R (R Z640 u5 5) u9 9) u14 14) u141 141)⟩,⟨(R u32 Z1632 32),Z7695,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u118 Z2776 118),Z5665⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z7275,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u118 Z1969 118),(R Z7822 u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R Z3099 u116 116),(R Z6593 u99 99)⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z7425 u99 99),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2186,Z3617,Z6837⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z7051,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1500,(R Z7602 u99 99),Z1500,Z1500⟩,(R u48 Z2404 48),Z5403⟩,⟨⟨Z724,Z7171,Z724,Z724⟩,⟨Z1749,(R Z7720 u116 116),Z1749,Z1749⟩,(R u119 (R u118 Z2869 118) 119),Z5746⟩,⟨⟨(R u118 Z1125 118),Z7312,(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u48 Z2041 48),Z3143,Z6736⟩,⟨⟨Z1339,(R Z7460 u99 99),Z1339,Z1339⟩,(R Z2239 u99 99),Z3787,(R Z6871 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z7086 u99 99),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1520 32),Z7642,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2469 48),Z5467⟩,⟨⟨Z920,Z7215,Z920,Z920⟩,⟨Z1833,(R Z7756 u116 116),Z1833,Z1833⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z6373⟩,⟨⟨Z1162,(R Z7347 u116 116),Z1162,Z1162⟩,(R (R Z2131 u73 73) u97 97),(R u119 Z3248 119),(R Z6770 u99 99)⟩,⟨⟨Z1375,Z7498,Z1375,Z1375⟩,(R u112 Z2280 112),Z4940,(R Z6937 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z6990,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1430 32),(R Z7536 u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2336,Z5014⟩,⟨⟨Z565,(R Z7122 u116 116),Z565,Z565⟩,⟨(R u32 Z1580 32),Z7672,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u51 (R u49 Z2577 49) 51),Z5616⟩,⟨⟨Z1003,Z7254,Z1003,Z1003⟩,⟨(R Z1950 u54 54),(R Z7796 u99 99),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3035,Z6543⟩,⟨⟨(R u96 Z1238 96),(R Z7386 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2167,Z3434,(R Z6820 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z7020,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1477,Z7577,Z1477,Z1477⟩,(R u112 Z2375 112),Z5375⟩,⟨⟨Z660,(R Z7146 u116 116),Z660,Z660⟩,⟨(R u96 Z1645 96),(R Z7702 u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u118 (R Z2782 u117 117) 118),Z5679⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R Z7282 u116 116),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1988,(R Z7840 u116 116),Z1988,Z1988⟩,(R Z3104 u116 116),(R Z6600 u99 99)⟩,⟨⟨Z1307,Z7437,Z1307,Z1307⟩,Z2193,Z3675,Z6845⟩⟩,⟨⟨⟨(R u67 Z345 67),Z7056,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1505,(R Z7612 u116 116),Z1505,Z1505⟩,(R u48 Z2409 48),Z5434⟩,⟨⟨(R Z771 u80 80),Z7181,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7733 u99 99),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u113 Z2927 113),Z5999⟩,⟨⟨(R u118 Z1131 118),(R Z7323 u99 99),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u112 Z2067 112),(R Z3155 u117 117),Z6741⟩,⟨⟨Z1343,Z7472,Z1343,Z1343⟩,(R u48 Z2243 48),Z3860,Z6882⟩⟩,⟨⟨⟨(R u78 Z504 78),Z7092,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u32 Z1532 32),(R Z7646 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2474 112),Z5475⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z7221 u116 116),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1868 u99 99) u116 116),Z7767,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,Z2978,(R Z6416 u99 99)⟩,⟨⟨(R u119 Z1181 119),(R Z7353 u99 99),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2136,(R u119 Z3254 119),Z6783⟩,⟨⟨Z1390,Z7504,Z1390,Z1390⟩,(R u112 Z2287 112),Z4959,(R Z6953 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z158,Z6999,Z158,Z158⟩,⟨(R u96 Z1445 96),Z7544,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2340,Z5282⟩,⟨⟨Z591,Z7130,Z591,Z591⟩,⟨(R u96 Z1601 96),Z7685,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u51 (R u49 Z2590 49) 51),Z5638⟩,⟨⟨Z1017,(R (R Z7259 u99 99) u116 116),Z1017,Z1017⟩,⟨Z1955,(R Z7805 u116 116),Z1955,Z1955⟩,(R Z3049 u115 115),(R Z6569 u99 99)⟩,⟨⟨(R u96 Z1245 96),Z7401,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2172,Z3528,Z6826⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z7036,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1483,(R Z7588 u99 99),Z1483,Z1483⟩,(R u112 Z2385 112),Z5382⟩,⟨⟨(R u78 Z706 78),(R Z7152 u116 116),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u96 Z1651 96),(R Z7706 u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u119 Z2821 119),Z5701⟩,⟨⟨Z1096,Z7293,Z1096,Z1096⟩,(R u119 Z2006 119),(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z6672 u116 116)⟩,⟨⟨Z1316,(R Z7444 u99 99),Z1316,Z1316⟩,Z2205,Z3716,(R Z6853 u99 99)⟩⟩,⟨⟨⟨Z380,Z7066,Z380,Z380⟩,⟨Z1510,(R Z7621 u116 116),Z1510,Z1510⟩,(R u112 Z2431 112),Z5445⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7187,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u51 Z1782 51),(R Z7739 u99 99),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u113 Z2934 113),Z6205⟩,⟨⟨Z1138,Z7336,Z1138,Z1138⟩,(R u112 Z2074 112),(R Z3182 u54 54),Z6747⟩,⟨⟨Z1351,Z7486,Z1351,Z1351⟩,(R u48 Z2255 48),Z3874,(R Z6895 u116 116)⟩⟩,⟨⟨⟨Z519,(R Z7101 u116 116),Z519,Z519⟩,⟨(R u96 Z1549 96),(R Z7653 u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2481 112),Z5489⟩,⟨⟨(R u51 Z945 51),(R Z7229 u99 99),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7773 u99 99),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2988,(R Z6457 u99 99)⟩,⟨⟨(R u119 Z1187 119),Z7360,(R u119 Z1187 119),(R u119 Z1187 119)⟩,Z2143,(R u48 (R u32 Z3274 32) 48),Z6791⟩,⟨⟨Z1400,Z7512,Z1400,Z1400⟩,Z2306,Z4981,Z6964⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),(R Z7006 u99 99),(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R u96 Z1452 96),(R Z7555 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2345,Z5342⟩,⟨⟨(R Z617 u80 80),Z7136,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 Z1605 96),Z7689,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u118 Z2771 118),Z5654⟩,⟨⟨(R Z1041 u116 116),(R Z7266 u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1959,Z7816,Z1959,Z1959⟩,Z3054,(R (R Z6579 u99 99) u116 116)⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z7409,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,Z2180,Z3591,Z6831⟩⟩,⟨⟨⟨Z310,Z7045,Z310,Z310⟩,⟨Z1489,Z7596,Z1489,Z1489⟩,(R u112 (R u78 Z2389 78) 112),Z5389⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z7160 u116 116),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1723,(R Z7712 u116 116),Z1723,Z1723⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5724⟩,⟨⟨Z1112,Z7305,Z1112,Z1112⟩,(R u119 Z2019 119),Z3132,(R Z6722 u99 99)⟩,⟨⟨Z1335,(R Z7454 u99 99),Z1335,Z1335⟩,Z2219,Z3760,Z6861⟩⟩,⟨⟨⟨Z459,(R Z7076 u116 116),Z459,Z459⟩,⟨Z1515,(R Z7634 u99 99),Z1515,Z1515⟩,(R u112 Z2435 112),Z5454⟩,⟨⟨Z894,Z7200,Z894,Z894⟩,⟨Z1821,Z7746,Z1821,Z1821⟩,Z2942,Z6359⟩,⟨⟨Z1142,Z7343,Z1142,Z1142⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3207,Z6761⟩,⟨⟨Z1360,Z7491,Z1360,Z1360⟩,(R u112 Z2273 112),Z3881,(R Z6908 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z7111,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R Z7659 u99 99),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,(R u113 Z2508 113),Z5502⟩,⟨⟨(R u67 Z968 67),Z7238,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7779 u99 99),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2995,(R Z6469 u116 116)⟩,⟨⟨Z1195,(R (R Z7364 u99 99) u116 116),Z1195,Z1195⟩,Z2150,(R u112 (R u96 Z3306 96) 112),Z6799⟩,⟨⟨Z1406,Z7519,Z1406,Z1406⟩,Z2314,Z4990,(R Z6973 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z6985,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u32 Z1424 32),(R Z7531 u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2328,Z5001⟩,⟨⟨(R u67 Z556 67),Z7118,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1576 32),Z7666,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2556 113),Z5602⟩,⟨⟨Z991,Z7246,Z991,Z991⟩,⟨Z1925,(R (R Z7786 u99 99) u116 116),Z1925,Z1925⟩,Z3018,(R Z6512 u116 116)⟩,⟨⟨(R u96 Z1229 96),Z7375,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2164,Z3339,(R Z6812 u116 116)⟩⟩,⟨⟨⟨Z247,Z7014,Z247,Z247⟩,⟨Z1472,Z7571,Z1472,Z1472⟩,(R u48 Z2359 48),Z5353⟩,⟨⟨(R (R (R (R Z643 u5 5) u9 9) u14 14) u141 141),(R Z7143 u99 99),(R (R (R (R Z643 u5 5) u9 9) u14 14) u141 141),(R (R (R (R Z643 u5 5) u9 9) u14 14) u141 141)⟩,⟨(R u32 Z1642 32),(R Z7697 u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u118 Z2777 118),Z5666⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z7276,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1972,Z7830,Z1972,Z1972⟩,(R Z3100 u116 116),(R Z6596 u99 99)⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z7428 u116 116),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2187,Z3619,(R Z6839 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z7052,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1502,(R Z7603 u99 99),Z1502,Z1502⟩,(R u48 Z2406 48),Z5407⟩,⟨⟨Z735,Z7172,Z735,Z735⟩,⟨(R Z1759 u97 97),(R Z7721 u116 116),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u119 (R u118 Z2870 118) 119),Z5768⟩,⟨⟨Z1126,(R Z7314 u116 116),Z1126,Z1126⟩,(R u112 Z2058 112),Z3144,Z6737⟩,⟨⟨Z1340,(R Z7462 u116 116),Z1340,Z1340⟩,(R Z2240 u99 99),Z3789,(R Z6872 u116 116)⟩⟩,⟨⟨⟨(R (R (R (R Z484 u2 2) u9 9) u14 14) u138 138),Z7087,(R (R (R (R Z484 u2 2) u9 9) u14 14) u138 138),(R (R (R (R Z484 u2 2) u9 9) u14 14) u138 138)⟩,⟨(R u32 Z1521 32),(R Z7643 u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2471 48),Z5468⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z7217,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1834,(R Z7757 u116 116),Z1834,Z1834⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z6393⟩,⟨⟨(R Z1173 u55 55),Z7350,(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R (R Z2133 u73 73) u97 97),(R u119 Z3251 119),Z6772⟩,⟨⟨Z1376,Z7501,Z1376,Z1376⟩,(R u112 Z2281 112),Z4946,(R Z6940 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z6992 u99 99),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1432 32),(R Z7537 u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2337,Z5015⟩,⟨⟨Z567,Z7125,Z567,Z567⟩,⟨(R u32 Z1581 32),(R Z7675 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u51 (R u49 Z2578 49) 51),Z5619⟩,⟨⟨Z1005,Z7255,Z1005,Z1005⟩,⟨Z1951,(R Z7797 u116 116),Z1951,Z1951⟩,Z3038,Z6557⟩,⟨⟨(R u96 Z1241 96),(R Z7387 u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2169,Z3460,Z6821⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u14 14) u134 134),(R Z7024 u116 116),(R (R (R (R Z272 u2 2) u5 5) u14 14) u134 134),(R (R (R (R Z272 u2 2) u5 5) u14 14) u134 134)⟩,⟨Z1478,(R Z7579 u99 99),Z1478,Z1478⟩,(R u112 Z2376 112),Z5376⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z7149,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1647 96),(R Z7703 u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u118 (R Z2783 u117 117) 118),Z5692⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z7290,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1990,(R Z7841 u116 116),Z1990,Z1990⟩,Z3105,Z6641⟩,⟨⟨Z1309,(R Z7438 u116 116),Z1309,Z1309⟩,Z2202,Z3680,(R Z6848 u99 99)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z7059 u99 99),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1506,Z7615,Z1506,Z1506⟩,(R u112 Z2428 112),Z5437⟩,⟨⟨(R Z773 u80 80),(R Z7182 u116 116),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7734 u99 99),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u113 Z2928 113),(R Z6077 u116 116)⟩,⟨⟨Z1133,(R Z7326 u116 116),Z1133,Z1133⟩,(R u112 Z2070 112),(R Z3156 u117 117),(R Z6742 u116 116)⟩,⟨⟨Z1347,(R Z7476 u116 116),Z1347,Z1347⟩,(R u48 Z2247 48),Z3861,Z6883⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z7093,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1546 96),Z7649,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2475 112),Z5476⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z7224,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1869 u99 99) u116 116),Z7768,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,Z2983,(R Z6425 u116 116)⟩,⟨⟨(R u119 Z1184 119),Z7355,(R u119 Z1184 119),(R u119 Z1184 119)⟩,Z2138,(R u119 Z3255 119),(R Z6784 u99 99)⟩,⟨⟨Z1395,(R Z7506 u116 116),Z1395,Z1395⟩,Z2292,Z4960,Z6960⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z7001 u99 99),Z160,Z160⟩,⟨(R u96 Z1446 96),Z7545,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2341,Z5298⟩,⟨⟨Z595,(R Z7131 u116 116),Z595,Z595⟩,⟨(R u96 Z1602 96),Z7686,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u51 (R u49 Z2591 49) 51),Z5642⟩,⟨⟨Z1018,(R Z7262 u99 99),Z1018,Z1018⟩,⟨(R u118 Z1956 118),(R Z7806 u116 116),(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R Z3050 u115 115),(R Z6571 u99 99)⟩,⟨⟨(R u96 Z1247 96),(R Z7402 u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2176,Z3543,Z6828⟩⟩,⟨⟨⟨Z300,Z7039,Z300,Z300⟩,⟨Z1484,Z7590,Z1484,Z1484⟩,(R u112 Z2386 112),Z5383⟩,⟨⟨(R u78 Z707 78),Z7155,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u96 Z1652 96),Z7709,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u119 Z2822 119),Z5711⟩,⟨⟨Z1100,(R Z7298 u99 99),Z1100,Z1100⟩,Z2007,(R (R (R Z3127 u53 53) u57 57) u189 189),Z6701⟩,⟨⟨Z1317,(R Z7447 u116 116),Z1317,Z1317⟩,Z2209,Z3741,(R Z6854 u99 99)⟩⟩,⟨⟨⟨Z383,Z7068,Z383,Z383⟩,⟨Z1511,(R Z7622 u116 116),Z1511,Z1511⟩,(R u112 Z2432 112),Z5447⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7188,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z7740 u99 99),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,(R u113 Z2936 113),Z6221⟩,⟨⟨(R u118 Z1139 118),(R Z7337 u116 116),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u112 Z2076 112),(R Z3184 u54 54),Z6753⟩,⟨⟨Z1353,Z7487,Z1353,Z1353⟩,(R u48 Z2259 48),Z3875,Z6898⟩⟩,⟨⟨⟨Z522,Z7108,Z522,Z522⟩,⟨(R u96 Z1556 96),(R (R Z7654 u99 99) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2482 112),Z5493⟩,⟨⟨(R u51 Z954 51),Z7231,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7774 u99 99),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2989,(R Z6459 u99 99)⟩,⟨⟨(R u119 Z1189 119),Z7361,(R u119 Z1189 119),(R u119 Z1189 119)⟩,Z2144,(R u48 (R u32 Z3280 32) 48),Z6794⟩,⟨⟨Z1401,(R Z7513 u99 99),Z1401,Z1401⟩,Z2308,Z4982,(R Z6965 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),(R Z7007 u99 99),(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u96 Z1457 96),(R Z7556 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2346,Z5343⟩,⟨⟨Z618,(R Z7137 u99 99),Z618,Z618⟩,⟨(R u96 Z1606 96),Z7690,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u118 Z2773 118),Z5656⟩,⟨⟨Z1042,Z7269,Z1042,Z1042⟩,⟨(R u118 Z1960 118),Z7817,(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3077,(R (R Z6580 u99 99) u116 116)⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z7411,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,Z2182,Z3614,Z6832⟩⟩,⟨⟨⟨Z320,Z7046,Z320,Z320⟩,⟨Z1497,(R Z7597 u99 99),Z1497,Z1497⟩,(R u112 (R u78 Z2390 78) 112),Z5397⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z7161 u116 116),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z7715,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5737⟩,⟨⟨(R Z1119 u54 54),Z7306,(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R Z2025 u99 99),Z3137,(R Z6725 u116 116)⟩,⟨⟨Z1336,(R (R Z7455 u99 99) u116 116),Z1336,Z1336⟩,Z2228,Z3761,(R Z6863 u116 116)⟩⟩,⟨⟨⟨Z475,Z7080,Z475,Z475⟩,⟨Z1516,Z7635,Z1516,Z1516⟩,(R u112 Z2436 112),Z5455⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z7202,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1822,(R Z7748 u116 116),Z1822,Z1822⟩,Z2946,(R Z6365 u99 99)⟩,⟨⟨Z1148,(R Z7344 u99 99),Z1148,Z1148⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3211,Z6767⟩,⟨⟨Z1363,(R Z7492 u99 99),Z1363,Z1363⟩,(R u112 Z2274 112),Z3883,(R Z6923 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R Z7112 u116 116),(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1560 96),Z7660,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z5587⟩,⟨⟨(R u67 Z970 67),(R Z7239 u99 99),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7780 u99 99),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2997,(R Z6472 u116 116)⟩,⟨⟨(R u32 Z1203 32),(R Z7367 u99 99),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2156,(R u112 (R u96 Z3309 96) 112),(R Z6800 u116 116)⟩,⟨⟨Z1413,(R Z7522 u99 99),Z1413,Z1413⟩,Z2315,Z4991,Z6975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z6986 u116 116),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1425 32),(R Z7532 u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2332,Z5006⟩,⟨⟨Z557,(R Z7119 u99 99),Z557,Z557⟩,⟨(R u32 Z1577 32),(R Z7667 u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u113 Z2557 113),Z5607⟩,⟨⟨Z992,(R Z7248 u99 99),Z992,Z992⟩,⟨Z1929,(R Z7794 u99 99),Z1929,Z1929⟩,Z3026,Z6525⟩,⟨⟨(R u96 Z1232 96),(R Z7377 u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2165,Z3432,Z6818⟩⟩,⟨⟨⟨(R (R (R (R Z268 u2 2) u5 5) u14 14) u134 134),(R Z7016 u116 116),(R (R (R (R Z268 u2 2) u5 5) u14 14) u134 134),(R (R (R (R Z268 u2 2) u5 5) u14 14) u134 134)⟩,⟨Z1473,(R Z7572 u116 116),Z1473,Z1473⟩,(R u48 Z2360 48),Z5357⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z7144 u99 99),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1643 96),(R Z7698 u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 Z2780 118),Z5667⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z7280 u116 116),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1977,Z7831,Z1977,Z1977⟩,Z3101,(R Z6597 u99 99)⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z7432,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2188,Z3620,Z6840⟩⟩,⟨⟨⟨(R u67 Z343 67),Z7053,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1503,(R Z7604 u99 99),Z1503,Z1503⟩,(R u48 Z2407 48),Z5411⟩,⟨⟨Z747,Z7176,Z747,Z747⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7722 u116 116),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u113 Z2921 113),Z5983⟩,⟨⟨(R u118 Z1128 118),Z7318,(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u112 Z2061 112),(R Z3152 u117 117),(R Z6739 u99 99)⟩,⟨⟨Z1341,Z7466,Z1341,Z1341⟩,(R Z2241 u99 99),Z3791,(R Z6873 u116 116)⟩⟩,⟨⟨⟨(R u78 Z497 78),Z7088,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u32 Z1523 32),Z7644,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2472 112),Z5472⟩,⟨⟨(R Z931 u81 81),(R Z7218 u99 99),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1843,(R Z7758 u116 116),Z1843,Z1843⟩,Z2973,(R Z6413 u99 99)⟩,⟨⟨Z1175,Z7351,Z1175,Z1175⟩,(R (R Z2134 u73 73) u97 97),(R u119 Z3252 119),Z6776⟩,⟨⟨Z1385,Z7502,Z1385,Z1385⟩,(R u112 Z2285 112),Z4951,Z6943⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),(R Z6995 u116 116),(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R u96 Z1440 96),(R Z7538 u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2338,Z5016⟩,⟨⟨Z588,Z7127,Z588,Z588⟩,⟨(R u96 Z1599 96),(R Z7676 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u51 (R u49 Z2579 49) 51),Z5624⟩,⟨⟨Z1014,(R Z7257 u99 99),Z1014,Z1014⟩,⟨(R u118 Z1953 118),Z7800,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R Z3046 u115 115),Z6561⟩,⟨⟨(R u96 Z1242 96),Z7395,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2170,Z3510,Z6822⟩⟩,⟨⟨⟨Z289,(R Z7025 u116 116),Z289,Z289⟩,⟨Z1479,(R Z7582 u116 116),Z1479,Z1479⟩,(R u112 Z2377 112),Z5377⟩,⟨⟨(R u78 Z702 78),Z7150,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 Z1648 96),(R Z7704 u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u118 (R Z2784 u117 117) 118),Z5693⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z7291,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1992,(R Z7842 u116 116),Z1992,Z1992⟩,Z3115,Z6643⟩,⟨⟨Z1312,Z7442,Z1312,Z1312⟩,Z2203,Z3708,(R Z6849 u99 99)⟩⟩,⟨⟨⟨Z353,(R Z7062 u116 116),Z353,Z353⟩,⟨Z1508,Z7616,Z1508,Z1508⟩,(R u112 Z2429 112),Z5442⟩,⟨⟨(R Z774 u80 80),Z7185,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u51 Z1771 51),(R (R Z7735 u99 99) u116 116),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R u113 Z2930 113),(R Z6079 u116 116)⟩,⟨⟨(R u118 Z1134 118),(R Z7334 u99 99),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u112 Z2071 112),(R Z3157 u117 117),Z6745⟩,⟨⟨Z1348,(R Z7477 u116 116),Z1348,Z1348⟩,(R u48 Z2249 48),Z3862,Z6891⟩⟩,⟨⟨⟨Z512,Z7094,Z512,Z512⟩,⟨(R u96 Z1547 96),Z7650,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2477 112),Z5480⟩,⟨⟨Z936,Z7225,Z936,Z936⟩,⟨Z1871,(R Z7769 u99 99),Z1871,Z1871⟩,Z2986,(R Z6427 u116 116)⟩,⟨⟨Z1185,(R Z7356 u116 116),Z1185,Z1185⟩,Z2140,(R u119 Z3257 119),(R Z6787 u116 116)⟩,⟨⟨Z1397,Z7510,Z1397,Z1397⟩,Z2295,Z4979,Z6961⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z7002 u99 99),Z161,Z161⟩,⟨(R u96 Z1450 96),(R Z7546 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2342,Z5321⟩,⟨⟨(R Z612 u80 80),Z7134,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u96 Z1603 96),Z7687,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R u51 Z2600 51) u55 55),Z5646⟩,⟨⟨(R Z1037 u116 116),(R Z7263 u99 99),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1957,(R Z7807 u116 116),Z1957,Z1957⟩,(R Z3051 u115 115),(R Z6575 u99 99)⟩,⟨⟨Z1254,Z7404,Z1254,Z1254⟩,Z2177,Z3564,Z6829⟩⟩,⟨⟨⟨Z308,Z7042,Z308,Z308⟩,⟨Z1485,(R Z7591 u116 116),Z1485,Z1485⟩,(R u112 (R u78 Z2387 78) 112),Z5384⟩,⟨⟨(R u78 Z714 78),Z7156,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z7710,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,(R u119 Z2823 119),Z5716⟩,⟨⟨Z1101,(R Z7301 u116 116),Z1101,Z1101⟩,(R u119 Z2017 119),(R (R (R Z3130 u53 53) u57 57) u189 189),Z6719⟩,⟨⟨Z1327,Z7450,Z1327,Z1327⟩,Z2214,Z3758,(R Z6855 u99 99)⟩⟩,⟨⟨⟨(R Z404 u80 80),(R Z7073 u99 99),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1512,Z7632,Z1512,Z1512⟩,(R u112 Z2433 112),Z5449⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7193 u99 99),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,(R Z7742 u116 116),Z1818,Z1818⟩,(R u113 Z2937 113),(R Z6313 u99 99)⟩,⟨⟨(R u118 Z1140 118),Z7340,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2083,(R u118 Z3189 118),(R Z6755 u99 99)⟩,⟨⟨Z1356,Z7488,Z1356,Z1356⟩,(R u48 Z2261 48),Z3878,Z6899⟩⟩,⟨⟨⟨Z531,(R Z7109 u99 99),Z531,Z531⟩,⟨(R u96 (R u78 Z1557 78) 96),(R Z7657 u99 99),(R u96 (R u78 Z1557 78) 96),(R u96 (R u78 Z1557 78) 96)⟩,(R u112 Z2484 112),Z5494⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R Z7232 u116 116),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7775 u99 99),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2991,(R Z6460 u99 99)⟩,⟨⟨(R u119 Z1190 119),(R Z7362 u99 99),(R u119 Z1190 119),(R u119 Z1190 119)⟩,Z2145,(R u48 (R u32 Z3283 32) 48),(R Z6797 u99 99)⟩,⟨⟨Z1402,Z7515,Z1402,Z1402⟩,Z2312,Z4984,Z6969⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R Z7008 u99 99),(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u96 Z1458 96),Z7566,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2347,Z5347⟩,⟨⟨Z634,(R Z7138 u99 99),Z634,Z634⟩,⟨(R u96 Z1607 96),(R Z7691 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u118 Z2774 118),Z5657⟩,⟨⟨Z1044,Z7270,Z1044,Z1044⟩,⟨(R u118 Z1962 118),(R Z7820 u116 116),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3081,(R Z6589 u99 99)⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z7414 u99 99),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,Z2184,Z3615,(R Z6833 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),(R Z7047 u116 116),(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1498,(R Z7598 u99 99),Z1498,Z1498⟩,(R u48 Z2402 48),Z5398⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R Z7162 u116 116),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7716,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5738⟩,⟨⟨Z1122,Z7310,Z1122,Z1122⟩,(R u48 Z2032 48),Z3138,Z6728⟩,⟨⟨Z1337,(R Z7458 u99 99),Z1337,Z1337⟩,Z2231,Z3762,Z6866⟩⟩,⟨⟨⟨(R (R (R (R Z480 u2 2) u9 9) u14 14) u138 138),Z7083,(R (R (R (R Z480 u2 2) u9 9) u14 14) u138 138),(R (R (R (R Z480 u2 2) u9 9) u14 14) u138 138)⟩,⟨Z1517,Z7636,Z1517,Z1517⟩,(R u112 Z2437 112),Z5463⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z7206 u99 99),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1828,Z7751,Z1828,Z1828⟩,Z2965,(R Z6367 u99 99)⟩,⟨⟨Z1151,Z7345,Z1151,Z1151⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z3235 u55 55),Z6768⟩,⟨⟨Z1372,Z7494,Z1372,Z1372⟩,(R u112 Z2275 112),Z3885,(R Z6926 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z7115,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 (R u78 Z1561 78) 96),(R Z7661 u116 116),(R u96 (R u78 Z1561 78) 96),(R u96 (R u78 Z1561 78) 96)⟩,(R u118 (R u113 Z2553 113) 118),Z5588⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z7241,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7781 u99 99),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2998,(R Z6497 u99 99)⟩,⟨⟨(R u32 Z1206 32),(R Z7368 u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2158,(R u112 (R u96 Z3310 96) 112),Z6804⟩,⟨⟨(R u32 Z1414 32),Z7524,(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2317,Z4995,(R Z6976 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z6989,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1426 32),(R (R Z7533 u99 99) u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2333,Z5011⟩,⟨⟨(R Z561 u73 73),Z7121,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1579 32),Z7670,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2558 113),Z5611⟩,⟨⟨Z993,(R Z7251 u116 116),Z993,Z993⟩,⟨Z1931,(R Z7795 u99 99),Z1931,Z1931⟩,Z3029,Z6541⟩,⟨⟨(R u96 Z1236 96),(R Z7385 u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2166,Z3433,Z6819⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u14 14) u134 134),Z7019,(R (R (R (R Z269 u2 2) u5 5) u14 14) u134 134),(R (R (R (R Z269 u2 2) u5 5) u14 14) u134 134)⟩,⟨Z1476,Z7576,Z1476,Z1476⟩,(R u48 Z2362 48),Z5363⟩,⟨⟨(R u78 Z654 78),Z7145,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u96 Z1644 96),(R (R Z7699 u99 99) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 (R Z2781 u117 117) 118),Z5671⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z7281 u116 116),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1981,Z7832,Z1981,Z1981⟩,(R Z3103 u116 116),(R Z6599 u99 99)⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z7435 u99 99),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2189,Z3656,(R Z6842 u116 116)⟩⟩,⟨⟨⟨(R u67 Z344 67),Z7054,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1504,(R Z7606 u116 116),Z1504,Z1504⟩,(R u48 Z2408 48),Z5433⟩,⟨⟨Z766,(R Z7179 u99 99),Z766,Z766⟩,⟨(R (R Z1761 u66 66) u97 97),Z7732,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u113 Z2924 113),Z5997⟩,⟨⟨(R u118 Z1130 118),Z7319,(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R u112 Z2064 112),(R Z3153 u117 117),Z6740⟩,⟨⟨Z1342,(R Z7468 u116 116),Z1342,Z1342⟩,Z2242,Z3830,Z6881⟩⟩,⟨⟨⟨Z501,(R Z7089 u116 116),Z501,Z501⟩,⟨(R u32 Z1530 32),Z7645,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2473 112),Z5474⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z7220,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1867 u99 99) u116 116),Z7766,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,Z2975,(R Z6415 u99 99)⟩,⟨⟨(R u119 Z1178 119),Z7352,(R u119 Z1178 119),(R u119 Z1178 119)⟩,(R (R Z2135 u73 73) u97 97),Z3253,Z6779⟩,⟨⟨Z1388,(R Z7503 u99 99),Z1388,Z1388⟩,(R u112 Z2286 112),Z4954,(R Z6950 u99 99)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6998,Z141,Z141⟩,⟨(R u96 Z1444 96),(R Z7540 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2339,Z5230⟩,⟨⟨Z590,(R Z7128 u99 99),Z590,Z590⟩,⟨(R u96 Z1600 96),(R Z7677 u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u51 (R u49 Z2589 49) 51),Z5637⟩,⟨⟨Z1016,(R Z7258 u99 99),Z1016,Z1016⟩,⟨Z1954,Z7801,Z1954,Z1954⟩,(R Z3047 u115 115),Z6567⟩,⟨⟨(R u96 Z1244 96),Z7397,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2171,Z3512,(R Z6823 u116 116)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z7026 u116 116),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1482,Z7586,Z1482,Z1482⟩,(R u112 (R u78 Z2378 78) 112),Z5381⟩,⟨⟨(R u78 Z705 78),Z7151,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u96 Z1649 96),Z7705,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u118 (R Z2785 u117 117) 118),Z5697⟩,⟨⟨Z1095,Z7292,Z1095,Z1095⟩,(R Z2002 u55 55),Z3121,(R Z6668 u116 116)⟩,⟨⟨Z1315,Z7443,Z1315,Z1315⟩,Z2204,Z3710,(R (R Z6850 u99 99) u116 116)⟩⟩,⟨⟨⟨Z354,Z7065,Z354,Z354⟩,⟨Z1509,(R Z7620 u116 116),Z1509,Z1509⟩,(R u112 Z2430 112),Z5444⟩,⟨⟨(R Z775 u80 80),Z7186,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u51 Z1773 51),(R Z7738 u99 99),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u113 Z2933 113),Z6193⟩,⟨⟨(R u118 Z1137 118),Z7335,(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u112 Z2073 112),Z3158,Z6746⟩,⟨⟨Z1350,(R Z7478 u116 116),Z1350,Z1350⟩,(R u48 Z2253 48),Z3864,(R Z6892 u99 99)⟩⟩,⟨⟨⟨Z518,(R Z7098 u99 99),Z518,Z518⟩,⟨(R u96 (R u78 Z1548 78) 96),(R Z7652 u99 99),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,(R u112 Z2478 112),Z5488⟩,⟨⟨(R u51 Z943 51),Z7228,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1873,(R (R Z7770 u99 99) u116 116),Z1873,Z1873⟩,Z2987,(R Z6428 u116 116)⟩,⟨⟨Z1186,Z7359,Z1186,Z1186⟩,Z2141,Z3260,Z6790⟩,⟨⟨Z1399,Z7511,Z1399,Z1399⟩,Z2302,Z4980,(R Z6962 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),(R (R Z7003 u99 99) u116 116),(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u96 Z1451 96),Z7550,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2344,Z5331⟩,⟨⟨(R Z616 u80 80),Z7135,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 Z1604 96),(R Z7688 u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2648,Z5653⟩,⟨⟨(R Z1040 u116 116),(R Z7264 u99 99),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u118 Z1958 118),Z7815,(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3052,(R (R Z6577 u99 99) u116 116)⟩,⟨⟨Z1255,(R Z7405 u116 116),Z1255,Z1255⟩,Z2179,Z3579,(R Z6830 u99 99)⟩⟩,⟨⟨⟨Z309,(R Z7044 u99 99),Z309,Z309⟩,⟨Z1486,Z7594,Z1486,Z1486⟩,(R u112 Z2388 112),Z5385⟩,⟨⟨(R u78 Z715 78),Z7157,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1712,Z7711,Z1712,Z1712⟩,(R u119 Z2833 119),Z5719⟩,⟨⟨Z1107,Z7304,Z1107,Z1107⟩,Z2018,(R (R (R Z3131 u53 53) u57 57) u189 189),Z6720⟩,⟨⟨Z1328,(R Z7453 u99 99),Z1328,Z1328⟩,Z2218,Z3759,Z6860⟩⟩,⟨⟨⟨(R Z405 u80 80),Z7075,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1513,Z7633,Z1513,Z1513⟩,(R u112 Z2434 112),Z5453⟩,⟨⟨Z883,Z7199,Z883,Z883⟩,⟨Z1820,Z7745,Z1820,Z1820⟩,(R u113 Z2939 113),Z6357⟩,⟨⟨(R u118 Z1141 118),Z7341,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2084,(R u118 Z3193 118),(R Z6758 u116 116)⟩,⟨⟨Z1359,Z7490,Z1359,Z1359⟩,(R u112 Z2269 112),Z3880,Z6900⟩⟩,⟨⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z7110,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1558 96),(R Z7658 u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 (R Z2487 u80 80) 112),Z5498⟩,⟨⟨Z967,Z7235,Z967,Z967⟩,⟨Z1899,(R (R Z7776 u99 99) u116 116),Z1899,Z1899⟩,Z2992,Z6467⟩,⟨⟨(R u119 Z1192 119),(R Z7363 u99 99),(R u119 Z1192 119),(R u119 Z1192 119)⟩,Z2146,(R u112 (R u96 Z3300 96) 112),Z6798⟩,⟨⟨Z1404,(R Z7516 u116 116),Z1404,Z1404⟩,Z2313,Z4985,Z6972⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),(R Z7010 u116 116),(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1466,Z7568,Z1466,Z1466⟩,(R u48 Z2349 48),Z5351⟩,⟨⟨(R (R (R (R Z639 u5 5) u9 9) u14 14) u141 141),(R (R Z7139 u99 99) u116 116),(R (R (R (R Z639 u5 5) u9 9) u14 14) u141 141),(R (R (R (R Z639 u5 5) u9 9) u14 14) u141 141)⟩,⟨(R u96 Z1608 96),Z7694,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u118 Z2775 118),Z5658⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R Z7272 u116 116),(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R u118 Z1967 118),(R Z7821 u116 116),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3088,(R Z6591 u99 99)⟩,⟨⟨Z1284,(R Z7417 u116 116),Z1284,Z1284⟩,Z2185,Z3616,Z6836⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z7050,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1499,(R (R Z7599 u99 99) u116 116),Z1499,Z1499⟩,(R u48 Z2403 48),Z5402⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z7170,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7717,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5742⟩,⟨⟨Z1124,(R Z7311 u99 99),Z1124,Z1124⟩,(R u48 Z2035 48),Z3141,Z6734⟩,⟨⟨Z1338,(R Z7459 u99 99),Z1338,Z1338⟩,(R Z2237 u99 99),Z3764,Z6867⟩⟩,⟨⟨⟨(R (R (R (R Z481 u2 2) u9 9) u14 14) u138 138),Z7085,(R (R (R (R Z481 u2 2) u9 9) u14 14) u138 138),(R (R (R (R Z481 u2 2) u9 9) u14 14) u138 138)⟩,⟨Z1518,(R Z7637 u116 116),Z1518,Z1518⟩,(R u48 Z2464 48),Z5466⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z7208,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1831,Z7752,Z1831,Z1831⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z6369⟩,⟨⟨Z1160,Z7346,Z1160,Z1160⟩,Z2110,(R Z3236 u55 55),Z6769⟩,⟨⟨Z1374,(R Z7495 u116 116),Z1374,Z1374⟩,(R u112 Z2279 112),Z3886,Z6929⟩⟩,⟨⟨⟨Z548,Z7116,Z548,Z548⟩,⟨(R u32 Z1573 32),Z7664,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u118 (R u113 Z2554 113) 118),Z5597⟩,⟨⟨Z989,(R Z7242 u116 116),Z989,Z989⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7784 u99 99) u116 116),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2999,(R Z6499 u99 99)⟩,⟨⟨(R u32 Z1212 32),(R Z7369 u99 99),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2159,Z3333,Z6805⟩,⟨⟨(R u32 Z1418 32),(R Z7525 u116 116),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2326,Z4996,Z6982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21531 ok21531)
