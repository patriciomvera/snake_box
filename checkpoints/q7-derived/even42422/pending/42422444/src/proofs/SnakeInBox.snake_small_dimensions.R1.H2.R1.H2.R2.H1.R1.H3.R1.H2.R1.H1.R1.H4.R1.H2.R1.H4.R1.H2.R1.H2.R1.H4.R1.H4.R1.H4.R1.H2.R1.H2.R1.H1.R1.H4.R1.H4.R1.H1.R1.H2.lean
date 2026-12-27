import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s29743 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3277179) (lf 1106053) (lf 1106053)) (node (lf 12684992683) (lf 8855401035659521736776) (lf 12684992683) (lf 12684992683)) (node (lf 121509793849541) (lf 9224119709167897591816) (lf 121509793849541) (lf 121509793849541)) (node (lf 139653413453998) (lf 9002920925262728740900) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 1207006484530069517) (lf 6641530507245635469328) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1482917) (lf 882794047046451212) (lf 1482917) (lf 1482917)) (node (lf 120410953392339) (lf 7453376395475658784780) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827377979451) (lf 9076743951245441122378) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252833928) (lf 6862900449926877265948) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341815) (lf 141298653020186) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 9224281842053018107918) (lf 50033349713947) (lf 50033349713947)) (lf 3211529)) (node (node (lf 1368103) (lf 9371783751342576058408) (lf 1368103) (lf 1368103)) (node (lf 1468220762757857351) (lf 1157562556476244038) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 882795691481792538) (lf 1810641) (lf 1810641)) (lf 3162439))) (node (node (node (lf 13221798021) (lf 878287698908119056) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 9372081009808703979598) (lf 11879702699) (lf 11879702699)) (node (lf 52232104534031) (lf 9224281838754483224584) (lf 52232104534031) (lf 52232104534031)) (node (lf 64329148440629) (lf 7748515307749944885286) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7526974222789667537028) (lf 7822131135164449013776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107989974287311014) (lf 738678859104550926) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206611) (lf 93468018163726) (lf 134705007206611) (lf 134705007206611)) (lf 139105067032763)) (node (node (lf 10330573028833030774792) (lf 9150566931048665137180) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819226783) (lf 765702107411333156) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 16778215450) (lf 6241869909) (lf 6241869909)) (lf 3408153)) (node (node (lf 2751782921) (lf 8855419032465845207080) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 630578716367486984) (lf 1646665) (lf 1646665)) (node (lf 1876165) (lf 945849385739436058) (lf 1876165) (lf 1876165)) (lf 3277139))) (node (node (node (lf 110510650499207) (lf 878296495940796446) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583703087) (lf 9298276037806919712880) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 115458116829196) (lf 13893165199) (lf 13893165199)) (node (lf 1135043461982617780) (lf 9002893906963499352106) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 113809185431691) (lf 5829873772398985314328) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416524441) (lf 11006148641) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822150) (lf 1107963581577773070) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 16980549853)) (node (node (lf 12684861581) (lf 7379508364282998194206) (lf 12684861581) (lf 12684861581)) (node (lf 1548449) (lf 882796790993436705) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 135251071254566) (lf 6376087583) (lf 6376087583)) (lf 3326247)) (node (node (lf 828759099802157192) (lf 9150666023434607001652) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 972891882211819716) (lf 9127018504) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 197920146980904) (lf 1098993765584617498) (lf 197920146980904) (lf 197920146980904)) (lf 3162467))) (node (node (node (lf 7379454317793297612932) (lf 5756068777307456864272) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174686353) (lf 1157532865501102088) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 9224110704167666089996) (lf 16174948557) (lf 16174948557)) (node (lf 136905775308983) (lf 7748542345840383574084) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7600842271574514024582) (lf 6641539518842936737816) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094124061) (lf 17248632906) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 9076545759876487626766) (lf 8120901705) (lf 8120901705)) (lf 1056881)) (node (node (lf 1319071) (lf 9150566932148176764958) (lf 1319071) (lf 1319071)) (node (lf 1459212463857270853) (lf 1157560355573907498) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 115462009143366) (lf 778333) (lf 778333)) (lf 3473717)) (node (node (lf 1417261) (lf 8855419042361449857082) (lf 1417261) (lf 1417261)) (node (lf 120410282221707) (lf 1107960283042889736) (lf 120410282221707) (lf 120410282221707)) (node (lf 138554573095084) (lf 7748398213060121411620) (lf 138554573095084) (lf 138554573095084)) (lf 3506545)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 11879686285) (lf 9150666034429723279432) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849485) (lf 9076563770976462258184) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974449) (lf 9076743930354720194596) (lf 1974449) (lf 1974449))) (node (node (lf 95118293049483) (lf 7600761199080276983824) (lf 95118293049483) (lf 95118293049483)) (node (lf 16443187381) (lf 945832893064945676) (lf 16443187381) (lf 16443187381)) (node (lf 119861130453186) (lf 9224263826554996965388) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727732002875) (lf 9224480033421971603530) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 12147957893) (lf 7895918118056491204636) (lf 12147957893) (lf 12147957893)) (node (lf 4228309039) (lf 141300532297754) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 9076897040647423164430) (lf 138003542139091) (lf 138003542139091)) (lf 3195149)) (node (node (lf 100617059377319) (lf 8043681228427855724584) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 1126010965704917025) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 1098968476816801818) (lf 2105561) (lf 2105561)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 878300893047848976) (lf 11208351879) (lf 11208351879)) (node (lf 105015105904807) (lf 9372062998708729348180) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300615) (lf 9224470989938833129480) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 7748524314949199642662) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7527046286980976582788) (lf 7379454313390888255504) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825639449) (lf 882783596853862414) (lf 3825639449) (lf 3825639449)) (node (lf 16443416787) (lf 115458251046926) (lf 16443416787) (lf 16443416787)) (lf 1144052860663316666)) (node (node (lf 2080612379) (lf 9372080982320913285148) (lf 2080612379) (lf 2080612379)) (node (lf 516129) (lf 1157532867380150308) (lf 516129) (lf 516129)) (node (lf 6241755165) (lf 108862657576996) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 89462576903014139050622984) (lf 9298239969427482083368) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5973286983) (lf 7453115184498247565320) (lf 5973286983) (lf 5973286983)) (node (lf 15369543845) (lf 891820483057057818) (lf 15369543845) (lf 15369543845)) (lf 3490133))) (node (node (node (lf 84122371432581) (lf 954870333990141982) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288670225) (lf 88520082333708) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 738667307118837772) (lf 5436465225) (lf 5436465225)) (node (lf 66528440377399) (lf 9076689890457726533674) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 113810124972175) (lf 6641530511643681980440) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638576050203) (lf 11408850977) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631495) (lf 7231862345302922264590) (lf 122609976631495) (lf 122609976631495)) (lf 115457138711704186634616894)) (node (node (lf 34636696870927) (lf 8043600158137004769310) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105529) (lf 1157540564095877158) (lf 2105529) (lf 2105529)) (node (lf 6375989279) (lf 111062083518506) (lf 6375989279) (lf 6375989279)) (lf 3195179)) (node (node (lf 1342104577880981547) (lf 9371846809433940754486) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 972891882211819656) (lf 107761266884616) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8255266859) (lf 1126034055449444378) (lf 8255266859) (lf 8255266859)) (lf 3309923))) (node (node (node (lf 11476770955) (lf 6420151563962208682000) (lf 11476770955) (lf 11476770955)) (node (lf 1523892) (lf 909815644542287880) (lf 1523892) (lf 1523892)) (node (lf 16174948497) (lf 9002758782482003574796) (lf 16174948497) (lf 16174948497)) (node (lf 1117028512710705334) (lf 9224317900536851087428) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 82209907429036952849072140) (lf 7600770210677578252312) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107757) (lf 17248698450) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 7748398200965493506062) (lf 14564384969) (lf 14564384969)) (lf 2105585)) (node (node (lf 1351717) (lf 9372080983420424912926) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1157540566109143108) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 115462277578826) (lf 761937) (lf 761937)) (lf 3375425)) (node (node (lf 26941055082509) (lf 9150666026733141884986) (lf 26941055082509) (lf 26941055082509)) (node (lf 981896882577490058) (lf 7231862342004387381256) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114734823) (lf 7305793448880598712356) (lf 17114734823) (lf 17114734823)) (lf 3277173)))) (node (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (node (lf 12684992653) (lf 9372062992111659581512) (lf 12684992653) (lf 12684992653)) (node (lf 14832738501) (lf 9224254817156718952456) (lf 14832738501) (lf 14832738501)) (node (lf 8255348851) (lf 9224480012531250675748) (lf 8255348851) (lf 8255348851))) (node (node (lf 95117487743109) (lf 9371648630159615164432) (lf 95117487743109) (lf 95117487743109)) (node (lf 1396180759832100919) (lf 1157560353560641548) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 64327672045637) (lf 9076743917160580661260) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827243630683) (lf 9224480056511715786868) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 98966516727940) (lf 9371657643955939688476) (lf 98966516727940) (lf 98966516727940)) (node (lf 8523341855) (lf 141301337702426) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 11140382746) (lf 138003676356811) (lf 138003676356811)) (lf 3211535)) (node (node (lf 819750800968704134) (lf 9371846801737359360040) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127008023109831) (lf 1108000965712068690) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445732885817342951584) (lf 882796790993436698) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244363))) (node (node (node (lf 1122313) (lf 981891930814890000) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 9372062999808240975958) (lf 12819226795) (lf 12819226795)) (node (lf 14027448463) (lf 7748272099076415275020) (lf 14027448463) (lf 14027448463)) (node (lf 139104933028053) (lf 9224281855247157641254) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 43433863553039) (lf 9297996761853464100880) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 945833992576573454) (lf 8120639513) (lf 8120639513)) (node (lf 16443416773) (lf 738668406630465550) (lf 16443416773) (lf 16443416773)) (lf 2072701)) (node (node (lf 50031738724379) (lf 8043537107742221467678) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 1157536165915082788) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 135250937036836) (lf 16980353243) (lf 16980353243)) (lf 3227941)) (node (node (lf 97318121824393) (lf 9372080988917983051816) (lf 97318121824393) (lf 97318121824393)) (node (lf 4899512329) (lf 78074452492296) (lf 4899512329) (lf 4899512329)) (node (lf 16577781959) (lf 1107993268392067098) (lf 16577781959) (lf 16577781959)) (lf 3539287))) (node (node (node (lf 110512261111941) (lf 981891933230809140) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702697) (lf 10805641224) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 945832893064888332) (lf 5436448785) (lf 5436448785)) (node (lf 69826975260727) (lf 9076707904856236048426) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 113811198697611) (lf 7895909108658213191704) (lf 113811198697611) (lf 113811198697611)) (node (lf 16845873339) (lf 13153894433) (lf 16845873339) (lf 16845873339)) (node (lf 999917878962176198) (lf 9002749776382260445198) (lf 999917878962176198) (lf 999917878962176198)) (lf 17114816735)) (node (node (lf 122058542678175) (lf 8043681222930297585694) (lf 122058542678175) (lf 122058542678175)) (node (lf 9445588753034933305504) (lf 1157562554328760358) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587355) (lf 137450362978346) (lf 17114587355) (lf 17114587355)) (lf 3391789)) (node (node (lf 102816082665643) (lf 9150666024534118629430) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829174317131) (lf 134149546344456) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175112365) (lf 7305658340891777351716) (lf 16175112365) (lf 16175112365)) (lf 3260777))) (node (node (node (lf 13624500363) (lf 7600743184681767469072) (lf 13624500363) (lf 13624500363)) (node (lf 1387172460931514421) (lf 1098966828892192776) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5839167571) (lf 7305676342096147333132) (lf 5839167571) (lf 5839167571)) (node (lf 1153058410315284696) (lf 7748542346939895201862) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 97316511015049) (lf 9297870665461944008728) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107357) (lf 16778215457) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 7748515294555805351950) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 160532187643941) (lf 8855256902879259574312) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747289221) (lf 909835981346619425) (lf 117111747289221) (lf 117111747289221)) (node (lf 663585) (lf 134154512400466) (lf 663585) (lf 663585)) (lf 3506497)) (node (node (lf 11068316686594672508940) (lf 9372062984415078187066) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 51132458688581) (lf 9002749773083725561864) (lf 51132458688581) (lf 51132458688581)) (node (lf 17114734767) (lf 9076680879959936892964) (lf 17114734767) (lf 17114734767)) (lf 3252619)))) (node (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 9372062994310682837068) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 9224263824355973709832) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 9076563787469136674854) (lf 8255332435) (lf 8255332435))) (node (node (lf 112711552868493) (lf 6641539514444890226704) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292327) (lf 17248141326) (lf 12819292327) (lf 12819292327)) (node (lf 119311307530437) (lf 9224479999337111142412) (lf 119311307530437) (lf 119311307530437)) (lf 114248065300118170422165562)) (node (node (lf 116560313417860) (lf 9371783744745506291740) (lf 116560313417860) (lf 116560313417860)) (node (lf 17114325179) (lf 141303753916442) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967399051466) (lf 13556596762) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3440913)) (node (node (lf 1035927981531652230) (lf 8043744278822639026216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7896134315035445444742) (lf 1126034055449444385) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876163) (lf 1107976775717404698) (lf 1876163) (lf 1876163)) (lf 3490125))) (node (node (node (lf 1188989886728896521) (lf 900827138327379996) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11745419407) (lf 9372026973210245202010) (lf 11745419407) (lf 11745419407)) (node (lf 14966972619) (lf 93467883945996) (lf 14966972619) (lf 14966972619)) (node (lf 139104664461493) (lf 9224471006431507546150) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1216014783430656015) (lf 9150485859658302554128) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622839) (lf 1125988427059118094) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003847) (lf 891790796242763790) (lf 65426781003847) (lf 65426781003847)) (lf 14020102025498824769596)) (node (node (lf 6107389979) (lf 7822194193255813709854) (lf 6107389979) (lf 6107389979)) (node (lf 1564833) (lf 1157560355171254308) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 108862791794726) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 828759099802173604) (lf 9150485876150976970798) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912455614601) (lf 7453124191697502322696) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121098281) (lf 1098987168514752538) (lf 8121098281) (lf 8121098281)) (lf 3473761))) (node (node (node (lf 110512261243017) (lf 1144024269602144328) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686289) (lf 1157515273314795528) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 7305649320498383061004) (lf 14027448521) (lf 14027448521)) (node (lf 13798732086666477846582) (lf 9076897056040585953322) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 7600770206283894702214) (lf 9371648634557661675544) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 138001528610987) (lf 17248600134) (lf 138001528610987) (lf 138001528610987)) (node (lf 1108007568553951430) (lf 7305658328797149446158) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105473)) (node (node (lf 270367) (lf 8043708244528061857822) (lf 270367) (lf 270367)) (node (lf 1728707) (lf 1157536166317735978) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 134153572876356) (lf 14967038111) (lf 14967038111)) (lf 3457327)) (node (node (lf 102266259734699) (lf 9150485882748046737466) (lf 102266259734699) (lf 102266259734699)) (node (lf 1486246157188956235) (lf 765686706262458376) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16980418733) (lf 9076545771971115532324) (lf 16980418733) (lf 16980418733)) (lf 3375473))) (node (node (node (lf 42333143965709) (lf 9297843639466133225488) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443187381) (lf 9395511308) (lf 16443187381) (lf 16443187381)) (node (lf 6107619411) (lf 7748515293456293724172) (lf 6107619411) (lf 6107619411)) (node (lf 2056315) (lf 9076743949046417866822) (lf 2056315) (lf 2056315))) (node (node (lf 114910844559501) (lf 9372026936926361485336) (lf 114910844559501) (lf 114910844559501)) (node (lf 16980091061) (lf 90170758299674) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 9224263827654508593166) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 810742502202318980) (lf 8043618178033072422952) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8412670170696942895236) (lf 1157540566243360838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827025) (lf 137455329034356) (lf 1827025) (lf 1827025)) (lf 3195205)) (node (node (lf 103915460059301) (lf 8855365006862502707272) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249052440094493458444) (lf 7305658325498614562824) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139654084739278) (lf 9002902910864219226148) (lf 139654084739278) (lf 139654084739278)) (lf 3449251))))) (node (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 11611234445) (lf 9150548940839411433544) (lf 11611234445) (lf 11611234445)) (node (lf 13758980293) (lf 7305676339897124077576) (lf 13758980293) (lf 13758980293)) (node (lf 1974385) (lf 9076707901557701165092) (lf 1974385) (lf 1974385))) (node (node (lf 1207006484530167821) (lf 6715317483540607893520) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16443154597) (lf 1157532865769537548) (lf 16443154597) (lf 16443154597)) (node (lf 981902380739748034) (lf 7748524300655548481548) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727732068443) (lf 9224317903835385970762) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 679963) (lf 7379409283991684235292) (lf 679963) (lf 679963)) (node (lf 4228341807) (lf 141300398063642) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694811) (lf 9002956941965119864846) (lf 67626072694811) (lf 67626072694811)) (lf 3293449)) (node (node (lf 161631296618535) (lf 7527172394363048755240) (lf 161631296618535) (lf 161631296618535)) (node (lf 179225630408775) (lf 1157540566511796298) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105565) (lf 891802890870751258) (lf 2105565) (lf 2105565)) (lf 3211591))) (node (node (node (lf 9597689991) (lf 878288798419763216) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 9150548947436481200212) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 9076743914961557405704) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727597867093) (lf 9002893904764476096550) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7527046280383705464964) (lf 8043492064049366286352) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825655861) (lf 738668412871671822) (lf 3825655861) (lf 3825655861)) (node (lf 14832804051) (lf 107761669537806) (lf 14832804051) (lf 14832804051)) (lf 140204578660539)) (node (node (lf 12416393353) (lf 9298140883638609985564) (lf 12416393353) (lf 12416393353)) (node (lf 17114325167) (lf 1157518573728776228) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 91270471270436) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 3288670245) (lf 9150566937645734903848) (lf 3288670245) (lf 3288670245)) (node (lf 48933166964805) (lf 6124949611188743929864) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876133) (lf 1098971775351734298) (lf 1876133) (lf 1876133)) (lf 3293523))) (node (node (node (lf 92919001325703) (lf 878300893987373086) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288703017) (lf 9372063014101892137072) (lf 3288703017) (lf 3288703017)) (node (lf 14966972559) (lf 134149814779916) (lf 14966972559) (lf 14966972559)) (node (lf 1117027413064843444) (lf 9224254835848416624682) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 96216999387271) (lf 6198808653873847435288) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622825) (lf 11007172644) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748167) (lf 1125977980355690510) (lf 119311441748167) (lf 119311441748167)) (lf 16980549821)) (node (node (lf 14832345229) (lf 7527082316872943042590) (lf 14832345229) (lf 14832345229)) (node (lf 2105533) (lf 1157532867514368038) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 137450094542886) (lf 6376054863) (lf 6376054863)) (lf 3408169)) (node (node (lf 1400875) (lf 9372026952319524274228) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 90169080578056) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 197919609782312) (lf 1108000964973576218) (lf 197919609782312) (lf 197919609782312)) (lf 3195235))) (node (node (node (lf 7379454317793767399558) (lf 5829855753602429288464) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12550856885) (lf 891801246032773128) (lf 12550856885) (lf 12550856885)) (node (lf 14027432081) (lf 7231871351402665394188) (lf 14027432081) (lf 14027432081)) (node (lf 140204310192311) (lf 9224281871739832057924) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1187857) (lf 6862900447727854010392) (lf 1187857) (lf 1187857)) (node (lf 4094074925) (lf 14093533217) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 9224119712466432475150) (lf 5973286937) (lf 5973286937)) (lf 2105599)) (node (node (lf 1319069) (lf 9298140884738121613342) (lf 1319069) (lf 1319069)) (node (lf 178125984563269) (lf 1157562554597195818) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 134153707094086) (lf 778329) (lf 778329)) (lf 3506485)) (node (node (lf 26941055131685) (lf 9150566947541339553850) (lf 26941055131685) (lf 26941055131685)) (node (lf 981897982156300482) (lf 1125974681820807176) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131956697825452) (lf 9002776810074652622884) (lf 131956697825452) (lf 131956697825452)) (lf 3539313)))) (node (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 9298239987019668127816) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980237) (lf 9224137723566407106568) (lf 13758980237) (lf 13758980237)) (node (lf 16174948529) (lf 9224317882944665042980) (lf 16174948529) (lf 16174948529))) (node (node (lf 112710479093899) (lf 7822122127965194256400) (lf 112710479093899) (lf 112710479093899)) (node (lf 12685058213) (lf 945832896219463692) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 7748542315054057996300) (lf 1744981) (lf 1744981)) (node (lf 68727731871803) (lf 9076897078030818508882) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14295670937) (lf 8043492070646436053020) (lf 14295670937) (lf 14295670937)) (node (lf 4228309023) (lf 141300800765978) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 9224470993237368012814) (lf 138003542139083) (lf 138003542139083)) (lf 3244301)) (node (node (lf 96218610196615) (lf 8855337967672552390696) (lf 96218610196615) (lf 96218610196615)) (node (lf 113812943986823) (lf 1157562556744679498) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777825) (lf 1107975676205760538) (lf 1777825) (lf 1777825)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 900827137522073616) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 9150566962934502342742) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448523) (lf 9224479997138087886856) (lf 14027448523) (lf 14027448523)) (node (lf 13724936103172250681428) (lf 9076689888258703278118) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1171471) (lf 8043555114444149587984) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 891801246435426318) (lf 8120639541) (lf 8120639541)) (node (lf 14564368581) (lf 134149948997646) (lf 14564368581) (lf 14564368581)) (lf 1144052860663316666)) (node (node (lf 32437673631771) (lf 7379454321087469649950) (lf 32437673631771) (lf 32437673631771)) (node (lf 499745) (lf 891802896977936420) (lf 499745) (lf 499745)) (node (lf 8389369885) (lf 111061680865316) (lf 8389369885) (lf 8389369885)) (lf 3522847)) (node (node (lf 97318121824421) (lf 9372026945722454507560) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528713) (lf 7748263089678137262088) (lf 4899528713) (lf 4899528713)) (node (lf 2023655) (lf 909834881834975258) (lf 2023655) (lf 2023655)) (lf 3359063))) (node (node (node (lf 92918464454789) (lf 981891931754414110) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703081) (lf 1319041) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 747674506507796492) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511255) (lf 9224263843047671382058) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 113811198713999) (lf 6862891440528599253016) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624193450011) (lf 11409825834) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804653068499) (lf 7305649321597894688782) (lf 135804653068499) (lf 135804653068499)) (lf 14093889002893577273406)) (node (node (lf 52228882915343) (lf 8043618172535514284062) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 1098969576328445985) (lf 1450145) (lf 1450145)) (node (lf 8523603999) (lf 115460130095146) (lf 8523603999) (lf 8523603999)) (lf 3244331)) (node (node (lf 1342130966160048171) (lf 9150539923744552026166) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 972891882211803272) (lf 108860778528776) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7181262891) (lf 1126035154961088538) (lf 7181262891) (lf 7181262891)) (lf 3342691))) (node (node (node (lf 13624254603) (lf 6641512492847125954576) (lf 13624254603) (lf 13624254603)) (node (lf 1523894) (lf 909801900177178632) (lf 1523894) (lf 1523894)) (node (lf 1728595) (lf 9076545758776975998988) (lf 1728595) (lf 1728595)) (node (lf 1144050110474928310) (lf 9076897070334237114436) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 82209907429036952849072136) (lf 8043492068447412797464) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107741) (lf 16375881844) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 9002776797980024717326) (lf 16711885015) (lf 16711885015)) (lf 3219847)) (node (node (lf 29140078370853) (lf 7379481348182792060968) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 1157559257807093828) (lf 125907840344261) (lf 125907840344261)) (node (lf 761889) (lf 134153975529546) (lf 761889) (lf 761889)) (lf 3408193)) (node (node (lf 33538124849165) (lf 9298239979323086733370) (lf 33538124849165) (lf 33538124849165)) (node (lf 981897982089117834) (lf 7305649318299359805448) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175128783) (lf 7453367401470543560740) (lf 16175128783) (lf 16175128783)) (lf 3309941)))) (node (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 9372081006510169096264) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758931085) (lf 7453376393276635529224) (lf 13758931085) (lf 13758931085)) (node (lf 7852679251) (lf 7231889380094826070054) (lf 7852679251) (lf 7852679251))) (node (node (lf 112709673787525) (lf 6198817656675055681552) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639143) (lf 1125976880844120076) (lf 12416639143) (lf 12416639143)) (node (lf 12544200349672429731908) (lf 9224317869750525509644) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 69827243630651)) (node (node (lf 116558702772356) (lf 7379454319987958022172) (lf 116558702772356) (lf 116558702772356)) (node (lf 12819325111) (lf 134148203487258) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 11408850970) (lf 138003407855819) (lf 138003407855819)) (lf 3244303)) (node (node (lf 1035927981531660455) (lf 8855364989270316662824) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 118211393151111) (lf 1157560358258262098) (lf 118211393151111) (lf 118211393151111)) (node (lf 942187) (lf 891803990382395418) (lf 942187) (lf 942187)) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 878287699444989976) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452175) (lf 9372081014206750490710) (lf 11745452175) (lf 11745452175)) (node (lf 122609439695047) (lf 9395453964) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104933028021) (lf 9076743931454231822374) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 43433863667727) (lf 9371783738148436525072) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639157) (lf 945833995731091470) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 747675606019424270) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727731888189)) (node (node (lf 3959676955) (lf 6862963501421172195358) (lf 3959676955) (lf 3959676955)) (node (lf 1564861) (lf 945846087204503585) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 137449960325156) (lf 14832853149) (lf 14832853149)) (lf 3260709)) (node (node (lf 101716168335497) (lf 9372026947921477763116) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614661) (lf 6051171642093026263048) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1126007667169984538) (lf 16577781927) (lf 16577781927)) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 1144021519950659638) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702673) (lf 88519813054472) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 1098955282677186572) (lf 5436416017) (lf 5436416017)) (node (lf 65428660084791) (lf 9002956957358282653738) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 113810124955783) (lf 8043483061248158040088) (lf 113810124955783) (lf 113810124955783)) (node (lf 138001394393259) (lf 13154656324) (lf 138001394393259) (lf 138001394393259)) (node (lf 1108007568621101266) (lf 9076536752677232869390) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 17114816703)) (node (node (lf 999903581619609742) (lf 9150485867354883948574) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1614019) (lf 1157532867782803498) (lf 1614019) (lf 1614019)) (node (lf 14967070879) (lf 108864805060676) (lf 14967070879) (lf 14967070879)) (lf 3440941)) (node (node (lf 96218878664843) (lf 9372026953419035902006) (lf 96218878664843) (lf 96218878664843)) (node (lf 58829979623499) (lf 137448081276936) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980517069) (lf 7453232293481722200100) (lf 16980517069) (lf 16980517069)) (lf 3309929))) (node (node (node (lf 909820592747806859) (lf 8043465042451602014224) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11363716799950966136868) (lf 1157559253780561928) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6107603027) (lf 7748398199865981878284) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812229816) (lf 9076707920249398837318) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 114908697059465) (lf 9371657641756916432920) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091067) (lf 16778535034) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 7453376396575170412558) (lf 14564368537) (lf 14564368537)) (lf 3416479)) (node (node (lf 160532187676709) (lf 9150404808059149271080) (lf 160532187676709) (lf 160532187676709)) (node (lf 8412670172896167502018) (lf 909835987185123398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106390194915959185433296928) (lf 135254024044626) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522881)) (node (node (lf 97318390292645) (lf 9372080998813587701818) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 9076536749378697986056) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174932143) (lf 9224254832549881741348) (lf 16174932143) (lf 16174932143)) (lf 3277175)))) (node (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 11142112670088899641358) (lf 9372081008709192351820) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 44535523139655) (lf 7748542312855034740744) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 9224137740059081523238) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835717) (lf 6862900443329807499280) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577454263) (lf 88520215707662) (lf 16577454263) (lf 16577454263)) (node (lf 134704738771155) (lf 9529671694) (lf 134704738771155) (lf 134704738771155)) (lf 114248139087094465260372026)) (node (node (lf 1253401) (lf 7600977378459460927516) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 141304022384666) (lf 12819292335) (lf 12819292335)) (node (lf 1126020867820241098) (lf 14093533210) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3457297)) (node (node (lf 1384489) (lf 8855401018067335692328) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 1157562559563251828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 1125991174495322138) (lf 1892547) (lf 1892547)) (lf 3457359))) (node (node (node (lf 1188989886728962057) (lf 927848736091652124) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7010555477762724118670) (lf 9298276025712291807322) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439694991) (lf 107761535320076) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104664330421) (lf 9224480013630762303526) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1216014783430770703) (lf 9371846788543219826704) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622761) (lf 1157562552718147598) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907527) (lf 909805195020681230) (lf 65427317907527) (lf 65427317907527)) (lf 16980599029)) (node (node (lf 10478164998020239958042) (lf 8043555122140730982430) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105535) (lf 1157562554194542628) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 111061815083046) (lf 14832738461) (lf 14832738461)) (lf 3211559)) (node (node (lf 792726454291169416) (lf 9372026949020989390894) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119310502125705) (lf 7748272096877392019464) (lf 119310502125705) (lf 119310502125705)) (node (lf 7583899689) (lf 1107994367903711258) (lf 7583899689) (lf 7583899689)) (lf 3490145))) (node (node (node (lf 6198790635083801870468) (lf 981902379597906006) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16174686381) (lf 747686057956655112) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 7748371178268217606156) (lf 16174948559) (lf 16174948559)) (node (lf 13798705064518622036022) (lf 9224471008630530801706) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 7600842263877932630150) (lf 6198817661073102192664) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16845856939) (lf 13556596769) (lf 16845856939) (lf 16845856939)) (node (lf 5973401685) (lf 7453232281387094294542) (lf 5973401685) (lf 5973401685)) (lf 1056895)) (node (node (lf 270365) (lf 8043735266125826129950) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 945849388893880362) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 135253084520516) (lf 17114587343) (lf 17114587343)) (lf 3506479)) (node (node (lf 95669055742090) (lf 9298059835337991585850) (lf 95669055742090) (lf 95669055742090)) (node (lf 1486246157188972619) (lf 882780298318921736) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15369609389) (lf 9224119724561060380708) (lf 15369609389) (lf 15369609389)) (lf 3441009))) (node (node (node (lf 42334217707533) (lf 5829873768000938803216) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685058213) (lf 10805673996) (lf 12685058213) (lf 12685058213)) (node (lf 7718232147) (lf 9002893890470824935436) (lf 7718232147) (lf 7718232147)) (node (lf 69827377979507) (lf 9224317901636362715206) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 7674566190327676371080) (lf 9372080980121890029592) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12684992669) (lf 141298250317850) (lf 12684992669) (lf 12684992669)) (node (lf 9150562459341049888920) (lf 7748542316153569624078) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3547567)) (node (node (lf 1026915284316102788) (lf 8855274917277769089064) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670172895966150788) (lf 1157559257941311558) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105567) (lf 137455463252086) (lf 2105567) (lf 2105567)) (lf 3227973)) (node (node (lf 95119232770189) (lf 9150512912042392404040) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 7453232278088559411208) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654084739246) (lf 9076689887159191650340) (lf 139654084739246) (lf 139654084739246)) (lf 3187075))))) (node (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 8855419050058031251528) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 7453250292487068925960) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657395039200477232) (lf 9224281854147646013476) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 86321394720907) (lf 7379400270195359711248) (lf 86321394720907) (lf 86321394720907)) (node (lf 2007221) (lf 891801246301208588) (lf 2007221) (lf 2007221)) (node (lf 117661972979906) (lf 9002902897670079692812) (lf 117661972979906) (lf 117661972979906)) (node (lf 68727732068411) (lf 9076897073632771997770) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 12147990681) (lf 7526983236581629083676) (lf 12147990681) (lf 12147990681)) (node (lf 4228341791) (lf 108856349040666) (lf 4228341791) (lf 4228341791)) (node (lf 67626072629275) (lf 9076743918260092289038) (lf 67626072629275) (lf 67626072629275)) (lf 3326217)) (node (node (lf 161631833489447) (lf 7600959370658021179432) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167279687) (lf 1157559258209747018) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810593) (lf 909817289648668698) (lf 1810593) (lf 1810593)) (lf 3227975))) (node (node (node (lf 11208302727) (lf 878294295977984016) (lf 11208302727) (lf 11208302727)) (node (lf 11879702695) (lf 9150666041026793046100) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720623630) (lf 9224317867551502254088) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68727597867061) (lf 9076680881059448520742) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7527046286980976582794) (lf 8855148803294062952464) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3825655833) (lf 747686058359308302) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 108861181181966) (lf 134704470319301) (lf 134704470319301)) (lf 139654890217690)) (node (node (lf 14563877001) (lf 9371927859933582409756) (lf 14563877001) (lf 14563877001)) (node (lf 17114325151) (lf 882795691481792545) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 93469494558756) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 3825541157) (lf 9298140890235679752232) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 7231754255613330292744) (lf 4899528773) (lf 4899528773)) (node (lf 16443547845) (lf 1107978974740693018) (lf 16443547845) (lf 16443547845)) (lf 3391829))) (node (node (node (lf 110511187370119) (lf 900827138461597726) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288702993) (lf 9372081028500401651824) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 135249326424076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135041811574325428) (lf 7453376411968333201450) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 113809185431687) (lf 6346382606463792283672) (lf 113809185431687) (lf 113809185431687)) (node (lf 16711622809) (lf 11141390374) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415315) (lf 6125057700878335901710) (lf 135804250415315) (lf 135804250415315)) (lf 9445872513900345000124)) (node (node (lf 14832607389) (lf 7822230222052832739358) (lf 14832607389) (lf 14832607389)) (node (lf 1515697) (lf 909818394999078950) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 107763548586026) (lf 8523604055) (lf 8523604055)) (lf 3424553)) (node (node (lf 32438747504683) (lf 8855337975369133785142) (lf 32438747504683) (lf 32438747504683)) (node (lf 936859236700815496) (lf 91268592222216) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 197920146653224) (lf 1126015363751493658) (lf 197920146653224) (lf 197920146653224)) (lf 3228003))) (node (node (node (lf 7379454317793767399556) (lf 6198790635077291409424) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12483739828) (lf 1157533965012746248) (lf 12483739828) (lf 12483739828)) (node (lf 16174948553) (lf 7453232280287582666764) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371723990) (lf 9002956971651933814852) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 9346855575561) (lf 7379409281792660979736) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 14094180434) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 7305676343195658960910) (lf 8120901657) (lf 8120901657)) (lf 2105597)) (node (node (lf 1319065) (lf 9371927861033094037534) (lf 1319065) (lf 1319065)) (node (lf 178126521434181) (lf 1157533969039278148) (lf 178126521434181) (lf 178126521434181)) (node (lf 778273) (lf 135253218738246) (lf 778273) (lf 778273)) (lf 3522871)) (node (node (lf 33538124898341) (lf 9298140900131284402234) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043708269824413548682) (lf 6125057697579801018376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 138554572898476) (lf 9076563786369625047076) (lf 138554572898476) (lf 138554572898476)) (lf 3178869)))) (node (node (node (node (lf 106661890015364) (lf 3506557) (lf 106661890015364) (lf 106661890015364)) (node (lf 12684992677) (lf 9372026963314640552008) (lf 12684992677) (lf 12684992677)) (node (lf 14027432133) (lf 7453367386077380771848) (lf 14027432133) (lf 14027432133)) (node (lf 16174948529) (lf 9076897052742051069988) (lf 16174948529) (lf 16174948529))) (node (node (lf 112711552835723) (lf 7895909104260166680592) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 1098955282677243916) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 9224281840953506480140) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243696219) (lf 9224471030620763357266) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 14295670941) (lf 8855148809891132719132) (lf 14295670941) (lf 14295670941)) (node (lf 4228243487) (lf 115454224113690) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 9224480000436622770190) (lf 122610245066955) (lf 122610245066955)) (lf 3293453)) (node (node (lf 127004935774343) (lf 9150485872852442087464) (lf 127004935774343) (lf 127004935774343)) (node (lf 127008023060679) (lf 1157559258746617938) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105553) (lf 1125990074983677978) (lf 2105553) (lf 2105553)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 954870333050617872) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 9150666042126304673878) (lf 11745452199) (lf 11745452199)) (node (lf 114912858300559) (lf 78074720927756) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724936103172250681396) (lf 9224263840848648126502) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 25840603766799) (lf 7379481334988652527632) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 1157533965415399438) (lf 3825541145) (lf 3825541145)) (node (lf 16443449557) (lf 135249460641806) (lf 16443449557) (lf 16443449557)) (lf 138555311210682)) (node (node (lf 50029859676187) (lf 7527028273677414498334) (lf 50029859676187) (lf 50029859676187)) (node (lf 466977) (lf 1157533966891794468) (lf 466977) (lf 466977)) (node (lf 14832853205) (lf 115459727441956) (lf 14832853205) (lf 14832853205)) (lf 3178789)) (node (node (lf 101716168335525) (lf 9298275998224501112872) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436416069) (lf 9076428662987640897544) (lf 5436416069) (lf 5436416069)) (node (lf 1892551) (lf 945863679390810138) (lf 1892551) (lf 1892551)) (lf 3424599))) (node (node (node (lf 110510650499205) (lf 981891932425502760) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703057) (lf 725157614459142152) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 882782497342177292) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511223) (lf 7748542331546732412970) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 96217938911371) (lf 7379400274593406222360) (lf 96217938911371) (lf 96217938911371)) (node (lf 67623924883483) (lf 11409563690) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804116164807) (lf 7453223274187839537166) (lf 135804116164807) (lf 135804116164807)) (lf 14093889002893308837950)) (node (node (lf 10551960982613844549646) (lf 9371783745845017919518) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105521) (lf 1157559255793827878) (lf 2105521) (lf 2105521)) (node (lf 14967070935) (lf 134151828045866) (lf 14967070935) (lf 14967070935)) (lf 3309867)) (node (node (lf 1342130966965354539) (lf 8855401025763917086774) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1663051) (lf 111059801817096) (lf 1663051) (lf 1663051)) (node (lf 16980517093) (lf 6272640672762163413028) (lf 16980517093) (lf 16980517093)) (lf 3178857))) (node (node (node (lf 11476787339) (lf 6862873421732043227152) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 1157536164036034568) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 9224119711366920847372) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 9224471022924181962820) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849055752) (lf 8855148807692109463576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107381) (lf 17248977012) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 9076563774274997141518) (lf 14564384921) (lf 14564384921)) (lf 3252619)) (node (node (lf 1315079681447624741) (lf 7379517376979811090472) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 112713432342661) (lf 1157560357318737988) (lf 112713432342661) (lf 112713432342661)) (node (lf 729169) (lf 135253487173706) (lf 729169) (lf 729169)) (lf 3440961)) (node (node (lf 90671650296583557193433100) (lf 9372026955618059157562) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 7453223270889304653832) (lf 1679437) (lf 1679437)) (node (lf 16175128751) (lf 7748515306650433257508) (lf 16175128751) (lf 16175128751)) (lf 3162487)))) (node (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 9371900864724097204300) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 7748524298456525225992) (lf 14832738445) (lf 14832738445)) (node (lf 8255365235) (lf 7453250308979743342630) (lf 8255365235) (lf 8255365235))) (node (node (lf 95118293082253) (lf 6346391609265000529936) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577405111) (lf 1157562552583929868) (lf 16577405111) (lf 16577405111)) (node (lf 12544308438262711230546) (lf 9076897039547911536652) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 69827243499579)) (node (node (lf 116560313417880) (lf 7527028272577902870556) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325103) (lf 134149076582426) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867210) (lf 13153894426) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293455)) (node (node (lf 1035923583082487942) (lf 9150512894450206359592) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127007486173319) (lf 1157562557281550418) (lf 127007486173319) (lf 127007486173319)) (node (lf 23757471850) (lf 945847186716147738) (lf 23757471850) (lf 23757471850)) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 878288798956634136) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015105872015) (lf 9150666044325327929434) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893198023) (lf 90169349013516) (lf 13893198023) (lf 13893198023)) (node (lf 136905641205941) (lf 9224317884044176670758) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1215997190170869775) (lf 7600959357463881646096) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416639145) (lf 1157540562485264398) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 765690004797341710) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700)) (node (node (lf 6107160603) (lf 7379472335485979164702) (lf 6107160603) (lf 6107160603)) (node (lf 1564857) (lf 1098968476816801825) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 93469628776486) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 97318121808009) (lf 9372080991117006307372) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502125765) (lf 6124958618387998687240) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 909835981346619418) (lf 15503777959) (lf 15503777959)) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 927851487487967304) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686383) (lf 141296371187720) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 1107962482066145292) (lf 7583965201) (lf 7583965201)) (node (lf 69826975031351) (lf 9076743933653255077930) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113811198697607) (lf 9150287705672744402968) (lf 113811198697607) (lf 113811198697607)) (node (lf 12819325099) (lf 13288128545) (lf 12819325099) (lf 12819325099)) (node (lf 1108004270019068102) (lf 9224110705267177717774) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17114783935)) (node (node (lf 999903581619609742) (lf 8043699237328807100446) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630403) (lf 891806195512819754) (lf 1630403) (lf 1630403)) (node (lf 14967038159) (lf 111063828348996) (lf 14967038159) (lf 14967038159)) (lf 3457325)) (node (node (lf 102815948431499) (lf 9372062982216054931510) (lf 102815948431499) (lf 102815948431499)) (node (lf 1486237360290627659) (lf 738665108095582216) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16980517037) (lf 7748380198661611896868) (lf 16980517037) (lf 16980517037)) (lf 3342697))) (node (node (node (lf 1155085) (lf 8855121781696298680336) (lf 1155085) (lf 1155085)) (node (lf 12416622757) (lf 1107974028146950152) (lf 12416622757) (lf 12416622757)) (node (lf 7718215763) (lf 7305793435686459179020) (lf 7718215763) (lf 7718215763)) (node (lf 1153058410315055288) (lf 9224281872839343685702) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 97316510998665) (lf 7379454317788934766616) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058221) (lf 17249026170) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 7748524301755060109326) (lf 16711885001) (lf 16711885001)) (lf 3449251)) (node (node (lf 99517413531813) (lf 9371765736944066543656) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 1157536168196784198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827037) (lf 137453047332946) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 97318390292621) (lf 9150503904843137646664) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 9224110701968642834440) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503843503) (lf 7453376408669798318116) (lf 15503843503) (lf 15503843503)) (lf 3309943)))) (node (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (node (lf 97318524510375) (lf 9150666037728258162766) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104534087) (lf 9002920909869565952008) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528306159701) (lf 7305793449980110340134) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 112711552966797) (lf 7379409277394614468624) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577388711) (lf 141296773840910) (lf 16577388711) (lf 16577388711)) (node (lf 14564368595) (lf 90169483231246) (lf 14564368595) (lf 14564368595)) (lf 140204713140443)) (node (node (lf 1261056277933719577) (lf 8043699236229295472668) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819292319) (lf 747687700647411745) (lf 12819292319) (lf 12819292319)) (node (lf 1126021967331868874) (lf 16375513114) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3490065)) (node (node (lf 22542605918217) (lf 9150548923247225389096) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 1157562559697469558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15436906690) (lf 882798990016725018) (lf 15436906690) (lf 15436906690)) (lf 3490127))) (node (node (node (lf 84122371432583) (lf 963877533110681628) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288719405) (lf 9372063002007264231514) (lf 3288719405) (lf 3288719405)) (node (lf 13893197967) (lf 108861046964236) (lf 13893197967) (lf 13893197967)) (node (lf 1135043461982748884) (lf 7453367404769078444074) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 87420906365067) (lf 9372026932528314974224) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416622745) (lf 1318938) (lf 12416622745) (lf 12416622745)) (node (lf 12617996333166656897094) (lf 945833992576516110) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 16980599005)) (node (node (lf 85837127663781805736280076) (lf 7379481342685233922078) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 765703206922960934) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 115459861659686) (lf 16980353181) (lf 16980353181)) (lf 3227943)) (node (node (lf 828755251310133384) (lf 9371846808334429126708) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455598217) (lf 9002650693891923230728) (lf 114912455598217) (lf 114912455598217)) (node (lf 8120770601) (lf 1126008766681628698) (lf 8120770601) (lf 8120770601)) (lf 3514795))) (node (node (node (lf 7379382255801213173892) (lf 1144046259834699888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879653521) (lf 1157516372826439688) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 9002749775282748817420) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672215) (lf 9224480015829785559082) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7600842271574581174410) (lf 6346391613663047041048) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1126004373065261226) (lf 13557309514) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 5973401625) (lf 7748380186566983991310) (lf 5973401625) (lf 5973401625)) (lf 1056893)) (node (node (lf 270361) (lf 8043744273325080887326) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 1157540564364312618) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 137452107808836) (lf 14966972575) (lf 14966972575)) (lf 3391797)) (node (node (lf 102266125508746) (lf 9371846811632964010042) (lf 102266125508746) (lf 102266125508746)) (node (lf 120410416455883) (lf 891787497707880456) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980222125) (lf 7231889378995314442276) (lf 16980222125) (lf 16980222125)) (lf 3457393))) (node (node (node (lf 1206988891270283277) (lf 6346382602065745772560) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1548469) (lf 88520081489932) (lf 1548469) (lf 1548469)) (node (lf 7718264915) (lf 9076680866765797359628) (lf 7718264915) (lf 7718264915)) (node (lf 69827377979499) (lf 9224480031222948347974) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 7674638256168252850316) (lf 6198817663272125448220) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091053) (lf 91270269943834) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 9002920913168100835342) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 1026919682362613892) (lf 9150422822457658785832) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630279) (lf 1157560357452955718) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 747687700647411738) (lf 1826977) (lf 1826977)) (lf 3293509)) (node (node (lf 11611234469) (lf 7896161336625625464904) (lf 11611234469) (lf 11611234469)) (node (lf 14027432139) (lf 7748380183268449107976) (lf 14027432139) (lf 14027432139)) (node (lf 131956832059566) (lf 9224263839749136498724) (lf 131956832059566) (lf 131956832059566)) (lf 3219847))))) (node (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 11879686309) (lf 9150566955237920948296) (lf 11879686309) (lf 11879686309)) (node (lf 14832738507) (lf 7748398197666958622728) (lf 14832738507) (lf 14832738507)) (node (lf 1974481) (lf 9002956954059747770404) (lf 1974481) (lf 1974481))) (node (node (lf 95117487743115) (lf 7526974222785304559632) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416622757) (lf 1157533965281181708) (lf 12416622757) (lf 12416622757)) (node (lf 119860996235458) (lf 9076689873965052117004) (lf 119860996235458) (lf 119860996235458)) (node (lf 68727732002907) (lf 9224471026222716846154) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 14295474329) (lf 7600770212876601507868) (lf 14295474329) (lf 14295474329)) (node (lf 8523341883) (lf 108862456250394) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 9224317870850037137422) (lf 121510733439179) (lf 121510733439179)) (lf 3178765)) (node (node (lf 161631833538599) (lf 7896107275837910876200) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167328839) (lf 1157560357721391178) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 945846087204503578) (lf 1777873) (lf 1777873)) (lf 3260743))) (node (node (node (lf 13355786375) (lf 878296495001272336) (lf 13355786375) (lf 13355786375)) (node (lf 11879702671) (lf 9372026969911710318676) (lf 11879702671) (lf 11879702671)) (node (lf 12322848423588720590862) (lf 9076897037348888281096) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 66528305913909) (lf 9224254833649393369126) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7527046286980775231620) (lf 9297870661063897497616) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639543) (lf 1157516373229092878) (lf 8120639543) (lf 8120639543)) (node (lf 14295916741) (lf 111060204470286) (lf 14295916741) (lf 14295916741)) (lf 139654890217658)) (node (node (lf 972878685320454280) (lf 9372026939125384740892) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516153) (lf 882795697723179044) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 107763145932836) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 2751766537) (lf 9371927866530652176424) (lf 2751766537) (lf 2751766537)) (node (lf 40136939708425) (lf 7305541231908302716936) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 1125993373518610458) (lf 16443547813) (lf 16443547813)) (lf 3424597))) (node (node (node (lf 110512261111943) (lf 918841536971112478) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583703085) (lf 9372081032898448162936) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 137448349712396) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 7748524317148222898218) (lf 2023543) (lf 2023543))) (node (node (lf 96217938927759) (lf 6420169582758764707864) (lf 96217938927759) (lf 96217938927759)) (node (lf 1531963) (lf 17248337958) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 6272631653468280750094) (lf 135804250415303) (lf 135804250415303)) (lf 2089087)) (node (node (lf 990895282853224588) (lf 8043591150937750011934) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515681) (lf 1157536166049300518) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 108863060230186) (lf 6376054815) (lf 6376054815)) (lf 3162411)) (node (node (lf 58827026571307) (lf 9150485880549023481910) (lf 58827026571307) (lf 58827026571307)) (node (lf 972888033719779464) (lf 93467615510536) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8255266891) (lf 1108019656671526938) (lf 8255266891) (lf 8255266891)) (lf 3260771))) (node (node (node (lf 9597722763) (lf 6346364587667236257808) (lf 9597722763) (lf 9597722763)) (node (lf 1491124) (lf 909801896485855240) (lf 1491124) (lf 1491124)) (node (lf 14027399313) (lf 7748380185467472363532) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371723958) (lf 9076743947946906239044) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 82209907356971112272592904) (lf 7526983234382605828120) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094009373) (lf 14093918290) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 7453250295785603809294) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 1319057) (lf 9372026940224896368670) (lf 1319057) (lf 1319057)) (node (lf 178126521466949) (lf 1157536168062566468) (lf 178126521466949) (lf 178126521466949)) (node (lf 761945) (lf 137452242026566) (lf 761945) (lf 761945)) (lf 3350935)) (node (node (lf 24741897609229) (lf 9371927876426256826426) (lf 24741897609229) (lf 24741897609229)) (node (lf 927853687049044106) (lf 6272631650169745866760) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 138553767592108) (lf 9224137738959569895460) (lf 138553767592108) (lf 138553767592108)) (lf 3228021)))) (node (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 9298276015816687157320) (lf 11611185293) (lf 11611185293)) (node (lf 14027432077) (lf 7748515291257270468616) (lf 14027432077) (lf 14027432077)) (node (lf 7986913395) (lf 9224471005331995918372) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321394720901) (lf 8043483056850111528976) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424767508519) (lf 1157559254048997388) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 9002956940865608237068) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827243696187) (lf 9224480037820018114642) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 14295670917) (lf 9150296715071022415900) (lf 14295670917) (lf 14295670917)) (node (lf 8523341871) (lf 115457378631706) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 11006148634) (lf 138003676356819) (lf 138003676356819)) (lf 3162383)) (node (node (lf 127005875364007) (lf 9298059825442386935848) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 1108000964973576225) (lf 118210990497927) (lf 118210990497927)) (node (lf 1712289) (lf 765703198936973338) (lf 1712289) (lf 1712289)) (lf 3195211))) (node (node (node (lf 891803995215036551) (lf 963877532305375248) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 105015105904783) (lf 9372026971011221946454) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448519) (lf 7305550241306580729868) (lf 14027448519) (lf 14027448519)) (node (lf 13724918087124272185396) (lf 9002920926362240368678) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 43432789811215) (lf 9371765723749927010320) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639529) (lf 1157536164438687758) (lf 8120639529) (lf 8120639529)) (node (lf 14832804037) (lf 137448483930126) (lf 14832804037) (lf 14832804037)) (lf 139654822838458)) (node (node (lf 6107144219) (lf 7822176178857304195102) (lf 6107144219) (lf 6107144219)) (node (lf 401441) (lf 909817295487451172) (lf 401441) (lf 401441)) (node (lf 14832853197) (lf 134151425392676) (lf 14832853197) (lf 14832853197)) (lf 3195173)) (node (node (lf 92919941079177) (lf 9372062974519473537064) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973286981) (lf 9224002615577585745928) (lf 5973286981) (lf 5973286981)) (node (lf 1892519) (lf 1098986069003108378) (lf 1892519) (lf 1892519)) (lf 3490135))) (node (node (node (lf 92919001325701) (lf 981891932693938220) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702701) (lf 1157503178686709768) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 891789696731136012) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 9002920928561263624234) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113810124955787) (lf 7600761203478323494936) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685107371) (lf 17248370730) (lf 12685107371) (lf 12685107371)) (node (lf 9076798002144061571270) (lf 7748371179367729233934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114816759)) (node (node (lf 104464343359630) (lf 7600959365160463040542) (lf 104464343359630) (lf 104464343359630)) (node (lf 2105505) (lf 1157560355305472038) (lf 2105505) (lf 2105505)) (node (lf 14967070927) (lf 135251339690026) (lf 14967070927) (lf 14967070927)) (lf 3326251)) (node (node (lf 1342130966965370923) (lf 9150548930943806783542) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 50033081294923) (lf 115457848393736) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175112397) (lf 7231871364596804927524) (lf 16175112397) (lf 16175112397)) (lf 3211625))) (node (node (node (lf 13624270987) (lf 7526956208386795044880) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 945830694041690120) (lf 64325255864357) (lf 64325255864357)) (node (lf 63227757764691) (lf 7231889365801174908940) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147509) (lf 9224480030123436720196) (lf 8121147509) (lf 8121147509))) (node (node (lf 79724190736521) (lf 9150296712871999160344) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107373) (lf 17248993398) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 9224137726864941989902) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 160531650773029) (lf 7896026211044618059816) (lf 160531650773029) (lf 160531650773029)) (node (lf 125908377247941) (lf 1157562556342026308) (lf 125908377247941) (lf 125908377247941)) (node (lf 729121) (lf 137452510462026) (lf 729121) (lf 729121)) (lf 3473729)) (node (node (lf 11068316686594672508964) (lf 9298276008120105762874) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 44535388921925) (lf 7748371176069194350600) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114734799) (lf 9002893903664964468772) (lf 17114734799) (lf 17114734799)) (lf 3211639)))) (node (node (node (node (lf 1155205) (lf 3441023) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 9372026965513663807564) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 9076689871766028861448) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986896979) (lf 7748398214159633039398) (lf 7986896979) (lf 7986896979))) (node (node (lf 112710479126669) (lf 6420178585559972954128) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669479) (lf 10805690382) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262711230532) (lf 9224470992137856385036) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 67627146502203)) (node (node (lf 116560313385092) (lf 8043618171436002656284) (lf 116560313385092) (lf 116560313385092)) (node (lf 12819325087) (lf 141303619682330) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051474) (lf 13288128538) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3408145)) (node (node (lf 1035927981128999046) (lf 9150539916047970631720) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486466157489772093634) (lf 1157560360539963508) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892581) (lf 1098969576328445978) (lf 1892581) (lf 1892581)) (lf 3457357))) (node (node (node (lf 40134926082057) (lf 878288799225069596) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226791) (lf 9298239996915272777818) (lf 12819226791) (lf 12819226791)) (node (lf 113813078204559) (lf 91268860657676) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641074869) (lf 9076897053841562697766) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1216014782356914191) (lf 8855337954478412857360) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639129) (lf 1157559254183215118) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254343) (lf 882783596853805070) (lf 65426915254343) (lf 65426915254343)) (lf 14020102025499227422780)) (node (node (lf 50031738740763) (lf 7527046288075924013086) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564849) (lf 1157559255659610148) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 107763280150566) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 6789194545579406164104) (lf 7600959373956556062766) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 6272532570977943535624) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121098313) (lf 945864778902454298) (lf 8121098313) (lf 8121098313)) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 1080973874818842696) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686313) (lf 738678858701897736) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 7231862344203410636812) (lf 14027448525) (lf 14027448525)) (node (lf 13798732086666477846614) (lf 9224317886243199926314) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 6420178585566483398790) (lf 9297861658262689251352) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16845889723) (lf 13288874054) (lf 16845889723) (lf 16845889723)) (node (lf 1108007568621101254) (lf 6272640660667535507470) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445881521099733975230)) (node (node (lf 1318945) (lf 9150503881753393463326) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 1157533967294447658) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 115461874925636) (lf 17114587351) (lf 17114587351)) (lf 3506477)) (node (node (lf 102816082649227) (lf 8855337977568157040698) (lf 102816082649227) (lf 102816082649227)) (node (lf 1486246156383649867) (lf 747672307484540936) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16174915757) (lf 9002758795676143108132) (lf 16174915757) (lf 16174915757)) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 9150269686876188377104) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515701) (lf 1157560353292206088) (lf 1515701) (lf 1515701)) (node (lf 63228026216531) (lf 7453367388276404027404) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153058410180837560) (lf 9002956972751445442630) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 114908697043081) (lf 9371765728147973521432) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685058205) (lf 90162369667098) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 9002902898769591320590) (lf 14564270233) (lf 14564270233)) (lf 3482023)) (node (node (lf 125906229502117) (lf 7379535391378320605224) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 945864778902454305) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827033) (lf 135256305746036) (lf 1827033) (lf 1827033)) (lf 3178821)) (node (node (lf 11879686315) (lf 9371864833728054919240) (lf 11879686315) (lf 11879686315)) (node (lf 51132458639373) (lf 7231871349203642138632) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114456239) (lf 7748524313849688014884) (lf 17114456239) (lf 17114456239)) (lf 3342711)))) (node (node (node (node (lf 1613957) (lf 878285499884830736) (lf 1613957) (lf 1613957)) (node (lf 97318524510351) (lf 9372026966613175435342) (lf 97318524510351) (lf 97318524510351)) (node (lf 43435743043599) (lf 9076707886164538376200) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306159669) (lf 7453367402570055188518) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 6346382602072256233604) (lf 7526983229984559317008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802505322663) (lf 738668406630522894) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330785989) (lf 91268994875406) (lf 121510330785989) (lf 121510330785989)) (lf 140204713140411)) (node (node (lf 10330573028833030774792) (lf 8855419025868775440412) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325175) (lf 747687708901818404) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 16509747226) (lf 1810525) (lf 1810525)) (lf 3375385)) (node (node (lf 2751782949) (lf 9371909852132142661672) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 76974940848136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007269) (lf 891806189405683738) (lf 2007269) (lf 2007269)) (lf 3162451))) (node (node (node (lf 92918464454791) (lf 878294296917508126) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288719377) (lf 9372081016405773746266) (lf 3288719377) (lf 3288719377)) (node (lf 14966972615) (lf 111060070252556) (lf 14966972615) (lf 14966972615)) (node (lf 1135043461982748852) (lf 7748515309948968140842) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 96216999387275) (lf 9372080975723843518480) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622837) (lf 2105370) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856315822162) (lf 1098956382188814350) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 16980598973)) (node (node (lf 10478164998020239958028) (lf 8043564129339985739806) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548465) (lf 1157518573862993958) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 134151559610406) (lf 6376087639) (lf 6376087639)) (lf 3309863)) (node (node (lf 828759099802173576) (lf 9371864822732938641460) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 119310502109321) (lf 9076437670186895654920) (lf 119310502109321) (lf 119310502109321)) (node (lf 197920146980936) (lf 1107996566926999578) (lf 197920146980936) (lf 197920146980936)) (lf 3539297))) (node (node (node (lf 7379454313395251101828) (lf 1144052856904466556) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174686377) (lf 765700456466169864) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 9076536751577721241612) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672183) (lf 9224263857341322543172) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7600842271574581174406) (lf 6420178589958019465240) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1548349) (lf 13557047370) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 9002758783581515202574) (lf 5973385241) (lf 5973385241)) (lf 1056889)) (node (node (lf 270353) (lf 8855419026968287068190) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 1157559256062263338) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587295) (lf 111063962566726) (lf 17114587295) (lf 17114587295)) (lf 3424565)) (node (node (lf 102266259726474) (lf 8043699252721969889338) (lf 102266259726474) (lf 102266259726474)) (node (lf 113813212455051) (lf 1098953083653931016) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554573095116) (lf 7305676355290286866468) (lf 138554573095116) (lf 138554573095116)) (lf 3482023))) (node (node (node (lf 1207006483456327693) (lf 6420169578360718196752) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16443220149) (lf 882782497342234636) (lf 16443220149) (lf 16443220149)) (node (lf 12470512453668972429395) (lf 9224254819355742208012) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 69827377979483) (lf 9002956974950468698186) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674638256168252850312) (lf 6346391615862070296604) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091037) (lf 141298384551962) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694859) (lf 9076707889463073259534) (lf 67626072694859) (lf 67626072694859)) (lf 3178761)) (node (node (lf 1026919682631049348) (lf 9297996775047603634216) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 47834058006599) (lf 1126008766681628705) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 765702099425329178) (lf 1810649) (lf 1810649)) (lf 3342661)) (node (node (lf 103915460059277) (lf 9150539933640156676168) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 9076545756577952743432) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654084542638) (lf 7748542328248197529636) (lf 139654084542638) (lf 139654084542638)) (lf 3244411))))))
set_option maxRecDepth 524288 in
private def p29743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be43dd85728f331ef43cc47698ed2204640988109e6f382c2808e0489eb13d433a4b2796522c9c1a84f3585ae0a641354f3391e218944774f3184ae0bd40ba82129e5f0594778858906a13cb63fc875e9e570bd412b8350829f05840a74f2986d20f2a59fc6d30bf52cf659e8b3f06a13c9e016800c850f0a1c0d6817c9dd304447928ee88d2f0d4c34b4f2589e63bc2791c28102213c7e1eb8ed99db20732783c5a10b393c0e0b284f7024d3bc60b281269d63058418b814e96471654778818295f716b42ce4aad8b56167239ec73d0e271fc43894a7786ae0faa52ac6cf0b5619aa51fc2db03bd0e5e1aa83968d9b1b6c36649f3900e1c9a4bdc3310fba1f7c3b74697894e121a349c7f10ffd19a62d586688d1316341a7834d013203f2343c6e50dc61a1c34486930d2e28fa377c6e90dce25f44bb85b712f51a1e37286e30dde279c34389f28ddf1a4433e89e48dd7060437486e50dc6160c2bd834d06761a9435384fd058e0b6c37585f90bf6106410a823b088210f428a83590b3a1bbc53b85cb16ea16842d18b671daa295253bcb570b42168c5a98b2314ab0e9478347898f661e22377cacf039e1d34377879307b62b82375c6e50dc61a9c16d82c70b2e16ac2d68aad14ee2c0458c8f030dd6066c0d0819f14aa2bec0098edf02f62c5c0f08eb90f8a1bb63768eb09e072c6437286e30d4e0b6c58086a50dd21b9c2c685890af60d341a185cb1616144c2ef85e11dfa102c58884cf07822c0c10984b9074a3b7c501866f162d1bae2d58a7716322ab437286e30d4a1ba47818b0b0a262c4425c8f1f0e921bac39d878303063c641c34f1f94ee1b943718f0316161a9c16d8b01058e1ba478b8a9d087a17fc10a81ce9e2f08640e74f0394ee1b9437186a705b62c042cb82c70d4a13f43748f16956b3ae458b4a778b56165c37286e30d4e0b6c16386a509fa1ba455a8f0316c22e1c2e58a771e2f3c5c37486e30e921d3437586ef0e761e4c0c183db1e33085420c85fe94ef066c0d0819f14ee2ce4009828102f93c5601180d89e071b9437186a50b0615ec55a8515155a166c2cb86a7058e13f437486e71e0617fc10a8f231e2a1d243a586eb0dda1cec3c187c51e32061c0c18f251e4e16ec1bf8a43145a194424085950c7a3c7a793caad0dca1b8c35286a7058e165c55a85830af614543748f030bfe08547918f150e921bac3c1873b030e060c792874b0dda1f142d6859b0dce16342c48385096a1954329848514220f042ca84a51e3d3c9632785bd07093c5637486e51e2a0722791c6e50dc61a9c16d8ace9e4309b478ec18302e23c6e772873893eb0fcc4fa4f038dca1b8c35284fd0d4e0b6c2cb8aad156a160c2bd85150b36106478d8b591e061e3c375878307060e1c1d284b516a6129c2424eeb80ce3baa781c6e90dca3c0c1ea4f1b956a15ec2d684190dca1b8c35284fd0d4e0b1c2cb8aad0b0614542cd8f190dda1d2c78e8f1b1e3f1b9437186a50d4e0b6c2cb8aad156a160c2bd85150b5a1ba42c6834f0686172c5c2866f0bbe178478f820f028e105c14084a71dd13c7e0c086e70b1a16241a68349068606e476a821308260f045b383a513193c7616381810dce1b942c68589069a0d2476f863d0c7e12940dc848104c60f0478d85cb16ce3b541d28987131a193c4b64f198f0a1f141c18387074a12d42428f191d723c6c3a686ef0f260f6c5c284a516cd3c6e37486e51e2d3c662e584a716cd3c0e1f685de956b040c55a474f8dd21b9c78146f18de21d3a55ac6e50dc61a942898aad0b2e1a9c16d82c70dd22d7478c8215043217fc21e8ab49e332d7437486e50bbe178477e83ed03c22da40e483a50e9e0d8c378877e955b16b458486e50dc61a9c16d85ad16ae16ac5be8597058e1a9427e8aad1e32172c5ba851302062de278cc1cf0e921d2c37586ed0e761f140c18eb9033e2dec76f8b2c955b16b42cb86e90dca1b8c10a82190bfe2ab420c843d16ea172c1ed87930dde1d3478bc1cd1e2b07842f04f138b963c461ed8ed9039d3c3e76583829e1b1bc43a04f0b8e820e1c784c6f10f151c463fe87109e0f0e0c0c18f058f121ecc39f49d18dd21b9c2dd85bd13a13c0e2dd85bd14593c0600a8eba9dbb3b742ca4eff8fe21e4239bc6f10e6d3bf637486e51ddd3bee1ab801b080a0dea77cc1731dca1d1a3cfcec50f3d3bd637486e51de93bde087800c8f471ecc3d147a18fae1e8277ac1fd0bc13bce2ca8ef18e761ff43e14eef8806177a776c19f02e13bae00d800c9dd3007408c4ee7894a18f2772c7fb0e591c1e3fd87069dc73b441ec4ea39d461e42770c0ef0046019c06d4edf8dce1b94141863e9dbb1f2476b83da9db70f64763cec706c53b663a68ed78f661e4a76ac19f16613b4e0cf8b289da31e4c2ca86ef0f913b3e0cf8b369d9b019c015800c9d973acc3c74ec987b20d9c763c78d1d8b1fec3bb4ec38dce1b8c26686649d831cec14681869d7f1d24375873b03053af60338ebb8046003275cc60f0b293ade2ca83871d6b1f0c759c7fd0f053ac63a581cc9d5f165475281ce9d5b1fc43a54eab8dda3aa63e285949d4f1654752c74b1d471fc43e24ea1830e3a7e3a48e9d8ffa1cea74dc6e90dc608b42fd4e9982062d724e0c6e90dce16f42dd89c09647067c5914e97853a3a562d986669d270d341a481890371) (ReplayFast.packedGroup 6 0x4860ae81208e2f1b9c3728ee688a71fe439142e980320d341a4800f1eae07047ca4249924e14ac5b28f850239062e3b6833081871a2c51c40478dc61ba402380c30dc61b9c3748a430b1a0d3c1a680ff008200fc7ce40478dc61ba445e82490316011c50684530af6008c19d834f02aa259c0128031069a0d240dc82e9047626ec0568a9885d305a437186e9010e23e40ae80750dca29140e181fb13660ba412281ed01da1d4440387168e531ba47a6418b84921ba41a683490315138637185f884931b8c37488bd010e23e44d582491f2a00cc2c685890792001c00086e90dc615ec1a7833b1e7600ac50f8a4f02aa02bc4b342498dc61ba445e89ab0492021c47c803300021b9c52182b109ca057403a8023004e0194270871981da1be638c86f50e46047a270c6e30dd216342c4857b08a211340bb8a1f088a10141e0430b8df21ea2182c6e50dc61ba452286e71486188c3128a270216270a121c6fb0ec9021e1a6834906860cec797800f0dd21b8c42e86e71486021c0068043008a3e72043c34f0dca1b8c374857b0676019c0aa8967010e249c073c08b01121792043c15900ce01a401880750dca1b8c3748a450dce290c36c834d067614ac1758b650e4e1bcc3a1876b010e26cc07389ab055e090c198830d06160c144dd885313da08ec0c08263035205ac4e140e78dc61ba402c8053141a22f412289bc810f1b9437186e9148a14ac0ac807516ca1ca437c880d0e4e1bcc38b82eb00d6019c03480310dce290c36c858d0af60d3419d8087011a22f40bb845101da039c11f8249015e26ec4d58a1f047601642228189141a13843da86b9029619bc7d58b18937b1ba4371845302b61c5c2c4834901da00c401a8ef111f122ee37486e30b1a160c1a7834d0686105c1f0806f07be28e407e81471e96287c45e892712ce02bc0968a9c8e4b1ef439248598b063dbc7c585890dc616341e1818d0dce284442c86e90dca0d341a48f9d038206fc00e85a314e6177c2f08f671f72083c45d89bd082e189454780e5156e3e4e0378f9294e71b9c3718a1114e6189414089bc9edf1ba437386e30b1a16242bd834d06920d4c00f85a107920ddc2018f6f148628442dd89af037e16bc7d484450bf13dbe2d0801f06a616342c483c906ee100c2bd834d06923e842228f6f1f531ba437185af047217ea7d0c58d069a16241e486e90dc60d242fc85af1edf06fc7ce4b6585d604fa530c6251edd06367d48a6107562d920c5c1bf031a062c7a64f9d8dd21b8c7ce85b71f413e7637486e31f3a28327dcc34d06923cfa7dbc57301d21bdc3dc4fb5828e044a38dc5730e461fe43db46f78dee1c6a7b2cf650f4d3ece060800c9f5f0d4c7d74fb180e200327d7c5a11f5b007c1bd412182423e1409f47ef8ffa1fba3afc75f04e13eae37386e30b62199a7d4c3b114c13e9e136863e9f4b005c7d1c06b00193e2e1428f8a91ef23dc1b24fa18b7a26aa7cfc5a702f93e762dc89909f371b9437186e7148e1ba4522858d0b120f2c7ccc5b714253e5e15082669f2b1ba437386e3148626ac2de8a0c9f230d9c7c3c8f702e13aee08080fd1d4701b475d4a17801e003250aceb50b2927de37286e313a70b6c35349bf8b2a3a8c1eb41779f0e26fc13686e50dd217940f086e30dce286450d8a170b1a16242c18f910c4628540bb8f530b2e1684259866f0b6e27dc1e08ec316da274c59c41778dca26fc37485e502ee3d4a7c8c9bf0dca1ba42f286e30dce286450b8f9102ee177a4dfc6e50dd21b8c3738a191436285c4df8f8b0c4a3e442d18f529f2700a40064f918dca1ba42f281e1166e3d4c2d08b6b0b6e16e47c7c3631f1b23dc0b74f8b8dce1b947c4c59f0c7d3e1e2cf8f529f0b1c9c40387208fbb1bdc3ee4a658dd21b942f04a6194c229927c1c6e70dca167c31e4f81841e1782530c3a514c13dfe1a68349037206fc062c0131d75030e06180c50bfd3df600b800c9ef70e147bcc3651eef3b143c04f75882e17927b9c5031ee314145c14f6f85ca1ae27b6c80710093d9e2c6834f069a026408049d593920d9a4e9c35f13931dfc39b817292eb3c6c0c248f78e6a1df63d9877c915f16d42ce48538dc61ba44e986e713aa16dc4e485b912ea214c36c858d0b1209ac1338f670b420f2c018805700b222bc47b815f049a11547b5c2b109ca3da609087230dea1f6c3024f678dd21b941a683490bc2177c0ba81c1008e014400681d5011a3cc23afc75f1ecb1fe44044f63808e01440064f6186c61dde2ca87771ebf1fec3e04f5d8b4617827adc5ab0bf13d662d6839e9db70fcc76d4f578b1a162400d800f07953c2601c87390dff1fec37f47418e823c241c24f55869a0cec016802b04753d4e37486e50bbd3d46371855b0b213d3e2998146873f0d541cf47b58f6a04fa7a6c6e30bf53d2e19d857b02a53d0e0b185331e853d260b182f106260d427a3c4850a293d0e2a78590929f0d4c22c854f1e86253c2c883dd09de0dea540ca8115060d427a2c3690a6a105a7a1c52d0a5e0dea79ec3dd08893a963b58330936f165475281ca929f116479e8590927b253c05880af1279253e4a780ad136d3d061a983788ed31da41984f3f82ea070279ec3b508893cee1aa838b00191efe37d87be8f6b15cc39388070f693ce64038750813b058c29d809d028d1e9640387a48f77)) (q (ReplayFast.packedGroup 6 0x177c3a6874b07da105c3d987f10f261f141ec84fd0d4a204c2828501173a2e5475c86ab1735204e58d8b1909fe3ae458886ab162d2036036858d00e2165c37486e50dc615ec2d684450bfe074c2f04807815e02c449f47ab8dd2165c37285df0f56100c5ac83ed069a0d241a1833b0b5e16ac59e8b6116021bac5b185050b8e0f643c887f10f8a3ae45af86ab1d3120162ca8eb507051ed62c6857b0f691eae2c6857b0f5601ac03387b58ed616b422247ab8b2e1ba4372858d0b061eac20b85de8f5701bc3b585970dd21b943d4c3df0bbd1db649e88b48ed71ba4371834d067617fc2fc80658b5e08ea031c0650002018a3aec25901f91c9e0918116878f11a413080fe878b0f142c383c68e3f115c79e471988be14bc2c8471788ce03f237ec2410c0918ee31d85370d891be617586b68d7316841bb45258b420dea173c4e90aaa11642c8413f89ba0472075c15b05ce01dc09f40c38dba149431486b8810f0d64254848680a301440618023010e01b437286e310be1bea043c0eb00a21b94371858d0b12021c011802b0e31021e043801700a2019c37c40c381d63e6a043c0c30022160c2c680eb010e105c028806f0186008c37cc6e50dc6217c00640878dca1ba41a68343010d030e37286e9069a0d0c0618087810e084c2b4c5a30bbd030e2c680eb00a2160c20b8569086e030a2b4c6e30dca16342b444c18e820612075c6e50dc61b9c523885f008216342c484c101d616dc2dc8a1313623d8c1e440eb8982014405586e50dc61b9c5238041069e16342c485830686019c0a3892902b616dc2dc8a1313620f2402b80310e4e016445f88fb08aa0ac427286f901d50de62d0837889831b9437186e7148e01042608f988db308ac0ef44bd889a12f2260c3b70dc61b94028802b0982008442f834f0b060d0c775814706920a0477444c18dca1b8c3738a4700820d341a481c10df90abe7c6836482ab005c034800c824f005c08b412184263dd2028c2af0dc61b942c6834d069e048407f88bf02be01441be85890af60d2419d812702aa23ec4b48035142613041c48a21015e2a622a3c1d704d1130637286e30dce291c27282b11f1628cc2a38aed023a1c7c40987ab0cde1302157c1210dca1b8c1a785890692049c47d80410dc61b942c6834d069e048407f88bf049a046c15741218dca1b8c3738a4700821c5c3ae871702421c9c01886e50dc61b9c52380410db222fc0af85b9136201647b588fa8ecb168c77a475d80ae1bf2395c5b11d851c5e37186e50e2d1c661e1818d142515b6202806b0141014637286e30b1a01442b4c6e7148e01042c485b70792284a028c6e50dc61b9c5238041006216dc2dc8a1313621c9c02c805711f622fc0ae82b109ca11540288718855f010422a86e50dc61b9c52388fb09ca0ac40ae86d91ed1014603a80410dc61b943738a470b6e284c2dc89b100ae22fc02c80510b1a16241e0834f0b060d0c7da80750dca1b8c1a7858306860da450d8079028e24a2090c0310dca1b8c3738a4700820d3c2c6834d0ada15a422a844f117e286c07e805700aa026404b8075136223ec4da8929055e0b9c090472780821b94371824b049a26c402b88be8e471f8438ec7bd0e391c5e50980410dca1b8c37385b7148d1bf62dc89b08df7004400646f582120032379c355002a0edc1bb46ab8b4a1c5a09dc59f0b3904de09d8925123204dc488413b8276253409689e68c4b0d542cf8afa8c471b9437186a687d70d5421b83ea897b1b9437186aa889b1b9437185830af61a9c28c44498df61caa182c6e90dca09262cf85e082ef010437386e313e216e44c0413b826204ac4b240d3859a0732061c6e90dc6011e2d685f880831ba43718583069e0d0c0238041028e249a043c6e90dca1792020c6e50dc61ba452282eb0a56056c023885d0dce290c36c85890b060d341a180870de61c9c402824902ee298435c86b71386186c3118a27060a043c09d88f909ca0ac408e871f0e461bf437a87ab0f6e18944d982130bb6030c006875d1dfa12cc23580d307ba120450f8a2f0a8615cc25e844d08920df445e8a0d00822162069c1770dca1b8c3748a4505d6021c37988050a561b6435b82490dce290c53089c306861ae43118a2702b61c9c09d875d021e217431289b3069a011c10980c3001a0d3c51c83eb025a259c0698f4a8ebb19e402386e90dc616342c1857b082e14642538f731471030e33c86e50dc61ba452285830af601c40ea80c28c4b1b9437186e9148a14ac0ad80870de61c9c36c86e71486201453089c305d61ae45b28623144e043c0bb804710ba16341a7834d03c201dc45e80fd0202008c0068a6506de22ea0bbc1770492021c37988050e4e1b9437186e9148a0bac295815b008e21743738a430db216341a7834d0686179453086b90426270c3118a27021e2d9403c8ebb1179030e4f6851901850ba6036800c849305a404386f30eba1b9437186e9148a0bac3738a4304920a044e142ab80de0032124c625055609ca043c6e30dd2056c3738a430e42021c47c84e505620472043c6e30dd2021c4e18305050a2bb2073c1d30019021e37286e30dd229143738a430c4a3e2c57640478dca1b8c3748a450dce290c03a808711f2057427282b104921b8c37482e9008e217400686e50dd2039a3a8c6e70dc63a5a3a1c29d0ccd) (ReplayFast.packedGroup 6 0x1cee24683648e2b0e941af46ef818a1b9c37186670cca0a3425a88bc82eb1b8c06286e90bf217ec10a84191d361b9c0ba86670cca0a3425a8ac7117a2b6225ec7b30e2905d6062858d0dc61ba42fc857b0bf608cc22283570f263a6c372858906920cec26b82a1091209ac38f81d10bc905b65ab83a516a5031606285970dd21b941a68349067616bc2d581b90542099c0ba85e0818b16bc0b680c5015616ac3da898709791a2637386e5141e19fc50344bd867605b41a4834312510d3e1a7858d069a03fc00780fc82db16bc4b6816d0b562d3c2d685f513ee1d3a0b6c6eb018a02ac4b685ab12a62e742d68b7d0bea085425e859b0dce1b941a7876b11f223ec20f8b8707ce3d2c42981e103a21a24135826912e60a3413681870e761ff4397816d11721bbc2dc8681131d05b62dd816c92a71bac4b685ad0b5617d43a7c76b0e9d249e337865a9173254c05788b891f71ba447d89270b7a16e44fc49278dd21b9c50e85bb13f51d3e47c85890af60d2419d84d70542249c3a7476b8ed616b42d584bd0b3616342c485830af60f0426b8489090a14641b483e692db16b44b64993834206124b6c6e90dc616242bd85ab0bfe135c4b6416d82da1d9459c496d8ed60314055859b0b2e15ec4b649878ed6260637286e30a261a924b8c3870cb61e1c3f9c7d70fe525b6244871f1ea520063eb8800924f1954493476b8b5a1daa4b3c02700191dae2d7876a9233009400648fb8dd21b9c47d46ef8dce259c377476b8b561daa45dcea71e2d217e4d185b713111dae3b58aee901b06844b5474f8dce1d3c406476b8ed60d2419d82a104ce0a0406280ab0f6a165c37486e50bc2165c37486e5069a0d0c109840b0bbd1dae3b2876a8f272ba40818abe8ed715ec25e858306920cec3c985f50ed6077416d851714ee0a842bd834d069206e42c484cf12e21b9c4b68993123215ec2c185170dce2bd4326865114551dae1a4833b0f2607443b5479386920cec150885e8e9f1b9c3c9874f117525be4a989b9015a22e242fc5890af6133c06280ab0dd21b8c2c685ff088a217c1a683490372249c4b786e711f2193432a898092df1b9c4b788f890bf16342c4885f078125be32686551405217e2cb8efc818b16bc062480d8f26280c2dc89868e9705cc396c5951ebe1cb2062c5ad018919463288f711621194628184ff1615010637386e3008228f42dc89a68c971ba43728041146e1a044f040c58ca21b9437189d30ca22a642d5823312de15ec2c484cf0dd21b8c2ff880d083210f40628b8116fa2de45848b750c2a140c2e38edc818b166c25e8f7f0af6160c28b899d018a192c3a540c58b3612f47bf86e7018a2d2457f87930a0628ac2dc89988c971b9c42f84b9162223e4282864b132a281c2dd89a28e971d2c58c499d972a040c58d496f8b3625bc4ce8488933f3a743bc499d8dd21b8c2c1857b046617fc21e85188f871ddc1b347838b8e1a462828edc818b0e1c3c187fd0f1e1f0c47c80c50d1a1a442ca40c591f203142ca861507b62e1a062c6e50b8e19f406289a49337171c28283da8fff1a6c75587fe932b1ba43738a05146a16f44d049678b7227623e2cad90f8a2bba328c9670ca216bc1a6833b06920d0c3758b3c8ca316ac2d7865093271ba43738a2d0c9a27324c0c74f133925c656c87c589722ba23c9c6e912e11d2e0818b928ca3259c4c086e30dca1a943758aff169e194428981031691194637186e50d4e1bac2d686a509fa0b1c25e859b0b2e1b9c5a385cb101a3dfc47c874b1d722d3431f82630b2a1944493474b8b961ba437187c90f8a1ecc3f887930e960f6c78c81ce9303259c3758aa692e723e437486e710261a0437789e90b7a275a409c6e90dce1b94409497193361d3c50048f98dce1b8c0208f9d11f216ec508496f8b1215ec26b496d8dce1b8c0208a310b72267a4b4c61917251f1e3e38594924f1ba4373892713a227142dc89c692cf16bc2d5834906860cec494c2dd0ed5249e37486e712e225cc2db896c924b3bcc0c2491992de16e44e748fb932626542db898491f31b9c3718f9d135d22f67858186917716dc4ce46ab972e2e4c3558b6c8f971f2c2ca48b58f86165242fc59b096a12e42448b82818b12f42cd8ed503420314536485d896a0e1a409ca41135216f4505480d897a166c2c6858907823c041e4468f8d2a1a2c02846858d1e1a1402847ab874a2dba3d4c3ed07b11e462cd859700360dda3b5c2a104d51a1e2e58f1e897b12f4055880d0b2e1ba437287b50f521daa25ec5970dd21b9440984bd0f2201bc2d78b470dd617843c8806f00ce16342c186e90b2e1b9440683430bbe105c0f08813097a2c2c3d5857b06760b7428c8b8b0d0e0b340e6874b0fe21f142d58b871d722e1408186ab17051e4640984bd0b2e1ba437287a9155d12f620c880d079a1ed403385970dd21b942f085ab101a1eac2e583cd0b2e1ba4372834d0686078410985df07da0f5c3c887930fe21ecc3e2874d039a0b1c25e8edf10ba0b345ce8eb91735217655a8b189027204c42e806f161620343d586e90dc6160c2bd8343067616bc2ff8b47042a1bac16e851917161a1c16681cf0e921ff4760826a90bb20343b54859874a0d8a409c81310a7165c532481383c220343d585cb079a165c37486e50dc616342c185ab0f6a17fc03382150396))) (q (q (ReplayFast.packedGroup 6 0xd5c58bc0c50b391a365cd8eeb16d61ca410a80c50dd21b943718b1716be17e420c843516f60e941c187810f0a3b147568f750bca078434681c89eeb3bac5b58f7387da0d8a58bc9991ee20f7458b4f718e521ba437286e30bca07443534b179362144c58b81031719249e307892695d31e8c3be848d1ede2ba41b24f6f8c26123423f4f6b804e0e727b4c0270df53d9e101806903b53d8e5cd860f0c262e743958b949e8b072c0f08f448d6716342c486b302413d7e24587778eee0d92580cae90b891f8e2ca8ed70f961bc437486e5137e0f6c1f6868f160217923ecc6590fe61f1a359c0130795090612086fd0fb21f843f188110eea1eec35986ca9e9f25d40b74f4d916a1ee42e24f0f9e1e0f5a7a5cb6316be18444024f4783c2072a7a2c3ed0bc93cf63ee88189e5706bc77e4b2d9d5a073a3d5c1cf0d1b0b1c35346838f562e02028c6830d1a0142090c6e90dca16342c1834d06860482543c34d06920d0c19d8b27074a2cb2540c34d06920d0c19d8a87074a2a0278fc3a51f1d3c66035840b07cd3bf601281949deb05d475485951d5a1df40e58b5302da0d8a396c1e70e593bae2d08efc8ed70e943b54ee99eee0e0a3b5c76b07053b9e2d1859c94bb069c0cf8a5c9d9f05a40cd8ecf169a1384062802d032a0854773843517093b9e20c86e90dca0fb42f281e10dc626ac5af85cb03961d3476b83db09fa1a945cd8505162d3b7e15c86749dab001c00180fd01f609740304ed1828e0bdc08b4ecb8afe15dc27984ed1e8d3b0e29c8ec185e2051a75dc52d0a313ae601681989d6f13bc27383969d6b19bc2e04eab84a6040274dc66d0cb53a6625c8386955f122c5574e97850209a25bac4b516cb122c2424b578916120a5a7c419070d03860a880e096930bd41278350967f16b41cd4b39846e2cfa58dc66f0b892c6627e89b28c5b19bc3164b1183c226da584c6030b852c060f081cc95ff16bc2ce4af589720e12577c3530b391da63b486ca95db0a0c1334ae9874212d41ce4a35946a1e5256cc597073502a61468266814b02a400180a4958f121c24284c314c12afe2178a30956f0ae43394ab587b62abe27e8486894312842434aa78742066c7c746ed8dda1cc225bc01507da0dd21d1c3a3096e0e1254ecea90b2a3bfc3be83d9153313f4243848b06cd27a610a89e8951f128c24347f987421fe2539c1cd058e09a2532c4b5090928e625a8a3894c314242878590949f13a42424a4780360dda522c49f090d290e7728a2e9483388410c8cf0947b12942424a3989fa122250ecea90b2a3bfc3be8a1c946f11cc1b34a358de2072a519c2b10ee528c61d9839a945f06740b74a2d8432061a515ca150709289e008806094433aa410c8ead0395287e163828d04d528761b3847307b1286e10c81ca94270eac1c24a0d87622f72505c1af02f1281e337862e940b0b441344a01883226fa4fdc4f9022d0a2e145817e93f31b442fc49f1844a06524f6c0e5010127a636386008ff31fe41cd49e7834e05ba4f0c4b508320e7a4ebc2390329274e10a86030bf92746378816f139f072c0cd8215032927361a9800c938f19bc4e2c8b50fde196a4e1c1031a2126f60818d9290371eec40d47fd851a196a3fdc1031af91fe620c83d68fe30e841f683768fd30edc013805c8f9f073416387ce8fcb3aa475681cd0e961f5e16387d68fbf0acc15047d784da09a23e7c26904da05ca3e6c41f070d1ef630287dd0ae50de61a9837882db05d40b646fd8dc21bf2393c0110e4d04fe0ae813e8df31b7437c47b38dbe29823d7c2bb1e5504f60ad813c8d931b6c36446cb8db61b2a076c15f01d903a60af80e8823b057408e411f82ba047a35ac6dd0d691ade36e86b68c0b1b84302479d8f7a1eba3b3c7bd0f391c163b387048e1b1ecc38647038f661c0a3cdc7df0f351e5e3ef87968eb31f7c3ac47558fbe1d523d6c7f90f591e9e3fc87a68f931f5c3f4470b8fe21c2a3dcc7fd0f9d1c063fe87008f6f1fec3f247718ff61f322cac7c90b2915ce3dc85728edf1edc2b943318ee20cc23aec76f0661138637480c509c105360ac814c8e3f153c38f463b8dca18ea27ac6e709e91c5e0b3875c8d73059c38b456d803615b2172c3530d71030e17280c28a4b0d4c29249bb86a63eb2394c0c50e5126e60b18f4e936b117c7a24287803a0a1a080c167020103ee0b380fa81ff059c07f437786a60dda07ec16701f9051e0b1814687cf0d5c1f3415182c205421bac35306e90dee1a9837a890b0d64242448386b2120a4d9c5cb07b10dce1a98372873b0d541ce439986aa0e621cdc3550735121e1ac848687c70d5c1f143e586ae0f921f4c35707d119de37386768ceb1b9c33a46738dce19ca338c6e70ce1054e0b081528daf1b8c36b46c58dca1b124a9c06912a50f1e0b383c6813b0bec04e49b180e229da4d7c17516ad26ae2d78e9a8e8b1fe43a247bf8c0610642fe4773866215cc3df87728eeb0cc43ba8772935316b4220802b073d269e03380ef0145268e0cf81849343122c1b249998dca1b8c35249958706261e759872e92d318544b4472d8e5a05ba3e0c7c10b291b6603686d892533b441ed84fd125212261ac848892db00541e4495384060772494c4b51d6d23ee7bb838491733b2c1ed4853874a1ed67bc83828f270e941b2476b9eee0d8a3a7c06d01c1) (ReplayFast.packedGroup 6 0x3145c3838b0c2e183c5c18b8507af0d6409d438b84961a345b3805117162e1c3948215018a1ba437286e307162e0c1ac86eb0d4e3b9c5a382c7166216742cf8b850cde0f5c3be836306ca0fb424585e51ee212140f08b59096a07243a487470fde3b9432d81730c970a34267c26d04cd0f5e33782c706b2092c3948215018a1d343e987eb0fea17140cd81a714da00940088197001a0a340eb865b16b212d40e4848502d6122c503438b84961b9437185830af611ac0bbc5150d4901460bb80510b9216841ad84cf0e52085437486e5162217820e9ca3507ad01460bb81d300a10106325804083a716242c683c106aa070c3948f5503a600342e486790496085406286e90dc6160c2bd81210a3217e420c83890716167c24489690ca21a143a681cf059a1f8c5854685818a3b5c1ed8b8516ce2ba45c1438b8dd21b942f0808d0bbd0db639480c50dd21b8c1a6833b047611042fc41d384963d5c359417780a21ca42c68589071605d433e895306d6074c0bb836d00220f2a1b6c5a106da3d4a0bbcf3b09c101060bb868f00810dae12586e90dca16342c185e50bc20dac20b467d82ea0d5412587290dd21b942c685890b06075c0e885e50bc20dac1e584170cab009c50b464b8dd21b9c372864b0d1e19fc4f589ef0b7225fa325c6e50c9619542dc89a50d0225e232ac6e70dca28ec34089e2899f1844342438b80a22d841c58b5f0c2a167c7a983ed0dc6031437485f90832092c5ac85c7137d0e2e30a824b16b2171c39480c50dd21b8c2c6857b0cde0e2c2fc8419099e08e4222838904962d642e38ea90f8e3bfc3e483db09fa19fc27f862b16ae2d72267c419069a0cec11d84410b2a3e144d7438b8cde1ca406286e90dc60d3419d87c70b2a22d43f987890f7219642e2828d033617e420c838b047611041c189ae87171b8c06286e90bf2092c394858d0af608e40cb838b0889014634486550c22092c39486e90dce1b943718051099e2d9c5c38b590cde283c50886810cfa27642ca81d10efa3dcc2f244cf80a21a2432a86110b8e133c5a98b6d0eca19bc45a87b90b8a26ac7698b42899f014432a867904961b9c37185830af61aac2678b608d57171c32a86110cf2092c37386e30b0615ec26786e90dca16543be836307da0fcc2f282031521014632a861100a21ca406281c30b923d541cd84190fc61aaa2b4c6e90dca168c7c0412184961ba4372858d0b06105c2b481208d57195433c824b0dce1b8c2c1857b099e2e1a344c0510b420d5458b465580a2092c4c08b85172e171c30a86550dde2d7c3e58ea90f821cdc77f8ec50d121aac5b585a10f523d4a355c6e90dca0d8c1f68ecf1ef21792344c24b170a1ca437486e509fa1aac27f81d1171a17942f083ed0b42121c3448b6a930301441aa87c5818a04ea355c68f0dca1b8c35546ef966e1d945af46ab93ba19fc4ed405180a21a362d08353162d1a1630a86190d5519562e485950f963b5c378868480a3092c0ba865500a218543468b5916a62d7c2e3859f0dce1b947af863c8d1b17241258729042a1f042ca87cb1d8a3b5c378868516ce2e147a386e90dca17947c183ed0d13122c1af46858b921ca410a86e90dca072c0e781e10d1e1ea42f2405182ea092c3948215170e2d842e386830fc61a140288f108d07031437486e30d0519560ba824b018a1ba437186110caa2e1c5b085c70fc61a0e20c85f88cab092c33c86e70dc6160c2bd84cf8cde284428c868884971b9c37286e30b1a1624775868d0dde05d41e08b03049619e44db8a870b922d843378a0f0cfa2842125ceeb0d1a1bbc5418b030caa1a0c27084190b1216341e08729042a1ba437386e3099e26045ce866f087a28245088abb07061e043c287710e26171405d80b904960c442a584550d963cf430244cf8caa2c0c37785890b1a3bac1e0868d0c36160c2bd84b3099e265c3e289fc932f15ec58185890dde133c775868d150619542c683c10dce123450146838b1216341e0861b0dce160c5c08b7d130219bc25989ff16f1195658187290dde05d45408a830d1a186c77586e90dce1b8c2c485830af6063434189810966133c5948b7916fa12343378a251452288c2dd8655132e272c0d78e9296530e945414b038e521bbc0ba875115012a1e0b685c90d052a0606286e90dc60d3419d823b087a17e24ffc48d13fd280e5c9866f0f8a280a4dbc68d0c223bac3778729042a1ba437289b70b46177c2f083ed03c23bd24dbc68d0c222a0c77586ef0e52085437486e5136e17941f6840b16061f04762836315022a1c0f38ef4960705b47b049b78d1a184433c8eeb0dde05d430d8729069a0d0c1098f19083226dc4d7816d1e9526de0f08215136d20161d2880495073bac37781750d1a1ca410a86e90dca0d341a18b5316f62a0c2f281e1042601ac1f48b031eea2dbc30889b6960705d45a985c916062dba541cb7b1dd62ca4377817516a61a34394821507da102c54181e71f162da45b74f8b82ea2d4c30885c91de9195e33786569eeb3bac5b4c9991607144c581810316d127264e4836296f70d5c0628ee68ddf031437486e3086a17e2346c4e1086a138420c8eeb0d1a3dd45b5817516f62d7c1d285c90e52085440286150e862e5c3778b4c9f0b1e241c14f7983c205ba3a1c0c50dce1b8c30a8743172d1a363468f758b3e)) (q (ReplayFast.packedGroup 6 0x77c17781da9383087412f825b032a001c0ed49bf845a076a4dbc5af0c0126be3f987d08dc713a437149ad857204ec33b49ab84020b4c0ee4297852e0d424d3c19503b60c4c4d2c2b5130126760ef898103b5266618e855902a5265e18e855d02a5260612b82ef06a125fe0b38165004a004c0d7805a92f3059c0b0897892fb00740b181651e4525e611580d692e7290c39c4969803e044a4a7c16302ca044a4a6c3a50b860e0c499c7890fa5248e2da839a91ff00442d084a713763d042428487077e153437148f989ce15542c848bd8b561b3c33248138a260fa23f5c3170aa60542327ce9d1d660e1432781848fc7198455b47c589d619d2065c4e701951ebe17a82ef04d11eae1618676827b14ac7b689f31e721adc09e82cd03e1091e12386048ea3155c3a847a981be1d962ac831d02a11d4618f86630dad1d2620183e68ca306842e28651030917b62f6859c8e8f050400b81108e8713e433b472b8a26121a394c22d1ecd1c662098a468deb01a40ed831503b91bbe2978535090d1bae12c80fe8dd315fc0a184a30232044c15e8ef0808301045a446e780822b1a372c04114c11b8e020871885cf010417346b38082253a355c0411e851a3e02087ae8d1b01047a44591808216421a8c04106a11a260fb81da8d0b01040ed8195033207dc15a83508d071cdc0b8467b87da196e20c83e686db0db44b146238dda05ca2dbc3670efa1faa2c6cf8706c9162620c83828b0724744aa812b13bd04c647f893b026224ca2bdc1a1030515a675485951dfe1e8c1ed89e108fd138616681ce889b18542ca436d93ca04ac491436b833e2c8a1a7c06901450d3600789a686931f04772817086871df41b2433b86ce0fb405343058336085477e424b8cfe25320ebc07103b9063603881de82ef01ac20283e682eb129c242416d805a0e72084c3110d95039e00f837681ab0d642ce40d1802605da065c48109a503163db87c0808301041258ae08083010406a8ace8083032c1aa80c51e0e03443b2834d0692032c1aa8041049616342c183430676105c03480e7164e0ec432a8a5881cf03441f680e681a301043b2834d069226ac0dc80d1074223e439486e90dce1b942f28f7103a21a0c4b986810b7616dc4be40e781ce05b44d584e1083226fc2e38175031a04245a186eb16dd06360738b4d0dd62e6a084cec506ce3b940208765069a0d244d581b901a2032c270844106aa0e842c681090c5203f407f834f02e201a401380610dea27020bac9ab09c2106439482150e721e341ea84fd133204845a8410980821d941a68349135606e406880cb07423b9476283670c5205c452e89c1004e017c084806282db01043b2834d069226ac0dc80d1074223e40b680ca81ab0354270841906d5035606581c306da172c39484e108320d5410a80c50dca1b8c2ce859f02ea03547b141758c221d0a0b6c67b13ee3d8a090c19f0305035635286a709fa0b1c78840d187421b9c37288130b7616dc4d640cb808205d406885a30b420634090800f09c201041d0824b0e5216342bd834d06921114065816d01aa06e402f40d181a205b42704177835e05ea0b6c24b0b1a15ec7d4844481a305d40208729042a1ba4372834d06860cec11d84e11ea603542f0841901a20fb40f081d302da0d4c209821300420032073c24b0dd21b942c685830b3e0c142ef80518406105a020c24b0e52031437386e300a2039c0ba87650e5605dc4cc81d70cce3a4c020899c83af039c125805102ea1cac39480c50dd21b9c37286e30b1a16242c181d103ae179418285e10b42199c20b84b304c605d41aa834d06920d0c19d8017022e00340138f2e82ef05d439585830af61452073c05106860cec07382dd058e092c39482150dca1b8c1a6834906860cec35284fd0ea21bac2708b47167a106478940e780a2039c3a8836c81cf1384028862302ee039c12587290b1a15ec1a68349088a08e406881b90ad204841a98f7e82ef1ca410a80c50dce1b8c3a88b5106da199433384e1170212d414684191179039e125844d0081014612586e50dc6160c2bd80e708d605dc028438b891a1dda028c38b00a21ca410a86e90dca138420c865b1736167c18285df03c20fb43418b6303a7172c0e9468383c21ca410a876513562cec5a8867d833e05bc78d81828cb7138420c80e700a22e7430b838b0e520854337836b16c61d944d58b3b16a2067c2e281830ca33c343ea436b8e52085437486e50b961f2c4df86f11e89039e028865b172a039c3288b9a81cf014432d8b9d07161ca410a86e90dca183c0738b630b963aa475681cb03c217941f68683137d039e028865b173a19bc5ca83590716092c06286e90dc6160c2bd81750b3a1684073836b00d2005c006851909120e4c2fc436b96de1b9c2c68583152a105c4fa40e782ea1ca42c685890cfa0f2c4a980270022039c1b5465b8716196c342868913ee2d72344c729042a1b9437185cb1d523ab43d5468587161b8c37286a7058e1bac1ac8729042a1a1456785cb1d5d1a1637186e50d4a13f40628f710b3a0fb42d080c50dd21b8c2fc89ab08322d0c76383d48cb71ca410a86e50dc61a9c35282c709fa1a144fb865b16c11a1637186e50d4a092c2c1857b0a2a183c37186e50d4a13f435382c70e52085432889f716be196e3418f128ca30d643e2438b8496) (ReplayFast.packedGroup 6 0x3b63d28720806b2af401a803281d71dd440786b6806b05840b18135120100ce0b18033122e2af40b0890a80672af40b0894b1d8e04ac075813d006a0c9c1658eeb12421394076836d1d9e1be44048453023e2af44a5812b02c2059c4518ec701d604f401a8303127e0c04019894881db2af44a58ec7025603ac09e80351dd62484272816102c60c1c09b8303127e0c044a482c902ce228c17081570be2247c22a80ed026217744aa80790a5209143f0871d0f321eec07483f9084217dc4ac424582ce05844518455146503b622a807703e21d5c38e80ed006700c40198ab7126104f60b38161157a252c09588a302c61b8436e891f12c6174c2ea8955014a01e452440eb82ce058455e894b0256228c126891f02c6091409885d1047e24fc42585ec806b058455e894b02560b84763815702c60d042c280350ac6159c26e84df09ca25744ad89210cba0ab409b87750ce619e475e86310d8900d60b08abd129604ac7638163006a0a9415882a9129224844a38ed3026e03ac1b68ecf1d7a1be44018811027a15144ae86611db104f636486471db103ae1a085850c661abc362403582ce058455e894b0256228c1708ec70b16055c0b1858f0eba1dd475283310fba203c4f98725006a254409e845101d61dcc29485270b06047c4ad80311e5103ae55e894b025605840b388a305c21584302891f01d60db435b824b0bde17c4403895881d7059c0b08abd129604ac45181630baa03ac098445182ae252c1708ea5027a1d743ee86f702ce058455e812b1146058c074807700f204c42c185d71466247a09ec16702c22af44a5812b11460b840b1845108aa160c48f85d30bae0db409880770279252e55e81610252252a48fc16102c6247c095895e92432af449089e286db2af40b0816306d93c6e0fe81d8924305840b189209e2b01ac1f44b9380da2e4a789c5ab02753c4626684889deb10f453b4b078c2a3b72032c34b06720192519c24d0c091ef612684550f7925962728a32917f0d5c57f48b380d6102c1f448b1894a121a34ac6950d1619fc459469591621a5445f496189fe3b8a3d5cb0716a118de0cf8f1e89c7107c10c81d28497092c345868112c9092e125894a8213152c08440358e4a138c01a42ad8b16058415682a91262251c31b87aa8ce7162c1a38161103a203c36486470ce6186c31889608cbb162c1a3865d0ce93bae0b0816306020c1c4a48ed3026d3b662c583470ce93b4e2c583470cbe19d24b0c6b512c500d601a811e921704cc48547ad8ede1eb425f4921924204ac4b04ecf825614ac4b14ec782c2058c0b288eb0256234a75ec16102c61a54340836c93bf0a74133829d0d9e3af42d7866714aa0afc7678ec70d4a0b5c2a689df0c6a16741ab800906b214540cc8585044a0d42767c5af0d9e0a7452a866709d618cc33b49df8b5e0a74367866713be2952763c29d04d53af61688b2905f2099275cc3cb08ca117c2f24eb1859e09a2749c1e702dd29865c58a609207056c0af815910f601544814b9d874a28aa5cdc2bf0c6e19da5cbc25902012e5620183e8972708cc0ef4b8d9eb21b8c59f4b8b873a11641cf46238b26188a5c3c71708ba11a42ff4b858d761ab25c1c27b04d12e061d881a713ce170c5bec7b90e5d2dee1ac8ee696f30edc7b54b6f891a281a5b6c22f043e0d425b5c269056609aa508c5a314212696189817f134a3e7a47cc4570dde122447c848696d30d8c1e8838296cf0b5c14d826a96c7003c75e4b618e92153c1f44b5f805603625aec6cf1eb52d6603a8b3a96af059c0b2800f168601723cfc48d0f3e3dba5aac16702c23c525a9c58b02ce163c0b2805b00c600541e04b43804e162c0b3858f02ca0f045a1806296a306747c74b07960e0e9c5294b4d94a206745614b4996aa0e9c52f4b479366172c76c4b43868e0d2c0e080250371062e08e845303152cee00b8a7a966f065c2c5857d0b6616d426b4b3187620e945314b2985a21a9a593c2b7032d2c5e15d82b3032d2a461d8866f06ca2a442e240df8032083c0bf40dd81ba001c06f4b1180b6018423387169617099c581c2ed04d52ba61598ae18b4605f2567c06100b613a4233859089b30024005825d04a2036a26ac4d90aee1352563c4510a461dba55dc3ef07e21dba55bc2b504a206240df4a95952a3ac41354a95863a26640a9855309111e462028790841b13bc273839c841716d4016851b0a32153c264839e840f08341038350840b081410583508f3f1e7c1b2463b85f218ea548c77d0fa52a1e037843707cd275e01485af13ad2a0e21e83e6950313ac3384a6d8b5205f2530c3cb07390c96192855f02a529760ed8003000e06542cb817a94b307740ef81f903e608a41a84a478aa21a8c36b4a4386360c4c0c64a3b863e1b5a371c54d0dc528d61f98362945308540ed4a11800e00040ee81db02f605fc50782ed142128962d685fc9447075c0ed8a11862a09441a84a0f82fe0aec0bd4a0b87620d8a504c489090e139c26b4923805a248a501c0e5007127d600981af13e927fe01485af047206624fec9dd007127de29a859093eb05ec17a817c93df00b41cf49eb80e20f9a4f2c01314152786333866b13bf13ac33b49dd8e0a1dfa4edc3a706c50b0e16181c0934f16d475c46d992661712115c06d045600a42d789a70db1276628984889397)))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c3e587f30de2073c675892719d9147600b8cff1d7a0464093848702821084276854d09ae16444b28519052f165c30386cf0a3a17ec3338225052d3b662828ee29da71b3c3524ecf8b2e17e42e686a49d8f165c30482250bf9278e03489e299df005c67784c9098633fc75e859104d2099c18982930b2e10bc3038ea50bf208943a882d106a13af600b84a302860462752c42f0c0e289267fc16502c60442677c02d0b2e12142288b8b0912128c106854f0d5616440b281109737094c07f4b6188ae0e6a574c9650b21272e11689ca93c70b3c4f1821d06a10826108820906a1278e16781db03ea0d423dec1ff14521be45748cfb005a16642cb88af02aa278c67483a10f792ce603588f89217242c6534ae9805a2b1e2cc8fa4957317cc2f249e3805a05b41cd855509a6139c4f14a29994a257465383a506ca1df4514859492bb25746524a4993960d42523cee51d8a1edc0b883650b7a18ba4f7c22d0329252e2e58729198d23e621a8a77171a0f9a457c29d04cd1ff6668848d199d0e4e0358599002e121408c800d0992130c0a1839311f21642181c3a706c90b2e296853507d107fe4f787fd03fe0b2c1818a010812122c2cb8485090e132426180170232050c2c88519085e19e420786070bfa17e44a583230d3a070c4574303891633dc246830319e922be09885e48ffb07fc64e89ef0596329465687fd194e22bc2e385cb129732bc4a48ca08ffb336c66f87fd0b8e172c671894919ad1ff633787c70b2a1fcc3be894b096a1ff41334a298b8e172c5144a33833e2c6a514cca10eea32ba511c5cb07b5284630185e48813122c2044a0789861212500ccab091a32a24f7c2cb13dd27ce3e58f0d13450dae1b583e893df1c6465242cb993a07fc165891f13dd1f862e58ceb1ece08540cf83a50fc127be245837d060632a24f1c4ed024d26de1d283848e0b1c143ea496580d610ac47cc3ff07cd0c0e00b88f909090b2e64f895d0596067c1d283650ef21ee4181496386ca3ddc57a42cb859633fa4aecf190832214a4adc3a71ef5252616d8268927f078451449218eea331a47cc117090e13b42a684d68d93144c409836b91f229da0ffc1ff06d6327437c895d0916248449f86c912c6067c4ad89650916165c4a485cb0f9622d439b87b902e2189c2e283a106ba28041cb46c980d21adc4a98f67042a1b224b2c4851a0524fe245893e92bb1be42cc8597193e25744b1896512b622bc2e385cb19de33a452a88bd134b26b4278848492b7067c266895b19d125e6296859092cb339c67d819f099a25943bc877f0efa3a7439b85950242071c0b749658b2e0d9417083a11ed62ee24b1ccf319ca172c457495d92a63d9c101821512ba085403486b70d93067c59182db0b8e1b224afc72f1d3a04824aeccf319f613344ac899f0241256e2e582670f960a34786818492b301a435b859706ce0d941f683a1073a0e5c0008027085e03fc1a7494b8b2e0b841b28bb507423daa4a4c80719d124fe66c880719b924862458cf3100e33ea48fc48d1955245e08c826704d20a543464807899a12123f1c8070e851f8659181830e7e1bde3c4877d16d10dae0ff836b0fc61bdc3f08ca7115e242e2e58ca0920305c431385c4915f1f2c786884b84ce204614689a28fc333346678cc70b962e7425a8b650fc11ef62e587768def0dac3f180690d6e3d9c10a86f70f7a0e94090880f933e0d9237bcaa10ded1f8e66d8cdd0fc6335c40185cb100f122c24284b517391f8e55280690d6e1bda3dec48b08121bda1b5c36b0f7a12343f18803194e0b2e0cf80a90595200e66b87e119b51f8e6668cc70fc3172c3a147bd99d633f42e583a5173a16543be87bb88e20d923d0c5c70b9633ba3ccc77d0f250dae1b5877585b6254a1b5c36b19be33f46688d0b0b8e1f2c78687259ece0854090436b891a1c947b382150eae0dac3aeccaf0b8e329a3abccdb19c6171c3a1c3a50eed1c962468ccd19aa13fc2e387c70b2a1e843be8ed71ede0d941bf83da8e47067c1d2858c881305940b18114853710242c841ff83fe1be4133826905361c8c3908ca88e47102c16e833f05de0bc408fc06b0b323c541f3811f01491c8628988b28e3f3bc4781871d89da0e5a38cc4351e311be60818c9a8dd3044479281188d932ae437b41ff952e01ac35b86e903fd099614a826683ff01ac35b81df03ae099411881ff0d911bde13486e984ce0b5416786c9852a0d4235bc1f50442076a339c15d12c919760af87bc8c67057c56346318b4e2692316c071144517be00b86e88bdb183c31645838c1e281a074c24d01d1159e15a8ae88ac7100c5b041bd8b4a007c2588f40837706f41a281ba8ac307f4508422b845627fa065c54d019514a603689788a4f08b44db451d8b5e2ce228dc4f1173511462da89ee81bf168c06f416d8b6a05b2210c2c50e850fe627587e286db168438c43318632291a193c3570b390c0e1d283018c9e1712170c3b106c90b2e1d281850e7e3a743c4877d116a0e0c1e8835e8563117407e42ad80e20fa2125c355115d091658b826683130b3c5b6413d8a460fe2074c45501d21c8c51941398a3a15d428d41378a621b12098c24f047504ae128831b031208ea08fc45d01fe03f4007800d014e009c38f40358b2e0fec1bb845907cd00ce55e8033027200cc55e812f0069) (ReplayFast.packedGroup 6 0x5bc49f81209203097432a47fd81de027a392c1af13ad1c6677489da8ce3066c02d4655832a066415a81c08c1b069c48045ed8b422fa22b4c3a7070514761d88433834e3e3a20ac05d154e016a071c3a70f69028e07180a2871f10643da43218642054207cc29d13fd03ae1498198814f08b40cc40898112029c1c780eb002e10cc2cb802d162e09b413e80f9082910ce0168eeb04da0d6c2cb816d08a212142448b8b14c20e8424584a30216153c2c881671542016c0cd858c882b005c016835b134e065c135819b04a2070478f835116ae2a844a783a10916163207cc0eb099a165c0168b17002e09f414c8263082a08241a884c9005a3bac2cb84330bde164420780f90c1a179405286c5021a10842434433836227c220ac0330196253a164c4150b21078e2a78eba81d715a40168ac7154a10cc28e859704da247c6818ab1156633a465e84910b961d2c3e087cb03ca078c77287b70de205c40cd81a5032a065c10a829d039e341416482cd01d617b22b4c02d08662b1c28e826d0df2340c6748cfb148e172c3e044338b2e2c5c2cc806908662d64006451d8b2e00b466787fd0e3233344a58cb10a0215a2219c51d12a50f4e1d084b502d90e3e053808904da0f4c38c84330916121424384cd098613f43388c9d071e067c0b8872f1dca3a743e0872512150e3e66f8cdb19c219bc00b838f00d2335c2e587c10e963b8c3b887b703c20fb41ae85ed0b7e1ac4508438f8b32195400681bb176a0e3c0d383b1131910ce04480a707a61c6413684331776256432a8069033e05c4772890b0f8125660cf858d02e22ee439a87331dca1df43e487c10b960ec45de8bb70b06080c4ac84cd177d2eee1368cdf0e3233f2219c08907a6029c1368597198a33445508719199a33cc5d980270caa3bac03483c7198e172c3e087b70b06334c2668665090a12241cf8b8b0a5a3d421e9c089014e09b438c83d30ffa10cc552819f02e21cbc77287010f721f042e58bbb00d233ac6744bbb8caa332c1d88ce687a70224053871904da33dc68083d300d2329c3558cb50b96040c67443d384da19540cf858d1f2205c439a8ee50efa1e8c3e08bb90b960f4c1d88bbb176e11fc10184b512b12ee61d88bb89a03337c67eccdb148e1f042e385cb19c61dd466b4cf7814e1c642cb8cc5199e33346798bb3004e19540348cb1198e14042e5856899e706841d882e10ef21c043dc8ce78072339607485c299bb01ac14d859108520f9a665cbbb091a2ef232ac5990ca92a9667e848d19f5280616a826b0636077a4aec2cf05ea0772490ca7707ce153429785168867337c2468cdc823f10cc14d40a78112029c652892112ba122c2428729023e2a94490895d0916121424387291996001c2a68ce51402135a672c007002e13b42748113010a0172500c5971401332e08f80170e5224844ae848b090a16640068025194a2a9625a890b15490f1e15f8676823f005c394892112ba122c2428487096a09b42cc806b08163c6408f8513001a106409b8025078e078467383871996339467c85c90e95339e3c08eb31dca05cc67343c78bca0f1c0514ce7998e33542e488b499b3069c0b84cbb857a28a2552c5950f120e141d38bb0945313b47784a0184fa277c14e826b033208dc16e495d92ba32924f1c3b113c52576394895d19751e863d08d010b92339a4f1c1a70b1908460b18167013d047e205833f05ee084408f495f8526064a490ca0114511f8614e81928a3b0b544f1420b845a064a053c08904da147410580a70fc2332c66c8cf3033e05c43978ee51d3a1f042e5872519c91f8664f80a70916121425a826d0fc2067c1d28171130e0e12401c2db03b91f862458485096a33343f08b9d0b9624823f0cccd19aa171c5ce40a78916121424384b504da144c3f080a719b233e40cf81710e5e3b9474e87c10242172410a8f6719c9029e2458485096a121c28987e104da3c6420c80a7070e1e043abcee51dd9029e78c8419081601ac1368aa519c60e9400b83810f023acc77288b502e617240f08cd7014e1bd435b82f70ead1f860358aa1199633545ce85c9198e080c4a986b70dea0bb43abc27706a11476044826d04161ff467b851d08323c643ab848d19ba33ec0cf83a502e21cbc39a8ee51d661df45b487c08eaf337c67e87e10d57067c1a4451d8d56123428e8cdc8d57337c28ec19f074a26540b8439384420d42105c0890416329214bc19f1ece05c410a895e8417257464e826d0e46200c3ba875683ff0c6c02040898b3207fc28e848b08120a5c016801714023af424283931dd6121c08c800d0992082c04580890b2210862cb842f0c0e17e434e85e481ef03dc0514143802e10540a180a6852f102424580170232049c0a1814108421aac5008485090e153427685190b220a5c26b46ab8916049c00b81191e3222cc791848509da25943554f238df232a2675c48d19d533de67b848d19e933be189835085370ffc14d47bd874e0e1228ec1ff0f7a33bc28e4f1f86263c7a775c5971dd53c7e18a89a699db1a846764eeb898608342424ced85e61b1228ec7bd03fe1ca428e8ca51977242c3a14ae9834e2a4228ec51d090a1274244801719fe3af42868ae88a3b147424088b3093a1ca425a859704d222bc13382c709ae0a342ab85550c0208544858cec996b32ec2e58cb499db)) (q (ReplayFast.packedGroup 6 0xc6c189831f03be01a4036850314ba0ac42ff45038ade15ac195815b02be056443d8105020e26e40a388991142228c29d853d0d2a227c45386a9171218a454983f3092e3d9435a41ed82ae2b24524815b02be05640f6850310f60414514815f02ae29240ac815b0a0621ec082806900220adc2a3893102f206d44a6493182be05640ab8a49112a056c43d810511320adc49881d905e21a340a3825f127714ec66b493182b2057c48b8892925f224c496c179122f05ac56045038a06055c15b826904fa0d4412c825303b1140e034806d14ba0154029807102ae2924008815b02b2075416d8503120623f42dd890c8a070564082810705e205e44dc81470a760dd42438917128224ec4a1816b125e24b42818930928725144a38503128524ee49c89371276140e1ae850292832bdc0818b32922f250449a892b19de25420f6c1571592292415b815b02be05640f688371046095434688a584b21d8612981da84ab077c0ee825305f60d420f6c01112322b240ab8a4900220adc2b7856b065e0cb4195815b02be0564150800d008a010c01e889310f62274082810704d2226448b88a105e209547cd88a70c5209c43b087630eaa0c2c24b835d113e027429d8895028e05ac03a81ec84ab057c0ac82550b762292559c10504d1292618e814f063a0adc011806d14922acc5b6818904fa09a2524c06d018e03c45244a5d88d22972677c16b1b0928a60ea82688c630a0c31848d985f60d4412b88d8929b1a3413448d984b2016a46bc5b50fd1234e0ae81591e6623823eec15d02b6057c0ac88c1009221ea37ec2b71451113e0ae815b11a6235c33f88d8854f067c1d2876b129a0e0c3da844f0f021e2c77287711e1a05c42e2818503060b8c153862704e21d843ee86fc947f0acc67741ff8566200c0ff8a3e970b1aec5c286a70aa214b428a495d80d225747584e61852a09dc133411b8e061df401d83650236122c08b45398222045c29c81469b57067478e439384620e4a281cdab1cc214042818e629cc339a42828e609b5736cc6d684ff1b55361679b8d8d1b0e13fc6c24f379e6e14142818dfe845301c416a822903bd29b60108a6c9f730a640c84fb58a5e0f7428c4fb180e2076a7d6c52f0a313eae2d585fc9f530a742d9866a8fbf09ac3ef82689f4b135426984e9073507ce0d581f29f43035c559cab301b53e7e2af81509f3b14f40a34f9b8a7a3d9c0a34f9985ee09a27cac53b028d297613080fc843b0b5416d86d683e707cc10e8a5c8c6318c41344f93890a00042d286e29f1b0c6c12a835093f316b421f89f89f17178c2ef82fd0a6e1b127c3c52d09ce15342c846e38dc63d024fdc9fb0c853e0e1f983d88dc70dec371848693ef3d041bb84e713ed3e061d28b68927f0674517893f03052dbe0388d7e811301d404443e588b20f92480c5ad12011976370865c92ff183c5b747e9804a25fa32bc60f0cad034e2e480d283f300740fc40a78b5e029a270c5c909c11ade03486b68a5300543f4422b845600a429446dd801e03bc011805e84831b74120471d86ae00ac15544f789ee1c727bfc3571f613b361aa8ecc9ef308b42d78194996b00b42da8cb49eef167c1254f758d761a927b9c99f05c13dc61d881a714053db60cf8f4e9eb310d47ac4f6b88320f8a7b4ce010b96378a7b1c3551ed13d7e778857f028d3d5e009817c9eab01b40ee4f5386ae3e4a7a5c6bb0bcd17a62ef85e90d493d261d2891f923e19ee3c4877d0cf53d1e1d2819f09813d161d28343123f1cd439f891e9e873d0c73a85cb1c953d0e2e485c71c893cf66a38f3b8b92359a79cc5030a0239d2797cf0d123d32d622089a9047232d41cd84e91d4a0f2a795c46707953ca62e585c71aa13c96101840b0bc53c8e35d864494c315f42c584d314c13ba60fe89be9d3737fc2e38e0a9c5f38bc72685c71cad38be2e485cb1d052d1e1f981e7168d252e136894b0c8534062e48d6e99fb3b7c3214cf79b96185c66e4cf399be185c6bd49f5828e04520fcc1f905150f962c0857908be145c1f2497f92fe27d240ec6cd029a1126224881c99d707ec0bf479d8f3a1d8a674c50507b11c4e38980b899cf3a0c30a8e8093eb27d479581af01a2065c0be824f06362c5c1a842bf8c8a18f415f87c499c33a6c3214cdf9ae618546ba4cdd9b8618546e24cdb9c1218547054cd78a7a1792207c3a113410b2620782c8999b078403b81db042a02d23fcc77d1dae1fe41b146bd8d9e3b3c352843f085e1af42c8491f833e247a665c59f1c5d331631c86a6823f047c288850b19b924064d48441047227fc4eb8cb512021ea265ac9a9088208e44ff89d70f52015c1cd411f94ee047c1f44bbf94ee2efc1f34145828a04523a7c7eb0e9d206e40d8108977f0f7449186e308a12ef615c8676862f0c5c0a848b9883e22e43e6479785b2077a36fc5a10b4637aa2b9c7970ae5170637086df0b812eee2d1859f1c012ee62d1859f1bc52ede1198f66976b1e9c24a45898b123b82563c59f0b4237ba559c55d02a1217620c885c8b4f169c2d485a51a5d169e69385a71ab12ac60cf8e92934f269c3e04aa780b61ae40304aa58b4230ea508c59f1a39273e0f389cf1d2527c652a8db093b70a344ff49a79d8a216238cc3a70e31196e1f6865b070525661d2878b0efe19ee1c1867b10b1252e33685c4923f) (ReplayFast.packedGroup 6 0xa842ae8f5a8117030404588d8820f025404782b904d103ce128805a8187004c56040c190d2219c0e2886c817f165c2ef409d868a084c0098566812b00f418e808f02a215d4082814705e209a2047c03d063a023c077814e811f00f418e8151007a023c15b800f063a055c0af85530aba156408281070282053c241835116c63b842cc882d09b220bc4188829049e05fc236882503de209a047c08f001e05740af809501de019c40f800c812b0ac401e408f807a0c74045c023029d021623185e480870964109403f86260a8201ec057038600f4011803f008602740ac8011020a022c05f82fb04b202540298ae10425010e01f803d004605740ac8043020a0212021c03f007a008c021800f01de02fa021c03f007a008c02b809d0022041c05f80f300aa023c0218357001902fe0af815910460032047c1e102b20124029805502f20dd404780bf01820d74423800c8183212400640bf908a003204ec03f007a05640ae8835012f008c37d4085906a1bea01fc03d00ae05740ab815f02b2019c01f808510c603c405f88df038a238c1788a3f0571021601e8085056e03c43468ab2811f29fc0f38b24810b00f401f8067010a0bc47cc40858ade15ac196832b02be05640a38105020e14ec29e88991142227c45386290186202479687a704e6125c0b5835d1126016444e403f807a019c02b815d02be056401f8863112a0bec0d4403f807a01bc033800300ae070c0ae815702b203c4060803f05f6027410989b9028e159c2d1853d0d1a0d4418f86a9010a23a447388eb11e2238c34581f0810b014c082817c807f00f4079806f00ce000c0ae815911ba015401f80438a76105c0838378807f056401e806f00ce000c49b8a7915b60fcc1728ad0807b015c0ac803f011e010c024805300aa04140838179007a021409589351272025c1ba893706ba2b4204bc463012e0cfc07e412b9582079c53c403d811e00fc0218053009204140bc803d02b2022c095883f122e210a095c03f008600f4024800c8117210400640438086057c0ac808f112a00fc15b8057038600440828107011604ac44b81c511360bc43468147048e14ec44f408b82b2057c44c892f1129010e0af8159011e2254411803f001e07b444f808b020a22640068043125d07be0b58b3283db05640af81ed1136015c0e18263113200fc15b868d011e003c44a810703de225c497824782be056445083ed00b206c444e837506ba2aa410c8b4083df05640af8899112a04ac49741ed811e003c0af8159112a00fc02b81c3038a225c0958893020a24b444c408f807e2acc02b803f05f6023c0d482b702ae0c4c10441a9838615ac196832b02be05644dc8147020a041c451853d11322284453862903da226c18982dd0cf206a20f6c6290ad60cb4195868b03531d7c35a403f82ba057c0ac8863007e023e17d809503da16040a3403f82be05640ae886300ae070c2b8832f065a0ca42b281570062237401f88e3038a237c095831b04a608ec46d818105260d4417b88e102d606a43a289e515ee205c3ed82cd0d96091c2a388f2807f05640ae88dd02be218c41a805703860c4c13188e10572023c04280f5001a246401f823b11b605e446f816b153e086458e41ed812a1c5a04bc0971f29015e56481ed03de01a403682550a0605640ae815f10c62974003800300ae3b542c08463028e0bec17f85e480af05640ae815f10c6297402b86b916220cfc49d81468a07095456481ef00da01a40388007000607b40ae815f063a0c940a985750af2154c2ae8ed1028e3b0c19f82ff01fa21e4354805d10e621c4436868b136a2e241e7886e84ab2b240f7806d00d207b40ae815b02be05644608861063a0c940a98a5d0af2157407e820184a617fa0f8c3cf171107be0f8831d03da2b240ab81ef12a6077c0ee824f04020d4415980110a7107be56481ed02ba056c0ab815f03de080410181f7147e0ae412a886085733b0c008811684ab07c418e8ac903de07dc0ab820106a20ad415c81ed02ba056c41988d511860ac4011800d02b6057402685bd119907be56481f1063a076c12a81ef018e0ac618e814e83df07b4564856b065e0cac0ae815b02ae057c430886705e21a3451f82b9056a21ac43b886502d607bc3aa880b0f6616e443c88750a7a174c008834f028d095610f814e83e307b4564815d02be05644318255114a07c40ae81ed02b6056446082f102be218c56481570d1a28fc15c82b511c223bc46d82b111ba07f428185bd0b72067c47288ed0d7217544eb88d31d8619045a5450382ba0564477815b118216e447685d511a63b0c3208b34856305740ad815911820bc42b5832f065605ac0f7875510161ecc7ce88f083e305740f6815b02b22304178815f10c62b24197832d0656055c146803100ea03bc07a80951ece1a3451f88dd042a0ad447080df03e2236c3a9816b0e8a2a7c0d481870e7a02d212ac50302be07b40ac815d10c6055c564815b11820ac40ef825505720ad446d815902ba23bc2dc85478be223b2281c15f03da05640ae886302ae2b240ad88c10562238c479895303ba095415c82b511de236c2a3850302b2057415c82b311e2234c3408f891731151e0ae815b02b2230417d854713721aa22a3c15d02b2140e2ea85b911d90ac618d831303bd07b65648157149207b419983371486))) (q (q (ReplayFast.packedGroup 6 0x7841f6819107ba02342ed8a51031e2b0c1258b310865063e0c7834b06b6162c1a3816102c6163c0db83cb076207c449581291225063e57c8a5306ae29f40f0816702c216740c780dd153627b438487011ee1063e0f0833903a209ac0c7820f15fa294c3d58af884e709b467f405183da0d6c2c7858500a106460f68203032107560818ae4832307b44d8803303aa07440fe81e10bb617742eb843d032107c60d381a1163d06460c889b108320d6c1f6858b068e163c1a5824d064e0e541e18b31038219d40f88273055609d43b58aaa84eb059c0b0827512dd0aae3b58a6284eb059c07285b9116d09ce3b58a84849b0d5c556419193620d5c0b083ed02ce035c7bf832703222ab4126419180660d5c77b8285090e0642126c58b068e19d41ad858f079610640b1858502ca045431f848b0966122425a839116622cec10d83610ef21dec759870b070227b4555419186b60fb42c5834702c616141a58165096604541368263038206445728ac3158a2d34575848d1f21091e2d783571dcd026e0b381610135086e2c583470cee059c0b08a4d14ea29c4337896e841f1f7c2d8859c83e3059c0b0816302ca262c47a892b1226263c4c688a912d61b84126852b05d6115418686730a82152442f83dd130907b604681ec82bb0d5c0ae41ef8432060a0f6c34b068225f4109408d841e02320e9c03306820ce416e409b927a026c45680b31139026e0b381610ed90236046809b03a60fb420581ec83a70d6c0f083ed0afa163c2c283cd082e083c10185db0bae026c046821b03e207bc5908b2b048e2a84222841f03a608542d785fc848f059c0b0802904e507be0f8807502ce058457f800903de091c139c23901ad091e2c7835b0b160f0c1e6857d02ce05842228b31108a20ac42b8855015e03a210dc5850b1e0d6c1e684170bae176c101820f03c20fb42be8339043604c4123844504b30d5457d424786b6162c2c785fd0b5a0f045ab8259048e172c13a81cd058e00cc27e89b30f1a3b1413942758e9a1df4139cb3106c5096658f8b211542138c595421b8b0a163c1ad83cd082e023404d8203041e07841f6816702c2086c5aa80dd01b208540158ac302c6059412385cb03961d343be836704ab122c089421b87da163c2c2835b079a105c1078203013602342ed81e10832110412a821503a62c8410d824684ab110420c83ed02ce058406b8009004609545908a571656172c1d38f0e84ab10641f68339048e1a1c1638aad0fbd091e1a3834106960ce452f8b3d16922d4210dc35b03c2086a0f6c35b03c22cbc0f6821b968607be0b38165082907b659781ed03de07c61aa8f2683df29a45b983a7086507b65348b2f168a0ec45a841c5820635fa0d4c4ab095e16420aec0230555056e18c82dc82a709d4133414f8aaa134a095c4b10b4a190a083c3a51ef503c614e8b03115d033e2d987e0819b122424384e70aaa135a064c199004a0702063c19704a20662061c02d044a065412f8a24818317ec21f86d6817b0af4133409d89da13cc24240959d2a3ea4047c4eb078d01661e083c9002a149202bcf130ced015627385370b21013e18a826a8093012473d85051b6d012628084ff1b7900f60af815b007a015c04a8023013a0c74024882100aa013c02c800d110a0334067806f0f5222240478151111a0dfc2a98b71160a1224447850116ed0156008809d063a015c15b80950182057c01e815b009220845b182a10c8e008c05585710ade15ac1948565001a017c06680cf00de1ea44448151111a15d42bc85530abe223c44886cd102a20643d2879b084a0f3c44389b5082e222c1ad846d09250126011815b0092015406480bd001a0d541ac883910762b541bf883d0ab213b426840c182be056c01e8057012a0274060818100461bec18e80ab0ae20cbc194856502b6057c06680cf017a21fc3b28151111a22242a9855f0912224410d875b0eb21d9c40c84270d9a12e457140c18046166c4108053018e065204ec15902b600f402b809500461f74481815f10f6014c47e80c3120e030404e89110cbe16f448740c382b6056441b815f1f6621ea060c03d02b6056402b815f10f6014c47e8095120602ac15b85710652159404e86470d9a20643cd842706fe0304484409d8b7a243c27c8ede812b02544cb809500ae00f40ad815f02b221ec41b890300a623f42dd85bd121a243c2f584f91359025602b803d0562240c04a815b02b200f402b815f013a0ac4484805311fa0adc060c5bd121e19843e2409d90f626644464095896a023c02b803d02b605641588903120e0dfc56a408f80ae0adc01e802707320e7c22883a10b62240c18e82a080af057401e815b02b2230402b82b08117168c0bd4057807a056c0ae81591182057c43080c9119e031c46380bd01e2008c18e883300ae055c04588c5038a232c3f5808f06a20bcc168800d0eca3e7c02688d1089e23341cc837f16fd023e0ad815d007a0acc464808b118a0ad4461816b02be21840ac88c1017a008c41980c30019022e0ad815d02be00f443080ef00ae070c045833d0139022e01e815b02ba0564460815f10c203c418e81570f5e0d4201ec08f007a0c740ab810705660bdc1a8808b01e2054c2ba81468117004404a803d05ee05740af805704c60c740ab82b306a2022c1288f8d00b600940118153064a) (ReplayFast.packedGroup 6 0x5a403a857d02c2058c1a0858f0b0a0d2c56e841707e601f403f890500ee04bc49b895504260ca428c407f95ba0fcc55e857d02c616140948133026a24745a3851906522b2a03ec16702c2058c05b407980f201ee5698255027d01e64be807d00f6106403c8081017227ac0388abd07da01440ed8367042a1de43bd87110e1602d4094807e81732b0c03a834106962b2c10981e702962af2040c35b00ea059c0b081630b1e161456e841707e60e04443407d82c60594245807d15ca12344b48ad280fb122c03d841900f200dc0b3816102c6059412a811315a6000c00e8011091e2b0c5288abd00fa020405bc8870252227a040c3f307ce2b7203ecad300ea09b4525816702ae058c2c7858502ca0fb40288417029607a40f381eb1596075c0ed8263042a01f438780b5029204a44308883054a062a03ec16702c205943838ee51d8a01fc0b8836302520ac203dc97d1586186c01b834100f601e403a826d0b16059c0b0858506962af408781730e6a1cc43868ead00fa02040c78ad309660fcc56e80b71596084c069889515e604b428988aa816f043c03c8ac3006e09b40b987350e1a020403d8abd031e2b4c1f98add00e202dc05c410f957a00dc03d810f158601e4136857d0b0a07840f38acb0172001c0388add04de05c439a8ed713362bcc16d803309fa14541ea84a707e62b4a137cac302ce05940cd805b034e294205cc037091609b40ed8803042a2bcc30887130e621dec3f38171020618bc57284a715a616f41b2407b80f200dc136807b129e000c0008011016e2af4561826d02062b94242814b03ce2b2c0ed81dd042a098c05c870f1dca05c40cd8b4d03ab2cdc562414b82ce05840b18895025221f205bcac303c205cc3978735157a1c4438680b701d304a403e407b82c6059400e811280f3058c0b280e514a200440898079006e122c0728a51002209b40b381650a52009c569805b00ba066c1d0858d00c901e607480e514a2004403c814b00f625f41ab834702c60d2c56181e7159601c47bf8919158a06e45a1819f080624520a5cad7006e122c136813f094e2b4c4be8ac302e61e6439a407981ca01dc03c814a831f129c0ea414b94a2004455e810315ca129c569818f00c903a607484a7027f2b940818abc81d32b7401b848b01ca294400880ab00ea09b42be816702c2058c2c7858502ca2b4c20b83f300ca063c7c880770336241402d80af004e111448d406592fa2b0a01bc037003a33fa01bc339072201941978a7b07da03a454b861b0b160d1c0b38163068216141a5816515860454259803719fe000c008881314a21b1407281c11d720cb413a403786720e4403283ed15a60cbc53d858b0b0a186c0b28163158604542598abd07ea0fdc0748a970812292c0b3815706820d2c0f08213055a27ac20c848119fe004452880e5006e052c094888110c2223413784dd0e3604fa01bc0e502ce05840b280b710c61c3c7728ec502de00dc1b2406587da2b4c0b3816315ba0fcc53d80a501be080c03243818702227a1c8c0e9152e102419c8ad3065e29ec67f83670006004400e87790ef6294456187110e1603944f6807f03ce2b2c666838182522af2074c33907022b4c0b3816119fe000c000801101b2294420c80e907e610f456e40e98e3203a456b4381865e29ea1bcc56d01350ce600f8cfe865f005c67f408b83fa022a196ca5107622b4a195c5b102750ca616d8b92864b0b6c13542ff833a3c240c242f7833a05c2175c741030d0ae639f8184856300dc431419183223c5a157c6f1055728b450f8f16811b059c0b18211011a028213ac1a7115109560b18165094e25a210dc40305c9083e1b8848683e306740c141ed8c1e3aa20e8c359039716bc77341b78b96072a0c8ce9f1459026e4be809a82630d542d68ee681d3059c0b0844116bd026e1a0834b0426064403283530b420db42ce809b0b5a162c2c783c88137059c0b1801b01420d4c2d0859d000e0d1c1a5816500b616bc0dc406595a606441a58341042601d40f0858b068e059c0b1858f02ca04c40db80a1000e002c033859d00ca017402d83c10b6a06e2032c0650b1615f41a381670b1e0d2c0e083cb0b5a2cc4222809b154229345c081a701d222a20dbc34b06822d64109413183220d2c1a0821302ce058c0988017014104c656981e102c605940018007158604c4089816702ca122c0e8820f0e6a01743be82e114bd04c6001816302ca09540f0834b0682084c5698003000e019c561816702ca083c02e8131149a069c1d882ae8263000c0b3800702ca0784569834b0682084c0338ac3041e01740db85d90b2e15f42c281ed0262298428a8ed28263165c1ce816702ca01740db859f0bb2078419c81f1099a04c410d83b114b609ce10c867c84370abc0d3821a841f162c0b3858f02ca0e841e58671055d07c61a3816702c60d2c0b2805d07360e740e08655166e17dc35382630dd107b62c581670b1e05941e0805d16620abc1b281a70ef2298c5348eb303a7107c1c141d184e605ca0dbc57d0b0a14640e9419180a20d2c1a0821308262b4a0c7c16302ca063a028c1e107da058c0b281d100a2063e67f811304da122c4ea4051831e07b4028819103fa00042ed83570b3a0d1c1a585ad036d07460f681fd158506de0dc8b52832301441ab85db15fd063e0f6805103fa)) (q (ReplayFast.packedGroup 6 0x1b6c3b442c589f20b1433a47ab8aae3dd23d4c3fb03151e962cf8f228f37067c33b479989e2146c76f82668edf0d6445e8f13155a0fe452a46c38c321f0231ec6c30c791db61f18395073d1dae13387658eca09aa0a5c42902951d9e2468f7a87f316642cb83f913491d960638199162e15823b0c27d14091d7e03783708eb7122424385838992127c0c540c58c1e03142c1417d803e16a4140817d04cd190e1a686428ca3165c321439d874a19420a7c39d029e0e6a107c5a5094a0dcc1078f408aa7171c2a9443f887e14023acc5c7083e154a3aac28504cd1d4e1ab835518251d16142819184d2099c163828d03211b560a086e8853f1b5414f89e08e830a0413482670b4605f239ec54d0a311cc61d28af48e170cdc14c81be8be31c6c74686151d150c8e0a983230e1617c4112816705de0bcc7ae471b8c32185c74847178e2e39b430c8e648e2f18443098e688e27040c6ab470f82063582385c32302a608945c1816682a70a4c0a943eb80de0faa1efc00700063d041ba859707be0e6a384c5b1099a1c1e24484850df70e7c5c5854f0a5a08340c546f3854a047208fc06b023d0e46176839082fb0c4c0bf817d056a0ab2376c333067e08ea373c60f0b29162e2d5858a8dcb0e940e946e385b60636134818d04d517ce7b38f250be63c62366c487090a141c262818a8d971694322801f04d21b262c781188d7b183c3378f4c83af079c0db403d807a29ba0c6c2b3031a075c52180408d73171c76c41f9803a07e40be817f04ae059a058c0b103051ad62cc81dd03b605fc50782510ac11ace1d5899513cd1abe2018d568d37007c2a48695880601fa341c1a70d051a3e29d811289cb0e9427244699b6a01ac627408588d202121c7c48b071e17e2345c3a514191a1e03883708693069c1a4468580c2016c23383c08cef25d40b846738bfa15bc0234671874a196a330c65b0b29197e20f89288cbb0ec40d3817116fa171232dc7890efa19461c284b516ca0d92320c5c71cb518c620f876a89cb1cfc39c87890e061df43b88383070a00e401d836306ca17142e1854309ca148c32e462f916a269c759865a8687264c328873f0c4e0d0a316c85906c60ec460a4629916a2c8c3808eb3075602c41c1462396ea249a2fbc4a7100d058e0b184888bc335b42668d5e8bb70e9447d88588b7b3b4408945bb89da044a058c0b1007116e609389f48b23098c662458f85e63e722c6c25f056a059a2c5c6cf0bf516162a580b3103915f616b86af063e09aa2b8c0270de60edc56c425384a603f22b7c3230dad15b61bd896d06e515ae274818a8acf0c4c156453f85e6059a019c03315d90986254848484030984100446d88da14fc3d6434d858a13e47784045808a3c0a17dc53508be062a04cc463013102860078067069a0bec0504565899612222b0c2ed062a059a2afc3f30ed5156630c89608aa7186427f8edc81d716bc0754275845a077c2d780a7062609d22a4c7490b422e540f4821a8a8f185c50a8af4878712941e145418d3627a40e7453d88b2062a29bc5570bf114ae5f583a517d114a60818bc08a4b15542ab86008a0713bc5274501885e062a279c8f702e513ae28583e889c7095c2f044d9976a1dba20ac01f094e1052268c77f0e6e1dec7568007139d11462da84511716153c0c54497965a1dea249c5530ab212220d8c1b10366059a204c55506ee115c20441e3890a078c2444483894a105222accf70c323372227c33d057614e220ac415090911167858182886711642328b5c884f09ac1338f1f05da059a212c1a1152100ce0198630882b00cc371439380660e4a204c03313ed06a601981a880ab00cc02a43dd80663e321e1c0331f250dae019836a83ff00cc0ff439580663e1a1c8c033147d0b2601982c8870300cc5df437980661af208fc033023d0dc601986c8853700cc14d435180662ce21a5c03311f108260198208868f00cc5c6418980660622102c03304090d060198a58840f00cc103433980661582197c033159d0cb601988fe85cf00cc4ce42b1806618b2156c033130109d60198684808300cc020426f80661b9a12ac0330dc9084601982e683d300cc35941d580663d420c7c0330d1d062e019859082cf00cc1a84165891a3b220b1c0330b2e0e7c2a78b8b090a3bac4bc4161851a12d4493414b87f6052c0abc00307cd04fe019813f02960f9c53b83691f0e0e5a0a5c3b307f60f9c1bb800715b1052601984030a4a000c00088f8827f000c1b883e6825b01bc77a409981322e5a094c0fd0e2e1d82087c5a108061d240018376817300540ae40b7800e0172052c4a9050a191204dc4fd00f502362cf8f4a8103079c3768e9280ff01bc541407d883e3e1203dc3f3136501e677c8a1a80cb004448c405180da08cc0ed403380662bac0b18165157a040c57282850952045201bc5af027500ce0b3816300ca29ec00b803300d20284108805100f500ce01b806514f6005c136816702c605945658079000e01ac55e8add0136172c05283ed0226122c0818ae504aa2b4c4be8ac31f223b240cd84fd00b600cc2448b4d04c6075203cc16702c60234108837915a501de163862280cb019403c8a97157a040c572825500ee01bc03c8a97006e09b455e810315ca095403b843d02ce05845aa80dd01b2294410a80291b562b1203bcad3157a) (ReplayFast.packedGroup 6 0x18ac13683ed07421ac4134839b00222a3c0c5845d08b6017c2b385e491231bbc20bc457082d223e2cf8c428ae718542e387ca8a0310bc1cd4425891616842cf8501084a223a280cc4511161874065848b0992130c2cf8c430b4218742cb866f0c1e224401681610fea1fb43be8ee50ee21edc31586b10a0215cc0d389e7151e3ad42e281e10316180c1d08b610bc914062cb836507422a3c280839a91232244631488b8c3a16842cf8163090a00b4013848b111631a46318c6b11232ba45d1488b8c3a009c2d0859f1116223e63e8c95175a22361d880a913c5222e30e80270b3e109662185a1187610945cf4889833e0864591414584fa128c0a248878d7e2ca230ec61d1549221666c8877930e284a30ec59f1886221c442838f05da21dc5458a8919220a7443a8267004a09b45d589e319b2197477287370c3a04f43e04877891a311414e887504ce00941368876910f22141c782ed190e320c2cf85a1053a321463a887504ce1234012826d13c62e9a442cc3d154a0e3c2cf83a5188631043e8c48d12c50e3e2cf8c430fa2311455282ed187a0e9432d83a50cde183c2cb87d30fea17142df81a70c062e7c0128875051a249c32c84b50d8e0e3c24246d9834e0eac36c8a129107009440f47d185da22bc07889df0fa121de4f18b9e8fa30bb414e826b0b3e0aec0ad809485db0bb461b46238fa61f443be87f30c460d92176c2ed18791b86167806d0c4f1a240b342ed85da268c39f87890efa189c1ce8aa48c4f0bb455289a30e721dc4772873f0efa3c340cf859f074a3d1c0b883650b8617143708627151a323c09e846f0f9521ae038836a8f7f21dc3c542ed986e0a340cf8aa50b3e21ac17687bf0e5e133c0b842ed990a09ac13382ed05b60b541368c8902e218443978ee50f823a742e38c8100e2060c10a868904ee059a435c28d04ce067c2cc859704da05c43978ee51d3a060c3df8c8518e208646178881191221ac6278c870206183c64187c10ebe172c64048818c2217243e047bf9d3a060c10a87b91d66165c1d283830f7e170a2b9c5a1174904f63bf878b074a0e0c1c2885916d20d942a18447027a148c26d857290ff1f741b246b3854e1aca43ec19f10ee1f74365c78b073909e613c886886670ccc19f82d105f10b9e14286ca84eb01c413a40c18b2e059c0618225032a163406042bb845a0a7406780a704ce09ac15d800705aa0b9a43dc4b509fa22e243cc4cd02c50c163b786cf16ba1314767860704a9075e2cb87350e9a3a4c18281d68f9f079c3e747118e6a1cfc49f40e9801e21ba05ac1e701ca28bc10c872f0e6a1c4438680e9016921de78687370fb521d62cb876a82c3165c01680c702c2058a29fc3150a7d014e16080531de10cc67d5833086870ad415d8266815309b4054834290bf0cdc42f47eb881601fa04cc071025a01fc21e8b9304661fac0ed809901b921ce0d88efc817b0adc05e48719de628b2437c3571f4521b61d88a02907707640c782688fb30b547308166884f165c41d42458cde183c3ec40c7805a031c122842690d71b3c52a8aad0c6a199a434ca0504ce0a4c0b342f984d61ab413482f90566059a433c4070315219616584ef10c710ec0c548618872062a42fc25d1f41215e1608b268cc7165c30085250cc63e9242ac5c90b96398a1cfc59707360e7c274885506f23e9242ac5570a9a3b3a424c19f1a4d211e39b8f2e908b141c0c5484386aa04ea420c63f0c8a13c476f483f8cde2c04493483d8b6220ee0168765915e0a743b248398756068441bc7b9060113d60ce867680af0cf402b84f488a330c40f38cce841b14b4106845085130a243934715874a1c545ba83848c6b18d4047446d89b611b236dcb850f4912b625689fa82b31b6c0ac48358c1e271a076c4df01d915662e38558812b0a7404a42e980560ba231ec59f0c790fe62cf83f88e170cd438546b580161ad2365c4b10d9509d64e5827488a300b422840c38b5e030a188c02912010536188814c904f0aec41346f389ba1bca38dc6130e3520ce00988d690631684777482f8b5a2afa095c2850255153e2a78fb48fd3004c3f44567856a159a3f3c4410fcd0bee27782fa903714c46764605867200322ddcf090305152e2e58e3082b305642a5881a81f7139c2dd405d81f601720a6c54b029914de2748467031514862aa8536865f0e940cf85cb0d7903f64bd860481f7062c27680fd01f60974197446d8a4211b2416c255091120ae218818a905317ac2ce482784ae3cfa412cd651ada107c65647a5850a1e92411c769033e2fda410c5b1099a0e5a40fc8af053a16cc3b2466984ce146e242851b0cd12076367815a9033153426b857f0a31205e19281ff83fe252213cc27904fe059a40ac00f1d99204e14282690952021c08a81270a663b02405c51307c5202620185a1043613bc1bd41a980de00ac1a540e79376039c22c81a8900f0e9431742058502037a0dac167040a06d40bc426584f20992401c359138634f216cc2d902cd1f9e0158b3e8fc3008c03380ef1f411f763bf87370ef23a743edc1850c9605c23e2c2191d7e286a190c02d0b6a0652124c6bb0491036606c832101b51ece1ac8aac8907000c2d2848281db0aa424a80ed0239032606481b88b0b145c1f140b7800602da1a6c34d022d0c3618685848ed32fa40d08dce89f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145c1ef8533076e0af2213c34b1a8a015c235811f086a01c449082f4880f208c0d3876887cb11ac1c0c61919e50d2e21a8f1900ae0d2c1c0836907c310d420183e2878f18646ae43818696015c235811f086a0bd449083e1070215c41b44381823e015c23582f50a9a145c296853309ee10d42d682bc85eb10d47ac82f5000e1d2215ec119057a044a1a5c11f0696348408f843500ae11ac1ad82f512420d2c2d6800707360e8425a835707021e7c508859c870317241a584350b5a047c02b846b06b60bd4490800707360e8427b81a909fa0f8c1f686f908e630cc1b08ec50702343c01988811a390e063bd8ead09a2079c50d8d108697040c02b42f580ae11ac08f84350b5a3d641cb8007004e0f9453b83e70a5e05262e7851680af10d42d6835702920d6c17d805714ee0f8c003839b1eb213a417a8535027612ca17ac43500ae26c417d8d4b06ae16b477382f5086a16b402b8a77000e0e6c7ac84e907c60e841f6806b1362052417d84f70352101c24085250dda051c08c826d1a5a27240f38c4085eb10d42d6805714ee001c1cd8f5909d20f8c22f83a107da01ac0a482fb06b6047c1e582f50b4620ca17ac363188235d469685c909a1015e17d84350b5a0d2c003839b1eb2153427484d300ae168c126405780ae0bec1a580071eb2153403882f51eb2047c21a83570b5a0e6c2748fa50b3a0f1c3a88381008d0f1e1358267103a0f1c3334381852a0f7433142f5823e0d2c17d80071eb2153428b84350b5a0e6c274853107c201c40d482f50bce2c2c3a886010dda109c26942f585f60d2c08f80071eb2153428b852d0a6613dc17a811880af047c1a582fb000e3d642a685170a6214b421a85ad073613a41f0807100d60d5c2cf85df0bce182410980570c790d2e21a83e707da0d2c013838102920bec1ad85ad03523c641fe85cf090216142638397074234f46548bcf1882068407289fd14151a3e2bd89d3027d173e2bb854d07960e5a2c2c43507ce0d5c2c285cf15f519ce4cf8a0a8b0b047c21a85ad0bfa011c452856e8aeb1584243414985f605222b0c50d1089052608f84350d5e0f9c1f180071eb215342c2852d0292355a17dc11f086a16b417d839b1eb213a426684c909020f8c283856103151206203848085f70bec21a800714ee0f9c286850707fa281c0c542fb886a16b475b82fb000e29dc1f382cb0a1a12061fe818a85f710d42d6839b1eb2132424082fb07c5158623286728a171fbc3dc866f0cae16fc3638603008d047e21a811f0b5a0f9c003839b07c6142c2888f5909d2062c405843309a5047e21a8f19023d14ee6ab8369820634521a3c1031a3d04fe0d085c2823f16b421a811f068e0af427b8369000e04fc53b850b0b790af615e871e86d30d1c08f843509ee3d641b48cbb0d1e16f21a8cc5d091a315a1a3c11f086a13dc2d6802706a20e6c7ac834709d2117c1b488670b5a15d44fc85250aae16f430485d30d520af42b0411f940a047a1b4c5ad07360da429d413f8b5a10d475b813e823f13dc21a85ad023e3adc3b6813f800e0dc409f82cb0c4a12ca3b6c5ad09ee047c21a839b114e052c1b4876c914f16b427b811f086a3d641cd853b10160f8c3b6851108663e9229dc5ad07363adc1a382fb0a6a13242ab8f75096513de00180010695047e21a8117023213dc08f8147137214ec1f148a5886a14842a88f59000e29da451c2190af506ae0d581ad02cd22860f3873713a1028607780a0913f0e9433d43d38d7a0f4c41a489d86ce27543bd826d1d5a29ca44dc28504d122660b989d50e6a122c76b8b19090d225e25c87cc87ab183c2f8422f91160fcc1ea421f843e08bc02085611ea90c5e24983168daf0b3c44b421d94760874135455b8b2e17ec2fe855b0dad225e17a81d891273bcc0c3483b859e20ea447c6110c2a32523a0c01d0e8105863f78160811f165c13582670d46023c333420d805a0832446c8791869222e43c85990b2e3b9c61a4879911e168461d861d1126109c4458c37188221e42668027090a2e7c245888c912b1cdc786819f0fb5224e05b888b820630ca3a5c5970e6a1f4c3fa81710c9620fa05bc0b7188111763b88ee50762069c3068a9081530ec4054865c885f165c3a58edd1dc6078420c83ed0bca11941cd40b78c3a222c05b8c45090e165c217819b034e067c22e828d018e30da22ec4c9098612d42cf845d03160954283889288bb2e7c2cb802707720e6c22e801100bd1ede2e48834885f222c05b8c45090e12d42cf842f0a12141c3db8893987e311c2e3883518851ede30e859f0b2e0a340638c430c1e30dc6238c3f0a03171c212442f8c3a222c62284c90986167c0c5842f188619bc146826704da18742cb8aa50cba2e7c01383b90a0110be217888b016e311425a85a10b3e310c33789270fda1fdc77287711e1a17140c28c63076205c45d1826d04ce09a4393803e885f187444584c90986062c217861d188a167c49183a1188619bc0b089af0b89188e51d85f88acf19bc31185c4884b1f04065c7cb1dca3c343ed40b7988a1874212888b0b42223c61d80270992130c2cb80b707360ee4251818a816f130c26480cb0ace05a42518389004e1324261818b00223d8c22e805f016e0d0c0dc810b066e3e5a2b3c60f0cde009c2458597018e05843fa87ed0efa1edc523836706ca) (ReplayFast.packedGroup 6 0x123416d826912a609b42008c4a8b6f18e404d45359a323444146819f0c2e344c2e5892481370a342678355013635fc09d8d89091a0b6c0ff826900d209b4624840192fe0fcc2db409b86aa35f430b85cb10e222d43e3859519623a743e48ed70276264c6c48bd5091a19bc12288150c561b1c62486b101361a92117c38f051a34641178d8b1b32370c29a84011b4914d66cc8359051a172c09d8dc7033e1e6c7b6892504da18840f381910c7a31546608b6317c108be1c78d190a6a1a8411787231b2a035416d81ff0bbe254c0368d9305da32cc318c3f30c611c8e1c78d190a6a1a841178639851a100616d826904da1e6a197c3f3153908be29a828d045e36546cb8d8f0c1e172c3e08595106a117476b84b517ae122424284fd0916288c3a187770832364c1d08400845f0a34197822f0c72172c4f9860f1b720e944d1865b0e7d18e66d18d9f033e159e1d285668b2332e45ee8b63189d0cbe19785cb04fe10be3078d1c865f368c44a819f0cde1f543fb80a9107e009c5ec427f833e1092117cda11b6e0cbc6e04173885e0b6c0ff826900d209b415986390b2209fc356831f0726059c27e81d904b607842fe817308321cd476b822e8d431aec09d859f10820d6413186da8a6b361c1468d7d0a6a35fc16d881712a601b46248cb107e6177c3188d828bbf205c00382db01aa3bac3ef82310afa3a9412a453587ae362429e83590b9621c441a81ed116a32c425a8eff1d3a264c5ea8b630912026c624442f8b3a002c0ff438f9a3210bc1c78dbb1b1636646d885351b860c941338da504da172c77687231dca11d43e04535874a099c1368732871f10bc6888d19071e133c30b85351b52067c25c832504ce09ac6ce826d058e172c75788890e5a221445a8215196e31345ed8eb3169e3b8229ac617064a099c13685350972177c35085cb1739177e133826d0f4a122c39145358eda367a267c6171b02360c25c85de871f34642678d811b5a0d6409d859d1b5e183c1c783251b390e3e1ac819f1b52172c3968889116a0e3c65b88390a69133e68c84cf1a1d182e0cf87dd10b1133e267832504ce09b435085cb0ef636dc3058dc08ef71aac3078db9074a1cce776865b0e691a866cf8da30c17067c1d2860a899f04ec3d28359091636dc267872280ef099c135826d00ed10be68c8355085e1a846c58d99064a099c6d2826d0b963bb477287c10276184c6e346a186aa34643508d910c2e0c941338d8f04da172c3e387c9027625fc6cb46a18c2e34643508d81033e0d541928d9d0b9622243968cb7189a00ac357c0671ef91a8668c86a10c2e0d54192826704da1db477687330f9225fc09d8da28d430d5430b832504ce35fc13685cb0f8e1f2409d897f1b1110be68f842f1a2919763578266885f0d5468c8d0f02761dec6ca8d970b3a183c337832504ce09ac6c7826d0b9619740628bd70916009c243826f09fa1a84217477b86aa04ec68c8d0f1a3a183c192826704da344c3b6c5cb0d551da643a859c8eb70eac2a342799e6a09e20b8c7cb0f821ddc39b87710916252c0b8471f8c06178a376c0171d9905f60be8e96806700cc57a411789620a1408b403392662c6a010c02100651b8610f81de8d9b062416a86e0869b007c095828509620d32357c26d1dd91aa61d387d08cd7067445a87c11d3a3b94332c1850c960bda01fc267007e09a2331c3a510fd192600980328c172c6c5be8170857f0afc24387a50c15109e26684c9098616942528457084e062a31ecf731325187e30f85c48c1714c428c45e786aa259a2efc3a5173a3dec3b385c7091636243d28d8c8b9f12e441a4585874a167c6c48d8d0c22171c2ca877d0b0a1cec6c34585874a171c2cf8d890c221982083c4b5020d128628484a08aeb009c0c5843f07722cfa1dfc4190d1d0ef61df83bc820f122c08344f18b561b3c45e84f107c515c624587a48ad71e2c78687810ee206844c986490b8914f66c5860f1b1114d65b18bda8a5f06141d2880e8a5b15342b544f79982107c6df44d19942351c20f8d48898f0eac2bd8f05070510b60818d7487c719945de866a87672ff40cf8bee85e70bcc18982dc871b1b34286848687130c6c2ff437587c610ac43042118b4a129451e821106e50af62d08831172a0af42f142fd885a218a15ec2fd026d000600f84a702ea0dd41db801f0002129c264837507660e241c6875b031614cc15e44b3803601ac2a444738a0e29121f4c49f0ac2062c1f08488876b0f9c1f4842b0ac1000624c83b506e60dd40008eea88bf35b43378d6a82030974231809300960402214c463173510060138398856300544e6414b89861324200814b098610a42c185748297052c2b083e2855b06341a182cf05aa0ab415844578b4a0afc29888b0886b059c1c9860b0bf9109e1d98f4106e6000422b8a30877b0ef40c543778802127c405853d06ed038606c81011d560cdc070440188021ea2206c4fd1ed5039e20185a101ce3c621f0c54d0aaa0f8a1efc8290bbd055e1b9837b08b2055a1a5c40d077a005417242f5894a1e92106c5b5090a083424442af8b663c44266820d0909052678682ae823f015c21a834b136227ac29784f71efe009c17a835b08d6047c2d683fd02910d2e02b834b072b040c68942f580ae11ac08f84f7086a16b4213814b07c20bd42a68921072a)) (q (ReplayFast.packedGroup 6 0x16841a98afa82cb21dc4f3403786ba00da04dc82f0b0609ba01bc03701360aec0b2803701360a743b2826b1616009415f82dc82cb075c01bc03702ca34542358d190412115468f863d02e5082604d8d191a3e10843df81b18c2e05ce2ca87890e61059668b8d15006e06c41aa809b1a3205cc09d82091b96371c2e384ff02ca0fcc3948c5484130d5409d802d1a3234842e380a713de0a340cd83d31a3905ce235845506aa348409d8173005a16543be876d07421cec68e41b18136082416d8f3504d208b419081d90dae06c44134209806e026c68c8d1f018e0a341258f770f7e347424686170eee0e840b684b50fad00de104803701360a7440f80f104d6009415f82bb05b90afe19a8337062a07040674209806e075e4ef809a806f346c68f80371a29015626482be806f346404d80551a1e0d640eb86ab091600dc200813b0b3a34842e3832f0eee0824446868b066701a450b403781360d6468c81731a4218542b987c70eee1d0c37887c910021a2c6cf80250ed600dc1468d1d066619bc12284b50c56078c33f86810a81075e04d805506b200b43b581d709ef167414c8293005a08b44f7883b0181075e04d802d0ed60a3410684b51a3201540b987d706b22bea0b0c01704fa050475e85750dd1015604d81611b1636c41ac8d19027610846e3859d1b4a172c02a8dbb074a196c42e859509ee187c5f08b6303ae315202acdb106b2031c68c84211b4a172c2ce813b1b8e14f402a8c5507e6079c44c86211139187e0d387350fa6187c66c453d8b960cbc02a8c54885f142454740c3894209e421f80c282c3026c0b08421902e0b6c4a48f35000e08b40ca818f831e07620b0cd15013634640b087bf06b204ec21783590276343c2ce820908420a343b444219e6a0ccc25a8489090a13f42458edd0eee10641bf8ec71b7221a413680c4866722d475989c50cde26dc6dc4209804a1a2c45a87cb0b2a196c3bb87b90e6e36e43068bdc82c3026c68c87bf06b204ec2ce820d096a05840168769051a14f402a888b07e6079c0e687f90c1e1cd40eb89e717bd01561498f35041a13240168eeb04120b2402a822510d2059c13186bf0d5a108412a4055841a132416482931e6a08241908ea504de095402a83330b1a17923ebc835142114f641a8da282c314f46c48d7f0b96058445a41cd87e6079c75381cd0fae2262438c359006d219e2cf87b28137026c6884863800e205a42ec3a50b961e161c187b50f0a122c77f8ab4837b0d4c2d28aac822f3a7475986cf030a060c146821514aa21743004045802a0d4c73081bd05ce045c0228154896312c4173884588263eba41fc353084f168455642b18786120c15843e3884e1334788848509320f8c75d4831899a13c21f1c55107c513c62788484904328e43e6471f80363b32127c6190c26372204dc35d0136093c68c8d0f1a42171c36dc61904fd161627f83ef8b2a1df43d1873b1dba0dfc7b7409b8136093c6c0819f1a3236cc2e38dad06b21094308813b1b5d0cae03486b712ba28040b3409b849e026c3238d190db616146c38b0d161e37142e3832b1b6e0fbc37d859f074a067c09d87dd0016216442383ed07e61f5462885c304061c7a195c355065620c22c2c24f013634641ac813b0b3a116c2c28d19107e171c410483f90fa36f22c2c5851b051b6e127809b0db620fc4228d1a90c3106415343ef934e1d0c5ce880507de0fc426d841d0f5921161ac8d1902e604ec410c27f10fa208241fc3551a3205cc22d813b10631bec13f48219b7a18446dc46fb9b8a18446e046db9a32361c22d8d830b0a1eca22dc4cd091212140f18ebb0df6208475b8579004e0f2a16bc47506c9093e04d845b1a1e18e468c824f05a2184c68e42d18f7e09fa132ceed0c962492127c46b0db6099416882d702ce18242c5824f04911efe2e58d1288b7116c68d45cd8f4a1f744d0445b8136343c41880d50b9a067c6d486cf0ede0c1425a84c50832111422d82150b15173604d8d0f10621dbc25a87be88b7173422d82550d491efe0cf8d170f7e26da419c2a70cf920c604d86a1899a1dba33ac06d00d232c43188c4885131684204400180021a82095c5a5003e12c41a6812b050a12b414486749053171c33546a1894e1a8434b40018002129c34b86ef090a132428c420f894a083c51e83730a9a3eb222bc4a5147a22c422b873c90473db403bc28d00ed102600a802716f20edc204839a8c7318e4192480f87561af204dc35d0135109e2138a3c86bb0d4c783409b81363442117c5c7097211343d1854708fe0d742ac409b9a1e026c117846b08aa1fde68c87a91a411db63b6839a8f53171c13f477b87e61fe23b6c4190aa51cce1468754845f026c1178d8b1b860d6468c8dcb0b8e36640cf84250c2204ec6e3422f845e3442391cbd719660d645b1832f189508be04d8d19045e0a343918d8708aa37142e389f28e47026c6878d190c7a0a341ac840113e51ac624586ab890e1a8640c8484845f026c68d8d0f1a320d64133826d0b3a167c11786ab0c7b171c69045e7801e179a2dbcc9b18662d8c5e04535876233640d3826d0235100609d822e871f0fcc42c422f8c1e18546e441738b8e172c6d3409b9a2a0e3c117809b1b16366431c819f051a34646d285cb0d42371c3098924813708bc1c78d19013614d40b985b71b2e) (ReplayFast.packedGroup 6 0x8ec0498331080a041c1294405880a015c65c440584e6015c6274331866208ec049810701cd0cc611d809301ce1a1c325425398a209cc65e40e78dc63682049c62b1a1e147404984051e2a144407340938a3a18ac33a80931a2a02ac035807506ae0cc42db40938a3a19d4129862b0126345a33ac51d0c5619d468a867f00d61be410c89591e1a0482325c11f1b3d147628e862b1a1d18c60a487ca8a3b1a94037869b0d4a01bc31583570a3a31340d48c4f012e0cc45d0451d8d4a18ac28e863103ce01bc1ab80970c962f6c7b68401051a12d425c89f08c970cc45e046318a3a1a94315806f06ae025c3718bd9066218c228ec6a50c56192c0f3806f06ae025c356807f03520fb428e8da88d5b06a45ee464b8d4a18ac0d4864a8bc7178c355c3a116111a96352862b18651a9633a82730df11a060f3819d12e607ba33fc11f1a2d19d631586658dc6344a325c6e31b3d18f66d5826d032118c63718d9c8c5711ac21d461d834221b2275c3a70cf510ee11d82fd820634b2155c73f0e9a0aaa129c06b04a60f9c53b85110535094e035843b05fa0a6c275423b84a6040c11d872100d61a6c6ab423b84a608ec035819f113e174e39a873f0fb5094e37182530d2a094c2e9810304761d7c63c875f00de0d5c19880971755174e129806f04760d5c3af8103012e174c6078e3f03ce2ac42008f6d0e5e12d4146883914aa399a2e9c331180e2ac4279c89f0e690cc60ce83a70cf60c9e39a873f0cc9094e371833104a6040c65185a1082a32a2129c23b06fa174c27981030c3a0c9c1298c4089e709cc27945d389e60cc41398c3a89e713cc0818d4b0aef144c34b44f386623512267c3a105c911be1d3867b0e210f065d58273180d02c60ce8569074e02c2198c6e30476040c19883c1020e08ec1be8357195209cc30e8aac878308ec0818331020e32a410c819f04e60e940908c910e7217343b88b1b191d0dde5588c308663040c11d81071a95045e2d58116820f2764083872a8477040c11d4093886e2a1c035802b0aee024a0f4c01710dd05de00a8548806b00d42cb8791003610140bb81e91e2900d603585970f223bec0bb803510c90bb619885fe84770bb42d6823a81273b3404980d88477358417685ad05da16ac11d82538b2e0dda11dc1810a26122424384e709160dac00380030e4215f4435875f09ae03343ef857907c21b4476183c10d4a174c2ff823b04a60d14128805f0dd209b46a989e317950dde2898489090e139c1b5800308060f841bb42ed823e358419386870e421d7c176446189020dd2176c18105da32946a3827383ce09ca065cd19006e18f41248d8703fe3484065837d099e165c2e3801f0a8e1fc42ac4401833e0eac442864b0981032e18a840108c20d342e3819f01961b0a1a6c5ad1b790116022834c83ff092401b81ff08c2346c30b863d08de10862d5842088df16ac30986171b8e067c09587551b620a347a3846f0a5d118618a86170b56118222aced7144510062d68d82862b16b46db42d18b5e365215fc06d108d07fe16882bf049200dc68c831505b60c9414681ff00da16bc6ca8d93196616ac20f8d99097225c4337889b1b2d0c5615f80371a320c542e58454862b0c5468c803704920afc1688ea9116a1f047568eb31dca11543e785ab0b3616bc6cc8d951b26312c44b824b19662d8c5eb4315806e0afc31542d1857e00dc2da8d10857f3464687863905a1092612485ab006d092601b8249062a0afc2d78d990c2a366a15fcd19006e092418a8401057d10862d78d988803171c2d78d9a857f0c5401b85971a32100420a82be880310042104315806e165c20a8249062a13cc6d986151b6113ce3458d0f033e09242798dbb074a1f74358836489e7092430a8d20862b343c3fb8249806e346412484f30c6216bc18a8d908c6316bc21082db102e2e4c0348cb30c62312a279cd19006e13cc124463f89521e92279c94904da0c94146879b0b2e205c2d68d830cea10546c044618b5a36ea210c5af0b5a364a124c0370b5600dc1248d15062b165c20a42bf8b5e3642125c5cb0b2a1e243e087710dfe069c1d580390e5a074c6724249862a343c01b8d1904920afc2e5824b080216bc6cc860f1b2d10061d285950e861e2424581d3090a12d450985af0e45092e2e583a508d6166c0cf885d084a107420f842108c2092c5b1840103ce0fcc7c744618b96347c0cf83a50d7a20e42b58b13162a1de41d1885906ca2aec1f88bb4857f36946d182bf0cde11541d2819f084a171437b87d28493343c18a80370b2e0e94046c4a10d761e942458799093618fc13684f303c2023412484610b2309540c587ab105911562d78d8e8643172c0f383f311390c5601b85ab1a1e00dc68c868b062a16bc6c943159b3e172c2cd819f064236a417a8315111219ac39685908643367c2e5859b0b2e0c8418a88890cd61152190cd9f0b960d6c35d87a50cfe1e64190863f043209b434081208d1716b401b46818eae1ce233fc6bb0f4a122c3cc8fa713c518f62d58d8a8c5716bc6be458387e61c522adc06d0d9a1b84134453d814a021c13086c10e7911562cd832f0b211086660860f197d1006629860f18a90c866d48d9f0b220fcc0f387a50916227218acdbb0c1e36e215fcda50c1e368a125cbe10c1e2f7a104c9c10ab5075e0128bc082e7))) (q (q (ReplayFast.packedGroup 6 0x10644cd43d587e60ba2117c617045d0ef624c83e883ef05a40fb439f8b3e14f2107c5a5041d0af620182bc86e70b3c3ec42f98afa0be2128c25110bd04d62d9813485830b04227412b849e1bea022c0450255055e1fd8156806b0f9466f401b803600d2187c64707a90c161ac800c85d3171c674429f800a1ad2052c59f014901de0b48076848317242a0414b861e090209ac335053d045e2da84f68177183c70740b791421f2a048c6131c1901362d6835505d211043f3806d046600ac2fe80db03b611940268091172d028e3078e068137059c11386090b15023e03b8d2c80fb0c143d9407780ee023c03e80570136028c05b85cb047621f41ac8c3b16c618fc5e48d590802115425a84f11ab502de1ac8c3f16c62f342008373096a1df4242848b094e0c0c6aa40a3833e2ac425e872f0b961ee408b8d6d107218fc5e68d6b065a2c6c1d28d5481370ca41ac8d49013602ec2008373096a1df4242848b094e0c0c6a2409b86e61e243be85830476351203bc08f0a1e01f402b83291ad2352c0cf85cb097a3104033809b1aae006c09a8bcf075601dc1b981e10e0600e420980a28137067c5738ae3074a0dcc3c4877d136e0e0c42c8365083a106c1f884db0f5a1af42e68d70811f02dc047807d029600ac1cf83bd080a1f9c4d484410a06132404d8c3b1e56019c06c4405902a11e461d43bd873e01f4015835b0892019c40a87e7135211042818f2b099203621cfc19f00fa133c01583290fce26a422083a10a0612d426684c91a9e026c6a2839f1872019c40a8f2b01b10e7e1f983630ef2142c3128d4c829701f419483591a8e067c2e5814b09ca19ac31f842f1ac6183c6b284050ede1314265882b0609052e2e5835901ce1cb46a985a105ea10143078d62811f01f40a5802b00ae16b43f389a908820964274839f0a9a134c28a86cf0b3e2d74298860116520ef4047414b8a1e358205bc07d00ae0ca46a4850f00fa015c05b814b1abd02de323851d0a1e01f402b8d5f0a6a079c12c86ed016d14d633e8f6d042a0a3413583170fce26a4220842f01ba132429b451d8a1e01f402b8e71029601f44d484b50fce0e84220850f00ae1bb46458ab103ce1cbc7b6850b051a1d5473f45118e7e1f4c34742d78ef20b5c45a450f80ae02d2272cc3d16c62f2a267c5cb097b079c411872c896f3aa43e08ead1dca1f3a259c3ed099d11e61db87e6889321e412c44158ff21652202caad1ac90f7645a8edd1d6611e41c343db88ea11f476443d99d3a3b9449f4077833a01da1dec29507b90cc6193813d8f121df409e87bc864f067419340779e9e01dc33541ff84da046c39f414d842a3aba073c321155e039a0a5c9a90bc235a209ac3531e01042625c8d5a81cf172c7c1878d0f2a3b9437887ce81772f1c5b18c38816b040c0ff407d80ae07fc0c080e700fa02d405d80310376042465184a714ca1002084c19d00620df41ad83a7078a042454a892a821319e4099813512ee26243518991021211240a6413d896a2d9418140bb80ae039c03e80b5194e10bc43e8bb119460dcc31c84a70d2e3b5c48584fd0a1e0ef41ec40898c1e022205ac07d01ce015c05a8ca50c7e32ac31c890b017619ac651860f0bee32b205dccab033a0ec435e8831195902d603e8bb101ce10bc03e8163194901f620280e700ae02d409e80bb075601f209ec05701ce101405a80bb033a060454a81bb029608ec0ce837d078a04f410c81ef0e7e1e246aa83a70ad224ac05785ba827b067471e83a709ca1acc49580b3024102ee09e841f017618e45e3413d94d6299c31c8c05027a303411dc5a1082902d620280e700ae0cc405a83db030216b412c859f1062177c11d8d4d1a9e19bc054849f86ba35121edc331016a18e41ed44558c1e19aa0a5c94902960c9211dc5cb047502d66af85ad0c72352405a88a3187e1cfc39c835d002e3b9429a8d5486632f3431c8331178d073e2e581ce880b18e422a8404877b0ef425b445581ce115420f80bb06e61e240e987cd074a12d40ba8d4488ab039c19680571a922b6c56f8d55027b08640908f0d04e604f4129407d80fa0dca222c1b9154d101631c84050876039a0b1c02702c510ee013842f02c709647758163099215d2202c0571abe0f6e1988d468783067c35e41a988aa06a21d9c3930f2e059a073c1031952039c02b81031ad2107c05d86391a950dce0cf85d2817708642e582ab097a3b5c05d813507b50dc62d0837281cf040c654805701ce040c3ba8d691a960cc62e582538432067c79081908477086431e41a98b960aaa073c0e70b42040c0d4825919e906a608180e702e606a20fbc181033a0eca0d4cc8304e618e472340e78e26039c387414b851a09b433b40e78206310408180571952040c07383f30c7201cc7b183c11ee2277450540e784e618e4726409385b607dc11081d880af024c2bb805701ce349c083809280af015c0738d288127039c049843b1b0d039e073875f01ce08ec049814b0d2a36b20a5c23b0126039c0d48db700fe0fb430540e782961c840a5823b0126039a02bc09300ad039e65e80e7096636b2073c0e700ae36dc10c8f19083220ca0a5c09304760cc420282530a26052c65b8489090e127c20184e706e9052e28983cd043209cc626848906e2100c25a814b08d2202c20c819f0889101611d86648663) (ReplayFast.packedGroup 6 0x184430a83150643011470643158b4e093217dcbf1037a2fca164cde70c2218546f181bd1bc90abe1d28bef0cf61cfc3e982ab0d1e10f4667420d8c22185470381bd1c1107360818d1882db040c6c64163875620320a7c839116904c67b38c5a822f00046ab40df80023ddc6b840d987e62872062c00106fa0c5401b405d802a0edc013800116f20e6c2aa814f0b0e13b42bf805c8187393c2e48e8681430b2405040738b46037c0bf81fd00e5011e1608aa680030004015870904761d043128047018634c406282fb1ad9031603b82ae8187011c08b8d40811b0b34040404782620004026804680ab18547364047811a060402a800108821f9c2d689a90a060f2c23384650992011c0b1831701ba15bc2fc40bd8e5a19ac5d2404780021f9c28183cb08ca11043768761008e289436982270fbe084c34f8eb88177185405d408d811a045c691408d823e02f402a808d0186045c06c80c5000103662e4854a818b11043f389a90742140c1e5846708ca13242c081630a320b1c18b848701ba122c10a849706c9030e08b8d36811b02f402a80c3022e34ec5e285cb0762069c35e8d3f0b3e0232061c0010056031469b85b5041a030c3b584b5051a133a062c5cb0622387a05ec001196a34d202ac055018a036469280bd0c1e189469740bd85f600040e685c90b96381422087e7135209641d080bd096a05b45dd41cd8002205420782fb065e34aa06cc2fb0002205403b80d90666073430a8c4703ce35bc19083f309162264243826d09fa09a41638b46866701dc10ec5c90b9635ba0e6c7cb0e6e2ac420740d980ee036430a8d5081b301dc17d8001102a036407fcf291a91036661c832f1a91031602a8001102a03146a28d2701fe357430a80d881ff047c42a40d99876212439640c580aa01dc69340558002015403780d880ab0ccc000881500aa38546328dd31c3e079c0628e310c2a17243f240c5800211043f389a904b20e8405e84b502da332a02ac00106aa025c1998003069e0e241cc85cb018a015425e832e80ab172c19081cd0916132c242859f00a903162e583f301ce000440a845b01fe375c136860f043a03121ccc333069e0e2421d8405099a0cba1c4ce131b9e172c25b860f0c4a388a1a7c001102a103a199c311000103fe3b0842f028e046407f853884df19cc4c9421d955e3b8a00cc01919d50366000802b086e03620b6c50b0ef105162e585c91d1103863208e4e81b30fac1f3850d01b2118c2b084c307320eec78c80e0822f32d4000411387e61ae205ec3a107720d94245826e815318541994001826205cc08f80011a56000405481450b5a0f8c6b640a9822e00040a28d550b5a35bc30a864706aa34ec0cf84250b9216746a4813b1ad6117c0548bcd004e1c1c77584c90aea08740088a8f094614cc0898119017a09b413e8eed07261cbc2fd87b90891045e000802d103e35b40008145005a16b43b5820d1eee0a3425a8355103e045c6b78d490f6e35aa0a2c14502d9030e12c802d1dd6030a199c60f1d0d05360a6845482db34ac03b8d3a82c709ac3ef87510711056631f839e82ab0b3445d40ff8246042c01f400182620002042ce6b0c2239ba000c001010a01dc64e808500021a840c085ad0bbe01dc1aa8d311a4a172c0a487cb0c1e04ec6974085879a11e41aa85ad0276021464e8085000203fc684816d1a1903fe2d6835d02b1021631285ad06ba0ccc69880010666021407f860f02861f2c0a48d248287172c2e38de681ff0f347078de31ed205242b94085879a0d541248d271a66058c35c83ed07e630d400b820302aa01a435b895d069e009c0a186c5010a03fa1d6c5c71cb90cce0008159055f35dc6bd816d833e184428041598b5a00041aa816d04b20abc2e585c71aa235740cf866f01522a545e980270e0e0ccc775874b09922a04623877d0aea08741f9851f0dde0d8c4ab8a19075a0ebc0ac42af8c1e09fa0b6c19f02c614046bc40c18182058e307816282c3058472d860f1cb9058630a86111cb103066bd86111aed000600080c1028b16d41aa859d005a1dac1498299041a130c3b0842f02ce10fc76340c1800200b42da876b05260a6415783cd06aa045c12c80c10b6a0834264802d0ed6130c3d7833f06aa3b9c1ae829302c209f437e865504d2051429f8eb902d905867b1816100e508960b3822510e5133e6ad88351ab1058e30a8d788003000435081630b5a0d7469b41638b5a00041aa842f0c7e058c6a084cf096a130c264843f03162f1469f8ee70c0e348c023845d0d8e1fb432b44cf8b5a350421781630c7e0d54242848b178a34fc7738ae91a4500061e6800108f316c41f1439791161eca000c397079a000469b4397872e350c30a8d4088b712a413084c308b50e5e2d68d411a86171c7548eff0d2615cc37883cd06aa133c282899b072e106423c44cf9dce092223cc4791a690e5e1aa859d0f823b8c76e8ec507e61064445839700d2179c26184c90bde08740c586070bf1116e2cf8755050a33f2207c88b04b10e5e242840f072d0f8e1f1845a899b386430a8e1a8997132c71b86151c71132e308860f1c7512f66ed86151bb111e6166824082db05b449184c3087d10561f9841488ab00b42da8199032a0a340cd83d2889f168c3d944498c063ad2202c5cb0b8e386a200c41904810fa62e58c0a87cb)) (q (ReplayFast.packedGroup 6 0x1e2c1d287bb070903861e685cb01c1021e130887b010d0dae4b280b381660daa1e7c65b0c3d053e201814e816b0eac05a41a7834e3dc43828b1a877f16bc1ae43bd883e266a05cc5f30b3e02e21bdc48906f6121a120c50504810ee62b38e3c875f16bc06a437b896a122c7bd40b5834e2c6a046c22b016a352c05a808d13be35cc04685af13fe0a344eb837b01b60a6411c839b0d8e09166b482451ae10e7e1d284eb034e1f4c58d42458b96091205ac08d01b602d21cdc5fb110e16321ccc3a50fa10dee13c859f0d76182427140918c2e02421b9c6e707de1df41ee83cf146d0d3e0f381648667185c737430d89723112046c22b061a352c0c0830d01b60b441b98029047227fc4eb819b01d60a641a78d75066602346204373861a34b2120c3e504810d3e03380170fc209440b3827d0da90d2e2d780368667036c717432d9416300a190ca0b18310c562e484b6816f172405b41b38022215c58b81b3144e1c9c277868485a30b4401b430d81b60bf62d782fb820600da02dc0ef001e016a069cc7d1cde079c06942ed8c2e186473e42e7984a185461141a9861e17c43088e8e8203324430a8c9281b73d4c2d7806f087a08e403f802901b604040ca40e9804a03a20a4c14903521e2c41042cb874e198215ec3f3134d08be27f822e85632d8c62d40cb8206032a157c6190c2e3842108c1031a1d05b650a856882c7184c700415580d61a6a0a7c4a71f5d02b630986191c1d0116201848308e602b200dcd291a56011400d814f0ff637520a7c14f1b9e041c6ed85c904de37320a7c14f1b9a01c443586e30a0e100c1ae8749042205520a7c5c90aee376a00dc01b008902e60a7895280370abc00d805702da382a00dc2af06ae172405c801b02c634b4081859f06ae3c4c0388d811b1606341d28755050a12e416a82cf10823dec10686c109160adc2dc41638c36164c6f08ddd17720e947898de509721cc47bd878709161fcc3aa8285051a338200dc3570b4a167400d82e681730abc05c816300e228040c682cf041a398417e8d2d1a4e0e946c481338ece12e469840b98b920abc02b80b900e2168409940b99bc202e434d42af855e015c69942af82c609be0c682cf10d6141c038850d02ee0b54106824d813a127413b85b8841b0e4c313417789020ed20b1c5c91a490556201807113d617ac15e40158806168400a834b077a0dea099c403172a158c28b857f0b020b2c2b640459a52011469540af87560832022c0af0ff60112057c04502660554057859502c60d5c664806f087a025c1584163874a19ec0378c9c82ab02bc09981551a6216543c487311a4d055605787cb029239846928071031a0b3c1b983930d11053e78c840b1ece22cc101881b157104ce00f81330a8e0e8410d4133907e34c205cc10316dd02be02b8103015d01160228d228167158424e838c815b08443a44045808a02b469680b302661f8c05c41338166053c3188132829f01c44038d2682671f8c6ee40b986ae332403780968167015c69986110c2a34bc0998d30815f363430886151b1204cc6c540ad808a06ec0568bef1bda0eac05788050f821f2c0a784190ee23c341378e08815f37b45f780571c16185470485ab015e333c0378099055e02e2057c0571c16184470383ab015e1c0c33d861d00d6316a057c73f0e66264a056c3c500ae02bc056815502c602cc0bb807f087a0fb412682b197d20eac3e087cb029e1dc47868df104df16ac347424d8b2a1e243be871482ef332454a8aa3153e33545d983a5173a20144d38777059a06840a7844708da3abc3ff830d125502ce65880b31b010556038809902aa33240bac3ab0c5d058e6638ddd016701fc1f689a6815b02bc0558a95015a18c405940ad81560f1403880ad02ab14ac3308be881672f9c0d08628815f02bc05980b901323272059c3c500ae3274037812d00fe10f41f68155075602cc6f9826f0cf60a340b1826a816706841d58d0f0c22185416689770166058c3c48385096a09820b1c73f0fa615ec09f82150c060bb2059c3ab1bde02cc706415597ea184430a8bf117e604ce2cf824c8173015c6638de71bba2f9c037843d0c2a0e946f280b38cf616ac28840af878a02ac54a80b91a4a01c45e180ad8756068449580af098e261410a80ad0856076c37588a8815f06841d580ab083202cc05789eb02c610a445440b981562a5468783c500ae02e45fa86110e8a2fc205cc3ab03420e24099892a808b05d40228d2502ee0cb46c380b900ae0554705417782ea011469286310d2a015c66a8bb3075606840bb88810d7a16543e5877119a61e241584177829e0e62022c157008902e605c8cce82af01c405c8176808b05d40ab8bef0756068402286bd0b2a1f043e582fb1c1101160228e0682af01c41ab818d10d6055c30d881b0b2a1e2418a83ab029e0d3c5568d30862b0d6c1ab85ed0665055e435850706b60c54190839b094a169451e81570a5a100c1b8439b829e2fc2199c40307be1d2217dc7890ee20ac678685ab041b0efc1c1417580ae0834199817505620b2669986111a5d05d602b82c905f62fd40ba869519a905d61558789142612d40ba42fb80ae0b24308861505f6068468782cd07121a541ccccd1037a334a1c4cf171d3e07ba1a7c385070612d420c848506de0f9a106c20d1c150cce02b8d3306b6) (ReplayFast.packedGroup 6 0x28d46304087805a000404380e9803603262e38d32810f00b4000801b0cbe021c03240b7805a11ac06480010036107c2e580b707c6373a05bc5cb083e0522016c3bf0059019605d8e110c223832016c02d193a019401680c9005a349c016808900ca34b405b81651a4902de69880e91a5602dc699861502e903a62e5865f0c1e21c469740c99a5a031e0008d2881130a74585826b0576277c2d982dd066a0cdc11b80c9019d0196108802d80ca277c15d802d053a09ac45785b301e219a40ad86670c6a1eca032c065005a022406381c301d209243d085af195a32bc65382cd089a15cc30a8ed70de21f1c400824081d3031c04483bf00ca00b40008ca3194a32b465786150b920c541658c2d01d22ec2063c08900ca00b40638ca081130efc032802d06b216bc05b83af031e328c6508cad194e039c44581d70c3602220c9c615062905960c780c7818e063c0d3406580ca0a7413581650386220c4ef80f10b5e207416e8667066e08dc16180ce81bf3a143088e8880cb059401680df077e019443881970b9617240c98d6e832f00040cb81a50c1e20946b683e31ab506966ac8d6b0347107c1f141978cbe16543388d54832716bc2e58d6d1aaa35ac1d2865b0fa602d42148bcc82eb17243f14065816e21c406088bf00ca3aa42ca87c11d5a1e2477287cf1116259478c88b3083215841c3849d14c901962d78359016e21c406088bf000217245788d7b1aba35e433783a507be196c37887d30fea02d458d806517a6066c0d281a3000e01ac77e81970366222c10a8237051a08940f389270cb20b7c0e484bb060e13e20b2c02d01be00040ba88af053a277c44182bb02ca064c2688d49036e0f8c6a241b793be0aec6a888af053a220c0b2819304da207c1e18d4d0c220d220c9c26d07d2221425a851a82eb00b4000819302ea0d2c0d38d511a9e03fc2688d490a0a2c1a0d3c5af000208b40d38819090a078c75d85510a4d069e00084890a4a28220bac193005a037c0638175096a122428684b5090a122c2d78d4f10e20efc0d38d4d1a8a10641bf8ae90cde196c5e387d3004a16fc3b586030c4505d606f802d0326031c6a783bf02ea351433887f4832700b406f8001031e02dc6a784d11a92064c25a84850916069e1df88531a89064e0c787cd0f0e1fcc0bac5af10e2353433789270db20a345e380250ed504d6307865e80cb01945e940df805a037c0ba80f1053a277c1358871026a0b720bac02d0b5e000406f8d471aca0efc6a981751abe172c4388d630c1e07b43e08ead1dfe1a4c22e8bcb004a0fbc68b83eb1acd05d60008d65016e359c30a85c908921f0418a845d086d037e2d78001031e0aec1168d671aca031c06f86151abe0cac2e38c3d077e0cbc6a94165853a09ac07888af117e20747d486351d29037e1a1895e818f16bc1568209041502de1d780010a26282406686d11d9d00b60b28ca902ca02dc01680c701be35cc15d8d691aea352c40f888300122f3c7898d710c22092a06fc0c702ca069a063c02d02ca02dc32380c71ad2107c06f414d9aea00d434840df9aea00d43c1834a818f00b40b280b7081e063c6a58d690b96107c0638d710c1e2012063c41f0b5e3cd413c833f068a08945e783a70ae21ed2016c1651ac20594016883d1ae500b60b28d6106aa16d409d80b702ca031c6b4802d016e05946ba8e2f061e06046a58d71029a0b34168402d805a05947bc80a71aea35c40cd828d0b8e0f4a063c165016e35846b486790b6a063c6a58ae30b963ddc06f80c70c1e07b422a814d0cde0a347568215138a09141e981b70a8a0c1c0d181a503ca13e20b2c2fd016f05946548165081e064c11480b702ea220c6b94175834e16bc1ab813b1ae60a746ba8bcf1ae21dac2e48611000e05d20d3c9df1ae502de11481930b5e059420786470526069c01280e9006a35d405b8c40834f103c0b282290b5e069a149c5af0852069e5e783a706ae04ec6b8839f034e01ac620422982ca0d1a0c9c40f02ca0d1c11482930326395414e881f1106099c0038c0704da1a0c4ac41938576064a149c9df031e3952114c40f02ca0d1c323840d1a96064e2d78071045a26fc0f082090326066c279816e841308b403889cb045216bc1498167041222fa206c18f1a950d1e08f8d6084eb18446b841d7827632aa0b2c43b087e103c0b2827503ae123430983470b921d0a1a3c1d7091a35ec14e888304ce0d1c5e941d78206075c30c85c9100e001c40f8d1e84eb12e430b8275091a040c69085c90dce1f0c3c487a307da3a642068f6e84eb185c25c81d70b922e720ebc5af06ae04ec6bc41658876103c0b2848d03ae09d46a7829d1106099c5e3834784da278a13ac2bb068d075e354839504ea040c0eb416582ca16bc1ab813b1a9905960388275057626fc01281e1068e12e408181651781112608f85af06ae04ec6b1443f881e10ec2d783570b3a277c0818d1f14221aa42148bc08877047c1f24437979603a461e4429804a0fba207c3bf1aae0efc1b443ad8eb62f22199c619066505160a283ac8817151c65643ad875a39421a4c349178d101630c86131cb50fbe79a87610ed60a4c11243e987de171c1f443ef9842172460243eb859a09021f3c10317b9063e40b80071e6a08b416d8f79031e25221f2c1031a2d0f8e1d2878487bf1dfc36543dd8efe)))) (q (q (q (ReplayFast.packedGroup 6 0x21405780d30295064e1ac819682970d640c98b6302960b920c9c2e500ee30ec6ad81931ab9052e03b8d5b1aba185417e40d381a6011403b845681a70bd41878456817b37ec30a8dfc810b02bc1ac80bd00de034c04b87eb0e82015c02a80850e820f340c080b681a71a5405ec0af00320d6405e8b6305ca01dc02a87410f961bc412480d3096e1f043b88ea90d261f2c37885951dae01dc63d8c7714fe31d463f82e9133613841668505033e27cc75a86bd088e107434c87ff051e0ea40a540bd85ca01dc02a82fc810b1d040c0840701790156042825500a90806100827884cb099413a419789520a142cf8813012e190a057c867015e065c037831f86b2025a188c06f00fe0ff4059430f8e820a4e1e681810035065e05781970e82015c14982e4832f01bc0cb40af8e8202bc03b83071a4d0c3620c807c860f0d6421342df8e820b22057c2df06b216ac789835d16c602bc149c29305fb19ac5e442e58e82349a16fc5ab06ba0d64556888b1e261d0401b82df1ab2357430884b685bf1d046f58def1be618441208ea8815f1d046f48def1be62fa430880ae85af11f476d418f8a1a063a045c01301150b4603387fc85870c7c19240af8f9602bc3e042c19d3a0b5a15dc6131a1509061668ead1dfe1a4c1204279911e325a12ac61b04f10806308860f1931062e0c582550926110c368857d0402059a14fc5c70a0a3b6a113cd670c22358a100c22704020372149cd590c223572144cbd30c222f4213cc60f010909d66148615184d099630786111855093e30786111cf9092e0d0880e844b390c3088e4081ef01ac1ff80f6843b359c2e38d5e824b34842e38d1881d304942bf80e8815f22d43b88f0d1d6602ba10dcd5d0b9235120fdcd011a9106d668c85c717c5069600087b31ac905e600e828102f209a413382cf0a720adc0d2417983f601a44ae81790dea076c13382b5036a2ada0d2c1a50a7107e608f8e4683ef047c6a341a59ebe1ba20bec3b110da277451a4149874a05242b586530f7905561f983a50bb628e476d407b8efa3b5c03d41498292264a03dc3f3153201ea045c1fd01160a7c302403387e6222a00cc23b003205f4287808e803308ec00c401f8a4a135a00cc01f003200ca00fc033003e01c434d405d84ea35d200fc01f1ad2073400fc4b100ba007c0fc82750f51030e0cf826480bb35d400fc05d006607e4061815506a6007c7518553083e1be20aac6190b8e19ac29440c38206348202ec4b102aa07e402e801f034a39dc73d819f0c22171c3e588b50e6e1ee46db86b907da05bc0f080c2834b16b4144415583f201740b98e771cf63054308882880bb055401981f9003e0d4c2d08aad00ba359c2e38103033e36ec13c8db880bb0d4c00f8ea30b5a3d8c034805c82ab09340aa81030d162f720aac1f91052040c1a68036806705f40fc85a1003e0d4c258803302aa100c10d811f1f5e3e2c1d086031a962ab40cf8d470b861f4c6a7878915e9055601980ff0066352c0fc84b10066093c00f819f0f823b943b88d5102de078406183ed0ab23522061c5a10bc60b92019c1f90066100c2588faf0b423e2c08f860302aa1a541a98aad0352030c2e48d75003e202420181a506ea13f41e68faf0916086c1d08549033e170c3e987d50f461cdc23f8ab102060c3423440c38d2a05540fb88890df100ce01984b103f216841a98aad0352030c71784b7188107de125888908a1030e25885a106a62ab40d4803303f2030c10e84b10b420d4c55681a9003e22d47548eb31dfe07dc25b822507422bd4622422585ca0fb46238225187d07de25885a106a62ab40d487c10ee2007c0cf84b703ee32046448c87190a09e62ac84b30d7907de2d689a90fce13a426986ab0a41030e06185c90b961e841398c8c818722240cf872d185900ce42284ab06da0e8420984b103f2168400f8353155a3e2c303829303ee09e40618e2f028a067c0194279835209e44448d030782341213cc889081507de0fc821d003e0d4c1b68845095612c420985a11f16181c1498603155a06a413c87c10ee207dc1db888919e907de1d081f70b850a4e7668b63079109e62588845082616847c5860706a62ab40d484ab06da09e41db8103111232e213cc2290791093e2028e570c22394a126c103049d092e125819f0f8a0912125c7c114423b941bb42459a06184468342298b5a0bea112c4ff136507e6043818104160f340fc801a84232ab4704420b819634b2104c6110c32381a0fcc01f0e3900662d4801f050229b400c82c103f20b5413441b38b8e06ca06fc33d049901ce0018072815302a406f41ed84920b420f2c0011411030e07080c2819b000406641a98e3606a202dc02300b5075e0468dd483930c44016408d811a00b20afc15f1f6d021e0438c9c836f13fc2e486190f961f1c2a986f1100210020d9c6190b09021e04382111a5906962d081a4834f169420441a5882212bc4dd41a3883e3b720cbc3590b5616740cb838d0b0e0fec1da419789320dbc1da418f887226c2043c23b010d02de000801a810f031c69380b71a4a021c01680010036107c3ba855f18690596730832a81d312742de4087805a021c00080e8810f00b41ac8087155a00040b28df3158e184432f801a82eb0f3400d4165805a00040d1801a82b70ef43c78eb30dc9052678683de81e3) (ReplayFast.packedGroup 6 0x16b41f240a38e8216b469487410b560e94099409b8e8216b42d585af0b36026c051801b00ee35d40488d4b1ad202961d28071123d028e2d68d6081371d0404781a91ac21d0404783a50136028c248848f014a1e243be8a35015a0ac404340ad874a0e0c20d89b70a86067c7c086bd171e2e443d640a5879a1d043e985950b8e3a6c5198e8e81470e941e687410f261de43be8eb30b2a074c2e38e2f1d36341c0368f4481370e943a0808f01461df41b28741011e028c3c483a50efa2da43e087711dca22d404d80c317dd028e1e687d30b2a171c74d8c25016a3a3a04dc7411072183470440918b9200aa020c1dd03be09a41188040810b06341678071140216ac73080b3085610d203dc6111bc500f600c8bc880570014015811f0e8208a2015c005023e01ec015803d000a22242d68ea900ee00043a08d0719f60904062407b805600f4002800100ee0d542d682530276026a015c005005601ec1aa86ae80f7001401e807b012209fc03b8084812301ec002811f000a00ac01e8001188201f42d6877b1ad1021623a8619188e01f40e7877d06ce35bc1f68a8680f700f403d8019012202140818889196d021600286ed0109024600c8208810b001401e807b02e602140f382090fc902160b98c3a80f7001401e808500f620543a0811f018a01dc000819f003239a467882cd071102162d6807700020d540c0809102e6303c520819d010a2c8a048c07b0e3e045a03dc07b012216b403b8001188209cc25b8cf1034e026a048c0010b5a01dc1aa87e700f60edc63c84b7010b04ec38b407b800201dc00c8c79181e079c0ce8f4f0e5a0a343aa8716807b001408f803d0e82021c002814b0dda01ec3a080870fce0e842d68355010a04ec1c58e00810b01ec3a085ad06aa04ec1ad80870fce0e842d6802b04b200cc2ca84150efa0d441af407b86b61d0404385ad06aa021403d8b630276021c3f389a909d20004056809108660f2a042c5ad00020d5409d816280f716b41aa813b0e82021c3f383a100020b5c0a4403d800a00043a08dff010e00ac1aa85ad007a01ec6f684150d5e316a03dc0050e82021c3f383a10b5a00041aa83b717de068409d8e070d7a1684108403d8b5a0d5409d87410002023c05640178626005c03d8118800b00f413f800480f7050416e407980f61652002c00500f100f6002803d00f201dc6b386191ac101e63a08d28807b001401e807900ee021430a8d66810b167c0d2407980ee089a01ec0050e82031a002c03d04fe00f43a0800500ae02140e180790eaa226c18982dd067a1d5444d831306ae060478982a080f301e43a080570256040c02e409b848a186415d40798e82015c0e180790eaa226c17980a480f3028c04d874100ae01e4155810080f31d0402b80c10efa028c04d801703d201ac3a08057030200bc080819104da01e40f080f7071a122c086833a813701ac3a0805706ae025c0c9809a8147032c05180818eaa0204409826100221bf2051c74100ae04043a0805706ae0644136807903ce028a080ccab0c2232ba065c74100ae01bc0c980cb00fa0c4410040cb80de064c1ab80970e82015c09e831104c9028608086190c2e326203ec74d0e6a1f3a01ec7410526001603e800504fe01dc01e86191add00f601e81591ad1020644d8285014a12a4364403d80ee35ac3088d6e800b021403e81b70eaa0a344f981b70eaa0a3412681b70e8a00140ac8ca8800b167c3aa828d11360b1c0c3821506260a1403b81c302b2001400b8067023612b401e82e7004603bc77080d705ba1574050403d8b3e0a1400b84ad11361d5418980ca800b1d54146889b058e0a14002803d0c36067c3058f6d054e3d1c297808107e2107426d849515161e9c55d400580ee067408d8081000a3c4c080424d874a0b044d1411b833a0e9c08d82b8836f09fc0db80770499073e1f983da836f01dc43e805c83670fcc31b40a38402222c556409b86620a2203ec0850e82060403e801b0b3e1d040438755050a028c35d809b1081028e44d81c30eaa1d0414682c7030e08540ac81b3014616543c481cf0e6234c20d9c1c301461d5444d8313058e0a142cf80871e2616ac00284ad01960af463081b718b5028e3aa889b06260a142cf8087032e3c4c00284ad0196028c1d28d851db5032e73087e105ba3bc43a340a398b61864630407d8e8234ac042807d01461d04065818b8e82023a051c0a300fa1d040c581cf04aa38340d98e1084ab0dcc1178e0e839f1d04696418b9d5216ac01b81030482382a051c07d0e82021c056809101372d9c3b08e610135024604880a31c11052662d861318b901f63f1874106b2060405b808705be01f40aa818b16c6073c0a48d30839f2fc43078bf2831731743078c5e80fb10bc3b0807d1cc213c421884c50315065e1578cda830f3a840e7416382c637fa084c06b06d5021604280190e82021c1298ca2810b021400c814b1aa604246ab8357032e2d8c10482fc821335546ab818709aa042403b825504ea2d8c09c885b09fe357213ac077066612dc61d4255875a356a0c3cd551aae065c104825504d60a340c382fc84ab0b1c2d58077036e3572104c077078d065e03b83c718760c546ae4187916a24947598e9d0336061c36e8215074216220a5c01905c9034e30b8619185502be3a080ca815b08240568e0a810b)) (q (ReplayFast.packedGroup 6 0x3c6c001817b044206fa009c01303fa168c78d817f04f60e4a027c2db0029001e012801503e6001c02f804f0681017e0a98024800f0054012800700be06b47bc405f802a00940f9804f1e3608b400a404f85a60b62012c01501860054027802480b326ac10683370765011e00883450246011a027c2db102e09ac13482b30016000c5c9886301661dd404982f90372111476587610216059c1c982c303b21a9c5c385d90bba175402f825900b211642ff4025802a02cc5e24015809e0054012874100ae01dc04380fd1bea2fb40008dff04b211043f389a917761b7c1d083bb096a1e7c39d84fd0ef20de42858e0281fb013c00a80250e8201dc2e58ddf000207140c5404f802a009403b818106fa1d0400d85cb1a490096027802501fd03c61d2819f12b219ec39b8f0d0fa63bb40b78121030a17042e182a3054e0b8c11e8309089603f2012c10101e200543a08181079a02dc00080248203013c6a5804f072903c6027801500323512027c5c917a6172c2e480151ade172402780e1885a3482027c7410b9200440ae80870002026c012c87d1e7900560128015009e034606d802c809f00941238014804b00540788107004a03840d780d10532013c7dc40e1821a171c2e5808d005a03e40808e4b1cba21c44ff89d7077e0384146819b0ace390a083c5cb178d03de0d58207051503c600a80f101ee0094083810d1e8616bc1f7410d800216d406c808c820f00940838e510b5e0364046802d10e21dac4eb8e4f077e0a340cd83b881a3168c0a9820701a1041e2e480250b5e0364046802d07ae1dac4eb83bf051a066c0808855028a159c74341018b5e10a207bc01501e20fa460f85af01ee023401681c907ae03544ff89d7182630742d0828d0336159c60640f78b5e307c2d180f70ea6167207bc5af16f6306c2d180f715de303207bc4b9074a0e647bd8571183903c62d9808901b2277c1f440d98b461fa200acd35002a172c69d40159a6a172406c89c31b362f5c0788d91002a3652078c11f1b26041c6ca40d982060364078814f1a6d03c60628e2081b3032c69e8d35020e17246a140cb823e34e2063c46b018b00141ae40b3845600b2057c1230a7102b600c8e6881470064608409b80323572002c0050032028a048caf5070e0e8420c810e8093165c2f44005800a01246ab408f8e8237a403b8e5e80930da4002c0050146023c03b8d75009216ac00286151ae501ae73c86151cf5012604780a30b5616b4002809b012201ac03b8597009202bc44a80ac815f39ec2e38e70815b1f543bf819f074a0e3c1b285c51d02122c327872f018d01260cf807702e216541d28ed71ce201247c14091815a16ac2d6809b01460014047806b00ee02bc05980911ae902ce1d2819f1caa02cc77688370e5d02ce5ad8ac90c3609b4059873f109502ce1d287890efa26dc1d1838310b20d942a1844707ee1362057c077016639ea056c5ad0146001404780a51ac101ae03b806b1cf239ec64180911c8e01a44238573017239c2035c19f00ee165c1d2817100d6324c04885c718e60294645406b874a067c056806b0cf61cd478c886102dd02b61d2819f00ee38bc0348f45108e122c3c5877f0faa2da42e280c71d02193c397408f800a028c3a085ab0b36021c047818b032e0ac43a08005010e16b46fb8e0b015a008c03788070b923782056cdff1d360af2047c5ab000a028c3a08e09010e16b46fb8bef10721de431683ed00fe023c0cb8e9b1169001600280a30e8216b42d585af015a021c0628de5004602ba062c7410056172c00d40ad8146026c2d580ad0b2e01dc44d8755050a0bcc42040ad814602b400285ab018a032c03681cd00ee040c66087591b95032e42383dc818b028c05280ad800a028c3a0809b0b5a16ac6fd80771cfa024472480c5015a39ca062c7411bf601dc1768e7d012239242e387cb01b2211c0348c86800b028c3a085ad018a001406580c380ee030a065c5ad01461d042cd80c50136001430b80cb01e2021c6fe8df5172601b404b84ff0ae6171c1638beb1e1a22d43ff81a10762264c3dc864d0b8903c60e686170eaa0a344f985c702060d32065c5ad0136028c062800500461d0404380ad8e6601c4423877f0b56165c3cd8f6d04da07840ee8fb10bea27ac1f683670916194432282c5024e163c08a40058196001405686db00ee07dc7a14005819601dc79d800481971d046ef80050e82172c2e48df500ae37f2062c0a30e82026c2d685af097206c41d287311ef61e042458ee50ee2031c062801b0f4a050a063ceed033e09b42e2866d0ca1031639887811d8a0e943a085ad0b5e021c02880c50406006c11780f0818b1d04061c329010d030616782d5041902ce04881f8815b1d046ef80771c95028e05681030b5e3442011c2331726026421e812d00461d3a04dc09b014602b62d78d3c8147026c05180ad0b5e34da056c5af1a7e0e640818420814716bc04d85ad1379026e29d87410b5a16ac04d80a31cee3a2c70383a500ee067c2f88e8d0122394c0528e7f0b8e1f0445a87710601028e04d85ad1ac61d042d685ab0b5e028c056850f1c1d02b603b8d7881471d04051822f015a067c00d40ad8e621e0477284b9074a1d04260801b051a1972051c6190e8238340488e59014a3a143ac85c71a120afc3e5409b81361234051819f0cc6) (ReplayFast.packedGroup 6 0x10600387e2805f1d0403b8086802b06bc7ab4007808200bc00a89c3000e005469e40078002001c00a8d39005e010603a80070082172c6a380011a9501d603a846b0e82023203ac0410b96005469a40078112001c1d3804101160f441b187790f72106403a837d0b960f3400a8d3509a216bc4eb823903362c242fe408b80ea001c04483a70082172c00a80e30ad2122c3c08ee50ee23ca469a87a50b5e35342468d4b16f618346924075811601d4059800701120e9c0208015186e348c1f98a350e321dfc20f8737193e01440f089e681171dd402085c7002a01d40598d428113022402085cb0b5e00bc24f4089811200540638d368113005469e807f847634da020c01500fe1d0406889c300fe1d04068801501961d0403f80d1002a34f4003807f01121cac4ec848b096a256c03f808913b212d439085770e82047c068801b008200540038e13069e318a044c07f0e82034402080150111010603f80710082022c435818f02ee141c06f408b8e8202cc00a8d3d002a270a044cd430b9234d203fc0150e8234ec03f802d01121d84046835900521abc2178147000e00c4000823b078a3cd42d783af13fe275c11c80eb07f20e6c0e086d11d8e09440f2843103aa000c765849d01f613ea03fc1fb00ea00540598d3a80eb001c018817880b33c4c70c402f816607f42d18075000605fc05180b3067207cc1c880a6802b006400a85c700fe00bc00380ad033a01dc02c8f2900d201b4623817d0eb9005601780ad00ee005410e8001039a35a200ac07f005e35540178007015a067403b83a71ade172407f806900da30fc65380e5002901fe01780ad00ee016403f821d0002022c2e38d6902060492045c001015a01dc070407f815a01dc003807f0662038203fc007074e00bc056819d0b8e17246a48adf0e221e24381877d0ad21ef401c803b06060d8c2a184df0c66114c08e86f3055213d202cc02f015a01dc6aa85c7013500be00380ad033a00c401780710e221c0c02c84eb00fe026405c8ca3187603941d5803880ff001c0178071015a1c4402c87890e9210641d5838280b3047c02c80191aa5016601780070062026405c80ad00e21c44381811f033a32944368c3c805f047c0568077005e02ac2e480590efa024c67c807f00320fb40458e5e812702ac02c80ad00ee001c05784eb000601bc0494059800e02b40ce8058815f02b403b8019043502ae08f8ac9005e02b403b8f3d194201bc00c80f1043500be08f80ad00ee06040038031015600bc79e80af159207a400380ad00ee006410d83a7159a067461c80e505fe16ec01c8309042e1c0437f872f0ef21e0451782f706060d8c2b487bd03d60a8c26d852307ea108c3b940af8302001c018811f015600bc05680770b921a040f48c46815b02b408f830f015b02b402780af0e820322057c7411a5502b63a08d250b92172c69980131a55028e1168f1a81271724003819d074e024c10c81ef03fe36aa049ccc302060cc4683408b800e00c419685c9064101ce2d180f680bf024c05940598e6a1cfc51781c70305013e3a080c2802b00e43818326800f001c02c85c7002a03f46b3401580b2028c2e380071aba01642e3800701c20054056805f0116013c043887d00e5028e02c80730b8e001c1ad809a80e7001c03980590b8e350a02cc05900e634ec02f80a3015a006413b87271ec6122c3a0804f010e01640038015043a3d146aa40a3815a0054020c0c10081017e02f85c700b22f3202fc05f0e82013c0438059000e02b400a81b50206309405180011832211c1ef40ad80b200540368741010e02bc05685c7020e043400c8d54821b21f400080591abd042e0818100820f1d0405685c700b204040818d68815b02bc02c87410202001c056810702063a0a083c059000e1d0400a806d010e000473a887d0032398a056c0590e8202b4080c249000a00da056c0af002a01b40348007020604040838c931a0e107c2af80ac820f040400a806d0e82021c057800710fa026a080c00700b2087407ec00101c102be0398007015e366c07e81031c6903f600a806d000e01cc0348c6d19c6016471880011c5a107c11d855f1c4d02be03980590b8e34ea02fc07300b2001c02f8bfa80e7016400a80b3067208ac1168ee9014e3c6c131807280eb3ba4059405980ea040c05780591a2101d6057807500b234f2057c075002a0276046809380e23ba203ac26f0029016602c8741009e0054049815700ea14ea049c0150e82013c04380711e9200543a08059009e01d408f83e51ac101d605c806380e2063c0bb858702520ab4281809d00c5016602c8741009e047c043801500e201d40028c151e920d7460740758e820054027808700e201d47a4818f00e205dc2818bc9080612641b84075823e2f2a02cc01500e21d04027811f07ce021c0818f4900322f6a027c04f00460052027c0150466016403a8025809e009203ac007002a01d42e38f67175d01d600a8f671751016600a805103c20134059800700b206d403a801b17f6304c00c8c0d020621f460d4075802a02cc00385c718022fd460c81b30145017e2e38c0080b3005403a80258022156c19e8024809f2e4c16a82330fc1009613b80ae800f001c371801480271d0402b4007800e009400a81fd0b46283c0018816800f001c0128015009e004c02c81fd0b46))) (q (q (ReplayFast.packedGroup 6 0x2c5c056405b903e0a7445780890051007602d801d0002012473a8c8101f239cc30a808f0e8237d2047c001007a0c54722405b80b6036c3a0808680b705a4068404984761d0401e805b011e0214047804900b6026c01e8001000e006c07b8dde81370124047808700b619e40008dd101ee027a047c08f0092016c05580770136000428989d90e56139c24584d70aae0f847ba83ed014e34fa055c08f009201dc02d809b0a2627642b284c5085e118204dcd3b007a039c69a408f80b6026a024c05b0092023c04dc0771a6d023e024805b007a0212024c05b0092348c01e80071a49012603b805b0156276469d808f009234fc0008d3900ee350430780f3013502ae25a807700b6023c02480ab1a7d026e04d8c9e815700046a0860f015634e2053c0a70c1e3502024c7a50942126c2c88579009202cc69d40498f4a126c35d83590276144c240804881670f340ac408f80ee016c000808f1a7634e418680f4811f1c8461b405b805a00a443885af07de3cd42d789d7047227fc1cd80d516f61b1c36886cf00b6034401681e50096275c11c85090d3a019c0748ec704ae097c20b85e480b7023c0008d3f00b638ac6ec8bff1c4a0e941e7800e80b70004307805b016602d470e845d17f102d630780930f7202ec05a8bf68177183c04987ef01822dd432b40b380022f946e8800f1b9d023e33c803d00ee023c0038de2811f000405d808f016617b205dc03d0176001c6f240bb807a000430780730f121df4003839d1bbd02de3088d3e815b088c11a8166813f34ec3af8d428137038c0078c3700122f12042cdcf000e3772038c00110320332031c49302a1012e01485af13fe275c11c8305053209447d0804b01d100f603183cd02b2017c00c809f1ab2018c02f8071010a0d6404f809b01ae03c403a806d012e00f204dc611013e017c03880770135027e02f808510fa01c2042c05f00e201dc03183cd0002359c0cf81591ac6184406740718e82021c1198f6700be1d040438329000201c4031835918b2021455680bd01c600646f4408580021d040388063079a040404383291bfa1414036823300a2165c2e885fd0832027c30881931bf101c60318741010e08cc0288329010a01c42cb85d10bfa106416480c680e301c402f8741013a021c0368359012e021403183cd02022ab40568def17d202ce07d8df0815b1d04043832900c6010405d826518be38441d3829e810b1d04043806d032501c63a08bb7010d018e137805f0e82060405b806300e2017c03b809d010a398a04ec01900bd021630880fc80c7017c43e806280e305646b540638002357c08380b300e2017c0098001010a043412780ad013a018c5e5409d831a0b5416786b7013a037c0b3410d8002358a059c741000202cc04340ad815a017a059c741004637d2056c05b07b2024a034c0d700bd0036034800c80bf1d0405989c31a7a000402f8d3880ff000469c405f80fe02b4007810d193e0ca402f810f1a8502b60868c9f00be02b408a810f8c22056469f40ad821a327c036831f00a2017c69d80ad07e6043a08ac3291a85043e1018ba2821b017c69d841f01e9018e0118062813b01c40c7829b0769017e04e805f04de34f2083c59f0be60202082c00102e902764e1846b013903a601486548023004407440df8afe037a026c04d010d01ae011808680af1d0402b806b08de0b9a07fc63b026e121a061c3f3015900a6014802c808b0bd40de84a500021214243854d09ae140c022402b874a030a003c007005501e6003807880fb001c03e40fd800e09fa07dc007049503de003815481eb001c1f140f3800e04d2078c0070cbd03be003866081d7001c76d40e5800e1dda071c007065d036600385ce81af001c33540cf800e1092065c0070e5903260038f82818f001c49440c3800e151a060c0070e8502e600387f8815f001c78740ad800e269a055c0071739029e00387c2813f001c76e4095800e1f2a02dc0070f8100de0038ea8806b001c0b6400f800e0b2a004c00916c50036007800d00130814004402f800e28aa005c0071645002600383590012002c1ab859b006e0254015803500b600bc07780a71f42018410f818904d100be1ab859b006e00bc1ac83550e1d00be1ab859b006e027c003802f06b20d5c0818ca91ad2107c0b2814c813f001c015835900c1016e0038035012a00ac1ab859b006e0d6402d80618206352a02dc26b1616099c004800b001e0b540b380f503ea027c0ed810501e500d613b833d068a0cd404a83570b3600dc1ac800906aa002c007826704d20a3414a82b7056a016c0308087005e0e8409c82dd0406076c10a8035015a3ce41758477015502b6428884d02d6213a055c007112500d60038355005e0d641ab80e1195200d46b08d690a0a068a02dc0ab056e0ad402d40ab8626003c346816705de0b4204ac359012a200a053c00900160c6c18e80d6814738841d28e28812b16642cd87e90119022613d8283012a02241354073800e165200ec02d014600742d18287040e01cc0bd40a3805a16bc11b80a701460652053c02d0b5e036438585af005a08dc0cc80a380123b9a04cc0071ec1024e00388b48117001c4034045808a083a03ac075193e00640458075193d022e0008ca519461d04045401585020052045c87d010d022619183190356033a03ac1d10059) (ReplayFast.packedGroup 6 0x17c0278aad006602e439f807300ba20443aa40098022005c1be80091cc2156a00bc00100be013c0708001000a35a400287410202056c0008ca88023017c3a08023010e047c052800a801f00042948bce800b00043a0800505f5000e00980110002000c02f804f002e0e040344003801e005c001800b0e8216c417d400f8006003a00bc0030016047c000801100be01dc00b805d01ad005e000805f0022067403b861b002e035c1938ce70e061df41d882e1141628d401d852301da0a5c05040178006002c2d888428023000c008800a8007000402f874106fa0e9c00c800300d6021c6ff8233000a014400b84190bfa006c1f98130803700c41ad87410302175c1e281bb0342260a00bc0010e82000c0438051003201ac6ff83a70406316c1f980ae8007006c00c83a700be067400b8569006a1c643c0878b0a461bfc7728f0d00760bdc0b7818509be0a9431082e30005005e02f801b0032005c1d3801f06c6148c049872f05ee18840ce80ed00761c0c37f873f0f0207c40c2838506120a8c32984db0a86007200bc419074e017c00c801b003e0d8c1f689eb0a46111c0ce8eb30e023a741c280b1007207c426d8543047e00840af83f3002d00860008ae6803f06741d387790efe1df475987011d3a1cdc03983850076061417b816f0c42136c2a182a50ca60b8c25f879d04e1006e00c83a700be006c4ad819d01ca0c0c3da87790a861c0474e803b03e2061426e82a50612194c00ec4bf0522090c3d8401b800200643a08087046604c4000805f0e82021c0028233003201ac6ff83a707e60d84057877908321ee42fe8603027d00661d3801901ca00641d3847b1ef5006623a83a708e200ba009c3950002352a007c11f00170f940008d6080130004007800b011a270c004400b8012003c4e18009001600641f3400b80121c94005810317c1002e004810300121c94005802b17b5002e0108bdf13b60362004c00f001600240008bce80130004004805f002600647198d3b1c2e319c71083f30036075c0f3807d0e1a3b5c04180c9025e365200dc0011c42192469f860f0146026200cc0010e4a0232009c0010189003e0058007001e004c00580010036009400c8c0e8037000400b804f0e82006c73c8c151cf6002430a8c830226040200dc001002e013c3a0801b17de382470580090c2a030c62d401b8002013c00d801d001202841f9860a803b0004173401b800201cc3be8025176e0e3c5d54017800235a2009c7410216002e06d8741002e004c0058bff000e008c604400b879a006c00e8007033e00040058023180d002e30b80950e6e002c10a816f03c23ec45e3401d97f22fdc0008bfd0c2e01cc3c484b90121004e000801701b601bc009801d17f200ac5fe401d800201bc06d80170026001c00e8c030056301a00ec00100de036c00b83cd0e82006c009801d182a015c045401d80562f2a009c001182e308c5ff801301a6022a00bc06f06ae025a00ac9c3000234f2008c7410099003e000874100c20402001c271092a0c2c3b140018002005c04040018022016c0008007000634ec084801480070004003846b079a000c0b481ed00220004003805b0b5634fc0248d430c22090401b400380220c1c00180110002001c02d844f1b9d000e00080070022016c69f80150092350c308800301e2003c03a8009089e2f9200ac0490002001c008805b1a8634fc308803d003a34ec00a80290f66168400f80790109007e008802900b600040038d3f0092007c6a14029872e004200fc61106290076008805b009200040038015020a350c69f8611062a053c00080070022016c0248d431a7e1844001804118c50056227801180920004003801509960d6400883bf003e16bc0e5859d00aa036c44580a901ce019200ac23b008600a40228015005a007400083590b5e275c2ce819b1116032c6934045803a08ec00080071a6d00a6014801d000208ec0038049007a0d64022804b1a6e007c2d781cb13ae08e40e0825f0bf9012e024807103c5011619a833d05ba2daa021c23b003a010a014c029029e007461d814f0087000400380111a6d00a600e804301b600a2021c01d06b2007c014c001000e012401e8d43029e0c543a08084803f072c016401d8082000a00ac5a30029000600f803d1a8a00040018049007a0d640148d430082007430a80588053000c1d28871003a03ba00fc3bf000200f469a401d8002012401e816100b602dc6a1400184760004001804100021d040c0803d01fa0212000c03d003a007c0228d4500061d040c0800110fa0e941bd801b09fa03aa00fc0030e82012401e804310fa007c112401d8e82000c024803d003a00a4112887d008701ec6f34029809200f400e801f860e058200ec7410302000c01e8001008a02cc00d887d18de005e024803d11360a143aa84a9002d000e0018001007a001c6a3400380fe000c008c359039600b4033804a800701fc02d8049007a000400e83cd005209a4133831705320b7419f82f10e8200b42d789d70472012c07480030022044400f805303c60372014c27d00fe00741e6815900b6012401e80ff00523cc43a0802d0086084c0448223066e096c03180bf01ba153c0664029803a0f343a085af005200b402480ff0ed62c5c0448299015a16340b380630476179412e889101b90226014802d032a)) (q (ReplayFast.packedGroup 2 0x543a080010119000e0038009000a000c1b44009800a000c0008d56800b027400940038026000c00880050002017c3a0820a800b00440078009000a002c0008d69002e0004013800d00be013c3a081811ec601b40238101003201cc76b8d7507aa310200cc00103520a1401f4017804e003400085b106aa) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29743 : (runProg 6 (evenMask 217) (s29743,get4 s29743 0) p29743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h11 h50 h51 h52 h74 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s29743 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3870,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u118 Z1130 118),Z5775,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1955,Z6817,Z1955,Z1955⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7543,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4755,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6062,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2110,Z7001,Z2110,Z2110⟩,⟨Z3109,Z7801,Z3109,Z3109⟩⟩,⟨⟨Z405,Z5062,Z405,Z405⟩,⟨(R u32 Z1573 32),(R Z6304 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2313,Z7151,Z2313,Z2313⟩,Z3352⟩,⟨⟨Z936,Z5372,Z936,Z936⟩,⟨(R (R Z1786 u33 33) u51 51),Z6600,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z7401 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3980,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u119 Z1178 119),Z5837,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1992,Z6862,Z1992,Z1992⟩,⟨Z2956,Z7590,Z2956,Z2956⟩⟩,⟨⟨Z295,Z4777,Z295,Z295⟩,⟨(R Z1411 u75 75),Z6114,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2168,(R (R Z7056 u11 11) u75 75),Z2168,Z2168⟩,Z3141⟩,⟨⟨(R Z591 u10 10),Z5184,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1606 96),Z6354,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z7306 u11 11) u75 75) u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3433⟩,⟨⟨(R u52 Z999 52),Z5408,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1818,(R Z6716 u77 77),Z1818,Z1818⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7427 u77 77),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3703⟩⟩,⟨⟨⟨Z174,Z4196,Z174,Z174⟩,⟨(R u32 Z1210 32),Z5869,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2022 119),(R (R Z6925 u11 11) u75 75),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2995 u121 121),Z7649,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z330,Z4904,Z330,Z330⟩,⟨(R u96 Z1456 96),(R (R Z6237 u11 11) u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2214 u11 11),(R Z7080 u77 77),(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R u118 Z3201 118)⟩,⟨⟨(R u74 Z714 74),Z5237,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1650 96),Z6409,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),(R (R Z7330 u11 11) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3506⟩,⟨⟨(R Z1041 u116 116),Z5647,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1865 u116 116),(R (R (R Z6764 u11 11) u75 75) u77 77),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R Z7471 u77 77),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,Z3765⟩⟩,⟨⟨⟨Z191,Z4733,Z191,Z191⟩,⟨(R u96 Z1247 96),Z5992,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z6958,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3035,Z7741,Z3035,Z3035⟩⟩,⟨⟨Z352,Z4924,Z352,Z352⟩,⟨(R u32 Z1522 32),(R (R Z6264 u11 11) u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z7105,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5304,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6488,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2456 48),(R (R Z7363 u11 11) u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3568⟩,⟨⟨Z1095,Z5743,Z1095,Z1095⟩,⟨Z1906,(R Z6791 u77 77),Z1906,Z1906⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7505,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u118 Z1137 118),Z5783,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1959,Z6827,Z1959,Z1959⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7550,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z281,Z4760,Z281,Z281⟩,⟨(R u74 Z1349 74),Z6073,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7008,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3114,Z7817,Z3114,Z3114⟩⟩,⟨⟨(R u74 Z499 74),Z5067,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1577 32),(R Z6316 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,Z7170,Z2327,Z2327⟩,Z3373⟩,⟨⟨Z967,Z5377,Z967,Z967⟩,⟨Z1796,Z6625,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R Z7408 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1185,Z5851,Z1185,Z1185⟩,⟨Z2004,Z6882,Z2004,Z2004⟩,⟨Z2965,Z7598,Z2965,Z2965⟩⟩,⟨⟨Z299,Z4789,Z299,Z299⟩,⟨(R u32 Z1425 32),Z6129,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2172 74),(R (R Z7061 u11 11) u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3154 u121 121)⟩,⟨⟨(R u9 Z619 9),Z5192,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1630 32),Z6364,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2363 48),(R (R Z7311 u11 11) u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3456⟩,⟨⟨Z1010,Z5413,Z1010,Z1010⟩,⟨(R u52 Z1826 52),Z6723,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u113 Z2558 113),(R Z7444 u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3713⟩⟩,⟨⟨⟨Z178,Z4228,Z178,Z178⟩,⟨(R u32 Z1218 32),Z5879,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),(R Z6932 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3003,Z7658,Z3003,Z3003⟩⟩,⟨⟨Z335,Z4908,Z335,Z335⟩,⟨Z1480,(R (R Z6245 u11 11) u75 75),Z1480,Z1480⟩,⟨Z2226,Z7085,Z2226,Z2226⟩,Z3234⟩,⟨⟨Z738,Z5253,Z738,Z738⟩,⟨(R u96 Z1654 96),Z6424,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2410 48),(R (R Z7335 u11 11) u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3519⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5671,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1869 u116 116),(R (R Z6769 u11 11) u75 75),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u49 Z2699 49),(R Z7487 u77 77),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4737,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5998,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),Z6968,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3049 u121 121),Z7753,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z377,Z4929,Z377,Z377⟩,⟨(R u32 Z1534 32),(R (R Z6268 u11 11) u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z7111,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z883,Z5312,Z883,Z883⟩,⟨Z1749,Z6544,Z1749,Z1749⟩,⟨(R u48 Z2462 48),(R (R Z7370 u11 11) u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3614⟩,⟨⟨Z1107,Z5747,Z1107,Z1107⟩,⟨(R Z1922 u117 117),Z6796,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u119 Z2818 119),Z7522,(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3880,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u118 Z1141 118),Z5787,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1967 118),Z6847,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2898 49),Z7566,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z285,Z4767,Z285,Z285⟩,⟨(R (R Z1383 u11 11) u25 25),Z6096,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2153,Z7020,Z2153,Z2153⟩,⟨Z3119,Z7852,Z3119,Z3119⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5072,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1582 32),(R Z6324 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,(R (R (R Z7294 u11 11) u75 75) u77 77),Z2335,Z2335⟩,Z3384⟩,⟨⟨(R Z983 u81 81),Z5381,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1808,Z6647,Z1808,Z1808⟩,⟨(R u112 Z2487 112),(R Z7413 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3665⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,⟨(R u119 Z1189 119),Z5861,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2013 119),Z6894,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2984,Z7611,Z2984,Z2984⟩⟩,⟨⟨Z310,Z4857,Z310,Z310⟩,⟨(R u32 Z1432 32),Z6141,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2182 74),(R Z7068 u77 77),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3158⟩,⟨⟨Z628,Z5203,Z628,Z628⟩,⟨(R u32 Z1642 32),Z6372,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),(R (R Z7318 u11 11) u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3491⟩,⟨⟨Z1021,Z5417,Z1021,Z1021⟩,⟨(R u52 Z1834 52),(R (R Z6732 u11 11) u75 75),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2615 113),(R Z7451 u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3724⟩⟩,⟨⟨⟨Z183,Z4452,Z183,Z183⟩,⟨(R u96 Z1232 96),(R (R Z5966 u11 11) u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),(R Z6939 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3012,Z7665,Z3012,Z3012⟩⟩,⟨⟨Z342,Z4915,Z342,Z342⟩,⟨(R u89 Z1499 89),(R (R Z6253 u11 11) u75 75),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2237 u75 75),Z7092,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u119 Z3251 119)⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5272,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1658 96),Z6448,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2430 112),(R (R Z7342 u11 11) u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3528⟩,⟨⟨Z1070,Z5702,Z1070,Z1070⟩,⟨Z1874,(R (R Z6776 u11 11) u75 75),Z1874,Z1874⟩,⟨(R u118 Z2773 118),Z7492,(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4743,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1330 u10 10) u25 25),Z6018,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u9 Z2087 9),Z6973,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z3099 u116 116),Z7769,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z385,Z4935,Z385,Z385⟩,⟨(R u96 Z1548 96),(R (R Z6289 u11 11) u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z7130,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3328⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5359,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1756,Z6569,Z1756,Z1756⟩,⟨(R u48 Z2469 48),(R (R Z7380 u11 11) u75 75),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3618⟩,⟨⟨(R Z1119 u54 54),Z5751,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1929,Z6803,Z1929,Z1929⟩,⟨(R u119 Z2822 119),Z7529,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,Z5815,Z1160,Z1160⟩,⟨Z1977,Z6855,Z1977,Z1977⟩,⟨(R u49 Z2910 49),Z7576,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z289,Z4771,Z289,Z289⟩,⟨(R u89 Z1397 89),(R (R Z6108 u11 11) u75 75),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2164,Z7036,Z2164,Z2164⟩,Z3130⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5147,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1602 96),(R Z6344 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u77 77),(R (R (R Z7299 u11 11) u75 75) u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3394⟩,⟨⟨(R Z988 u81 81),Z5403,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1813,Z6705,Z1813,Z1813⟩,⟨(R u113 Z2509 113),(R Z7421 u77 77),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4152,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u119 Z1193 119),Z5865,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2017 119),(R (R Z6920 u11 11) u75 75),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2990,Z7631,Z2990,Z2990⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4865,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),Z6166,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2203,(R Z7073 u77 77),Z2203,Z2203⟩,(R Z3184 u54 54)⟩,⟨⟨(R u9 Z637 9),Z5215,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1646 96),Z6396,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),(R (R Z7323 u11 11) u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3498⟩,⟨⟨(R Z1037 u116 116),Z5548,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1851,Z6740,Z1851,Z1851⟩,⟨(R u52 Z2646 52),(R Z7458 u77 77),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3761⟩⟩,⟨⟨⟨Z187,Z4588,Z187,Z187⟩,⟨(R u96 Z1241 96),Z5976,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z6950,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3021 u51 51),Z7685,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z348,Z4920,Z348,Z348⟩,⟨Z1507,(R (R Z6260 u11 11) u75 75),Z1507,Z1507⟩,⟨(R Z2241 u75 75),Z7098,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3264⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5287,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2434 112),(R (R Z7359 u11 11) u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3540⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5714,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6781 u77 77),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 Z2778 118),Z7499,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3826⟩⟩,⟨⟨⟨Z262,Z4749,Z262,Z262⟩,⟨(R u89 Z1337 89),(R (R Z6037 u11 11) u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u9 Z2096 9),Z6994,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3105,Z7780,Z3105,Z3105⟩⟩,⟨⟨Z395,Z5053,Z395,Z395⟩,⟨(R u96 Z1558 96),(R Z6294 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z7144,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337⟩,⟨⟨(R Z930 u81 81),Z5368,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1762,Z6576,Z1762,Z1762⟩,⟨(R u112 Z2474 112),(R (R Z7396 u11 11) u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3633⟩,⟨⟨Z1126,Z5764,Z1126,Z1126⟩,⟨(R Z1948 u54 54),Z6809,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7536,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u118 Z1131 118),Z5776,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1956 118),Z6820,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2840,Z7544,Z2840,Z2840⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4756,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1342 89),Z6064,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2130 u121 121),Z7002,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3111,Z7802,Z3111,Z3111⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5063,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1574 32),(R Z6312 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2314,Z7155,Z2314,Z2314⟩,Z3357⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5373,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6604,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z7402 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,Z5840,Z1180,Z1180⟩,⟨Z1995,Z6867,Z1995,Z1995⟩,⟨Z2958,Z7594,Z2958,Z2958⟩⟩,⟨⟨Z296,Z4779,Z296,Z296⟩,⟨(R u32 Z1414 32),Z6115,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2169 74),(R (R Z7058 u11 11) u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3147⟩,⟨⟨(R u74 Z605 74),Z5185,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1607 96),Z6356,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),(R (R Z7307 u11 11) u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3434⟩,⟨⟨(R u52 Z1002 52),Z5409,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1820,Z6718,Z1820,Z1820⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7431 u77 77),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3704⟩⟩,⟨⟨⟨Z175,Z4204,Z175,Z175⟩,⟨(R u32 Z1212 32),Z5870,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2023 119),(R (R Z6929 u11 11) u75 75),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2996 u121 121),Z7651,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z332,Z4905,Z332,Z332⟩,⟨(R u96 Z1457 96),(R (R Z6238 u11 11) u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2217,(R Z7081 u77 77),Z2217,Z2217⟩,(R u118 Z3202 118)⟩,⟨⟨(R u74 Z715 74),Z5238,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1651 96),Z6412,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),(R (R Z7331 u11 11) u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3509⟩,⟨⟨Z1042,Z5649,Z1042,Z1042⟩,⟨Z1866,(R (R Z6765 u11 11) u75 75),Z1866,Z1866⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R Z7472 u77 77),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,Z3767⟩⟩,⟨⟨⟨Z192,Z4734,Z192,Z192⟩,⟨(R u89 Z1281 89),Z5994,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2071 112),Z6961,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3044,Z7747,Z3044,Z3044⟩⟩,⟨⟨Z353,Z4926,Z353,Z353⟩,⟨(R u32 Z1530 32),(R (R Z6265 u11 11) u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),Z7106,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5305,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6492,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R (R Z7367 u11 11) u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3569⟩,⟨⟨Z1096,Z5744,Z1096,Z1096⟩,⟨(R Z1918 u117 117),(R Z6792 u77 77),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7509,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1138,Z5784,Z1138,Z1138⟩,⟨(R u118 Z1960 118),Z6828,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u119 Z2876 119),Z7551,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z282,Z4761,Z282,Z282⟩,⟨(R u74 Z1350 74),Z6075,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2136,Z7009,Z2136,Z2136⟩,⟨Z3115,Z7830,Z3115,Z3115⟩⟩,⟨⟨(R u74 Z501 74),Z5068,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1578 32),(R Z6320 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,Z7171,Z2329,Z2329⟩,Z3375⟩,⟨⟨Z968,Z5378,Z968,Z968⟩,⟨Z1798,Z6628,Z1798,Z1798⟩,⟨(R u112 Z2483 112),(R Z7409 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4012,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1186,Z5854,Z1186,Z1186⟩,⟨(R u119 Z2006 119),Z6883,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2967 u50 50),Z7603,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z300,Z4808,Z300,Z300⟩,⟨(R u32 Z1426 32),Z6134,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2177 74),(R (R Z7065 u11 11) u75 75),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R Z3155 u117 117)⟩,⟨⟨Z621,Z5198,Z621,Z621⟩,⟨(R u32 Z1634 32),Z6366,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2364 48),(R (R Z7312 u11 11) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3467⟩,⟨⟨Z1016,Z5414,Z1016,Z1016⟩,⟨(R u52 Z1828 52),Z6724,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7445 u77 77),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3716⟩⟩,⟨⟨⟨Z179,Z4236,Z179,Z179⟩,⟨(R u32 Z1219 32),(R (R Z5891 u11 11) u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R Z6933 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3005,Z7659,Z3005,Z3005⟩⟩,⟨⟨Z336,Z4910,Z336,Z336⟩,⟨Z1482,(R (R Z6246 u11 11) u75 75),Z1482,Z1482⟩,⟨Z2227,Z7086,Z2227,Z2227⟩,(R Z3235 u55 55)⟩,⟨⟨Z739,Z5263,Z739,Z739⟩,⟨(R u96 Z1655 96),Z6437,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2411 48),(R (R Z7336 u11 11) u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3521⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5690,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1870 u116 116),(R (R Z6770 u11 11) u75 75),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u49 Z2700 49),(R Z7488 u77 77),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4738,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5999,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2083,Z6969,Z2083,Z2083⟩,⟨(R Z3051 u121 121),Z7766,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z378,Z4932,Z378,Z378⟩,⟨(R u32 Z1535 32),(R (R Z6282 u11 11) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z7115,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3320⟩,⟨⟨Z894,Z5330,Z894,Z894⟩,⟨Z1750,Z6560,Z1750,Z1750⟩,⟨(R u48 Z2464 48),(R (R Z7374 u11 11) u75 75),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3615⟩,⟨⟨Z1112,Z5748,Z1112,Z1112⟩,⟨(R Z1923 u117 117),Z6797,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u119 Z2819 119),Z7523,(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1142,Z5788,Z1142,Z1142⟩,⟨(R u118 Z1969 118),Z6848,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2901 49),Z7568,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z286,Z4768,Z286,Z286⟩,⟨(R u89 Z1388 89),Z6097,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2158 u10 10),Z7021,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3120⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5078,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1599 96),(R Z6337 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,(R (R (R Z7295 u11 11) u75 75) u77 77),Z2338,Z2338⟩,Z3385⟩,⟨⟨(R Z984 u81 81),Z5393,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1809,Z6648,Z1809,Z1809⟩,⟨(R u49 Z2499 49),(R Z7414 u77 77),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3668⟩⟩,⟨⟨⟨Z158,Z4052,Z158,Z158⟩,⟨(R u119 Z1190 119),Z5862,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2014,(R (R (R Z6917 u11 11) u75 75) u77 77),Z2014,Z2014⟩,⟨Z2985,Z7616,Z2985,Z2985⟩⟩,⟨⟨Z320,Z4858,Z320,Z320⟩,⟨(R u96 Z1440 96),Z6143,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2183,(R Z7069 u77 77),Z2183,Z2183⟩,Z3168⟩,⟨⟨(R u9 Z630 9),Z5211,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1643 96),Z6373,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R (R Z7319 u11 11) u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3493⟩,⟨⟨Z1023,Z5505,Z1023,Z1023⟩,⟨Z1845,Z6734,Z1845,Z1845⟩,⟨(R u113 Z2616 113),(R Z7452 u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩,⟨⟨⟨Z184,Z4512,Z184,Z184⟩,⟨(R u96 Z1235 96),(R Z5970 u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),(R Z6943 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3015,Z7670,Z3015,Z3015⟩⟩,⟨⟨Z344,Z4916,Z344,Z344⟩,⟨Z1501,(R (R Z6254 u11 11) u75 75),Z1501,Z1501⟩,⟨(R Z2238 u75 75),Z7093,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z774 u77 77),Z5274,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6456,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2431 112),(R (R Z7353 u11 11) u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3530⟩,⟨⟨Z1071,Z5704,Z1071,Z1071⟩,⟨Z1879,(R (R Z6778 u11 11) u75 75),Z1879,Z1879⟩,⟨(R u118 Z2774 118),Z7493,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3799⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4746,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1333 u10 10),Z6020,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u9 Z2090 9),Z6975,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3101,Z7774,Z3101,Z3101⟩⟩,⟨⟨Z386,Z4936,Z386,Z386⟩,⟨(R u96 Z1549 96),(R (R Z6290 u11 11) u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z7137,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3331⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5360,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1759,Z6570,Z1759,Z1759⟩,⟨(R u48 Z2471 48),(R (R Z7381 u11 11) u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3619⟩,⟨⟨Z1122,Z5752,Z1122,Z1122⟩,⟨Z1931,Z6804,Z1931,Z1931⟩,⟨(R u119 Z2823 119),Z7530,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1173 u55 55),Z5816,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1978,Z6856,Z1978,Z1978⟩,⟨Z2946,Z7577,Z2946,Z2946⟩⟩,⟨⟨Z292,Z4773,Z292,Z292⟩,⟨(R u89 Z1399 89),(R Z6110 u77 77),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2165,(R (R (R Z7053 u11 11) u75 75) u77 77),Z2165,Z2165⟩,Z3131⟩,⟨⟨Z565,Z5157,Z565,Z565⟩,⟨(R u96 Z1603 96),(R Z6348 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2346 u77 77),(R (R (R Z7300 u11 11) u75 75) u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3395⟩,⟨⟨Z989,Z5404,Z989,Z989⟩,⟨Z1814,Z6708,Z1814,Z1814⟩,⟨(R u113 Z2513 113),(R Z7422 u77 77),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4160,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1195,Z5866,Z1195,Z1195⟩,⟨Z2018,(R (R Z6922 u11 11) u75 75),Z2018,Z2018⟩,⟨Z2991,Z7632,Z2991,Z2991⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4867,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z6168,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2206,(R Z7074 u77 77),Z2206,Z2206⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z694 u10 10),Z5217,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1647 96),Z6400,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),(R (R Z7324 u11 11) u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3500⟩,⟨⟨(R Z1038 u116 116),Z5583,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1853,Z6741,Z1853,Z1853⟩,⟨(R u52 Z2647 52),(R Z7459 u77 77),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3762⟩⟩,⟨⟨⟨Z188,Z4676,Z188,Z188⟩,⟨(R u96 Z1242 96),Z5978,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z6952,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3023 u51 51),Z7686,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z349,Z4921,Z349,Z349⟩,⟨(R u89 Z1510 89),(R (R Z6261 u11 11) u75 75),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2243 48),Z7099,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5293,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,Z6467,Z1712,Z1712⟩,⟨(R u112 Z2435 112),(R (R Z7360 u11 11) u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3542⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5715,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6783 u77 77),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 Z2779 118),Z7500,(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3828⟩⟩,⟨⟨⟨Z263,Z4751,Z263,Z263⟩,⟨(R u89 Z1338 89),(R (R Z6038 u11 11) u75 75),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u9 Z2099 9),Z6998,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3106,Z7781,Z3106,Z3106⟩⟩,⟨⟨Z401,Z5056,Z401,Z401⟩,⟨(R u96 Z1559 96),(R Z6296 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2292,Z7145,Z2292,Z2292⟩,Z3339⟩,⟨⟨(R Z932 u81 81),Z5369,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1763,Z6592,Z1763,Z1763⟩,⟨(R u112 Z2475 112),(R (R Z7397 u11 11) u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3635⟩,⟨⟨Z1127,Z5765,Z1127,Z1127⟩,⟨Z1951,Z6810,Z1951,Z1951⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7537,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1133,Z5779,Z1133,Z1133⟩,⟨Z1957,Z6821,Z1957,Z1957⟩,⟨(R (R Z2864 u54 54) u55 55),Z7545,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z275,Z4758,Z275,Z275⟩,⟨(R u89 (R u74 Z1343 74) 89),Z6066,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7006,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3112,Z7815,Z3112,Z3112⟩⟩,⟨⟨(R u74 Z497 74),Z5064,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1575 32),(R Z6313 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2315,Z7156,Z2315,Z2315⟩,Z3359⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5374,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6620,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R Z7403 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3988,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u119 Z1181 119),Z5847,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2001 u55 55),Z6868,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2959,Z7595,Z2959,Z2959⟩⟩,⟨⟨Z297,Z4780,Z297,Z297⟩,⟨(R u32 Z1419 32),Z6118,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,(R (R Z7059 u11 11) u75 75),Z2170,Z2170⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨(R u74 Z606 74),Z5186,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1608 96),Z6361,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),(R (R Z7308 u11 11) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437⟩,⟨⟨(R u52 Z1004 52),Z5410,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u52 Z1821 52),Z6721,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2556 113),(R Z7432 u77 77),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3708⟩⟩,⟨⟨⟨Z176,Z4216,Z176,Z176⟩,⟨(R u32 Z1215 32),Z5871,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,(R (R Z6930 u11 11) u75 75),Z2025,Z2025⟩,⟨(R Z2997 u121 121),Z7652,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z333,Z4906,Z333,Z333⟩,⟨(R u96 Z1458 96),(R (R Z6242 u11 11) u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2218,Z7082,Z2218,Z2218⟩,Z3207⟩,⟨⟨(R u74 Z716 74),Z5240,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1652 96),Z6418,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),(R (R Z7333 u11 11) u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3510⟩,⟨⟨Z1044,Z5668,Z1044,Z1044⟩,⟨(R Z1867 u116 116),(R (R Z6766 u11 11) u75 75),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),(R Z7473 u77 77),(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,Z3769⟩⟩,⟨⟨⟨Z193,Z4735,Z193,Z193⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5996,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2073 112),Z6963,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3046 u121 121),Z7751,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z354,Z4927,Z354,Z354⟩,⟨(R u32 Z1532 32),(R (R Z6266 u11 11) u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z7109,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5306,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6536,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2460 48),(R (R Z7368 u11 11) u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3579⟩,⟨⟨Z1100,Z5745,Z1100,Z1100⟩,⟨Z1919,Z6793,Z1919,Z1919⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7510,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3878,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u118 Z1139 118),Z5785,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1962 118),Z6840,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2882 118),Z7564,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z283,Z4762,Z283,Z283⟩,⟨Z1360,Z6089,Z1360,Z1360⟩,⟨Z2144,Z7015,Z2144,Z2144⟩,⟨Z3117,Z7831,Z3117,Z3117⟩⟩,⟨⟨(R u74 Z504 74),Z5069,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1580 32),(R Z6321 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,Z7172,Z2332,Z2332⟩,Z3378⟩,⟨⟨Z972,Z5379,Z972,Z972⟩,⟨Z1799,Z6644,Z1799,Z1799⟩,⟨(R u112 Z2484 112),(R Z7410 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u119 Z1187 119),Z5857,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2007,(R (R Z6885 u11 11) u75 75),Z2007,Z2007⟩,⟨(R Z2968 u50 50),Z7604,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z308,Z4816,Z308,Z308⟩,⟨(R u32 Z1430 32),Z6136,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2178 74),(R (R Z7066 u11 11) u75 75),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z622,Z5199,Z622,Z622⟩,⟨(R u32 Z1637 32),Z6368,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2375 112),(R (R Z7313 u11 11) u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3488⟩,⟨⟨Z1017,Z5415,Z1017,Z1017⟩,⟨(R u52 Z1830 52),Z6729,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7446 u77 77),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3719⟩⟩,⟨⟨⟨Z180,Z4296,Z180,Z180⟩,⟨(R u32 Z1221 32),Z5958,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R Z6936 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,Z7660,Z3006,Z3006⟩⟩,⟨⟨Z340,Z4911,Z340,Z340⟩,⟨Z1486,(R (R Z6247 u11 11) u75 75),Z1486,Z1486⟩,⟨Z2229,Z7087,Z2229,Z2229⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z749 u11 11),Z5267,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1656 96),Z6440,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2428 112),(R (R Z7340 u11 11) u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3524⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5694,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1871,(R (R Z6771 u11 11) u75 75),Z1871,Z1871⟩,⟨(R u118 Z2771 118),Z7489,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4740,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,Z6000,Z1307,Z1307⟩,⟨Z2084,Z6970,Z2084,Z2084⟩,⟨Z3052,Z7767,Z3052,Z3052⟩⟩,⟨⟨Z379,Z4933,Z379,Z379⟩,⟨(R u96 Z1546 96),(R (R Z6284 u11 11) u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z7116,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3322⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5353,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1751,Z6564,Z1751,Z1751⟩,⟨(R u48 Z2465 48),(R (R Z7375 u11 11) u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3616⟩,⟨⟨Z1116,Z5749,Z1116,Z1116⟩,⟨Z1924,Z6798,Z1924,Z1924⟩,⟨(R u119 Z2820 119),Z7524,(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z5801,Z1148,Z1148⟩,⟨(R u118 Z1970 118),Z6849,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2904 49),Z7570,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z287,Z4769,Z287,Z287⟩,⟨(R u89 Z1390 89),Z6100,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2159 u10 10),Z7034,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3121⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5079,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1600 96),(R Z6339 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u77 77),(R (R (R Z7297 u11 11) u75 75) u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3388⟩,⟨⟨(R Z985 u81 81),Z5394,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1810,Z6652,Z1810,Z1810⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7416 u77 77),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3670⟩⟩,⟨⟨⟨Z159,Z4056,Z159,Z159⟩,⟨Z1191,Z5863,Z1191,Z1191⟩,⟨(R u119 Z2015 119),(R (R Z6918 u11 11) u75 75),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2987,Z7617,Z2987,Z2987⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4860,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),Z6144,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,(R Z7070 u77 77),Z2189,Z2189⟩,Z3181⟩,⟨⟨(R u9 Z631 9),Z5212,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1644 96),Z6389,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R (R Z7320 u11 11) u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3495⟩,⟨⟨Z1027,Z5508,Z1027,Z1027⟩,⟨Z1846,Z6735,Z1846,Z1846⟩,⟨(R u113 Z2617 113),(R Z7453 u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3759⟩⟩,⟨⟨⟨Z185,Z4560,Z185,Z185⟩,⟨(R u96 Z1236 96),(R Z5972 u77 77),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z6944 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3018,Z7671,Z3018,Z3018⟩⟩,⟨⟨Z345,Z4918,Z345,Z345⟩,⟨(R u89 Z1503 89),(R (R Z6257 u11 11) u75 75),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2239 u75 75),Z7094,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u119 Z3255 119)⟩,⟨⟨(R Z775 u75 75),Z5280,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6458,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2432 112),(R (R Z7354 u11 11) u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3531⟩,⟨⟨Z1076,Z5706,Z1076,Z1076⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6779 u77 77),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 Z2775 118),Z7494,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3800⟩⟩,⟨⟨⟨Z247,Z4747,Z247,Z247⟩,⟨(R u89 Z1335 89),Z6022,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u9 Z2093 9),Z6992,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z3103 u116 116),Z7775,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z391,Z4942,Z391,Z391⟩,⟨(R u96 Z1556 96),(R (R Z6292 u11 11) u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z7138,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3333⟩,⟨⟨Z920,Z5362,Z920,Z920⟩,⟨Z1760,Z6572,Z1760,Z1760⟩,⟨(R u112 Z2472 112),(R (R Z7382 u11 11) u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3620⟩,⟨⟨Z1124,Z5758,Z1124,Z1124⟩,⟨Z1937,Z6805,Z1937,Z1937⟩,⟨(R u119 Z2832 119),Z7531,(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3886,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1175,Z5832,Z1175,Z1175⟩,⟨Z1988,Z6860,Z1988,Z1988⟩,⟨Z2949,Z7588,Z2949,Z2949⟩⟩,⟨⟨Z293,Z4774,Z293,Z293⟩,⟨(R u89 Z1401 89),(R Z6112 u77 77),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u74 Z2166 74),(R (R Z7054 u11 11) u75 75),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3134⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5160,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1604 96),Z6349,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2347 u77 77),(R (R (R Z7304 u11 11) u75 75) u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3397⟩,⟨⟨Z992,Z5405,Z992,Z992⟩,⟨Z1815,Z6712,Z1815,Z1815⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R Z7424 u77 77),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,Z3686⟩⟩,⟨⟨⟨Z172,Z4168,Z172,Z172⟩,⟨(R u32 Z1203 32),Z5867,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2019 119),(R (R Z6923 u11 11) u75 75),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2993 u121 121),Z7644,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z328,Z4900,Z328,Z328⟩,⟨(R u96 Z1451 96),(R (R (R Z6234 u11 11) u75 75) u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2211 u11 11),(R Z7075 u77 77),(R Z2211 u11 11),(R Z2211 u11 11)⟩,(R u118 Z3192 118)⟩,⟨⟨Z695,Z5225,Z695,Z695⟩,⟨(R u96 Z1648 96),Z6402,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),(R (R Z7325 u11 11) u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3501⟩,⟨⟨(R Z1039 u116 116),Z5616,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1857,Z6745,Z1857,Z1857⟩,⟨(R u52 Z2648 52),(R Z7460 u77 77),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3763⟩⟩,⟨⟨⟨Z189,Z4720,Z189,Z189⟩,⟨(R u96 Z1244 96),Z5980,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z6956,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3031,Z7687,Z3031,Z3031⟩⟩,⟨⟨Z350,Z4922,Z350,Z350⟩,⟨(R Z1516 u77 77),(R (R Z6262 u11 11) u75 75),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u48 Z2249 48),Z7100,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5298,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,Z6468,Z1723,Z1723⟩,⟨(R u112 Z2436 112),(R (R Z7361 u11 11) u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3564⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5716,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1899,(R Z6784 u77 77),Z1899,Z1899⟩,⟨(R u118 Z2780 118),Z7502,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4753,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 (R u74 Z1339 74) 89),(R Z6042 u77 77),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u9 Z2102 9),Z6999,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3107,Z7796,Z3107,Z3107⟩⟩,⟨⟨Z403,Z5057,Z403,Z403⟩,⟨(R u96 Z1560 96),(R Z6298 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,Z7149,Z2295,Z2295⟩,Z3341⟩,⟨⟨(R Z933 u81 81),Z5370,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1765,Z6596,Z1765,Z1765⟩,⟨(R u112 Z2476 112),(R Z7398 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3639⟩,⟨⟨(R u118 Z1128 118),Z5768,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1953 118),Z6811,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7538,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u118 Z1134 118),Z5780,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1958 118),Z6822,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7549,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z276,Z4759,Z276,Z276⟩,⟨(R u74 Z1347 74),Z6068,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7007,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3113,Z7816,Z3113,Z3113⟩⟩,⟨⟨(R u74 Z498 74),Z5065,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1576 32),(R Z6314 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,Z7157,Z2326,Z2326⟩,Z3372⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5376,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6624,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z7404 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u119 Z1184 119),Z5849,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2002 u55 55),Z6881,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2962,Z7596,Z2962,Z2962⟩⟩,⟨⟨Z298,Z4782,Z298,Z298⟩,⟨(R u32 Z1420 32),Z6120,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2171 74),(R (R Z7060 u11 11) u75 75),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R Z616 u75 75),Z5189,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1628 32),Z6362,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),(R (R Z7310 u11 11) u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3452⟩,⟨⟨(R u52 Z1005 52),Z5411,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1822,Z6722,Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R Z7433 u77 77),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3710⟩⟩,⟨⟨⟨Z177,Z4220,Z177,Z177⟩,⟨(R u32 Z1216 32),Z5872,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),(R (R Z6931 u11 11) u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2999,Z7653,Z2999,Z2999⟩⟩,⟨⟨Z334,Z4907,Z334,Z334⟩,⟨Z1466,(R (R Z6244 u11 11) u75 75),Z1466,Z1466⟩,⟨Z2223,Z7083,Z2223,Z2223⟩,Z3211⟩,⟨⟨(R Z721 u77 77),Z5242,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1653 96),Z6420,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),(R (R Z7334 u11 11) u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3517⟩,⟨⟨Z1046,Z5669,Z1046,Z1046⟩,⟨(R Z1868 u116 116),(R (R Z6767 u11 11) u75 75),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2698 49),(R Z7486 u77 77),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4736,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5997,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),Z6964,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3047 u121 121),Z7752,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z375,Z4928,Z375,Z375⟩,⟨(R u32 Z1533 32),(R (R Z6267 u11 11) u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z7110,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5309,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6540,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R (R Z7369 u11 11) u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3613⟩,⟨⟨Z1101,Z5746,Z1101,Z1101⟩,⟨(R Z1920 u117 117),Z6794,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7511,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u118 Z1140 118),Z5786,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1966 118),Z6841,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u49 Z2895 49),Z7565,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z284,Z4763,Z284,Z284⟩,⟨Z1369,Z6092,Z1369,Z1369⟩,⟨Z2150,Z7019,Z2150,Z2150⟩,⟨Z3118,Z7832,Z3118,Z3118⟩⟩,⟨⟨(R u74 Z505 74),Z5070,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1581 32),(R Z6323 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,(R (R (R Z7293 u11 11) u75 75) u77 77),Z2333,Z2333⟩,Z3382⟩,⟨⟨Z980,Z5380,Z980,Z980⟩,⟨Z1800,Z6645,Z1800,Z1800⟩,⟨(R u112 Z2485 112),(R Z7411 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3663⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4028,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1188,Z5859,Z1188,Z1188⟩,⟨(R u119 Z2009 119),Z6892,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2970 u50 50),Z7609,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z309,Z4848,Z309,Z309⟩,⟨(R u32 Z1431 32),Z6140,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2180 74),(R (R Z7067 u11 11) u75 75),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨(R u9 Z625 9),Z5201,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1639 32),Z6370,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2376 112),(R (R Z7317 u11 11) u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3489⟩,⟨⟨Z1018,Z5416,Z1018,Z1018⟩,⟨(R u52 Z1832 52),Z6730,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7450 u77 77),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3722⟩⟩,⟨⟨⟨Z181,Z4352,Z181,Z181⟩,⟨(R u96 Z1229 96),Z5960,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),(R Z6937 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,Z7664,Z3009,Z3009⟩⟩,⟨⟨Z341,Z4913,Z341,Z341⟩,⟨(R u89 Z1497 89),(R (R Z6248 u11 11) u75 75),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2236,Z7088,Z2236,Z2236⟩,(R u119 Z3248 119)⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5269,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1657 96),Z6444,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2429 112),(R (R Z7341 u11 11) u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3525⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5695,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1873,(R (R Z6772 u11 11) u75 75),Z1873,Z1873⟩,⟨(R u118 Z2772 118),Z7491,(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4742,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,Z6001,Z1322,Z1322⟩,⟨Z2086,Z6972,Z2086,Z2086⟩,⟨(R u52 Z3054 52),Z7768,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z380,Z4934,Z380,Z380⟩,⟨(R u96 Z1547 96),(R (R Z6288 u11 11) u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z7117,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3326⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5357,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1755,Z6568,Z1755,Z1755⟩,⟨(R u48 Z2467 48),(R (R Z7376 u11 11) u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3617⟩,⟨⟨(R Z1117 u54 54),Z5750,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1925,Z6799,Z1925,Z1925⟩,⟨(R u119 Z2821 119),Z7528,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3883,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1154,Z5813,Z1154,Z1154⟩,⟨Z1972,Z6854,Z1972,Z1972⟩,⟨(R u49 Z2907 49),Z7571,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z288,Z4770,Z288,Z288⟩,⟨Z1395,(R (R Z6106 u11 11) u75 75),Z1395,Z1395⟩,⟨(R Z2162 u10 10),Z7035,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3125⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5143,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1601 96),(R Z6340 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u77 77),(R (R (R Z7298 u11 11) u75 75) u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3393⟩,⟨⟨(R Z986 u81 81),Z5400,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1812,Z6704,Z1812,Z1812⟩,⟨(R u113 Z2506 113),(R Z7420 u77 77),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3675⟩⟩,⟨⟨⟨Z161,Z4124,Z161,Z161⟩,⟨(R u119 Z1192 119),Z5864,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2016,(R (R Z6919 u11 11) u75 75),Z2016,Z2016⟩,⟨Z2988,Z7630,Z2988,Z2988⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4864,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),Z6160,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2197,(R Z7072 u77 77),Z2197,Z2197⟩,(R Z3182 u54 54)⟩,⟨⟨Z634,Z5213,Z634,Z634⟩,⟨(R u96 Z1645 96),Z6392,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),(R (R Z7322 u11 11) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3496⟩,⟨⟨Z1036,Z5543,Z1036,Z1036⟩,⟨Z1848,Z6736,Z1848,Z1848⟩,⟨(R u52 Z2645 52),(R Z7454 u77 77),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3760⟩⟩,⟨⟨⟨Z186,Z4576,Z186,Z186⟩,⟨(R u96 Z1238 96),Z5974,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z6949,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3020 u51 51),Z7672,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z347,Z4919,Z347,Z347⟩,⟨(R u89 Z1505 89),(R (R Z6258 u11 11) u75 75),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2240 u75 75),Z7095,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3260⟩,⟨⟨Z777,Z5282,Z777,Z777⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6460,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2433 112),(R (R Z7355 u11 11) u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3533⟩,⟨⟨Z1082,Z5713,Z1082,Z1082⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6780 u77 77),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 Z2776 118),Z7498,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3823⟩⟩,⟨⟨⟨Z261,Z4748,Z261,Z261⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6024,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2095,Z6993,Z2095,Z2095⟩,⟨(R Z3104 u116 116),Z7779,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z392,Z5001,Z392,Z392⟩,⟨(R u96 Z1557 96),(R Z6293 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),Z7142,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3335⟩,⟨⟨Z927,Z5363,Z927,Z927⟩,⟨Z1761,Z6573,Z1761,Z1761⟩,⟨(R u112 Z2473 112),(R (R Z7395 u11 11) u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3632⟩,⟨⟨(R u118 Z1125 118),Z5760,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1942,Z6808,Z1942,Z1942⟩,⟨(R u119 Z2833 119),Z7532,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3976,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1177,Z5834,Z1177,Z1177⟩,⟨Z1990,Z6861,Z1990,Z1990⟩,⟨Z2950,Z7589,Z2950,Z2950⟩⟩,⟨⟨Z294,Z4775,Z294,Z294⟩,⟨Z1404,Z6113,Z1404,Z1404⟩,⟨Z2167,(R (R Z7055 u11 11) u75 75),Z2167,Z2167⟩,Z3135⟩,⟨⟨(R Z590 u11 11),Z5183,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1605 96),Z6350,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,(R (R (R Z7305 u11 11) u75 75) u77 77),Z2348,Z2348⟩,Z3432⟩,⟨⟨(R u52 Z993 52),Z5407,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1817,(R (R Z6715 u11 11) u75 75),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7425 u77 77),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3697⟩⟩,⟨⟨⟨Z173,Z4192,Z173,Z173⟩,⟨(R u32 Z1209 32),Z5868,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2020 119),(R (R Z6924 u11 11) u75 75),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2994 u121 121),Z7645,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z329,Z4903,Z329,Z329⟩,⟨(R u96 Z1452 96),(R (R (R Z6236 u11 11) u75 75) u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2212 u11 11),(R Z7079 u77 77),(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u118 Z3193 118)⟩,⟨⟨(R Z697 u10 10),Z5230,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1649 96),Z6404,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),(R (R Z7329 u11 11) u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3505⟩,⟨⟨(R Z1040 u116 116),Z5624,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1859,Z6746,Z1859,Z1859⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),(R Z7466 u77 77),(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,Z3764⟩⟩,⟨⟨⟨Z190,Z4732,Z190,Z190⟩,⟨(R u96 Z1245 96),Z5982,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z6957,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3032,Z7740,Z3032,Z3032⟩⟩,⟨⟨Z351,Z4923,Z351,Z351⟩,⟨Z1519,(R (R Z6263 u11 11) u75 75),Z1519,Z1519⟩,⟨(R u48 Z2255 48),Z7104,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5303,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6484,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R (R Z7362 u11 11) u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3566⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5720,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1901,(R Z6790 u77 77),Z1901,Z1901⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7503,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4754,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u89 Z1340 89),Z6061,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2104 u33 33),Z7000,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3108,Z7800,Z3108,Z3108⟩⟩,⟨⟨Z404,Z5058,Z404,Z404⟩,⟨(R u96 Z1561 96),(R Z6300 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2312,Z7150,Z2312,Z2312⟩,Z3351⟩,⟨⟨(R Z934 u81 81),Z5371,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1770,Z6597,Z1770,Z1770⟩,⟨(R u112 Z2477 112),(R Z7399 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3641⟩,⟨⟨Z1129,Z5771,Z1129,Z1129⟩,⟨Z1954,Z6816,Z1954,Z1954⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7539,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3869⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29743 ok29743)
