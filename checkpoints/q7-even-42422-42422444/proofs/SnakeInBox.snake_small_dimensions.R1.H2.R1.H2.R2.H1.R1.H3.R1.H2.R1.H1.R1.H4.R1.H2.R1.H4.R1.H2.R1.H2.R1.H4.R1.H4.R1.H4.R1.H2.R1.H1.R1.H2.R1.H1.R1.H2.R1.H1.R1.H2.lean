import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 7453376416366379712562) (lf 57349)) (node (lf 1053944579064430763) (lf 9372062994310682837068) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 59928551661581) (lf 141304022384744) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 801718805977251854) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017446539126980612) (lf 9371648630159615164432) (lf 7748542346939895201862) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 945844441829752844) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522266157846528083) (lf 1125974681820889096) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040562678857908) (lf 891794097462362132) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182836931263069331460) (lf 7896134290838605381660) (lf 1126035154961088616) (lf 10182836931263069331460)) (node (lf 9224227824150620029098) (lf 141297311399958) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191327264458147414166) (lf 9002650696090946486284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872510601273245884) (lf 9224263832052555104278) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 119859250970762) (lf 9371756733043346669614) (lf 119859250970762) (lf 119859250970762)) (node (lf 125907840344261) (lf 141300398358596) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087583) (lf 7748542315054057996300) (lf 6376087583) (lf 6376087583)) (node (lf 3178789) (lf 7382827044) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 945853785665323058) (lf 1543577607)) (node (lf 130304007577741) (lf 9372026973210245202010) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 6272523563778688778248) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167084) (lf 9076689875064563744782) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43431850270731) (lf 7896044212248988041232) (lf 1107994367903989830) (lf 43431850270731)) (node (lf 1098981675319574676) (lf 765700456868823054) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327135043605) (lf 9076599799773481287688) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117028513516011702) (lf 1107966880113295380) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 47830836387863) (lf 7896134291938117009438) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 17247879204) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 675616916899020812) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 9076897045045469675542) (lf 3162371) (lf 3162371))) (node (node (lf 52228882882575) (lf 9298276001523035996206) (lf 52228882882575) (lf 52228882882575)) (node (lf 963883583378350274) (lf 909835987185123398) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761937) (lf 1125976880844701708) (lf 761937) (lf 761937)) (node (lf 3326259) (lf 801734199542693930) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110511187435657) (lf 954870333855924252) (lf 7748524331441874059332) (lf 110511187435657)) (node (lf 855780697969082510) (lf 725157614459142152) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 122609439695047) (lf 639585920856735752) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279994892218925104) (lf 1098956382189502478) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113811198697611) (lf 6641539518842936737816) (lf 1098989367538286666) (lf 113811198697611)) (node (lf 8120639543) (lf 1157559254183215118) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406084) (lf 7748542312855034740744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 7305676347593705472022) (lf 2056315) (lf 2056315))) (node (node (lf 117659959230615) (lf 9371864816135868874792) (lf 117659959230615) (lf 117659959230615)) (node (lf 17114325151) (lf 141298653528106) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139083) (lf 7231889365801174908940) (lf 138003542139083) (lf 138003542139083)) (node (lf 3383707) (lf 97863917256740) (lf 3383707) (lf 3383707))) (node (node (lf 1319071) (lf 9372080995515052818484) (lf 1319071) (lf 1319071)) (node (lf 110514274869385) (lf 1126008769299300422) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 6272568603073497448462) (lf 1712289) (lf 1712289)) (node (lf 3408201) (lf 7748542331546732412970) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1155211) (lf 1135024766928781398) (lf 945863681269973060) (lf 1155211)) (node (lf 16174686377) (lf 1157559253780561928) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 7748308125674411048968) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 7305676346494193844244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79724190736521) (lf 9372026936926361485336) (lf 1108000964973756498) (lf 79724190736521)) (node (lf 34638576115755) (lf 1157540562887917588) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038939215052822) (lf 9076861008551869251592) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372081034554964132026) (lf 9224173760060007530518) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7969822190145161576584) (lf 7896017206044386557996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105529) (lf 945853789087875122) (lf 2105529) (lf 2105529)) (node (lf 6241820749) (lf 9002812825677532119052) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 1098987168514752548) (lf 3277077) (lf 3277077))) (node (node (lf 57727112224777) (lf 9298276008120105762874) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 141301337882706) (lf 120410416455883) (lf 120410416455883)) (node (lf 974959) (lf 1098956382188896270) (lf 974959) (lf 974959)) (node (lf 3424597) (lf 9003074050948594499626) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1589386) (lf 3178869) (lf 891810590136778802) (lf 1589386)) (node (lf 1417261) (lf 9372062995410194464846) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1157562559026380908) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 7305793436785970806798) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787531) (lf 8043492064049366286352) (lf 9002920943954426413126) (lf 112709673787531)) (node (lf 64324987297813) (lf 1062938032141598732) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953392339) (lf 7748398197666958622728) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 7748542319452104507412) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99516339658901) (lf 9372080982320913285148) (lf 1108019656671527022) (lf 99516339658901)) (node (lf 4094009373) (lf 93469293232164) (lf 4094009373) (lf 4094009373)) (node (lf 9076798001593970114710) (lf 7231790286609372577804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578889919) (lf 9076707893861119770646) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10478164998020239958036) (lf 9298086850338686091310) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1026932878649893058) (lf 1157554859760517188) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6375989279) (lf 9002920912068589207564) (lf 6375989279) (lf 6375989279)) (node (lf 3309861) (lf 129749754937380) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3342715) (lf 97863917699122) (lf 4764917767)) (node (lf 1062946280693907596) (lf 9372063014101892137072) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132620) (lf 7748263089678137262088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 909805197436993550) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43432789811215) (lf 8043708236831480463376) (lf 1107994367904038982) (lf 43432789811215)) (node (lf 11437512784544570728470) (lf 882783600947789838) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 119311307530437) (lf 8707745983091911983112) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393833) (lf 1107966880113344532) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832447049751) (lf 9372062969021915398174) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 141304022384676) (lf 8523341879) (lf 8523341879)) (node (lf 16711885013) (lf 801717702841630732) (lf 16711885013) (lf 16711885013)) (node (lf 3252619) (lf 891806189405683748) (lf 3252619) (lf 3252619))) (node (node (lf 10551960982613844549646) (lf 7822320306140008218676) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1646665) (lf 108858631045153) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 1098955282677874700) (lf 1827033) (lf 1827033)) (node (lf 3375425) (lf 882798992432857130) (lf 3375425) (lf 3375425)))) (node (node (node (lf 109961364504713) (lf 1135014319756378152) (lf 9002902928456405270596) (lf 109961364504713)) (node (lf 3288702993) (lf 801729253485199368) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 5534689829625983565832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 7305586274501646270484) (lf 16577896691) (lf 16577896691))) (node (node (lf 927837190414786698) (lf 8043492068447412797464) (lf 9003074068540780544074) (lf 927837190414786698)) (node (lf 8120639513) (lf 88520618442772) (lf 8120639513) (lf 8120639513)) (node (lf 9003002017000365523092) (lf 9002920909869565952008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827243499579) (lf 8707628897198181531670) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 31337759301653) (lf 9298140890235679752232) (lf 31337759301653) (lf 31337759301653)) (node (lf 96718788214909369626001440) (lf 93469293789226) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070931) (lf 765688909446594572) (lf 14967070931) (lf 14967070931)) (node (lf 3178765) (lf 909834881834975268) (lf 3178765) (lf 3178765))) (node (node (lf 10773132750418941878276) (lf 9298140897932261146678) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 119310502109321) (lf 111061479784522) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876163) (lf 675618016410648590) (lf 1876163) (lf 1876163)) (node (lf 3162443) (lf 9002920928561263624234) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11476787339) (lf 1144052856904466556) (lf 1062957271447568452) (lf 11476787339)) (node (lf 168228903354419) (lf 1157503178955145228) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448525) (lf 9224047651573859532808) (lf 14027448525) (lf 14027448525)) (node (lf 1675405039931916340) (lf 7305712375291212873748) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 114908697043081) (lf 7526983236581629083676) (lf 1108000964973805650) (lf 114908697043081)) (node (lf 12685107371) (lf 1157554856539291668) (lf 12685107371) (lf 12685107371)) (node (lf 135804250415255) (lf 9224470989938833129480) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658288700) (lf 8707745990788493377558) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698143901) (lf 7600977387255553949740) (lf 14698143901) (lf 14698143901)) (node (lf 9445588753034933305504) (lf 1157554858552557618) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369885) (lf 7748515293456293724172) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 111057654333476) (lf 3375385) (lf 3375385))) (node (node (lf 101166882300040) (lf 9150512912042392404040) (lf 101166882300040) (lf 101166882300040)) (node (lf 8043708269824413548682) (lf 1157554860700041298) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584161865) (lf 7231889366900686536718) (lf 7584161865) (lf 7584161865)) (node (lf 3375457) (lf 1107978974741250090) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 7748542335944778924082) (lf 4630585349)) (node (lf 33538124898317) (lf 9372062998708729348180) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306960629963) (lf 141304022384750) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639378441600868396) (lf 8707745986390446866446) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 112711552868493) (lf 7600833256674315042832) (lf 8707809067571555745862) (lf 112711552868493)) (node (lf 134702859460787) (lf 1098966829160628236) (lf 134702859460787) (lf 134702859460787)) (node (lf 1089988771796639938) (lf 9002776794681489833992) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 7986667575) (lf 9002920916466635718676) (lf 7986667575) (lf 7986667575))) (node (node (lf 98966516727957) (lf 8043564129339985739806) (lf 98966516727957) (lf 98966516727957)) (node (lf 12685107373) (lf 108862456250404) (lf 12685107373) (lf 12685107373)) (node (lf 5973401625) (lf 666609718046916620) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 9224317875248083648534) (lf 1056895) (lf 1056895))) (node (node (lf 12684861589) (lf 9371900848231422787630) (lf 12684861589) (lf 12684861589)) (node (lf 47834058006599) (lf 1157559257807093828) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 8707809035685718540300) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 135247849963556) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 1062947375977168946) (lf 22541666230281)) (node (lf 1433647) (lf 88520082333708) (lf 1433647) (lf 1433647)) (node (lf 44535523139599) (lf 9002641686692668473352) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826572574767) (lf 945833994456023054) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43433863667727) (lf 9371927853336512643088) (lf 945866979402203210) (lf 43433863667727)) (node (lf 12819292339) (lf 945844441963970574) (lf 12819292339) (lf 12819292339)) (node (lf 134704470319301) (lf 7453376393276635529224) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 891795194289356822) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10256777044238889312262) (lf 7379535391378320605224) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325103) (lf 891806189405683745) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 945832893064970252) (lf 16711884953) (lf 16711884953)) (node (lf 3318163) (lf 93465870680100) (lf 3318163) (lf 3318163))) (node (node (lf 12819095695) (lf 9371864822732938641460) (lf 12819095695) (lf 12819095695)) (node (lf 40136939708425) (lf 1157554859894734918) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810649) (lf 9224479999337111142412) (lf 1810649) (lf 1810649)) (node (lf 3547567) (lf 7453376411968333201450) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 963877534318641198) (lf 909834883848290372) (lf 1138699)) (node (lf 11879702701) (lf 1157533965012746248) (lf 11879702701) (lf 11879702701)) (node (lf 999912930287337614) (lf 7453151213295266594824) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846348531) (lf 765693303332306964) (lf 16846348531) (lf 16846348531))) (node (node (lf 9346855575561) (lf 8043555118842196099096) (lf 1107996566927294538) (lf 9346855575561)) (node (lf 16711622839) (lf 1157522970701611028) (lf 16711622839) (lf 16711622839)) (node (lf 48934106587159) (lf 945830695921139720) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067163867) (lf 9224137731262988501014) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 84628054252200188107194376) (lf 9372080988917983051816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564833) (lf 1107978977626996778) (lf 1564833) (lf 1564833)) (node (lf 14698569931) (lf 9224137725765430362124) (lf 14698569931) (lf 14698569931)) (node (lf 3211535) (lf 107759522054180) (lf 3211535) (lf 3211535))) (node (node (lf 12282355881) (lf 9150485882748046737466) (lf 12282355881) (lf 12282355881)) (node (lf 972891882211803272) (lf 111061479833674) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 133056612303042) (lf 801718802353258510) (lf 133056612303042) (lf 133056612303042)) (node (lf 3342667) (lf 945849387618811946) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624500363) (lf 7526956208386795044880) (lf 1126007667170279492) (lf 13624500363)) (node (lf 133602945179827) (lf 88520081571852) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027432137) (lf 891787497707962376) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461525) (lf 7748515297854340235284) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674638256168252850316) (lf 6641602571436743295004) (lf 129749754937448) (lf 7674638256168252850316)) (node (lf 12819325107) (lf 1157560354097512468) (lf 12819325107) (lf 12819325107)) (node (lf 135804116164807) (lf 6567680478356856487948) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245789) (lf 9224254824853300346902) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550660235) (lf 7896134299634698403884) (lf 12550660235) (lf 12550660235)) (node (lf 1728707) (lf 1157562555134066738) (lf 1728707) (lf 1728707)) (node (lf 14832853149) (lf 7453376395475658784780) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 1126010965704917028) (lf 3490073) (lf 3490073))) (node (node (lf 1342097980676988938) (lf 9371927884122838220872) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1679437) (lf 1157559258746617938) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 765690008958222350) (lf 66528037642313) (lf 66528037642313)) (node (lf 3514795) (lf 7305793456577180106802) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 2483200005) (lf 3473785) (lf 9076707909254282559538) (lf 2483200005)) (node (lf 130304007577771) (lf 9372062999808240975958) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 5239505895649074839560) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 7748524301755060109326) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401546) (lf 9371720687753653223440) (lf 9224317901636362715206) (lf 918828891648401546)) (node (lf 846777897163571348) (lf 1157562552583929868) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 51132995624981) (lf 7748434226463977652232) (lf 51132995624981) (lf 51132995624981)) (node (lf 135805995245751) (lf 9224317874148572020756) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 954862087519273109) (lf 9297969747952281223198) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685058205) (lf 17247830052) (lf 12685058205) (lf 12685058205)) (node (lf 8120901705) (lf 7231799293808627335180) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 1125982378402840598) (lf 2105599) (lf 2105599))) (node (node (lf 103914386137229) (lf 9298140893534214635566) (lf 103914386137229) (lf 103914386137229)) (node (lf 4899528711) (lf 1126007669787672644) (lf 4899528711) (lf 4899528711)) (node (lf 17114587343) (lf 1062926485121990668) (lf 17114587343) (lf 17114587343)) (node (lf 3162419) (lf 7305712387385840779306) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760533807327459983364) (lf 963877532305375248) (lf 1107983372787761202) (lf 79791760533807327459983364)) (node (lf 11879702671) (lf 141301337702433) (lf 11879702671) (lf 11879702671)) (node (lf 61028197556239) (lf 6567680476157833232392) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946281) (lf 1098956382189453326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 81605370723245044522893318) (lf 6346382606463792283672) (lf 9076743951245441122378) (lf 81605370723245044522893318)) (node (lf 16577454263) (lf 1157554856136638478) (lf 16577454263) (lf 16577454263)) (node (lf 119311307415701) (lf 891787500392595464) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775554745) (lf 1107967979624366102) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118209782161559) (lf 9297996775047603634216) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292319) (lf 1157536166317735978) (lf 12819292319) (lf 12819292319)) (node (lf 67626072694859) (lf 1098955282677268492) (lf 67626072694859) (lf 67626072694859)) (node (lf 3449251) (lf 891810587452260388) (lf 3449251) (lf 3449251))) (node (node (lf 270367) (lf 9298140896832749518900) (lf 270367) (lf 270367)) (node (lf 99135754527527676485877768) (lf 141300532625478) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777873) (lf 666610817155891214) (lf 1777873) (lf 1777873)) (node (lf 3293509) (lf 891806192090267690) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2885804043) (lf 1135017070347386952) (lf 9076707919149887209540) (lf 2885804043)) (node (lf 11879686313) (lf 141296371826696) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 675614713312362504) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 81370840072212) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361898505) (lf 7896134288639582126104) (lf 9224480033421971603530) (lf 44531361898505)) (node (lf 12416524441) (lf 1157533965818052628) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 1098953083654569992) (lf 47834326425623) (lf 47834326425623)) (node (lf 138005018534075) (lf 7748434234160559046678) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 101715094446217) (lf 9297942734051098345516) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548449) (lf 1157532868319674418) (lf 1548449) (lf 1548449)) (node (lf 1810525) (lf 7748434228663000907788) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 945864778902454308) (lf 3457297) (lf 3457297))) (node (node (lf 1491118) (lf 9150566947541339553850) (lf 1491118) (lf 1491118)) (node (lf 12175256455500821782538) (lf 1107996569813041226) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 134156258156740) (lf 945833992576598030) (lf 134156258156740) (lf 134156258156740)) (node (lf 3277139) (lf 93465871188010) (lf 3277139) (lf 3277139)))) (node (node (node (lf 42334217707533) (lf 5829873768000938803216) (lf 1107993268392411204) (lf 42334217707533)) (node (lf 133053390684339) (lf 801729253753634828) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027399313) (lf 1062924286098178056) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618513076) (lf 7453376399873705295892) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139004497941) (lf 7600842270470639566876) (lf 135247849963624) (lf 29139004497941)) (node (lf 12550824107) (lf 88520753217558) (lf 12550824107) (lf 12550824107)) (node (lf 122609976533143) (lf 7748272099076415275020) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664527037) (lf 8707754997987748134934) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 102265185861770) (lf 9372026947921477763116) (lf 102265185861770) (lf 102265185861770)) (node (lf 1459208065542299652) (lf 1157536168062566468) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16980353229) (lf 891789699415851020) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 1098993765584617508) (lf 3473693) (lf 3473693))) (node (node (lf 96218878664843) (lf 8855365009061525962828) (lf 96218878664843) (lf 96218878664843)) (node (lf 42336231399437) (lf 10805428328) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 9076563774274997141518) (lf 16846266603) (lf 16846266603)) (node (lf 3309933) (lf 8707746006181656166450) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 7748524321546269409330) (lf 90117)) (node (lf 1053937981860438154) (lf 9372081008709192351820) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827939109294114897932) (lf 141303082762348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 8707664921597154050062) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017453136196747268) (lf 6346391609265000529936) (lf 909835983359918150) (lf 81000834017453136196747268)) (node (lf 64324987412517) (lf 1157540562351046668) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823237144659) (lf 7231889363602151653384) (lf 185823237144659) (lf 185823237144659)) (node (lf 2023543) (lf 9002902902068126203924) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046451145187332) (lf 8043744272225569259548) (lf 1099008059236008044) (lf 10182981046451145187332)) (node (lf 8389107771) (lf 1157559254720086038) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571222) (lf 9076437672385918910476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243729007) (lf 7748542320551616135190) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1286173) (lf 7896044228741662457902) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 1062957271447273505) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376054863) (lf 909804097522712588) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 134148204068900) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3244411) (lf 9076743938051301589042) (lf 4764803079)) (node (lf 130304812884109) (lf 9298276025712291807322) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132676) (lf 6567671468958578475016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 7748542316153569624078) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 25839664226311) (lf 7600977371862391160848) (lf 1126008766681907270) (lf 25839664226311)) (node (lf 1098981675520925844) (lf 1157518572252381198) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 102762089264516544363790356) (lf 7305793433487435923464) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050661371592886) (lf 1125981278891212820) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 47830433718279) (lf 8043708244528061857822) (lf 47830433718279) (lf 47830433718279)) (node (lf 4228341791) (lf 134151224066084) (lf 4228341791) (lf 4228341791)) (node (lf 16711885015) (lf 675616917301673996) (lf 16711885015) (lf 16711885015)) (node (lf 3187075) (lf 9224480004834669281302) (lf 3187075) (lf 3187075))) (node (node (lf 10551816850933027094542) (lf 9372062977818008420398) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 113263121064130) (lf 909835985037639750) (lf 113263121064130) (lf 113263121064130)) (node (lf 729169) (lf 1062926485256241164) (lf 729169) (lf 729169)) (node (lf 3424565) (lf 9076599818465178959914) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110512261177481) (lf 963877533110681628) (lf 891820485338775620) (lf 110512261177481)) (node (lf 3288719405) (lf 725160912994074632) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 8707502788712033533960) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663525072) (lf 1107963581578461198) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 113811198828687) (lf 6715326495137909162008) (lf 1107996566927245386) (lf 113811198828687)) (node (lf 8120639541) (lf 1107974028549603342) (lf 8120639541) (lf 8120639541)) (node (lf 8117540287063797563540) (lf 909801898499457032) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69827377979483) (lf 7453250300183650320406) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117659959279767) (lf 8855364989270316662824) (lf 117659959279767) (lf 117659959279767)) (node (lf 516153) (lf 1062942981353209898) (lf 516153) (lf 516153)) (node (lf 14832853195) (lf 7305676342096147333132) (lf 14832853195) (lf 14832853195)) (node (lf 3178761) (lf 1107983372787269668) (lf 3178761) (lf 3178761))) (node (node (lf 1319069) (lf 8043618185729653817398) (lf 1319069) (lf 1319069)) (node (lf 114912455614601) (lf 1157562556476244038) (lf 114912455614601) (lf 114912455614601)) (node (lf 9445732885817342951584) (lf 6567716508253387145230) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424585) (lf 909820590197129258) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11476770955) (lf 1144031966183538774) (lf 9002956971651933814852) (lf 11476770955)) (node (lf 16174686353) (lf 1107974028146950152) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 675614717875765256) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 7453250299084138692628) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 97316511015053) (lf 9372062965723380514840) (lf 1062964968163213394) (lf 97316511015053)) (node (lf 67623924949035) (lf 88520618999828) (lf 67623924949035) (lf 67623924949035)) (node (lf 119311441748167) (lf 1098953083654619144) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298289549712696230074) (lf 7305793441184017317910) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7969822190145161560200) (lf 9371756731943835041836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1450145) (lf 1157540564901183538) (lf 1450145) (lf 1450145)) (node (lf 8389369941) (lf 9076599801972504543244) (lf 8389369941) (lf 8389369941)) (node (lf 3293461) (lf 1107994367903711268) (lf 3293461) (lf 3293461))) (node (node (lf 89464347826477860678565896) (lf 9372062984415078187066) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113813212455051) (lf 1062964968028782625) (lf 113813212455051) (lf 113813212455051)) (node (lf 909383) (lf 1107963581577854990) (lf 909383) (lf 909383)) (node (lf 3359063) (lf 9076861027243566923818) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 872488965) (lf 3277173) (lf 9002902918560800620594) (lf 872488965)) (node (lf 26941055131661) (lf 9372081009808703979598) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 141303619682414) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 7453367389375915655182) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093899) (lf 9371702673355143708688) (lf 9076707920249398837318) (lf 112710479093899)) (node (lf 93091568025198314593222676) (lf 1157554856002420748) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133605361377491) (lf 765686710423339016) (lf 133605361377491) (lf 133605361377491)) (node (lf 8523800663) (lf 909808495569223700) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108525703317) (lf 7527046288075924013086) (lf 1126034055449444462) (lf 117108525703317)) (node (lf 8389107757) (lf 141298653020196) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 7305577262904345001996) (lf 5973401685) (lf 5973401685)) (node (lf 1153061709118423230) (lf 945838392099880982) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10478164998020239958028) (lf 8855392014166615818286) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1026937276696404162) (lf 107762944950340) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14967070935) (lf 9076707888363561631756) (lf 14967070935) (lf 14967070935)) (node (lf 3326245) (lf 1108015258624950308) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1098976173398753330) (lf 1122313)) (node (lf 8707709976289488486540) (lf 9372081028500401651824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 630578721601978376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523751535) (lf 9002920913168100835342) (lf 8523751535) (lf 8523751535))) (node (node (lf 43433863553039) (lf 8043744265628499492880) (lf 1126008766681956422) (lf 43433863553039)) (node (lf 12416639155) (lf 1157532865903755278) (lf 12416639155) (lf 12416639155)) (node (lf 121510330785989) (lf 882780301137838088) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440393817) (lf 1125981278891261972) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 47832446984199) (lf 9372080983420424912926) (lf 47832446984199) (lf 47832446984199)) (node (lf 4228243487) (lf 801734202965245994) (lf 4228243487) (lf 4228243487)) (node (lf 14564368537) (lf 882782497342259212) (lf 14564368537) (lf 14564368537)) (node (lf 3260675) (lf 909820588183601188) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550765582) (lf 8855337974269622157364) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535120453701) (lf 108862456528966) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827025) (lf 1107962482066833420) (lf 1827025) (lf 1827025)) (node (lf 3408193) (lf 8707746001783609655338) (lf 3408193) (lf 3408193)))) (node (node (node (lf 109962438246537) (lf 963877534184423468) (lf 9076689904751377694788) (lf 109962438246537)) (node (lf 3288670225) (lf 882794046778015752) (lf 3288670225) (lf 3288670225)) (node (lf 936862535504150670) (lf 666607514057605128) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846332147) (lf 675621314945531924) (lf 16846332147) (lf 16846332147))) (node (node (lf 927837191354318991) (lf 9371702677753190219800) (lf 9076861044835752968266) (lf 927837191354318991)) (node (lf 12416639157) (lf 141297176576020) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834291348) (lf 9224281838754483224584) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1702428837122097210) (lf 765694407407386646) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 48929945346069) (lf 9371927866530652176424) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 141298653577258) (lf 1564861) (lf 1564861)) (node (lf 138003676356811) (lf 765688909849247756) (lf 138003676356811) (lf 138003676356811)) (node (lf 3244301) (lf 945863679390810148) (lf 3244301) (lf 3244301))) (node (node (lf 1315075283132653572) (lf 9372080996614564446262) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 972891882211819716) (lf 141300801011786) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1990891) (lf 675618016813301774) (lf 1990891) (lf 1990891)) (node (lf 3244363) (lf 9076707904856236048426) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624270987) (lf 5756068777307456864272) (lf 107759522349124) (lf 13624270987)) (node (lf 168229171789875) (lf 725160913262510092) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448521) (lf 765686706262540296) (lf 14027448521) (lf 14027448521)) (node (lf 1675407238955171892) (lf 8707664924895688933396) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 114910844559497) (lf 7600770212876601507868) (lf 1126015363751723090) (lf 114910844559497)) (node (lf 138001394393259) (lf 88520619048980) (lf 138001394393259) (lf 138001394393259)) (node (lf 122609976631495) (lf 9224479997138087886856) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672121417788) (lf 882787997719232534) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643851) (lf 8855355984270085161004) (lf 12550643851) (lf 12550643851)) (node (lf 1614019) (lf 97867340300338) (lf 1614019) (lf 1614019)) (node (lf 14832853205) (lf 882782499758440460) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 1062960569982205988) (lf 3408153) (lf 3408153))) (node (node (lf 1400875) (lf 9371873840927309676616) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 115459526344786) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584161833) (lf 7305676343195658960910) (lf 7584161833) (lf 7584161833)) (node (lf 3408225) (lf 1125993373519167530) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1409392645) (lf 3408249) (lf 909824988243640370) (lf 1409392645)) (node (lf 59926403964941) (lf 9372081013107238862932) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793849485) (lf 1157560360539963508) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639371844329504812) (lf 882783599672721422) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 112711552966797) (lf 7895981161854204739600) (lf 945864780781600838) (lf 112711552966797)) (node (lf 134702322573461) (lf 1157559254048997388) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089990970819895490) (lf 7231925392399170682888) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204444672215) (lf 9224281845351552991252) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 116558702772373) (lf 6715425577628246376478) (lf 116558702772373) (lf 116558702772373)) (node (lf 12685107357) (lf 111061479538724) (lf 12685107357) (lf 12685107357)) (node (lf 5973385289) (lf 9076464693983683182604) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 82470754910230) (lf 1056893) (lf 1056893))) (node (node (lf 14832345237) (lf 9298122879135705120814) (lf 14832345237) (lf 14832345237)) (node (lf 43435608825863) (lf 1107993271278157892) (lf 43435608825863) (lf 43435608825863)) (node (lf 14967038159) (lf 945832894944395276) (lf 14967038159) (lf 14967038159)) (node (lf 3260715) (lf 137447141654564) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 9076861031641613434930) (lf 40133852274697)) (node (lf 34637770743823) (lf 88520216551438) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028197556295) (lf 9076428662987640897544) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 9002956941965119864846) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81604190059559036492267526) (lf 9372026932528314974224) (lf 8707809069770579001418) (lf 81604190059559036492267526)) (node (lf 12282388631) (lf 1157540562485264398) (lf 12282388631) (lf 12282388631)) (node (lf 117112149942421) (lf 7748524298456525225992) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445145505848) (lf 945838390623109142) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10256777044239291965446) (lf 8043618178033072422952) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819325087) (lf 891806195512819754) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 76972793561100) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 1107978974740693028) (lf 3326211) (lf 3326211))) (node (node (lf 14966579343) (lf 7822347327737772490804) (lf 14966579343) (lf 14966579343)) (node (lf 57729259986953) (lf 108859033698337) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810641) (lf 7231790287708884205582) (lf 1810641) (lf 1810641)) (node (lf 3178821) (lf 7748524317148222898218) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006739467) (lf 927848737702264884) (lf 8707773037675025088580) (lf 1006739467)) (node (lf 11879702697) (lf 909815644542287880) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 666607518621007880) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 882786895388770324) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854093) (lf 6715425574329711493144) (lf 1126010965705211978) (lf 26939175854093)) (node (lf 12416622761) (lf 882794047583322132) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907539) (lf 9002956938666584981512) (lf 65427317907539) (lf 65427317907539)) (node (lf 139105067163835) (lf 7231925400095752077334) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 84122774184073) (lf 7527055302971760164908) (lf 84122774184073) (lf 84122774184073)) (node (lf 2105535) (lf 1125993376136511530) (lf 2105535) (lf 2105535)) (node (lf 16846119123) (lf 7231925394598193938444) (lf 16846119123) (lf 16846119123)) (node (lf 3244303) (lf 1107993268392067108) (lf 3244303) (lf 3244303))) (node (node (lf 12215238824) (lf 9298059835337991585850) (lf 12215238824) (lf 12215238824)) (node (lf 1663051) (lf 141300801060938) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 882783596853886990) (lf 16443613413) (lf 16443613413)) (node (lf 3457357) (lf 9002956957358282653738) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155085) (lf 7600743184681767469072) (lf 1062957271581818948) (lf 1155085)) (node (lf 133603213631667) (lf 141296639705100) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948557) (lf 909801896485879816) (lf 16174948557) (lf 16174948557)) (node (lf 139104664461493) (lf 882786897804951572) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7674638256168252850312) (lf 7600833263271384809500) (lf 1099008059235991656) (lf 7674638256168252850312)) (node (lf 138001528610995) (lf 1125988427461771284) (lf 138001528610995) (lf 138001528610995)) (node (lf 118211661586583) (lf 7231763265011608305676) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245757) (lf 7453376400973216923670) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698143883) (lf 8855364991469339918380) (lf 14698143883) (lf 14698143883)) (node (lf 1613893) (lf 891820489163980868) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 7748524300655548481548) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 115455700910116) (lf 3375389) (lf 3375389))) (node (node (lf 1342104577746755594) (lf 9372026963314640552008) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 44535388921925) (lf 1108000967859552338) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 8707628892800135020558) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539297) (lf 7453367409167124955186) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 4630683653) (lf 3506553) (lf 9224281861844227407922) (lf 4630683653)) (node (lf 103915460059277) (lf 9372081014206750490710) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 5460866824533992112136) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 891790798524825614) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828892453707914) (lf 7527055287578597376016) (lf 1062958370959196230) (lf 918828892453707914)) (node (lf 1098981675520925874) (lf 725160913396727822) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158341) (lf 801715507442368520) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310192311) (lf 1062930883168501780) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 7896044219945569435678) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 129753177489444) (lf 16980091061) (lf 16980091061)) (node (lf 5973286937) (lf 7305586270103599759372) (lf 5973286937) (lf 5973286937)) (node (lf 2105597) (lf 9076861016248450646038) (lf 2105597) (lf 2105597))) (node (node (lf 8117414157133615890572) (lf 9371927869829187059758) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5839052807) (lf 1126007667640188996) (lf 5839052807) (lf 5839052807)) (node (lf 14966972575) (lf 76973196771340) (lf 14966972575) (lf 14966972575)) (node (lf 3227955) (lf 7748434245155675324458) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79791760605864921497911300) (lf 1135014318145765392) (lf 1125997771565678642) (lf 79791760605864921497911300)) (node (lf 12819226795) (lf 17247830049) (lf 12819226795) (lf 12819226795)) (node (lf 61028197523471) (lf 7231763262812585050120) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722695761) (lf 1107963581578412046) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113809185431691) (lf 7526974227183351070744) (lf 9224317903835385970762) (lf 113809185431691)) (node (lf 16577388695) (lf 88520216395790) (lf 16577388695) (lf 16577388695)) (node (lf 134705007206597) (lf 9002902895471056437256) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284696) (lf 1125982378402283542) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 118209782210711) (lf 9371783751342576058408) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 945849391041364010) (lf 17114325175) (lf 17114325175)) (node (lf 12765696389844770185290) (lf 1107962482066227212) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3482023) (lf 909824986230177828) (lf 3482023) (lf 3482023))) (node (node (lf 270365) (lf 9371927873127721943092) (lf 270365) (lf 270365)) (node (lf 99135754527527676485861384) (lf 1098987171535028294) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105561) (lf 8707529813608332689422) (lf 2105561) (lf 2105561)) (node (lf 3342661) (lf 9002902914162754109482) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033287691) (lf 1144026468625399884) (lf 9224281871739832057924) (lf 5033287691)) (node (lf 11879686289) (lf 1157554855733985288) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 6272568599774962565128) (lf 5436465169) (lf 5436465169)) (node (lf 16309182643) (lf 81371242725396) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 8043708241229526974488) (lf 1062964968028962898) (lf 44531361882121)) (node (lf 16711622825) (lf 909815645347594260) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003799) (lf 1107960283043528712) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372081034555501134042) (lf 801723204023762966) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 119307280490633) (lf 9371729710346070769708) (lf 119307280490633) (lf 119307280490633)) (node (lf 2105533) (lf 891810593559330866) (lf 2105533) (lf 2105533)) (node (lf 6241869909) (lf 801717706465624076) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 108858631045156) (lf 3490065) (lf 3490065))) (node (node (lf 1384489) (lf 9298140900131284402234) (lf 1384489) (lf 1384489)) (node (lf 1486230763086635018) (lf 1126010968322555978) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 909417) (lf 78072305188878) (lf 909417) (lf 909417)) (node (lf 3293523) (lf 1098971775352242218) (lf 3293523) (lf 3293523)))) (node (node (node (lf 42334217805837) (lf 6420169578360718196752) (lf 1126007667170328644) (lf 42334217805837)) (node (lf 133053390700723) (lf 882794047046451212) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948497) (lf 74774172958728) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618382004) (lf 7748524305053594992660) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 46731190542357) (lf 8043600157037493141532) (lf 137447141654632) (lf 46731190542357)) (node (lf 138001260109995) (lf 141297311350806) (lf 138001260109995) (lf 138001260109995)) (node (lf 135804653068439) (lf 639588119879991308) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445872513900345131196) (lf 891795196973989910) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119857371906186) (lf 9372080991117006307372) (lf 119857371906186) (lf 119857371906186)) (node (lf 1459212463588810756) (lf 945863684692525124) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14832738461) (lf 9002902897670079692812) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 1108000964973576228) (lf 3490077) (lf 3490077))) (node (node (lf 129205167038635) (lf 9298086866831360507980) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551710733) (lf 17247879272) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 9224137726864941989902) (lf 15906726091) (lf 15906726091)) (node (lf 3342701) (lf 882803390882021426) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 141837671120900) (lf 3482023) (lf 891810589734125618) (lf 141837671120900)) (node (lf 1053944578930204810) (lf 9150666037728258162766) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912724082885) (lf 1157559260491448428) (lf 114912724082885) (lf 114912724082885)) (node (lf 1126029664986939562) (lf 801718806379905038) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 86321394720907) (lf 7526983229984559317008) (lf 8707773038774536716358) (lf 86321394720907)) (node (lf 64324987412501) (lf 88520082128908) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505580115) (lf 7305676339897124077576) (lf 185823505580115) (lf 185823505580115)) (node (lf 8523817079) (lf 9076689878363098628116) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981059645284720644) (lf 9372026939125384740892) (lf 1108015258624966764) (lf 10182981059645284720644)) (node (lf 4094074909) (lf 1157560354231730198) (lf 4094074909) (lf 4094074909)) (node (lf 9076770979996205891734) (lf 666609713080860684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711701987074490430) (lf 909809595080851478) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 51129237020685) (lf 8043708253324154880046) (lf 51129237020685) (lf 51129237020685)) (node (lf 8412670172896167502018) (lf 1062957275004371012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604055) (lf 8707773006888699510796) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 135247849914404) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3277179) (lf 9224317890641246437426) (lf 1543626759)) (node (lf 846773498580123788) (lf 9372063002007264231514) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8117504253868195217548) (lf 7231754255613330292744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368015970476) (lf 909805197034340366) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43431850270727) (lf 7896125277042280857616) (lf 1062958371093446726) (lf 43431850270727)) (node (lf 1499191) (lf 801729253887852558) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 7453367386077380771848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050111280234678) (lf 1062930883302752276) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47832447000599) (lf 8043744273325080887326) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 141303619682340) (lf 4228309039) (lf 4228309039)) (node (lf 14564384921) (lf 9076473701182937939980) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 801734195516096548) (lf 3195139) (lf 3195139))) (node (node (lf 10551960966121102950414) (lf 9372080992216517935150) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 117661167575234) (lf 945864784204152902) (lf 117661167575234) (lf 117661167575234)) (node (lf 106390194915959185433296928) (lf 9003074034455920082956) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522871) (lf 7305793452179133595690) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110512261243017) (lf 981891931620196380) (lf 8707755023276515573828) (lf 110512261243017)) (node (lf 3288719377) (lf 88519813136392) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 639585921259388936) (lf 122609439662223) (lf 122609439662223)) (node (lf 140753663295664) (lf 1125977980356378638) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 783713206245908618) (lf 7600770210677578252312) (lf 1126010965705162826) (lf 783713206245908618)) (node (lf 3825541145) (lf 1157560353694859278) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834406036) (lf 8707773004689676255240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69827377979451) (lf 7748398205363540017174) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1253401) (lf 9150512894450206359592) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 1157554858015686698) (lf 516145) (lf 516145)) (node (lf 16846135515) (lf 7453250294686092181516) (lf 16846135515) (lf 16846135515)) (node (lf 3211529) (lf 1125997771565187108) (lf 3211529) (lf 3211529))) (node (node (lf 1319065) (lf 9297996782744185028662) (lf 1319065) (lf 1319065)) (node (lf 119310502125705) (lf 945866983227408458) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925349) (lf 7231799294908138962958) (lf 1925349) (lf 1925349)) (node (lf 3457353) (lf 8707773023381373927466) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13624254603) (lf 1144046259834699888) (lf 9076743947946906239044) (lf 13624254603)) (node (lf 1466419) (lf 1157562552315494408) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 675614718278418440) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 765693307493105684) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 97316511015049) (lf 9372080980121890029592) (lf 9003074072938827055186) (lf 97316511015049)) (node (lf 12685107379) (lf 141297177133076) (lf 12685107379) (lf 12685107379)) (node (lf 135804250415303) (lf 1107960283043577864) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372076526007534436538) (lf 7748515298953851863062) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10671595659) (lf 7527109346167288709164) (lf 10671595659) (lf 10671595659)) (node (lf 2105521) (lf 97867340251186) (lf 2105521) (lf 2105521)) (node (lf 6241820701) (lf 7305793435686459179020) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 1126008766681628708) (lf 3211543) (lf 3211543))) (node (node (lf 11879653513) (lf 9371864833728054919240) (lf 11879653513) (lf 11879653513)) (node (lf 120410282221707) (lf 1062964971585765458) (lf 120410282221707) (lf 120410282221707)) (node (lf 974919) (lf 1125977980355772430) (lf 974919) (lf 974919)) (node (lf 3391835) (lf 9224434979833511772202) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1409359877) (lf 3309941) (lf 9076689894855773044786) (lf 1409359877)) (node (lf 24741897609229) (lf 9150666041026793046100) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 135250735710318) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 7748515294555805351950) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835723) (lf 6420241635954756255760) (lf 9224281872839343685702) (lf 112711552835723)) (node (lf 134702591025331) (lf 88520082178060) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929206034056162730178) (lf 8707628889501600137224) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8523800631) (lf 8707773011286746021908) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136316053) (lf 7600833264370896437278) (lf 1126035154961088622) (lf 117110136316053)) (node (lf 8389107741) (lf 97867339808804) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 7748299120674179547148) (lf 5973401673) (lf 5973401673)) (node (lf 1153061708849987774) (lf 945838392502534166) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 85837127663781805736230924) (lf 9150539919346505515054) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026937276964839618) (lf 141300398407748) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14967070927) (lf 9224281840953506480140) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 1126029657402867748) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541129293831) (lf 3416479) (lf 1107983372787712050) (lf 22541129293831)) (node (lf 1062952877763674252) (lf 9372081032898448162936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898083468) (lf 8707493781512778776584) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 945833994053369870) (lf 7584210991) (lf 7584210991))) (node (node (lf 43433863536651) (lf 9150566924451595370512) (lf 9076897071433748742214) (lf 43433863536651)) (node (lf 12416639127) (lf 891801246435426318) (lf 12416639127) (lf 12416639127)) (node (lf 134705007206611) (lf 9076680864566774104072) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950943320) (lf 765694402843934742) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10256632915856673923078) (lf 7379508369780556333096) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8523341871) (lf 1157522972178006058) (lf 8523341871) (lf 8523341871)) (node (lf 16711885001) (lf 891789696731217932) (lf 16711885001) (lf 16711885001)) (node (lf 3285391) (lf 945849385739436068) (lf 3285391) (lf 3285391))) (node (node (lf 10671546511) (lf 9150485879449511854132) (lf 10671546511) (lf 10671546511)) (node (lf 48933166964805) (lf 141300532576326) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105567) (lf 1125976880844750860) (lf 2105567) (lf 2105567)) (node (lf 3506497) (lf 882798992835510314) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109962438312073) (lf 1135014320024813612) (lf 9224263857341322543172) (lf 109962438312073)) (node (lf 7583703081) (lf 1157532865501102088) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728590) (lf 7231790284410349322248) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16443662547) (lf 675621315348185108) (lf 16443662547) (lf 16443662547))) (node (node (lf 927837191354310794) (lf 6641602569237720039448) (lf 9224434997425697816650) (lf 927837191354310794)) (node (lf 12416639145) (lf 765700457271476244) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 945830695518486536) (lf 1761367) (lf 1761367)) (node (lf 1702429936633724986) (lf 9002776802378071228438) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 84628054252200188107210772) (lf 9372026945722454507560) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564857) (lf 1098971778372239402) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 9002776796880513089548) (lf 16846151899) (lf 16846151899)) (node (lf 3293453) (lf 107759119400996) (lf 3293453) (lf 3293453))) (node (node (lf 1315079681179164676) (lf 8043681238323460374586) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 7969930299079227113608) (lf 1062960573539254346) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925315) (lf 9076473702282449567758) (lf 1925315) (lf 1925315)) (node (lf 3260747) (lf 945849387216158762) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1400971) (lf 5829855753602429288464) (lf 1098986069003403332) (lf 1400971)) (node (lf 168229171806259) (lf 1157506477490077708) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948559) (lf 801715503818375176) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576213) (lf 7305793440084505690132) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6493974569610265067656) (lf 8043492070646436053020) (lf 9076897078030818508882) (lf 6493974569610265067656)) (node (lf 16845873339) (lf 1157559254585868308) (lf 16845873339) (lf 16845873339)) (node (lf 135804653068499) (lf 639588115316588556) (lf 135804653068499) (lf 135804653068499)) (node (lf 114852675792886373586534460) (lf 9002893895968383074326) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698127499) (lf 9150503889449974857772) (lf 14698127499) (lf 14698127499)) (node (lf 1630403) (lf 141299190448178) (lf 1630403) (lf 1630403)) (node (lf 14832853197) (lf 882782500161093644) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 111058056986660) (lf 3424537) (lf 3424537))) (node (node (lf 32438747504683) (lf 9371909869724328706120) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058123378647646346) (lf 141301337931858) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121032777) (lf 7453250295785603809294) (lf 8121032777) (lf 8121032777)) (node (lf 3440993) (lf 9076897056040585953322) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 2483134469) (lf 3424633) (lf 8707773027779420438578) (lf 2483134469)) (node (lf 59926403915789) (lf 9298140915524447191126) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 1157562559563251828) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441399271468) (lf 9002893891570336563214) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 774704907479523466) (lf 8043555114444149587984) (lf 9002956972751445442630) (lf 774704907479523466)) (node (lf 134702591025301) (lf 1157560353560641548) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089990970954113218) (lf 7305712368694143107080) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204444672183) (lf 945837292588253204) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 116560313385109) (lf 7896017198347805163550) (lf 116560313385109) (lf 116560313385109)) (node (lf 16980091067) (lf 115459526115364) (lf 16980091067) (lf 16980091067)) (node (lf 8120901717) (lf 6272568601973985820684) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 1098960780235964438) (lf 1056889) (lf 1056889))) (node (node (lf 12684861581) (lf 8855419035764380090414) (lf 12684861581) (lf 12684861581)) (node (lf 5839069255) (lf 1157560357318737988) (lf 5839069255) (lf 5839069255)) (node (lf 17114587351) (lf 9076743917160580661260) (lf 17114587351) (lf 17114587351)) (node (lf 3309867) (lf 1108019656671526948) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 9224434984231558283314) (lf 40134926016521)) (node (lf 61026049810447) (lf 108862456733766) (lf 61026049810447) (lf 61026049810447)) (node (lf 43435743043599) (lf 639585916293333000) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735087) (lf 1062927584633618446) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370651179753903570950) (lf 9372062961325334003728) (lf 945866979804856394) (lf 81605370651179753903570950)) (node (lf 16577388723) (lf 141296774479886) (lf 16577388723) (lf 16577388723)) (node (lf 134704470319253) (lf 891787499989942280) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955257345633878072) (lf 82470351699990) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 100615985504407) (lf 8855274917277769089064) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325179) (lf 891806193365336106) (lf 17114325179) (lf 17114325179)) (node (lf 52232909905995) (lf 1062926485121433612) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 1125993373518610468) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843072142) (lf 8043744285419708792884) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259970569) (lf 108862456578118) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105565) (lf 7305577264003856629774) (lf 2105565) (lf 2105565)) (node (lf 3227973) (lf 891806191687614506) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2885787659) (lf 954870335466537012) (lf 909834884250943556) (lf 2885787659)) (node (lf 11879702673) (lf 945844441561317384) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 666607519023661064) (lf 5436465229) (lf 5436465229)) (node (lf 16577880243) (lf 891794094777729044) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 7896017195049270280216) (lf 9076897073632771997770) (lf 44531361898509)) (node (lf 12416622745) (lf 1157532866306408468) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470487) (lf 9076743914961557405704) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067032763) (lf 7305712376390724501526) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101715094462613) (lf 7600842279266732589100) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548473) (lf 1157562554597195818) (lf 1548473) (lf 1548473)) (node (lf 16846119115) (lf 7305712370893166362636) (lf 16846119115) (lf 16846119115)) (node (lf 3408145) (lf 1126007667169984548) (lf 3408145) (lf 3408145))) (node (node (lf 1425576) (lf 9371846811632964010042) (lf 1425576) (lf 1425576)) (node (lf 50032947060747) (lf 1098989370558283850) (lf 50032947060747) (lf 50032947060747)) (node (lf 15906676933) (lf 891790796242845710) (lf 15906676933) (lf 15906676933)) (node (lf 3162451) (lf 9224317886243199926314) (lf 3162451) (lf 3162451)))) (node (node (node (lf 24740957921293) (lf 7895891089861657165840) (lf 9076861041537218084932) (lf 24740957921293)) (node (lf 102266796671155) (lf 765700456734605324) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432081) (lf 945830694041714696) (lf 14027432081) (lf 14027432081)) (node (lf 139104664330421) (lf 882786898207604756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252833928) (lf 9371720694350722990108) (lf 1108015258624950376) (lf 7674638256168252833928)) (node (lf 12819325099) (lf 1157562553120800788) (lf 12819325099) (lf 12819325099)) (node (lf 135804116164759) (lf 7305550241306580729868) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067180253) (lf 7748524306153106620438) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373279) (lf 9371873825534146887724) (lf 14698373279) (lf 14698373279)) (node (lf 46734412161093) (lf 1157533969039278148) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 891789699013197836) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 1062964968028782628) (lf 3391773) (lf 3391773))) (node (node (lf 1342104577880973322) (lf 9372062992111659581512) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 51132458688581) (lf 1157562557281550418) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129453998121) (lf 765690009360875534) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178861) (lf 7748515314347014651954) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 4630814725) (lf 3539321) (lf 945853785262669874) (lf 4630814725)) (node (lf 130304812884139) (lf 9150666044325327929434) (lf 130304812884139) (lf 130304812884139)) (node (lf 121509793800333) (lf 5534653800828964536328) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 891790798927478798) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828892453732493) (lf 8043564121643404345360) (lf 108859033976902) (lf 918828892453732493)) (node (lf 9002857885867424759956) (lf 725162012908371982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 8707664918298619166728) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371822294) (lf 81371243282452) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 17044108140551) (lf 7600977379558972555294) (lf 17044108140551) (lf 17044108140551)) (node (lf 12684992669) (lf 141303082745892) (lf 12684992669) (lf 12684992669)) (node (lf 8120901657) (lf 7453160222693544607756) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 1107967979624972310) (lf 2105593) (lf 2105593))) (node (node (lf 1302559) (lf 9298239972726016966702) (lf 1302559) (lf 1302559)) (node (lf 12027664488512367419398) (lf 1157562556342026308) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 17114587295) (lf 1098955282677825548) (lf 17114587295) (lf 17114587295)) (node (lf 3277107) (lf 801734199140040746) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79791760605869319544422404) (lf 878296495806578716) (lf 9224480020227832070194) (lf 79791760605869319544422404)) (node (lf 11745452175) (lf 725156514947497992) (lf 11745452175) (lf 11745452175)) (node (lf 114912858300615) (lf 7305550239107557474312) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279995991998988336) (lf 1125977980356329486) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 96217938927759) (lf 8043483061248158040088) (lf 1062960569982451786) (lf 96217938927759)) (node (lf 9076653869361651925142) (lf 141296774529038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 9076689871766028861448) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315055288) (lf 6567806584643981230102) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 100066162573463) (lf 7600959370658021179432) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819226783) (lf 1157540564364312618) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139091) (lf 1125976880844144652) (lf 138003542139091) (lf 138003542139091)) (node (lf 3514795) (lf 945853783786012708) (lf 3514795) (lf 3514795))) (node (node (lf 270361) (lf 9372026952319524274228) (lf 270361) (lf 270361)) (node (lf 114912455614661) (lf 1157559257941311558) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777825) (lf 9076464695083194810382) (lf 1777825) (lf 1777825)) (node (lf 3342663) (lf 9076689890457726533674) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033517067) (lf 963883583041880142) (lf 945863680867319876) (lf 5033517067)) (node (lf 16174686381) (lf 88519813742600) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 6567716504954852261896) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1107966880112738324) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072136) (lf 9371900836136794882072) (lf 115456103743570) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 1157536164841340948) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907479) (lf 1125974681821446152) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372081034555501134010) (lf 8707664925995200561174) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6789122479188201341064) (lf 7527082324569524437036) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515697) (lf 909824992068845618) (lf 1515697) (lf 1515697)) (node (lf 6241869901) (lf 8707664920497642422284) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 1062958370958917668) (lf 3522833) (lf 3522833))) (node (node (lf 57727649128485) (lf 9298239979323086733370) (lf 57727649128485) (lf 57727649128485)) (node (lf 1486237360156401674) (lf 1157562556744679498) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 974953) (lf 1062927584633061390) (lf 974953) (lf 974953)) (node (lf 3342675) (lf 1107978974741200938) (lf 3342675) (lf 3342675)))) (node (node (node (lf 80999653353768227677749252) (lf 7600761199080276983824) (lf 9224471022924181962820) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 891801246301208588) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1098953083654012936) (lf 1728595) (lf 1728595)) (node (lf 9150688575524852891828) (lf 891794097059708948) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46732801155093) (lf 7527109337371195686940) (lf 1108019656671527016) (lf 46732801155093)) (node (lf 16845856947) (lf 1157554856673509398) (lf 16845856947) (lf 16845856947)) (node (lf 135804116066455) (lf 8707502790911056789516) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 9002902903167637831702) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119859250970780) (lf 7822230230848925761582) (lf 119859250970780) (lf 119859250970780)) (node (lf 1459212463857246212) (lf 1157540566109143108) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376087639) (lf 9076689873965052117004) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 1126015363751493668) (lf 3359007) (lf 3359007))) (node (node (lf 102816082649227) (lf 9371900864724097204300) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388872717) (lf 141303619682408) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 7231925395697705566222) (lf 15906726059) (lf 15906726059)) (node (lf 3285391) (lf 9076680887656518287410) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 1597579) (lf 3506545) (lf 8707755013380910923826) (lf 1597579)) (node (lf 1053944579064422538) (lf 9372026966613175435342) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 130306155323595) (lf 1157560360003092588) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 9076599803072016171022) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 7600770206279531741200) (lf 909835983762571334) (lf 95117487743115)) (node (lf 64325524299813) (lf 141296640262156) (lf 64325524299813) (lf 64325524299813)) (node (lf 185823505596499) (lf 7453250292487068925960) (lf 185823505596499) (lf 185823505596499)) (node (lf 8121147479) (lf 9224263830953043476500) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645553156100) (lf 9372062967922403770396) (lf 1126029657402884204) (lf 10182981059645553156100)) (node (lf 8389107765) (lf 1157562553255018518) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061472918) (lf 6567707499954620760076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578889951) (lf 9002920917566147346454) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 51131384569877) (lf 8855364992568851546158) (lf 51131384569877) (lf 51131384569877)) (node (lf 954875284611965122) (lf 1062957272856887364) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376054815) (lf 909804097925365772) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 137447141605412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3309947) (lf 1062947375842918450) (lf 4764852231)) (node (lf 1062952877965025450) (lf 9372081016405773746266) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8707800064226900869260) (lf 7305541231908302716936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 8707773007988211138574) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 25840603766799) (lf 7896134284241535614992) (lf 1098987168515080262) (lf 25840603766799)) (node (lf 65424633258007) (lf 882794047180668942) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400518164) (lf 882780300735184904) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 1098959680724385812) (lf 2039929) (lf 2039929))) (node (node (lf 47830836371463) (lf 9372026940224896368670) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228309023) (lf 141303753916452) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 765688905285795852) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 882798990016725028) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613844549654) (lf 7896026217641687826484) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 117661570228418) (lf 1157540566243360838) (lf 117661570228418) (lf 117661570228418)) (node (lf 1827037) (lf 9076861010750892507148) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 7748515309948968140842) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92369178460297) (lf 1135014318951071772) (lf 891820485741428804) (lf 92369178460297)) (node (lf 7583703087) (lf 765700456466169864) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378728646) (lf 9076437670186895654920) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1153054011597390000) (lf 9224480000436622770190) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 927828394321764490) (lf 7895918115857467949080) (lf 1062960570116702282) (lf 927828394321764490)) (node (lf 8120639529) (lf 1125988427059118094) (lf 8120639529) (lf 8120639529)) (node (lf 9002984002601856041108) (lf 909801898902110216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727731871803) (lf 765694407004733462) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 13745439023113) (lf 9371900844932887904296) (lf 13745439023113) (lf 13745439023113)) (node (lf 499769) (lf 93465870680097) (lf 499769) (lf 499769)) (node (lf 138003676356819) (lf 7748398199865981878284) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326217) (lf 891820483057057828) (lf 3326217) (lf 3326217))) (node (node (lf 1319057) (lf 8043744286519220420662) (lf 1319057) (lf 1319057)) (node (lf 114912455598217) (lf 1157540566511796298) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990885) (lf 7453160223793056235534) (lf 1990885) (lf 1990885)) (node (lf 3490121) (lf 909820590599782442) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1171595) (lf 1144050657881211000) (lf 9224317900536851087428) (lf 1171595)) (node (lf 32439284441139) (lf 725157614727577612) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 9076473698983914684424) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768852) (lf 765693307895758868) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 97316510998665) (lf 6346391615862070296604) (lf 1098993765584846930) (lf 97316510998665)) (node (lf 138001394393267) (lf 1062938032678469652) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311441649815) (lf 1125974681821495304) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 882787997316579350) (lf 2072701) (lf 2072701))) (node (node (lf 12550660253) (lf 7527172396562072010796) (lf 12550660253) (lf 12550660253)) (node (lf 2105505) (lf 141299190399026) (lf 2105505) (lf 2105505)) (node (lf 6241755165) (lf 7453367388276404027404) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 945866977925742628) (lf 3277079) (lf 3277079))) (node (node (lf 12416524425) (lf 8855365006862502707272) (lf 12416524425) (lf 12416524425)) (node (lf 120410416439435) (lf 1062964969438281810) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121098345) (lf 6567806580245934718990) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 1098971775352291370) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 2483101701) (lf 3342709) (lf 9224263847445717893170) (lf 2483101701)) (node (lf 59926403964965) (lf 9372026969911710318676) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 141303753916526) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 882783599270068238) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479126669) (lf 7527046280379342618640) (lf 945864780378947654) (lf 112710479126669)) (node (lf 103915996995733) (lf 141296640311308) (lf 103915996995733) (lf 103915996995733)) (node (lf 981902380739748034) (lf 765686710825992200) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69826975031351) (lf 909808495971876884) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136348821) (lf 8043555122140730982430) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107381) (lf 107762944606244) (lf 12685107381) (lf 12685107381)) (node (lf 8120901719) (lf 666609717644263436) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 9002956946363166375958) (lf 2105473) (lf 2105473))) (node (node (lf 10537312397) (lf 9298113871936450363438) (lf 10537312397) (lf 10537312397)) (node (lf 1630279) (lf 1098986072023400516) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 945832894541742092) (lf 17114587355) (lf 17114587355)) (node (lf 3162411) (lf 134148204118052) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852209159) (lf 3441021) (lf 1125997771565629490) (lf 40133852209159)) (node (lf 1062952877965025420) (lf 88519813898248) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695823) (lf 630578722004631560) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 8707809036785230168078) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863536647) (lf 9298140877041540218896) (lf 9224480031222948347974) (lf 43433863536647)) (node (lf 16577405111) (lf 909815644944941070) (lf 16577405111) (lf 16577405111)) (node (lf 121510330785941) (lf 9224254817156718952456) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 801723200399769622) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10256777031044749778950) (lf 7822230227550390878248) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819325111) (lf 882798996258062378) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 909804095509135372) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 93465468026916) (lf 3293443) (lf 3293443))) (node (node (lf 14966579351) (lf 7600977391653600460852) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 1062958374515998790) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 9076897039547911536652) (lf 1826977) (lf 1826977)) (node (lf 3522881) (lf 9002893906963499352106) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900812294652559497) (lf 927848737299611694) (lf 7748542345840383574084) (lf 900812294652559497)) (node (lf 7583703057) (lf 891801246032773128) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378695822) (lf 7305577260705321746440) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16443662515) (lf 9076473705580984451092) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 7527046284777389129752) (lf 1098989367538335818) (lf 1187857)) (node (lf 12416639129) (lf 801729254290505748) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587207) (lf 8707809033486695284744) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204713140443) (lf 9076563778673043652630) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 84628054252200188107210760) (lf 9372062974519473537064) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564849) (lf 1157559256062263338) (lf 1564849) (lf 1564849)) (node (lf 138003407855819) (lf 9076563773175485513740) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326221) (lf 1062957271447273508) (lf 3326221) (lf 3326221))) (node (node (lf 1315079681447600132) (lf 8855337977568157040698) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 972891882211819656) (lf 1157554860163170378) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1990851) (lf 765690004797423630) (lf 1990851) (lf 1990851)) (node (lf 3293515) (lf 8707809052178392956970) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1663115) (lf 6346364587667236257808) (lf 1107993268392362052) (lf 1663115)) (node (lf 102816619602099) (lf 1157507577001721868) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448465) (lf 882780298319003656) (lf 14027448465) (lf 14027448465)) (node (lf 136905641205973) (lf 7453367392674450538516) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7674566190327676371080) (lf 9371702679952213475356) (lf 9224480037820018114642) (lf 7674566190327676371080)) (node (lf 105015911276715) (lf 1107974028952256532) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631447) (lf 6272532573176966791180) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067245805) (lf 9076680872263355498518) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373277) (lf 9371864818334892130348) (lf 14698373277) (lf 14698373277)) (node (lf 1663171) (lf 1157559256599134258) (lf 1663171) (lf 1663171)) (node (lf 16980353243) (lf 9076680866765797359628) (lf 16980353243) (lf 16980353243)) (node (lf 3473689) (lf 1098989367538040868) (lf 3473689) (lf 3473689))) (node (node (lf 1342104577880981547) (lf 9298140907827865796680) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8634058124478159274122) (lf 1098993768604794962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7047028777) (lf 7748398200965493506062) (lf 7047028777) (lf 7047028777)) (node (lf 3473761) (lf 9224480015829785559082) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 4630618117) (lf 3449251) (lf 909824988646293554) (lf 4630618117)) (node (lf 97318390292621) (lf 9372026971011221946454) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1157562559697469558) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 7453376396575170412558) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918820095555379338) (lf 8855211853688846254096) (lf 9076743949046417866822) (lf 918820095555379338)) (node (lf 134702859460757) (lf 1125988426924900364) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 7453286321284087955464) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 9076743921558627172372) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 116560313417877) (lf 9150395795362336374814) (lf 116560313417877) (lf 116560313417877)) (node (lf 12685058221) (lf 10805379108) (lf 12685058221) (lf 12685058221)) (node (lf 5973385241) (lf 6567716507153875517452) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 1107967979624923158) (lf 1056881) (lf 1056881))) (node (node (lf 14832345229) (lf 9150566940944269787182) (lf 14832345229) (lf 14832345229)) (node (lf 47833655336967) (lf 1126007667169984545) (lf 47833655336967) (lf 47833655336967)) (node (lf 14967038111) (lf 9224317869750525509644) (lf 14967038111) (lf 14967038111)) (node (lf 3326251) (lf 7231925411090868355114) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79790579942186610048679940) (lf 3473791) (lf 1098976173398802482) (lf 79790579942186610048679940)) (node (lf 11879702699) (lf 111061479989322) (lf 11879702699) (lf 11879702699)) (node (lf 52232104534031) (lf 6272532570977943535624) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826438094895) (lf 78072708399118) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 81605370723237347941498886) (lf 9372080975723843518480) (lf 9002956974950468698186) (lf 81605370723237347941498886)) (node (lf 12819292311) (lf 1062938032275816462) (lf 12819292311) (lf 12819292311)) (node (lf 134704738771141) (lf 8707754990291166740488) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554777) (lf 82470754353174) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118208171548823) (lf 9150422822457658785832) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292335) (lf 909820594022334506) (lf 12819292335) (lf 12819292335)) (node (lf 67626341195859) (lf 76973196214284) (lf 67626341195859) (lf 67626341195859)) (node (lf 3416479) (lf 882803388063301668) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 9150566944242804670516) (lf 1318945) (lf 1318945)) (node (lf 99135164195684672269221896) (lf 108860309094470) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1810593) (lf 7453151216593801478158) (lf 1810593) (lf 1810593)) (node (lf 3260741) (lf 8707755008982864412714) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033271307) (lf 1144021519950659638) (lf 9002920942854914785348) (lf 5033271307)) (node (lf 16174686383) (lf 1157540562082611208) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 9076464691784659927048) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 909808493555646484) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854089) (lf 7822338305145354944536) (lf 9224471026222716846154) (lf 26939175854089)) (node (lf 16711622837) (lf 891801246838079508) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 74774173515784) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578660539) (lf 7453286328980669349910) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119307280507029) (lf 8855220876281263800364) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548465) (lf 882803394304573490) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675210) (lf 7453286323483111211020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440913) (lf 909835981346619428) (lf 3440913) (lf 3440913))) (node (node (lf 1491112) (lf 8855419042361449857082) (lf 1491112) (lf 1491112)) (node (lf 1486237360290627659) (lf 1157559258209747018) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443547845) (lf 909805195020763150) (lf 16443547845) (lf 16443547845)) (node (lf 3227987) (lf 1062942977796407338) (lf 3227987) (lf 3227987)))) (node (node (node (lf 42333143965709) (lf 8043465042451602014224) (lf 1098986069003452484) (lf 42333143965709)) (node (lf 133053122248883) (lf 1157518572118163468) (lf 133053122248883) (lf 133053122248883)) (node (lf 16174948553) (lf 74773770305544) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513108) (lf 9076680871163843870740) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220629) (lf 7527055294175667142684) (lf 134148204118120) (lf 1220629)) (node (lf 16845889723) (lf 882794047717539862) (lf 16845889723) (lf 16845889723)) (node (lf 135804653068487) (lf 7453124193896525578252) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067180221) (lf 891795196571336726) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698373259) (lf 8043744281021662281772) (lf 14698373259) (lf 14698373259)) (node (lf 1459212463857270853) (lf 909834887673495620) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832803997) (lf 8707754992490189996044) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 115456103563300) (lf 3440925) (lf 3440925))) (node (node (lf 102816082665643) (lf 9372081006510169096264) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551710789) (lf 141303082745960) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500509225) (lf 9002776797980024717326) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244397) (lf 882803390479368242) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1006706695) (lf 3187075) (lf 8707809056576439468082) (lf 1006706695)) (node (lf 130303739125901) (lf 9298239996915272777818) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 630578717038575624) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 9002902898769591320590) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 7527109330774125920272) (lf 1098987168515031110) (lf 1171471)) (node (lf 1098979476296319124) (lf 88520215789582) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327135158293) (lf 801715507845021704) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144050661371822262) (lf 1098959680724336660) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 30238650343447) (lf 7822338308443889827870) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091053) (lf 10805428260) (lf 16980091053) (lf 16980091053)) (node (lf 14564384981) (lf 7748308127873434304524) (lf 14564384981) (lf 14564384981)) (node (lf 2105585) (lf 1125982378402889750) (lf 2105585) (lf 2105585))) (node (node (lf 34636696838159) (lf 9372026949020989390894) (lf 34636696838159) (lf 34636696838159)) (node (lf 118211393167559) (lf 909835981346619425) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 1107962482066784268) (lf 778329) (lf 778329)) (node (lf 3309875) (lf 8707664936990316838954) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92919001391241) (lf 900827138327379996) (lf 7453376426261984362564) (lf 92919001391241)) (node (lf 12819226767) (lf 1157502079175065608) (lf 12819226767) (lf 12819226767)) (node (lf 114912858267791) (lf 7453124191697502322696) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991730552880) (lf 1062927584767868942) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113810124955787) (lf 9371648634557661675544) (lf 111058057232458) (lf 113810124955787)) (node (lf 3825655861) (lf 1098966829294845966) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 9224263824355973709832) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410180837560) (lf 7231889371298733047830) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117658348617879) (lf 9371846801737359360040) (lf 117658348617879) (lf 117658348617879)) (node (lf 17114325167) (lf 93469293740074) (lf 17114325167) (lf 17114325167)) (node (lf 14832853203) (lf 6567806579146423091212) (lf 14832853203) (lf 14832853203)) (node (lf 3547567) (lf 97863514603556) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 9372062981116543303732) (lf 270353) (lf 270353)) (node (lf 119310502125765) (lf 1107994370789785670) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105553) (lf 675618011847245838) (lf 2105553) (lf 2105553)) (node (lf 3375433) (lf 9224263843047671382058) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9597722763) (lf 1135020368882270286) (lf 8707809066472044118084) (lf 9597722763)) (node (lf 11879653521) (lf 1098966828892192776) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 7305586267904576503816) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 7231889370199221420052) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849055752) (lf 8043744270026546003992) (lf 1098993765584797778) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 945844442366623764) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 1062924286232985608) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372081034555501002938) (lf 801723204426416150) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7969822190145161576596) (lf 7822230229749414133804) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515681) (lf 1157536166854606898) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 801717706868277260) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 108859033698340) (lf 3178773) (lf 3178773))) (node (node (lf 31338833158153) (lf 9372026955618059157562) (lf 31338833158153) (lf 31338833158153)) (node (lf 1486237360290619402) (lf 115459526295634) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 860231) (lf 78072707842062) (lf 860231) (lf 860231)) (node (lf 3391829) (lf 1062942977930657834) (lf 3391829) (lf 3391829)))) (node (node (node (lf 81000833945388945089052676) (lf 7895909104260166680592) (lf 9224480030123436720196) (lf 81000833945388945089052676)) (node (lf 31339638579237) (lf 909815644810723340) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033618231379) (lf 1107960283042971656) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298262528114529304756) (lf 8707754996888236507156) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801187861) (lf 7600977378459460927516) (lf 1126034055449444456) (lf 46732801187861)) (node (lf 16845856939) (lf 88520753266710) (lf 16845856939) (lf 16845856939)) (node (lf 9076798002144061571270) (lf 639588120282644492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 9076689879462610255894) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119859250954378) (lf 9150395804158429397038) (lf 119859250954378) (lf 119859250954378)) (node (lf 117111747322053) (lf 107762944901188) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087631) (lf 9224263826554996965388) (lf 6376087631) (lf 6376087631)) (node (lf 3408159) (lf 129749620686884) (lf 3408159) (lf 3408159))) (node (node (lf 837765199746654346) (lf 9372026965513663807564) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51132458639373) (lf 141303753916520) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250187) (lf 7748434229762512535566) (lf 16846250187) (lf 16846250187)) (node (lf 3375473) (lf 9224254840246463135794) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p31171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28049018a2a979f14e45e7806f07d948b638e871b0c9e0a4c33c522b8a72474a913c36d10b616fc2dd83d1244e47fc52d860d8e361c6491586090c1a483c4bd522b8e3e1c6c38c8a2b241e280252dc5bf0b760f4438f871d0e32296c5fb8a2913e648a62fb894ca44f0db438f871b0b7e16b41b2835b0c4a174c30f91bf0bf608941d191150899296e2df85bb07a21c7438c8bf71712296c1da89f5244b17cc49f52238e3a1c6c08581090cf5488638d87190e3a28b438f8a2b0b7e16ec1e889f70be200cc52c521f8d12285a90ec71d0e361c64516868914350eb638d87190b5a0d4c1b381b512561c74516870f0b7e16ec1e58ab517022eb457d89f703420eb42d286b5232e1fb2901c60d12f527f638f871b06ca0d6c4fe862494031c7c38c8a00a3db0ec45d64a018c12183c4bc49ff897e480a4f2c37d136347a40e6485b8e3226c442d920d23d925060188a5890b726c438c885b0e3a280438d8a030e3e27fc1b2836112de182c5fb85f10be627944a081e9008646e48ec91daa4371c7438d85bb0b6a19e433d864d098548462df836706ca027404d805f01e50a2e0dd828aa3db216c0044b278b7e0d9c1b2804301e92c9628786b493631c7c38d836506b6189490889b113fb174c8df8224936326c413e92110e361c7c31282090e321c745008a0313fe16fc2dd85b506ca0d6c592865f13fa08948df85c70baa13048f686a90be227941e5911d172a47bc59351ed950e2c645c0801523d92c96908871f0e321c745008b2513fd48662f98bfc9363484438d871f0e321c745008a0313fe26c490986611649485e06891c315812c96549871b0e3e1894104836506b6089459291bf002a17545fe8b910be217cc90ac37923d2072a909c71f0e3a1c6c2e986790b96187a908c71910b646ca401c775105a1daa314c73b1005189631485c50c49483e004920d86ca0d6c1178063044d482e38e87190d3d29465288a4d075e2962904c6b507761a0640c88050f8919ee34085c70cf5481e32a869e810f021c004520580e20022901c5d7071948060328008a3ff0d941b081e8a3fb01bc00451fb82a21dac39b8775031147e618386eca3ef0c342b486b50dda204c8fac82d105547ce2df836706ca024407a51f1803a47b68f6837ca3df0ddc00e91ed8f7647ae3c581cea3d31e248f3c7e70f71479640b882ea3c730045e5853917c147862f08bfa95e32bc43548ae4a3bf30545a782e316dd47762f08c0aa3b72d14545820d16394766036800890af1c6442b836506a600240368067048207628ebc65905fa09ea8eac05b07b52f0e5e184331821474e171913aa3a3019c0c051cf890e473600287d90ffa1caa8e5c2fd02f14726002803d0e421d0e40f8742a38f17745fb51c589e60e9a8e1c0670011444e1449112a38314e424251bf8e3e1c6c2fe861ea37b1c642cc85c2864b0c9415f8348a3771c54287857d0b4905ae0b58008a373018404c51918b4a464425351b783860c4c1978368a36b192c2e851b380c200228d5c36b08d616348d591a10b860f84293838ca36301b4120518d8e3e46328d7c5ad0b5e0da28d6c37f0ae61092571caef0bba2b8a323c71f0c8d46ae2b5856d07192b265658ac906d1468623591a10b8546a61f08428a34f001c03783a5089146961b5838aa347192434f51a1877e11228cfc06101294676328869ca3370b8c13651998e7e1fca8cbc739102946562d28775105a1faa8c9c55b0afa142c23f85a5094646463f5882d0fbd463e12c81e88d1f0afc34783490e0a1ea4419c83510651d964108764a31b11dc323518b8bf2189a179c2f30562462632c827a94e729cc5388368a30f096418b82248f4707148b685bb06d10a2e0c6828b0eee205c3d151858ca217428c1c08d0011460618b829aa2ff0c5c12c836882bb07140ae517d86da00228bdc5cf001145661b59158a2f31ff43c951778bc23db28bac52b22d9448e89181f2a2e717542e851718cb217428b7c1c50a5e05828b6c1c502c145ae1b58008a2d31f2c3eb51678fce209a8b2c6010ba1458e1b780088ea720443a9516186de180c1f7515f89aa13442d2515d8c020bec10343a186da0e828adc3f107b91c163888704a2b312cc24951578fae208e4088822a2ab19542e847e3906a1f8a1d3c36d074d24de3c787f5903e1fd23b3c7fd0ecd24d62df836706ca024407849318e3e1c7449b89310be224d28a9d12907bd1c9e3938004a2a301741ef914fa24607d239ac7350f2d45363ca872f800a1cc4397475190421d423e5c8110f951e4600e81ce8e531e440e587290f091e2e39a878aa27b1c7c38d913ca29744d43c751498f661f5288bc005222e073a3afc81f0ebd451e330865f228b09ac8a1d139090945063f387daa27f1ff43ec513d881a187a89dc48704da44e63ed87e70f3d44de3cc9135903e1e02899c28304d51d2640f8748a26312cc08b512f8e3a1c6c25a8676a25b1ff43ce512b87ba44a600287cb10221c9a893c05d07b9267600e81ca92b31c7c38d899d12b1449688f8378a2471e54890c7e70f9d447e3e487b3903e1eca88ec71d0e3213c434e40bf817e00224cec71f0e361834307899c92b325643048956932b1c7c38c8995133618bc1ef511b839a446600291178f02207c390511580be0022889c019039d44464088790a21f17342e584f30929) (ReplayFast.packedGroup 6 0x216c9068a0115d127d6145871b0e321c7c515871d1452198413e880310ca27d4581867b14130e5c283c4bf0a0d27d638c871d0e3e28a413e8183100616fc1b3836506c2054c07a88b300ee216c4fa81e90e7527d62df85bb07a20dfc08b428b8e321c7438f8a2905861c6c5158661061a15a4401836506c229b4537828b02a628fc0f481e1129927b616181bb0a3a03e40a649bf95e22bb24a0c71d0e320ad4903493fa22a03ca3ecc1bd0fb124a638e87192345219e38c871d0e3e28a42dd85ad160a140c90f48638e3a1c6c258864d0ced20be38c871f10ca002240ec1bd02a2037c3b688170ead1e96507810f13791cfe38d87190e3e28ac38e8a290cbe1984507810d13790aa640e82a90e7e1e92401c71f0e3221948d947df80c20c8a2c0c1bb0b021dce8ca818a864716fc2da83228c1b2eb45e5843317f5182609c916c879b0c340c643b38cc247e205fd1ed14a22dd41d98b8081131c7438d87190b7e16ec2d68497017e022432f8609079a18342e986770c9219348ff84ff0e762eb45c08a5917fe2f841d884d713d918362dd85bf079a1c7c38c836506c229845c88bbd076227cc90c922e8c13022432f80bf0c1a125c2df85bb0796200c38e871b0b7e16d42e9867b0c1248b433b87410c921f7c4178773009120be1b0835302a60af400481d9011a07e48c347df8b7e16d40258773926a0384004806b08491d0638f871d0e36174c33b85cb0c411cee38f87190e7617c4914473b8e3e1c6491289f28b1317cc4a045078b7e16d48fe84248117125c08940898e3a1c6443380bf0c1a16fc2da808b001201bc212808d0112467a251c73b0eb1116637688310e7a1dec0c4408b8e3a1c6443385bf0b6a0024045832380de109205fc60d092e1c7438c85bf06ce0d941b585d5083e0e2c41780bf037a06fc47188b5008203d205fc71d0e3220bc1b584970baa0e2c306840d0ac603dc2df85bb0b5a0d8405f859f0a16145c50c88e308b2141c280916d0ca601042498009116a05cc0b6817700ce24a448389e308920c8c186818914121dcc05487410efa06a222cc5bf0b76054c1e74303906a1df205fc71d0e3220bc38f8a290c1a10341b9836b0ac61c3c2df85ad0606128c05f84590b4902fe306836b081a20bc38e87190b7e16b405f8a2502e624a42c48a09238611220b9c173001102fe38e87190b7e16b42bf8581141224a405f84488a6f47943f0445988b2111c50444a38ac603dc38e87190e1e16ec2da85ad0fd21fac3f687410e6e1ce43be87750fbe20ac3b684a709461bac332847d0d8226fc2ab8a250d8e11fc29b89e30312286448381670a020424494811b11c6069c1a1814c86071c7438c830d0606241c0b589e2905f0dcc2b180f70e1e197c28a84a70fbe1f8439b8739102620bc37683470fb71ad42ee86b08c1b125c306873186d61cc2306c7db072e216c306865f10072ef42ef8bfc8c1b16fc2dd83cb0e3a1c6430689f50bd22e023edc39710b6125c38f871d0e3216fc2dd88651452197c3988b9106ea0f2c4f947318baa0e32306c71d0e3216fc2dd837306ea0f2c4fa439790c6174c3068bf7072e177c5d843978c1a218c2e985c7072e182438d871d0cf60a4c3988491223a13cc52d460d90c6174c1cb860c8fb30544401818c8e63218c2e985c70b8a0e5c304871b0e3a19ec149827d0e322fa45b48bf70fb21a7434f84cd054a09a43cf87310fb6121c29986db179e3022431c3970e361c7438f86770b96192430f8863127d2c760b2813e90c71c7c38d83970e3a19dc2e5861f0c1b1824306885a8c131c7438d85c90b9e19da1cbc85b0e3e1c6c38c85bb0b5a125c25a839706da17242e6886510d248b430f860917622fa45b48afd09fe301c26b8862872f1c7c38d836506b60e5c31285d3237e46cc1124a4d971a1cb62ed8b80872f216c4ff8397149a183425a849717122fa45b4872d17ee1f6457ec71d0e361c64324869d0d3e19e426682a504fa2ae62418781a27209a2396c4b5092e17142e38b1d17ee00745f480090e5a1e043ecc5dd180d1e0638e87190f011cb60288b690e3a1c6c38c8afd14b61a7434f84cd054a120c3ec87db0e5a1cc4395879f000a09b401282df15721b740348c0905c62d1252dcafd16d20d841a982bd180e0a9c42b4a4d90b6193c14982772426483c15a8a01127f471c60347b9889a0e9a3c0c4fd0d390e5e4ff85bf0b760f2c1cb472386ca0d6c117920d012d0ebe0a98140872f216c4ff893f149a0e5c25a871d0e3216ec2d687230b8e1e045008b8917622fdc1d792330d3a1a7c15d85008f0327fc49f8a4d241d1c8e4ff885b0e3a1c6c33c8649246618345c48bb1075e2fda1cbc4b5092e043402681db04fa483c0048a0100a22e245d88be9163a00740e687810f121c8c39887210faa1ee40028483072e0dea526c71f0e361894909810d13fa021c02449ff86d627fa49fc85b0e3e1c7438d87190b7e16ec2da85ad06ca0d8491383cd149a47b44f989f514b6174c30f85f90bf6172c0f4912f127e155c2f991e313e1296e2dd85bf079a480c1b2836103d2296a8f6ca51076a47b2919c5ad0b7613fc38c920313da48c65d88be909ae301a526d2270b7616fc1e6871f0e3a1c641b28361149a2dd45c083b313e627d42f9922f83d224fa901c71f0e361c644fb860913e5280638f871b0e32)) (q (ReplayFast.packedGroup 6 0xd6c1b080d3023603643d188e1059214741b380f511661c6c515830d0ad206ec38785bb0b5a197443186ed10561cdc3f588130d621a0c2818a1709b613745418a5701b6169206cc1ab01a6046c38d87190e3e28ac18685691006219438e8a290e1e16fc2dd85b50b5a00ac1228a0f01b2238428e82c9051619740c5885b235a10a4212860709621bb4415873710261ac43418503142e136c26f83a5174d062e0dd871b0e321c7c5158569061a092c0c5880310ca16fc1b3836506b601dc03d88b312f203c40d2880307e227f4145c71b0e321c7c5158569061a00ac06c88e10e3a28a428e82c9031203dc145424b8e361c6438f8a2b0ad20c3401580d911c21c74514851d0592062407b824b0cba0a2e07c89bd06c20d6c151424b8eea1cdc40987190e3e0364470871d14521474164870f0fb506260dd91fa81b306ac069811b0e361c6438f8a2b061a15a40dd88030e1e16fc2dd85b506ce0d941b0835b02be1cfc07b81890ef61cf441886ed0c0e08bc06c42458e321c7438f8a290a2a1c6c515865f0356034c08d830d0ad206ec401870f0b7e16ec2da836706c20914470815f01ee06243bb877b0e721cf43f08831094e1bb41b9842510b60e5c2008a92848b14540dd82c901f647ea0d5c06f105d034e38d87190e3e28ac186856903761c74514870f06c20d6c06987370eea20ac122860707661bb44de865d03560a8a122c24510061c7c38c88650b7e16d41b2836106b60d4c117842912f2092c1458a73041e481453b428b84961c6438f880306b60d9411789790b6a16fc122842906ce01d4109821511662c2c078860300e208f4101424b8e321c7c401835b06ca08bc4bc85b50b7e09142148865240a476a122c8030e3e1c641b2835b10b609141178979140201ec545424590b6034c39b882b0eea1c6c38c871f145615a40dd880310ca1c74514870f0b7e0d9c1b2836106b6181c4fe8625076608944de82a301ee0f3403b88b3034603c20d5c0f70311069611581a380d200220b8c30d0ad204de0dd818a81ff181c2df85b506ca0d6c036806f045603662148a0110b5035e0dd818881a71c6438f81bb10061c7451485bf06ce0d943b580d311c21474164814f005603d445980d5806247fc4a640d38e321c7c06989bd1026219438e8a290e3616ec1b3836106a603540af873f021a2c0c5078293072e145406b82c110ae0af400486490fbe175c33b40d786ce0d842dd815f0e7e2c0c1cb880314de0d941a9835b0f461c6438e871f14521c3c35a86b10e761a0c45982bd00ea215c4bc8867045e193430d912e81ab204c40187190e3a1c7c514870f0b7e0d9c1b280ff142e143c06a88b301ea1cec01f894d058e2a1c3e086b281ab1c6438e871f145203fc50b850f0fd61dfc38d8a2b0ad206ec401870f01ae0d0c16382c1129a215c09b813502a6249c2c385a50356036406a8a3e81af204c38c871f01a626f438e8a2901fe285c28787eb0efe1c6c51585690376200c38780d70e7e054c358868910ae04d449385870b4a1f040d280d9147d035e3d581bb0e361c6438f8a2b061a1c3c06b83490fd604dc1b383610b76058c06787190e3e219402580090e321c7438f8a290a1e1c6c51585690376200c38785bf0b5a05c44938587065616944cf846108b6216c503832301820f8c1e0844882e31c7c38c813510ae0c840b889de826f0d9c1b085bb02c61c6438e871f1452143c3f5871b145615a40dd88650e1e01144f984650b4a46ec2c38a2102e6249a07fc7190e3e1eac38d8a2b061a06ec38e8a290e1e04dc09c892710ae0b0419383490e321c7c06989bd0efe06ec40185bf06ce0d9406b88b301e2027c0d140d790061c7c38c886504960924122894d12f2267c8c381f90011034e3d5877f0ed61c6c38c871f14560c340dd88030e3a28a438785bf06ce0d9433082c313da238407f859f0a1e145428c8a17141e27cc14581370272249c42b8327069206ac04f80f11166034c06b428b90061c7c38c88650b760d9c1b0815f14122c0a069c71f0e3216ec1b083450496034c4a681ab008a249c09b916c81af1c6438f871d145203fc28c89f30a1e285c2cf876b13da238416187ab0efe1c6c515830d0376200c3878a6f026e04e44938857064e0d240d5824b01ae25340228a3e81ff1c6438f871d14521dac4f688e105861c6c515866110261d540dd88650e1e16ec1b383610d6a0a2c07b80ff02c6283c0158009076e1cec4598a1913ea037a50cc8030e3e1c64230846510b627cc1bf832293eb200c38f871906ca0d6c124824512f2267c0fc82248e7700fc020873a876f0d9c1b087190e3e1c74514876b13da23842dd828b01ee057c161871b1456198438788130d621eac3bf830d0376200c2df83650f82285c09b8139124e215c19381a30692027c06983b68f831fac3bf871b0e321c7c51585690376200c38e8a290e1e16fc1b383650d12215c09a89270b0e16940d2809f01aa0ede07888b285171c6438e871f14520b0c38d8a2b0cc21c3c40986b10d6a1dac4f688e104fa0a2c4fa8aed0e361c7433d836706c216ec0b1802b0d061fac3e087190e3e28ac2b481bb10ca28a438785ad001228641b985d709622b84528837f13e61cec01f88b308ca16941db84d3071e13fc50b4a518e321c7c432885b071201dc02088b29433200c90d83230ba6) (ReplayFast.packedGroup 6 0x146409a8951049a0b1c35a88151032205c40288010f1a19040f18607241e25ec500821514061cdc54341358e321c6c47289c110d200fc00488b70e361c64030806d150e461c03a897a810f1c6c38c85bb0b6a130c1cb8a1280671c6438d89090376092c32e871d145a022438783670b760d841b98459010e27dc23185f10a322f84019802b0bce0eec1a182c105921efc3e389cb11ca20d43f8815f0efa206c08d8139026a1ab450d892b09a6069a019c0890e361c6438e8a2d0be221a41b385bf0b760d941b0816314b2239401988b7127e03d2043c7190e362424125871d145a21a404483670b7e16ec1b0842d02c60f3c4728031035648448ff89510b12021c45b41ab88b206ac125871d0e361c642da85ad06fe103c509867701f6192c5708af515ba155c29c8a26885b1c6c38c871d145a10b416382c912a2137602288e4885b0f0401584590496197438d87190e3a28b4044870f0b7616b431d88e50a3a1abc2f98951008622dc12784670e461ac434184ff14361374501837f142603ec570842d15b113760dd856700ee037c3ae87590f6220143f9876f0b4a13740a747238112119c127871b0e321c74516851d0376205440d88170fe21d5c3b880df02a201dc07d8a0306fe284a357c71b0e321c74516863b11ca14741e0802b08b206ec125865d01121c3c2dd85ad15ca2f8435a80fb102a206c50988170fe20dfc3f687711406053c22f85670236457c2808a1a8c770f040158459037606ac32e871b0e321c7451680890e1e010402288b712a2093c23385f317c22eb42168bff0d5e192440a8677102e0dfc3ab8a0300ee037a216c71b0e3216ec2d6868309ae13fc50d418b8e361c6448481ab0496197438e8a2d01121c3c1b385bb06c209f4161921b0cf60dcc21688e502c600ac2f389f706fe484c0c545e788c617c428c9208831706ac125921b06ce0d842dd81630e361c7433d871912120dfc0208a03116e01dc391809d031510b638e871b04961c64516808901f2179c57241ab8e321c6c0d58869236506ae2eb824b0e361c641b385b506b606ac216819b12f6280c0c5807b1211167e8d98030872f2b945c0849d17c1092e38d871910d216fc2da83970b3e18ec2e285c70bae174c1258737a402108a31dc71b0e3221a42cf83970c7646cc216463b8b3e143c1cb80f70e361c6443480890e3a1c3c2dd85b50b5a0dcc22c84bf14261d0433b864b0c920f9427f8a27143611fc9188a3917c218ec8c94689897e0e2a1f2c55707ca0022162c9cb0d460b122cfc59f06ca0d6c112806d0a2f1c6c38c85168b3f1c6438d8397011a145e43480088a2b02a4495450f8062141e1b691b2879b15a41e683b30dd9129e279813e83171c7c38d818b10b511861b683c1071110b62df85b5084a10b42fd81a488b3175c43142c58e361c6490e82c514350ede2b4830d08b10ece41883458fe21dea193c6490ba10c8e1e0804c806300c48be42c5824a2c12145d1f50f55092e2df85b5034a17442eb842c848b175c2e841fb835607ec2e841ab86ca0d6c2e9822e81b71c6c38c80da834b1c7c38d81898ba618820b6c71f0e36174c2fe862081b30f0402540d381121c7438c89e30be624ea018c5bf0b6a0d9c1b2835b01fe01bc033806d01e2034c0cd803110b627f438c836506b62a2c11580d581aa220403d889881ab01dc03c88f480630d9c037806d0b7e0d9403380f101fe00c48d6836d0b7e16b422683a2806316d42df84290ba61094431835b06ce034c0cd865d06da1c7438d87190b7616b41b083530cf61d041c58677230e0f04325864f02c6155c18080d501b228b450888b5129e238c2b4830d0a2e03ec01882c5031103661b383610b76058c044871b0e321c3c0d2851d0592036445b816d11150696044871b0e321c3c46e88cb11ca1454163816d8be647da06cc0890e361c642c4894b128e254449d86c701f62bd206ac0890e3a1c6448388ef1102162445f40d38b7e16d41b2835b072e10a421284bf0349022638f87190b7e16d41b3836506b6219440180d3120a066c06a80d924460e5c044800900ce0c8c078816b87820122044c35b100616d41b387190e3e034c482819b01b20e5c38d8a2b10ca16fc00480ff00de0c8c21484bf0112283a06cc8030e321c7c069890501b21c6c5158865001205ac07f816d13be301451086c7182a036e2fc86e081ab036440180d501b6200c38c871f01a624141ad85b506ce066c38d88650e3a06ac283867a83571c6438f80d3120a0d6c40185b506ce066c06d88650b7e0d94087800923fa01b421481a5844a1d0206dc35b100616d41b387190e3e034c482819b072e036406ac0d5152503661ad88030b6a0d9c38c871f01a624140cd871b14561c74514865f0cc21e9206ac7190e3e16fc1b28367100603d44598865242e2982069c8030e321c7c2df836706ca0d841ad835301a6046c06c80f50f4622cc47080db10b601dc06a8a3e831718945008a8a81b71c6438e871f14520d941a9835b06c2034c08d80d90f462384164851d0b7e0d9c40180f5116606ac38d8a2b061a15a406d818b0cbe198450789bd235a27cc019818901ee0a8a0c5c0db0b7e200c38c871f06ca0d4c1ad836101a6046c06c87a311c20d9c07a88b301aa298206dc5bf100606ac2da84250852175430387190e3a1c7c514836506a6))) (q (q (ReplayFast.packedGroup 6 0xf2a201c71f080615942fb85f313cd159638f871d140a17d44f445638aa20fba28ec71b0e32153c36d45178ffa2092201c71f0e3a100a231c71d08c624c228ac71f0e36261c30589888a231c7438c8089144a17cc4a543bb87760eb438d885707761b144e444dd8e3e1c6c0448a1f0d8a275a269c1f70c41118e2f989d088bf1b348ab8486885b06b40a1440f8f2e1b343d388288807250c4a285f112790f3e0d680cc87771c6c42b89c30d8627121d6c6c90d8e00c21d5c9570c5e25521cbc71912ea16fc1e985b508521c7c4b4897312aa18c41b3438b951e084c6014367951e0fec60143438c6e18cc04443259136228c058888485930b2444480b111390b2605480ab12210b1e42d871f0e3627e431789690c1627ea162c66d0ce21742145c58f0e190a1e2ca84fe849f056408a424d88f6098c079424b88e215b42e142478b9a171434441e3848e18f20cdc1c3033506ae32a8494833f04e41678108831b17541c4418b86ea11742014185860e1c4c121860f064a0a2c0c2414d8a2204840a6418783760c2403a818c830b1c4c2b186650dd9058614182891cd105463268371096a124a084c52502bd03fe32886dc810f0e1c1c585d5085100ce11e820680631c6438d803110d2470a018c71b0e321c74516808906ca0d84043803300622ad42f885f313ee254405fc3c103d100c6019808700621c6c38c871d145a02fc06e8186817f00cc555803115821c6c38c85bb0b6a06145594041844a109431240338212021c018871b0e321c7451680890b7616d41b2836106b600cc15181ab138217cc4a881e9078201140f184cb11ca03f450940338212021c38d87190e3a28b404483670b5a0d941b08353006617cc4a881e90086011445b88e5008206d449580a70152269450581d1073e0b12020c36506c207a404387190e36010c45b8045006221a41ad8353001201040e882b3017e0a6c1cf8b1d022101068d881d8806703dc084871b0e320d9c2dd83610066239402080ff02c100ce38d87190e3a28b428e803281ff03fc0188bfd0e361c6438e8a2d06ca0d844a082b317fe075c35581e90066137207fc03117fa2c6438d871906c20d6c14d8b6705062702020c109010e1c6c38f85bf0b6a0d941ad83c122fa0184036806f01fe0894212862517ed00ce043803300560f04020815080671c6c38c871d145a02241b385bf06ca0d8407981e90065054638d87190e3a28b41648a3b01121c3c52c815103161dc43f8881b100e1acc2f0863e8213021c1c7871b0e321c74516808913ee118c2f8851904960ee43e288050ede28ec0d580f702122394164815082131c6438d819f1382022438e8a2d13ee17c412581ab147629642318519010e0e3c1dc87c3102e1fb438783670b5a0d4c0a9810d021206d457d8a13121224ac0d085650b49067e12580890e361c6438e8a2d13ee17c452c81ab01ee28ec0188bfd1632118c28c8087071e0ee43e288050ede1f1c3f887ad10d21c3c1b385bf0b5a0d941a982c3050e05444728153001206d457d80611256067c0788349049e22da0d5c03117fa2c6438d871906c20d6c0d5424b8e361c644fb83670b7e0d941b0802b01e622dc01a81e912a1061e5608ab50d522b120c2c4c10936284a06ec6532239021e2df80dd0b760f3c04387190e3616fc1b2836701ba03cc45b871d145a02244fb85f1156a29640688a86829f103c09ac065012d037638d87190e3a28b44348089005604d42f885f313ee25440c580450086239445b81bd0592147423380dd01be20743ad875d0eb21fc43d888050f5a1fcc3b7814f23661c6c38c85ad06a60d9c08d81b5125603dc38785b506b629a40cd819f034224241a481870b49037603980890e321c6c38e8a2d026a17c44fb85f312a2010c45b8467008a239428e82c9037a16fc2dd83cb031600ac43485ad030a05443b688170eae03740f1824b0012044c8fe844902ca1454505424b80e61c6c38c886906ca0d6c1bf8a0300f225ec8ec822483c700c438d87190e3a28b41b0835b137e2bb41518acb128227041418ad0830b00c438d871906ce16d41b0835b01ee066c151890901f22702020c02b00621c6c38c871d145a02241b385bf0b7616d41b285a30b42119c22f88b7140603c402180410122023c039895111ca25ec48482c706121f6407d818483572b9415182891381062e044871b0e3209341278951008622da09ac71b0e3216b443485bf156a2eb4004806f0269061607b84cb142504d65e58449086a282a05fc71b0e32282c04489a50c661c6c38c8a0b134a02ac55e403186b6092c2da83670062066c043c0610a2d00ce45b858912a100c638c871b049621a41b385bf0b760d941b08033010e058c1e888e513ee488405f88b7127e00c2043c0330e321c6c38e8a2d10d202242df85bb010e17c44fb859f0795021e38d871910d246cc38d87190e3a28b4043851d059200ac48481bb0cba1c3c35a881b0fe21dc40a7811b049600cc5c08ae510d216fc2dd8031150e0f2c5d6818513ee0eac8e183ac810f00ac019871b0e3224240dd824b0cba1c7451680890e1e0d9c2df85bb06c223940af8135079601040228031116e2544039824f08ce17cc16380df010e1d6c27987f11436206c59241358e321c6c01580330316242432e871d145a21a4044870f0b7e16d44fb84630be2) (ReplayFast.packedGroup 6 0x91c2ee8f80929700440108726928f17747ad494587ee0df24a1c23103e924fe393889b0f96237249dc26d0f2f44b42fa46878d0e00440068e528d0f31bc00d8c4a8d0b195c249849109c6151a123c2470bca11862ee909c848f083c123805d0bba118483583f7003a1e5a230c5dd17f22fec32b805d0d0624ec24b84b309623a7487b80190512444c3c687290f0a1e1c888873f03e607c4334866b05be08c434386850dce0754166893d0b8a11840f4834f06ae0964151896312c2165437e493d8dc61b7419d828a9277195c248849309c6151c498c3bd074611a41c3492b86361bfa493c2a704d9091e123876d8bba4372230c46107820fc43b649118bba423a484c785222207ca483c1f30c83190413549058bba437a47ac3c1074923be2998493092e239640b837c91c712bc24948bf8bae22fa470c79523ce44841bc88dd8f620f6a465c4770a4e0f2a2a3c53d0a8e170a45fc4b1071922de32b8494916b038c04a48b389061f5c3ea87cb0f660f6c3d88376913b0ea41d147e18fc2121a44dc81706f122660ca81789117008400685f4910306bc226486985fa1d72433c3df22d21212123c5e1048d219601287de90c705ec0e181970b85216e24f8482906b44443f74831a39a120a417c49709091d3e1bc80810e9e1eea416c73503e120ae1e091a48dc30ef41d146df8dc2172c36f4825846a07c2410c00f0fa5207e2998486903b054c026481ba23e0f6a40cc28304d1205e3d98004902b083c0e7481381c2012a408c2df0d55202e0ed81d690131e540f84807828e003401081310ece17d2402c01f0e5d200e397879f04d120060ec81d503621ff616682bc8fe30bb43f847f7850a09a23f9c47501e51fc617b83688fdf0b7c0f947ed883a0e323f5c0d101011fa610787e48edb1db41d1476f87ee12743b747e583c2003c0e547a1854a0762123c05d0bba3e0410782470f4240a23edc3df0f57133421783a68f4319642f285dd213a0db45fc8bfb05fa475c3b587e505e60acc155827d0fb63c4c0e784db0f0a121c3ef91110a66009401081f11c6e335c118806703aa05fc0f2831906d1091e10785e50bba42741b6805d0fca091c83583f70f2f1e5c21783a307520de43da87bb22221e2c3bf4247841e17942ee909d06da01743d087e50fb61e3424184970f563c4c15387c50f4e3a7413e8283022a43dc32582450bae091c33e83c105ba45ba3d5c36d2366366c1fd83db085e0e8c1de83c119ae1eac71b8067035a0f3c3f3c0c7047203d23f2c0152366366a3d0c20f0bca177484e836d00ba13341d383a5085e0f043d091b30f1a1d6c6cd47e1a2d2449a3efc727000a444489a868f83e6073c16f868e8fb71f5c3ea9111226a1dfa3ecc3a30fae10bc3e583de8fa7008439747cfa2821e223e3c015003a46cc6b547c5850200643d347c3893e0a1455c47c1854a1ca60ec81d70462076c39447bf8f4e073c152878503b2444411881f08f630ea421783a28e531ca40f847af8c961bc437147ab803e03443d547a1802a1e823b1c49d0ec51eb600f80d100161eae393873901011ea614187a784d21e9689b81ce8f470acc0ec47a1801e46cc615479d8566475a3cbc20f00ba0fdc00e83db0f1b1f243e891350e6a1dfe0e5877d83e21dee0ed823103a91dde00a81ca8eeb01848b5424586d6192c12247718936120a3b7c01b06f91db621783da8ed7196417e82788ec7006c3b0c48322920df23aec061031e05fa3adc3fb07b51a3e13e827887cb15b41f2432986521a3a043c36b010d0f360dd83cc8b03157c2c043b783760eda3acc067234d158e037856283c71c5c0f1414d837a05320c5c56103151ace169917e837f1c5435940df837e037a374c7130dd11bb638986ec8dd71c4c37547238f4e1c8a3abc7a70f411d3e3d3874e8e8f1e9c3a347558fce1d8a3a6c7e70e991d2e40287d28e8b205c3f04741905a1f9239fc7fd10151cf63fe87608e7720443fb473990221d2a39bc8210e891cce40f88088b4b1fbc2d2472b8fda1692392c7eb0b491c863f485a486931eb41a440058e420012391c73300091c3e39280048e1b0dac88a41a78372069a0d4c1b903510a2e38c828a83570dc40d54109838a04220c6c36b03191c2e169918081eb071c07a40ef838e03ba076c1c701d903ce0e380f287130dac1c440f1838e03c21f5c36f07d506d60e081b48c8b1c7c32246438e3e190a1c3c36b070d0e361b5838c89230dc4248448f86e2123a246c37109190e161b58384874b0db41d243a386da0e8a249c371092512561b8849487df0dbc1f74163838a058a0afc1c502bd0fa61b783e887db0dbc1f647018bf644f237fc71b0e011afe38e86be8dfb1c6438646bd8e3a1af235dc71d0d751bee38c870a8d931c6c37f46b58e361bf2358c71b0df518be031862e849b071c126419f838a067a357c07122c11ab6136864103e51aae37386e28d130d242d291990f5d19c63d483488cdb09b40fa8641a2f21e7231fc05f01c2026231ec1ad23a1114607080c4879f019c1e7444b88a216ac225463b8c762ee42ed8bac806701a4019463b8bc6177c5fd46338d9a459c3e7462f8bfa087c102460f8bba2fea305c06d047a0f3a2fac72b0009179e11e81d88b472fec2ee8c0e8b430bfc07fc71b0e3203fa2cfc0d1016d162629982df227515962df85bb0706)) (q (ReplayFast.packedGroup 6 0x302a018c08903461c04018863b0e3a1c641a185a3149a1eb45a58c0f0c62037434e8bed099a126c24187d5226a1ecc3e3899c8f5b176c31d81a30b461c04526865d0e3e1c642dd85b517fe1eb406e84c110ae2644315898a8f8f0d0c31d81a30e02168c526801d0e3e1c6c1b2836106b60d4c104820d0c4a0fc420a837d152a126c06e89bc8b471a0c2f085a28f5b02240d1863b168208d455a81d5088628443d6472d834617ec018863b0c530db42e843438c522c82044c343011218a62ed8b1881130d0c0d180710bf618ec1b680310406081c45881fb065a0d0c0d187010e5a18ec0d185fb00e20db401885d10406186c1f685510686068c03885fb0c760db401885d10406186c1f68207116207ec38085bb0b6a130400e85330406082449a849b0f8e1e240e7827d01121c7438d8628926b176c5f047c7a282479c3e34343834601c42fd863b06da00c42e882030c360fb42998209040e22c40fd8701171a2c845fd8c0b003a18c40e5878923ce45041a18bed0f8f126c1bd894f09010d0e06e86a8834700c431d836d0e3e1c6c2df85b50b5a0d0c2fe85d10baa22c4212862504121f1c5478bd3171a2c8400b83f90c62072c3c491e706f20ea41d181a308991f1e38f871b0c760db401883430bfa17442ea85bf0b6a22c421286250412174c03681d9054a0db423385db17fa2c645b387c70f5122c62fe821f00c6080a1a1c63b06da46cc1a18040915f270c2ab483786da16fc1b28a04868722bc31d836d006217542e885f9068618d62ed8c10868722bc35488af0c6a18ec1b680310baa17442fc85b50b5a03742ab83430bb62d2a1a1c837006218ec90587190e3a1a7426682a501ba1c7c38d805d11622fb45b182e30cda1ab4136834304121e7c312912107e2010a458c05d0a72474c5b684870fae1f2c1ef8343132922be31d836d006217542e885f90c6a1c7438c8bcb16ce2d0460091e117fe0374905869d17c20a94266922a8c6b18d40ec46a98bba176c6074635856a09c2287c539090d09c613885a2808701741ed4031808600c4044c6350c5a0222196c5db17f900c62e3871b0e3e172c30f80310c7610341b685bf0b5a0cb445783a2865b00c431d81d506ca0d8405f42718bc2176c5ff40318c7607640ea832d00861c7c38d85c70b96188430f871d0b7616d4018827117221aa45ca87030a1e2e744d086570cb21304385898d0cca25fa354cb910e3616ec2da80dd0ca2195434c8b7d09822e745ac83a711620f844ba86c3132611fc4c7450f84e22e443548b8084e3192c3248b9d0e062e52018c63b03aa0764196871f0e36171c2e586210e3a1c6401889a304e2143c5c842718cba19844c082710e1520ce036883291632df42da85ad16f2155c29c8974915f470c22648ad87c2155a42bcbe109362ff23f5c0530fd520ce17f82068fff005c3d447ad80d6110c0648b2707451c1602987ac8c5326344c7866112f90f5e2f08c16865b0f5c037832c88cf0be410343d786e61c7c38d85c70b96188430f863b06da16fc2da918308490cb68be863a8123015435640438c76171c38d871f0b96187c0218bd30e022e3420a8a8f002e1e840488b6d07e2183c60780dd0ca219245f68c111816078e24d837d0f761edc3ab913f04da0eb424240918b8e1c6c38f85cb0c3e010c5e98415151e1c045c6801707e21954327865b181e302c5f6849b06fa1edc89f81d9056627b458040438f420f4c31d86070e3e1c742da85ad0b461a0c06e86510caa19245f68c110aae2db4605853912ea010c048832d03c61b144b9913b143a161423386290e09078e19686830e3e1c6c4e48a1f0d32119c50a81e30b0a1ffc419870481231c7438c8031144a198432f914304d1010e31d85a301ba2fb43288c110a7216d41e985ad0aae1c7c38d85c70b96188430f87190b7e010c458809110ad010e31d85c70e361c7c2e5861f0c420f4c2d180dd17da19446088539115e19545b68649181616d42d6855707e21c74362897304da22b43cf89352242010c21783d6915f16d406e85ad0ca2155c38d85bf115e2724048d1f301221a6447a842492eb1c7438d87191336265c4cc89738d8a451a021c63b0e3e1c6c2e385cb0c42187c1d181d512e6010c8f9497380ce03223f0c5390fc1256e89a877687571c7c38c83aa906f176c5e9462983c618a441b40418e3e1c6c2df85b506ca0d6c020463183b607521d5c6310756256a318c3430e3e1c644b9863112e928462fd8065082a0faa507c05503e1282e02a82e30d591c062ea8700941317ec1f54a0785a21af2502d1b301e1280e07880ef04be0132500c24104a6075a4fdc6570aa6124a3f3c7e7019927e611887a093ef10cc1ed49f595f62be41b441b1836208fc06649f389b6201a4f6c4db090527a61fb837d07ba125c299849293c70a940eb49dfa29a07ca4ebc231054a19b24e8c553116d272e012893e938b0dc48d949c386e2470a4e0c31704a20da24dfc01f127d26f65418a8106d126968a681f09167126c1bbc3770f6a1f2c1ed842f11660e9a4cfc0050f6625124c4c13d0a4a13fa4c3c153022925ee23683a292f31f2c1ee496384c603224b0c01b102e1dba4abc4970a6612121bbc37707520e94459c4cd1165255610980808da71b4c33f49518906253e1d484cd07492536234844c905b20b43e842478bc2) (ReplayFast.packedGroup 6 0x2e7454c801d09360fe41bc81f7a292120a0f7c0bf0cba01040d2862f0bfa022435480ff01b618ec1b6871f0e3a1c6c38c85d50c421744104865503de034c5ee8b7116522a6414185f300ae00541e081cf0f4e29943c482a510421a8c27e8b0683df18ec04480310b7e16b41b2836103d208f41e085a2817f01040d2862f0bfa022435480ff01b618ec1b685bf0b6a0d941b081ef084a17542e88649182a103c05f80d283df00c438f871d0e361c6430f89fd0b8e305428e869e834b0224020863b006207dc38f871b0bfa18841b686250b7e16d42ea91b3084903fe31d80dd0b6a16b42d0855680831aa404485bf0b7616d42d681a5080611642f780ff00822f7459c8bd705c607bc06984630aae0dc406e865322e60f2a0f7c08900621c7438c81ef178e194c0e8869e83df03fc0448bdd05c600c4118871f0e3a1c6c38c83810d3e1a8c2e384cd0c4208240f787950f264504896848304d6199433189e08703074401840418d52100c22c85ef01fe00c4118804107020eb41dd851d83a2034a1ddc2a50a3a2d521d6c5ef01fe069438f871d0e361c6434f86a30b8e194c26686210c3e0fc431a826501a61c2c1d68bf10fc22d3a1d6c3ad0bb62fb21d6c71d0e3614e42b289d90cc2276a1c0c0410d52100c22c85ef01fe09940d2871f0e3a1c6c38c91df07021a7c2e386530c4218d417183ad07762cf413385650e16034a2b2c71d0e361c644db89b912e626ea1c0c031054a074422c86a9080617bc07f81a504ca477c020836506b6034c59485f30c1e159457a875d044a0e022b2c7190e3a1a74266871f0e361f0c3e28bf50412037431085650925183e07f8b290e3e1c6c1b2835b0b8e188430f8209044a1ea43e2841f0eba007456a45f384ca1c7c38e836106b60a6c5948283135a24b42f989aa80831aa420184590bde03fc04485b50b5a155c1b886530ba217544e2804088c71c7c23189ce8bdf0994044803104621c7438d871906b60d4c16f83010ca21b6c34e869f0a66154c26682a522762f1c59e851d80ba19b222cc6a91282176c5b644038d520224018871d0e3216d42d6836506b60d4c2e585f90d3e09040e88941060218d445780d2834b0224018871d0e361c642df85bb0b5a0d6c1a985d30c9224a434e8677092e06942fc81d112820c0428e80d317ba2dc457e8bf501ba11641e584471786100a28ec5b50b5a12242ab41a58e3a174c38d86490cee125c4948089006208c438f85b50b5a147430f83f1128217bc0e8860f0a66155c07f82df034a2bf45af805d229e449a0d2c089034a2f1a307c71d0e36192433b84970e320d6c1a986db0602034c5fa8afd16e117be38e871b0c9219dc24b8b3d15fa2cb22d1c44d0745134e02e84d2834b17e401882310e3e1c6c38c85d30c96069430f86dd0db608240fb83f10a662cf4893805d105914761b885118ba617420d1c5f9011216fc2da81a3084a137617f862e89a720b41ed40d389a6034c1d685108703022438f871b0b7e16d4312862107021092269c71f0e3a1c6c26983ad0d8627744f085f31271134e38d84dd09a617cc4a486c51265134e38e871b14461b144ec404181120102207c5d500621c7c38d85fd09a618840fb840e89a717541b686c1011200c438f871b0b6a16b42fe85d10c4207dc269855709160e92207c3ad0e361c6420744d38e361c644e689f10d8a27ba207c9d50d86274a1a1c7b306f50226044863a83f70b8c0f1d14d03e902263808a4d0bf6022432e870106de1c7c38e871b0b7616d40f183a9074a07ec30f85d107e209c434c894101ba075c26081db0686176c2f685e917da126c50643438cba215c5b38b19050600744f241fb8062078c1d483a5099a022432e87010e3a1c642dd85b50b8e09c44a080dd0d3e130415281d103f6176c5f0885716ce2c6424182830f0107ee1b0865d06b60a6c5908bed16da2fec24d82830bde24ba0f1c0890bf61974380871f0e3a1c6c38c85bb0b6a0d0c312862107e210542e382711282037434e869f0982133415281fb00e2081416f84d30a661b6c357839f081e176c5478bed16da304400b81e289a709c44a084d30bb62fb489d8b6c89a72f8489d8b6683f709c44a0868309a6176c54381fb163208345a044d396962a3c5908b6d002e08343d4434380620d941ad835306860904112844314210d0e38e87190686171c2fd82710d3e0a942da87010b76022432e80dd09821a744a0861b041201c410f83eb073e103c2ed8a8f16421ffc5b6440f86c219741ad829b10ae2d9c58c828313510d0e10485fb0e361c7c30f841501120fc41a1860f151e303c590801712820de45b687bb050647aa1a1c3f10bb617840fdc65d17fe2c644a080dd16ce215c14191ee811307ec1a1808887af103c0fa434386861b041eb83e586de470a1ebc4d30c9a17ec38d871f0ba6187c1b780310b5a0d941a9824107ca1aba1a1c5fb0e361c7c2e9861f07c6458a0fdc5fb06de1c7c38d83430ba6069430f841503f6134c32483d71821134e2fd85d306de17420fdc71b0e320d941ad864b0dba07ec11243438bf61c7438d8719182a477460986510d3e03fc36d851d0d3a0a9416f853317e2133489d82b516dd0cb616f86dc834700c438f871b0e32189430f81f70b8e1b7206dc0310e3e1c6c38c86db01b6171c26940318e5a00c42e98089865a)))) (q (q (q (ReplayFast.packedGroup 6 0x28a458a8a550762025c04a83f10412036c0f08bde9453154450c4a27943215445d24a2596e6178c5c54a239432071c0e081c300a2289c5118a2500aa28a4516c35f06b20d8c1a88551137928ae2a88b7a944b289450c4a29812e0f840634a2794320164512c5511675288e50c8a1f8aa22ac250cca19143e2886510805d00b62a82510cb3700b22aba50fca190382070c0288a1f155e014c53f8b1302f2231c16f8b5d038e070c0e28051012a08243d2827d0502044456d47a580061e941354a1f9432016c558837100ae016c8d98a66943b178c5564a1b838e070c04b4a199432071c02881c1018e16bc2e08a1b088d284e50a8a12943716bc0e081c306b20d440288a1b00ba2cec5a481f90bc205e418086fb132b26545a84a1b8b5e07040e1835906a22f145e881f90bc205e418086fb17b2265632d82b51329286602888ae942f0a0413544a7838207142534a1580ba015453f4a1394ea015c59b4a0d96660ec45234a098bc62faa502c35f06b20d8c1a889bd093a29ea4fec30d0dd127c60e081c302f127be327827693db03ec241404f83ce26ec02749eb85a60b2c0eb402f8eaa479c3978105005e0dea116c2a105ca0af2114c22906ae08b24a0c027086a2504393474f87f21d3a23cc04d008e148423c83528a130db41b7846d088d141628485a90a09279e1b5836d0b8216f41e549e187e60fd439549dd8b3a06d2293c5270a3e0e924edc5a70b6611324ecc48322920dea4eac33b0b2a1a6c37e499b80d6110c1f5497b933625ec3224647a31a25ec32349d387460e9c29083d08fe3095c3f8899b0745273e2ff9184939b0adc0ec49c989b2120a4e0c47901e5190e236864293770b3c0eb46e58d621bfc2d3856f0dfa1b924dcc3d1074926de2b786c88d5f180c21586af13630e8c1d3824b8b16092a4d6c3f906f126ae29c886693530bfc0bf49a3876a0de24d0c0d10075266e23b8644933315cc1a9499789fa0502215c07107d5109e21585b3084d1d1e3a387ba932b13c4352499387620de24c8c2db03d1263e2cc86fc931b029c01b498b85b204f24c0c147007925fe29c8974926b24d4019424b8a42092a4bec43907bd25d61ef8973a2d2121a4acc5fd0ba1252610e82eb85d608124a0c7cb23a924ce0ea8933040d24e620583bf06a509c6038860304e224d60ea893384060cbc1668928925f081c494820282770ce409d892d8b2e06d2163c603058d24a612c831105412366250837a8bdf07040e285ee918f07040e182f902f122be0e381c110e9227642b837c90eb08f4062486380b21c8a42bd149090920de18081789067070c0e28112905b071c0e081c511b221d405488c68fff196c24847f188da095c32247c788e619123e1c4770c851eb628f87818b260d4a3bcc4cd028a0a940a047738a9e0fb2396c65904f11c7e32c82768e3b0b4435f471b8a461af238cc4f50ca61242385c2db0d7d1c062068a088d8b14c416e81628d87148429781408333066408846b389fa0e9a354c2bb03691a8e29886be8d33056c1e480488d0b107c1c446658ada15cc24944af895e045c08982d522d900c601889c08c7700c443145c380621a122a3c0310a8d118e01887f0849700c41254369806246aa1b3c0310d650d9601891b686b700c48d043538062170a150c03106d10a7e1508355053d086610c8202806300c40f7c36f23f9069600e89b106f500c631d836d0012019c01840ff8426283a018c0ff06ca0d4c12081a50c76118c018835b0a0e20dc11581ef07f625641b38a77046a29a22dfc49b0ec116d615284cd0f8516b632b9164875719448b241f98aa605ea0f7c36506b600c411581a50b7e16b41a9844d048207bc5348abd0756084c55141ef806216fc2da8429034a118c0f781f88cc702a405384d28cc3038402446358c020bfc10244a389461de20d2c031034a2fda318d141090905b61ef842f02da0e9a315c6011065183e171866c8c1b083c3ef45f389e612522f7c2b30279100e03684028b77018c04c446388c62f4a1d5c5bf0b5a0d941a9844d04820eaa2d1d1350399037600c80dc8b4300741bc4565913a0dea28ec49b06f51456896826888c7176c5e5445980ba448c893440f80c2063c04d44038b9200221ddd135039d0eb602c80b6872f09f41c5c18f022d0e06381845e86c301bc2a883ec858f01c4102427180e2081a0fcc0310b7e16d41b2835b045610a41cb851503f22a3c11a8a7683f30fec10982c7169507be1b2835b006208ac21c8b4b0716223c0558952834b176c60141a383760c2403d877282db133424340ff8c7602261b691d8808300741be4031806218ec02085bf011216b422680c122f9010644e804081bb0a240e6404180821754018871f0e36037407f85fd03f2188207fc0dd00620d941a98067048103768b58040817f017c8be4041817e00c41b283530482019c8be80890b7e16b4223804101ba16ec2df83cb0e3e1c644f589e70c562fea06ec0890c19036e00e9214817f036c02080bf17f9036e2fe80890e3e1c6c2df85b50ba605b430f80d3843e109205fc2710cba01045c08b19003a02245e5863b01ba2f8442b81a306f630043db8539227e1212020c08900621c7c38e871b0e3216fc2da86a9008218ec2fe80dd01fe036c0d2862f017e07bc212861f0b8e1a7434f84cd03a2034c5ee8b2917ea) (ReplayFast.packedGroup 6 0x329a8a4c5df20a12cfe1d8849b167d451e2ef90c0967f2cfc1bd4e958bbe3a528a1c5df216144f617d820495eb2bd402551398bbe31da897c5a70b66111a0aec1d102ba011a847d0930bb6423a630c02300523182891c5e30bbe437288ed05d0bb64182734c5e320c1390e2f090e09c3b178c8754e1b804244643f44e07a086176c8234e0584aa0a82626c49d003a07840108147076a2be43a3803c982f428c60ac5db2155304e00780191899304684f85db214d303e73e85db1d01302e24d849d1d0530262f185df1d39301e104863e980b2be4010881692f33d6c2ed8f5e8a5f25e43da415d82ba057c297804a9807169c2d8850098030a848d785bd0a011086210835297ff1e2446ed1e7224223742d04bfda3ce45044a8c95106f52fee187820497ef13cc1d24bf5831e044a204c06508120d4c21e83ea97e3171c2e282ef04f60cdc1034bed888210223f9c0950fe6026a5f4c317044d2f8614d8319022502162928521022602140244bdd8f1a449a5ebc2d50a4a45b25e9c3b503c206925e7c1c3038e0252209c20f0e5103ce18c831708260d5c18c831701e602525e5c0290e5d2f1e187829a8bef00742fb4bc3856a074a39dc6150e761e125dec33700612ee61d881a4976317746dc4bad8f2e09aa5d3c3b1113511d619f869e8827026c23a8094881310242094b9d83b21ff40ea4b81865e2e025cac34b06ae0d5415e88f09723171c5c843c5878a0e925c8c4e30a4e12425c6c15302aa04e40eb8b8983b2094c0f4478187de29b43c0498b855a262c0eb4b81866207624d3c9a705412df62d385a90995269e157891383ce075a469c9a71226048446949158d6a189246ac129122a047c46a48c1859e057a094c129024a230204cc097063a02625bcc33d03692dd65ba85e10bba38da5bace3b0bb6390a5b9c1c5038604425b8ce010bba381a5b7cdf10bba37e25b6c7bb06f90bae03182ea96d307345b3c5150f0d287650e8aba96c70cfc37d4b5f9c42177470d4b598446088415042c784120b7c1634b558f161d5c4f14b4f8b9246ca5a5c28313c51cce70085db1c0917de89a87b30e6607341bd85f70cd12d163c48b418f3e278e4f181cc967f1edc89f89c8967b178c2ef8e369673386c2ed8e1c93c7076c4f18268965b377c594c5db1bb52c9e15a8276964b006c590c7dd0f76120c1ca837a963b15ac2b983ec8f5b051408a4773828a00f22a7c54f0ee61eb41f74b198ad60d4a585c7d107b90f561ea84848b470be413c44c98b461e62263c4c90b62131a537c209081d1e96171820f14de1e92353c4cd054a1a9c3504b0787e20102363c6c70cd50bae10d82ea8827104c1a94b05a2da45bc29283a0936304448ba81168e2314cc388494193620fba388c3f107d90ca638883288e9f015c3a7422d865e08b2354c05b1281159e19b86a88347159c0d1463b80c218ea49cc3bd127124ce49981d892ab01544aa43cd861a0f32235c46908d52a2e00a8a8a8fd7002c3f5427184e207621dbc713076d27f62b489fc950717ec5414b038bae12fc8d24b018cb612524e9c06b13a5252630089488ee717fc3b948af80d222ba43ac06910e9119e036846695db180c5764a2780d6289a284c5990a1127761a089dc918f01b446346a385ba1a8a342c5d50d0918d6036863495fb196c13d4afb8cb609e257cc011076a0dea57ac2d902bd2bc623780f095db01c41f642eb8c020baa262c9eb04ed11ae2d985b908d60e241c385d709892ba615d81d895cb14642f881be95c315bc35a46bf8a521afa4c7ce1b1c6e10cc712498589fa0e92376c5690dd9248e37186df0ca2263a454c1c70382248c45480a713092b76012915295b317ec032841507d923f603a88fc894716bc2e0844c81bf128c06f4ad5a29a283a568c06b038e070455a497392e60f72565c20904092b160e083590b8216dc1b184290456242a560c439046a134a55ec1c1038605f255ac23101892ace34a86fc8d37136424341ab8caa09ec34d81aa9557149c1a94aa38bbe178c7c04a9984a208ba3d7c56d0f5d2a561d183a7075213344ec4a9385ca09e2547c3d108ee11c43124a8b841a072a4dcca7713712a1e2c58500897708f40ea442b8c0610aa25bc4b709760d4a541c40d07d91e9610787a503e529de1d2846b074d29be8a581ce8a2319242884a6d87da11a41f7499f80ba267a534c5f90c961bbc37149938022264a532c01f0872454a530c79b0fae09ac2428a5b84fa296624b811694af0be4163456386de158c2a88a518b961252526c279059609ea45bc281039e09ac10482df04091eb623486570cca195c45b87ad092528fe24e8484945b13c41d34a1f8e7a1e1a1f0c5b70b5e0f8423e8a2d0aae01440e181c1147628fc02e8a1e947f2f442ed8bc894770bfc0bc4a39842a1dda516c36f1457014400448f183d2075a466c1c3038a233407d88f09447136c1c04a1f9692176c59f4a19838e070406343e194320f845168053143e071c02881c110ea288a514c1c7038a011a513c1c70382274e22180c687c328642a880510386071c1f080950412025c1f88a29144607140018b15118e2d844e981cf0f12479c1bc83a90091274e0e181c504fa0a040888ade87c328640e381c3029e01445148a2713a60f8404b49d38b82274a514ca19038e070c0a78a2a944f289c0e381c300a2)) (q (ReplayFast.packedGroup 6 0x192c8b243c589ce0f1298fc5db1e2d4c767c885db1f094c6e11a805903c54c66012805b26053cce3cb89269e633ccc2f08f30a423007424d921124a94b3e37792cf14d14c5e377867ea1eb43d42f090f0a62b336c2f08cd6a6274ad4959c5db25654c462fe8510a61f0a04134875725614c366618cc68fa700443e9530b87f224fa984cf691ed94c1e64785db19152a56378867e90cf219c54a4543893649521f6c43d08820d4c208854307d94c161fc8376a60714e43edc723239e1f443ed445987f2083422c5301819e08248dc49518936254249dc05d05c624ea31bc6370d991f8e29c82e322a113863f184e0a5ff176c76352fd80ba0f7a576c54315d94bee29c8a6580b6299297cc5db1d950d0e1d4834290cf14e421788668cfb281c33e4a1f943e0732979d2f320413e8e7d085e11f454b9e97c85e125cd4be67f492f78bba3f62721ce430edb1db487442c78f161d5c0e782c704d5390e2ed8e42a5eb4bd42ed924ea5eb40e42ee9028a5e7178481152f1850212ec2f381db054a2d9e5b391d0a05f176c81752ef8bb642c2971d2e30be94bb62f08feaa5d7176c71d52e99fd24b9e2ed8fdca53b017494e52e58bb6430296ac5db25a94b8e3b38132a5c30d441b18240a5bf136c8e74c0580223012661c5db19854b762ed90c4a5b7176c72c52d988021c1296bc2471fb14b562f08f84a5a7178481652d193d600c2245c48b0ba14b3e36d83350df926060108980a59b10e48ea52cb8cfe19dc16b871a881317fc20452c98fa2449a7e3c6011f8d4b1e373827d0cfd4b161428f60a587082431a52c18bc2327a927d24f205940ce81885e120654afe2ed85dd2071372e2ed8dcaa57b0ab448952ada55a3e2295dc5db1e5d4ae62f08f16a56f0b7c13652b59e2e178478952b38bba3c72958c01b093a4952955c5dd25554abe00b8d30a553004495452ad8ba63e3a955c5e11f01494e2ed9252a5530ed4010889aa49f17848145227a44e3a2a7b4c5db1ed11a069278fc287731a041dc4f5b8bb63d6a49bc9370c254a9e943901ca54b176c6c952a39eee4a862ed8f72a53f364c2ed8d8e8843106c210529da52a471a94dc20f03e14a6664f92978bb6326a3bec77d151547ce10683f911ba1e243ca91f29f9b3f442ed8fcca4231e2c3ab8b4a9c733f5c2e98fda93af0a0413589d70f32076c9084e359c6a174c71c481b9036168294ac3f711b94a4e4f58298a52308d40fa528f8e5e46c2946d09b0ba6427a222c4f7088a0e9a945c0250e5d4a2615287c4a50f176c81052639fb6176c7f343d58006479c8a083d506f93cfe9318f3e97fb2ff48d8452f8a5e0df293ad275204d4a162aa83eca507368c2ed8d98934f08dc4d352819a6649fe2ed8d36a4fb176c85e527b8306046292bc49b24ad49e679785db1e6149de2ed8f88a4eb176c8185273a136176c85245ed8bda19a2938ce2924df176c71249a78476269a936c021186949ae2ed8df0a497492c7da52699f3a176c7d052679ab649962ed8d5e8a83150480252638bb63d02930c20f24bd2fb62ed90168a97038404b45418bb64022204cbed0a961504204525f804a269611a89a4a4bb016c4e5525b8bb6361a926d24d21052fb61f78bed07d9352e2ed8d4aa4b3008462047118e220df24a0ca271281495e43192558fba1eec4a84bfd893a006c5fe52538bba3e42928c0410e231c44242524f8bb63f1a926c5db210d492e2ed8fb8a493009443152478802490a922c4e50749490e10a8704933713941e249419336110c4a0524184c60984025523f80361284472523d89b216fa776cee90ba63bb291dc43507bd47b63e087c4a37747b47d550f3a376175c2ea90f2a47343042eb9050a46f3dfc2e98f82a46b0b8c0fa52338bc6177c8785231a2822d123a2c745094948be85e85d3218148a691490b0a45b007400b8d2ea453176c85a52278bb63a3a912c74d0f11488e2f190bea443178c2ef90bea43f177c7e1521d89360e6290dc5df1a9148667298d2a8737005c1cd5217842607ca7bccf790bae3d2a90ac4a10bed484e00a8055041a445a872c5d31b39418e87285d30baa418a872d05f0bae4392908d13523a1483e6b585d71b39483620082150105482e2ef8d8ea413178c903c5df2051394e00a80131ca52c9624e83990e462c921cdc01b1a090e661cd839913b1480e69380171e4d47fe18e8204a3f7097c57851f98bc635b28fbc5e30bbe366a89bd13704d547ce545877b141d47be1418b44a34f177c8d351ed8ba63eba8f5c49d164902d63a880b49ce3006473851e58bbe3ea28f1c5df1e1547862ef8fcca3bf178c87151dd8bc640828edc55507dd474600c82810399386e0078e1aa38f083c3c48795237f1df44ce46ab8d5619aa8ddd06d0ba641a28dbc01905021e928d8c019235f0a045a2481580320a0440a48b7803222da8d6c1d9059a07528d5ce9f0bae39ca8d3c5e321ed468e2ed8e4c93af075c4eb81d483ef07dc02051a1855e07628ccc145020946562e28935847a24d42f3519383aa46360ec82cd03d146062ef8cd6a2ff178c2ef906aa2f30ed40f080daa2eb01248b7c0470752076c06d51698576075a4f2c01d093a0a044f251678bc6439a8b1c5e31d4d287e50f8104a2c30a1408248298eae20a28afccb50bb632e28abc019028e0a2424f81e1020a287c06e514d8bbe) (ReplayFast.packedGroup 6 0x2a403b88e695ef224403b8af69123071c0e1889100f621f29cec5af0382070c2db800706e2155c0bd539b8382071427e813ea7332d7456d828517a94e5e2d781c1038616dc2ab939580ce05ea5f9c4d909be2fca8f6ca53028e2b6a54eca9d1482201c54d4bdf97e617745ef51e98a6625d25d5cbbf0bba2eaa8c1c7370e1d2f2617e855315791b665e48ba10db22ed25e4c43508762f4257bc1c1038623e405388ea949716bc1ac85b706a20c042ab8abc93cf019c06248378382070c1ac835103f220da046c08d06c60d6411281c7038622a603080968593071c0e082c911511b662198439155908be00f91190fc9023658f836306b2089c112841f011a071c0e2822f149601244f380088c3300648f6422f845e2c7c1b18359044e089420f8b0f001e186230dc5af0382070c2db817b02f20bfc2ab4619963e08241f8835906c6089c112841f15ee2ddc597802100ba1c8c39787d10f2a4e52117c35906c608bc11291b30b7a16bc0e081c506da0dc4245c13d027e0aec27f422f845e0dbc1b580d2845f01b40e281c1027e1b641ac8363230608bc30d8619038e21d410483f103862f24245817a97930d7c1ac836306a22f2236cc35906c6460c117861b12b211f40e081c3240a01b436c817aa227444c25091e8963f2c7c9029396a3d347a40205397963e0dcc069c5c10b6e034c2114bc995621c144de4b1f941a0d8c1ac8224941b023450683f106b20d8c1138415179128361b9820907e217042db83d30846109410f808d22fa283458f91758b5e071c0e085c1088e031a506d17d22ea0f4c2d785c106c60d442238a19144209040ea81db133a036c3c48785141a44848889395a24e07cc29982df15792e9e0118ba68db316bc0e081c30b6e155c36c8178a72701749c8d12900852c7e5848b1f15822a7a5e4c209162645d4589917d14a62e841d880db03c22f228bac1c7038a45d20b6d141224205b225cc4b9097a0d4a154c2a9037d4e3e16c81088dff164c28146b1a71a076419e82a08a570fe4297415f8a56057a2bac6b10dfe14f42ba93888e371af438d852909214e360eb825303b14e2e0f2823903a92c0637e828b0b2a2c02295c5250a561242593c655164d03d612f80f4a6fb147c2ba8352a2bb0cdc198834d06960a8c14c864f04f51d0618d86b485cf0b9c396453b8e4a1d0429d513d86de17342e4836b0c42189c2bd8473084938163228624977b0cdc702447b88f64df25a3c36b23b1096e18e82a104b2096c0234b319662178c5a3410f84de2c049c4810f02fa05fc033813a895b12b49bd4609859e18220d4c32b03512aae165913d177a457249bc93703e12356327827891a7235446942ef9556113a103c60300e20bbc11d8206a713196c2495373963a4dca9c3c655056a1a928ffc06d23fe05e29c2c179067209ea9c1c65b04ed4e0611785fd040d4dfe17c806d03fd4df613180f0a6f719342495379866e095c1505377828e003408246238c46187c18f85750d694dd632684b109214dce28f8780a6e3012c23783a28497092c8d2536f80ae0fe41ee536d831e025a9b5ca6d237a0fba125c38d0496124a4ecc49b13b126668d283890a3e26622c8c1790b2205fa2cfc7530b3d1fce24d87108b0b063c3f943298b0a0ca21f6c06f07d9021628f80848e9f005c3a753458ba64d124e7c36f139d260600689808a9f17fc2a74c099812303a1e6c7130799468603491a08b5b0dc42d64fc78bfe3f1a729c0171ca54da63298b26a27b180489e528580de4a128edc06f23b540d60369034805f006c0175367833a05e29b2c18f02f14d8e05c853305be4d329b0c53303014d360ce8180826304c49a68268a6bf01a400485cd0065352e6a58d48a6bb176c617535b9aea1ff62ed8d788067179c25d803323420cbc3fe520586de48129acc5db26af17747f453558c9617e42e98628a6a7176c8684935915e01a449a53498dde1b6a8dac5d3236939162ed8e4493430ed40f089a0a34308f445791a1269140ee81d8df0a6a3178c886534f8bc643428cac8af23292b2e16f8acb222d4d3613e87ac858f126c30182c6a32b01a48ca534b84fa278a353c49b050619a424186a704d14d2625d823d1fd624ba388c7dd0f761c42928c01d04d21e9c3cf820923ce2c1c31342c780e2007414182c70fba1eec928494180d625028c5c6ef23154d1e26b89d8a68b1804377821f0c4d4d0e2f28fcaa68317942ef8d9ea67f17942ef8fdca67b35f42ee8d74a67748c451f5339a116178484349d9803a2762942c5ff2509476e2ff91da88c3118485450a18bc2428299bc5e121154cd639791c6a07b147c3504feb857208fc0ec48578a72215a4a3c9471ec52d8e0ec869f0d4216545b1485790ae2512414c5e520791a462f18fea8d171a44345882904d94b1e85490a18bb6428228bd12d0a2e09ac96386caa01b178480653338bb63ed277fceff0bc23bea998cfbd0bc23ee2997c5e321a54cb6377861ea65708243bb53299d72178475b53278bc23d0281ac5fd043a0ba410241c9a296072280dd0350bf217ec80d5035a06a17fc80a503b8bb637d2433c49b10cd0fb62fd83eca05f40bc81d53258bc23b3a991c34f05150f5e38183d6905320a43665321804a257e02d872e919b23344af4f7ba6423dea870d0e10bb643a2990c5dd1ee545961a086fc89cf))) (q (q (ReplayFast.packedGroup 6 0x27d40128ab504620c94217890907f24e42484c1d503b62c4c02a820d12122a2a4a9c9f5004a01540f1478f8386071445c8077119d0356454801700aa0eec4fa80d5143622a43c780d506de01cc0f583590b6e0d8c1a882411576178456189530bf6144435a822516cd254e03981eb06b20d8c1158ab7042610044a94ab580aa005c4fa8a1b804a078a4b7c8a117490356118878f11520ca42d783510df6286c11a8ac703b20ad4561870300e607ac0e381c306b20d8c1128a9f01aa08344b74a1b8462076415a8c0d0bba2fe247ec9f5004a01548c1478f91520eec19481c7038201ac55a8a27002e015424585af06be0d641b1835103ea1e3c89a88fd0df62ed458885e1041a2efc0e79387056a09f49c18c0091fb015400b93a291530eec4fa81c1038622a45ed8a1b14ce4e7c53e8029274e01ac56888fd03c54e9e9cf93a580ce45d29d1c9f50052078a9cfc1c70382289c53f92c980ce246c06380c50a6610bc11891509437018450d48a9838e070c00e88a914e12f6e4fa802500b20eec0e381c317b60274702c20913bd2f6e02c89f5004a2c36397879503ea08d4546486d838e07040e280b1015621b21ddcb9900c20eec53882df157a2a5c5cc806100da22845bf853307c22bdc1dd8b0f002e2c4c58487d1153e219692489f487770ca416f8abd0a660f8454b8b9900c201b44508b7f15ee023457d836306a2219453d8aa716ee0054106930f04fa0eec3e448659142018413e83e10a6600744328a7f14ce27d492487d107be10e45464865803a228432d83e10a6627d410681cf0f1244845848865155d2c261fc912695ef27d40e181c5165e29d45508b3707f200941ee87c90fa21ecc57b8113161a2c225ccc2df13e12d9e2e083631c092a5e55e85af0382070c2db939f0aad292e16f817886530ca40368b67001125960e081c302f523f61f0817a913f0f740e081c3112714cc0bd46cd823a1cba2cfc42f22a5129e2cf8726826b071c0e181348653292c1ac835106022af41f0853313ea07040e18179094e20dc0308a9727420ca45ab8b2b16ba2a941fc80252252449a194c08d157a0f8429989f506522cbc59b8aa107f20094895432993ea2af4299832917322f6c56383f924924b22194c1c703860b8c1948aa7155e0fe44b288fd113d0ca617189f5157a0f8429985af036e1704012872f0e4e1e543cf88270f9607cc0fa919b124e09ac366820b042208c411a832916460c944498bd909e211229d0c017273700545874a9786b20d441808abd07c227d45338a7914f62a5c53a802527360074538539b85c61cbc3ca879f03ea4e564fc919aa61f090459152b7841a07c28b9c0270e5d2c7e2e9895894372c7c50d4bdf8bf20dac8b944a78382070c03784a702f52ee6104911697571f4402148f980ea23e2450c1c10386228258fcb1f179d2dfe0e081c316fd2e4e2a8891a96ff019c0bc48a18aa2228257fc3a3115e16bc2e08b7f089927d6245835f06b20d8c1a88aff0bb627d25bfc2ff0aaa2af23adc0570eb52dae32c82fb04f52d9e1b783710c352d9653580d11535260e8c1803a8bdf29f400a8b10891717bc2458b650bb62daa48dc1c103864e5247bc44d064922960e081c3114301bc0bd4893838e07044c1891b014e228243fc533239d21ee43f889300f62292192c1c70382070c43d832516ce254c03a88f696cf029c055891c96470f84299912707be10bc43d4b0d892e0102506c01d0399129e2a88555149511662538b5d14f22cac29981c1038605e416f84591619129e03081c703862f3c506809689172c8c24584a70382071409e82bb175520de03388369647122c0e081c5027e13d436841fd8c0207f449e4b1b811a0272573c28116cd2a460e081c300da05ea52fc1c3038a12cc0894797881a06323b1ca9b05022a7a368c5e30bca30322dac49b17711626899800f0f2d15968e7872f0a661e7c95b8abc891715941c7848a8acb1594245c5bd0b5e07040e2848a8acb16d45ef81c1038a04f409f939b054a13343688a5f0aca2e4c2ee8b7e8acb16d41328bdf152207040e2813d273604fc26682a50b124e849aa836d15ce1274987801b09061f543ee87b30eae09b416f8abd0ec60f9c2b24763a3662c6c00d849d128a1d8c2008a7e95cf09949d08aef15ce07bc56d824700da2b322c4c2a50382070c2c44a5f84ca07040e1877514be16260bc858902f5297e2eb85c10b6e4e84037838d26aa10a2368c1c5038204fc266813d054a09949cd8a910b6a2f7c2de835f038616dc24b84c314be120c2eb827d0fba1d5c13682df157a05e49d0864b048a1b4435e867895232f7c54888328b6b2f7c0e181c50b6a044c548cb73092e09f452fc1c1038a04f409f82a5099a2ae22dac5b515ae4e6c57145b58b6a0a041428b228b6b2f7c2de85af038e07040e185c1038a16d45dd813d027e0a9426682690f3e45042418487093a14cc5c7817b0c7605ac02880671522297c55f800b100916d60e081c5027a16d409f4bdf974a4e6c5ef53a180da292a260c5bd0b6e13044194a4b8382070c1ac835114960c049cfc06f02f12b162db85c1085202340e383fb07b61f4457b8213111e198c5624af7959a004c391488d97aa2b6c91f8b7690f7071c0e08af7273e21ec03d88830162223243dc1c70382070c43d80b110f14e7e0e081c300f2) (ReplayFast.packedGroup 6 0x3542cf40fb8382070c4fa88ed023e0ad447d40f9838a022c0e3848b0b5e16f4447850102d616dc2ab8abd05be27d40e081c306b20d44180806d0d9a034c8f680fb028e03e452a8a4911da047c89d40fb81aa071c0e08adf239e016c43a8a9a81f327d40a380f901f6132a447c5af0b6e155c55e835906a2223c180806d0c35223e0e288df13ea0704492811f138e070c48181c711562af42de85af0b82223a44dcabd13ea122c2de85af06be071c0e081c30b820d440e285031156237c4928903023e271c15e888f84de231c31d8b73136a023407c897700ea29aa446c43523a9221602f88af011a2f3a441c0d514862bac54d8a6515b521c610a87e490d710342fd861e906f2ccc8938ba088b327d40148021149d035606a87750115089e0a7836308b2107c1ac8227233d1b360458a5f0c35198e21c8a5c8bdf2b6c21c8aea899729548a28a4889830a1446940d58116071c0e284c1002a003c54280d514791306045835f038e0d641b18351038a29cc58b800b148a03560b585df0bdd022e0f7808a81a7071c0e08875019703544fa408b8116071c0e185c10b6e10948cf80d30119022e06592850115128e192811d07fb01dc03dc07b10dd04760e381c3038a0c9445c807910d5022e065811d01162ddc4fa81c103860d8c1a891cb118e0bf40308067165e023455e8a7b154e4e6c92487d1261d047606583fd01162ddc2518a7b10e221943668b2f00ae2d5c06589f5038e13045c793a107762e141fd8325111e047c08e81210cc61594553883716f513060458b57019616f40e185b7038a1974260811115a6132c14288cc898319741af835904fa0a742608553157a0b7c483487181161b34597820d161d1b3631a80ca8947032c0e381c3013a0ff6441808c8117022c00e801707fa29c422cc1c70386027404b806301190ff694280ca8117032c942808a865313640f8c029239d022e065888303e2022c06585bd0b5e0d7c0e381c103860d642e085b706c60d4404684a3013a285453f8a6b065226f42618a0507fa2a2422c87230fba1eec8f5848509060dec53e8533099a0ea40bd83a18eb20e8222cc1c7038602744fa802514ce2dfc48d86d516cd0ff64fa81c1038a0fdc4b088d7023a247a194c9f5038e070c04e80cb0b7a07042db81f913f6019c24b84cb14ce0eec012832883e3022c06589f5038e070c0e28883011a128c04e8a1514fe07c403381110226299c13e8497004a0ff45e4855314f22af416f8bac87fb071c0e1809d019613041dd8329933e2a220f8c1c703860274065835f03820d641b1835103f205e426082df077629cc54483f7041e1b32045c0cb0382070c43881f113ea02344328329064a047422c81c3038a022c4724329811a07c422c80cb038607141fc840106522f341dd84c11792154c5ae8abd02220b7c13e8bac83e3116406586c113ea16f40db85b703e20fe420083fd07fe28dc56d8bcd11060234194886507761c8c2658bd50fba27ec2508bc5090628fc2c384d10a75220e0e081c310e301b40fc861a88b301cc1f08a91142507c606589f503e222bc046832510ca0474090811f0e461f4445781c10386019c0fc91cb10e2159422c817a90e328642178b3b00862f12432c88511050c960e181c510e222ea0f8c0cb119e07c44738adb13ea00940468acd10ca1f4419241f193ea032c4678025247e1c8c3e888e9011a07c41dd8b4d064a22320f8c08d13ea00943939111000a1d2444d8b37179a084c0f88955014e220a44dc08d13ea009439187d111362d0c192c043224e10bc2998325157a08c416f81e2913727d401287230f7601cc4a28961158a226c24b842f086a0ea44fd83a3174923a606588e78382070c47448cf8382070c54d88e7119e23a60368a3a919f2abc4fa808d154223a44388a9f023a08344414871838e0714467807510e123a6391923f0fa22afc89383bb0a662adc55e821305be1b32473c9f50382070c0e288e911760474002923f0e922afc04182090c6a0eec5508213156d22160e381c10386239c47480751109239e0e381c1038601ec03c88788777174c8c54329838e070c046809d13ea071459b8a7f16260834441811d11cd04d654285db1519035601080251481032e06583bb065207040e180d5026a032c19488c70947071c0e18b1b14e904d609a807301960ca42d785c106c60d44463808d09461bec4848aa1048223da484c8c7169216bc2e080671432111c2f089948947231c59b8a1316a64e5c59d853915ed04d606583bb065207040e180d5918e2284037817b0a662d4c59d89f5091616bc1af835906c60d4437d8b4914462d4415a93871802289c50081d88197071c0e181eb0196035453d809d026a023206ac0cb0776071c0e080d516ee128c9648aa691cf1e3c43744a381964e6c1dd84a29107071c0e081c31216239c03b88828947128c4a948ff93ea009402a88a98162078a06ac9f501960eec06a8aa7004a4e6c02a81e3094708d45c540d5944e2892065c3bb115203549ce89090196470c55740cb83d6023400b805507f21b34065804311461f4425187351285032e02a81c7038210bc47f891b019614cc118914f16111b364fa81c1038a07cc467890b0d9a1e5247fc20d153d228e0e381c3114625a403a88fe8947071c0e089e70945242606a81eb011a22a400b80550776)) (q (ReplayFast.packedGroup 6 0x35404581c70382070c393911101fa2d6c4638b33013a053c0378a7d02f20b7c0f9820d162103f606580d50e46049204ec1770196049c5d089f50206135426880d50e461f4407e8a35038e070c0e28837011a0f7c1f8809d08aa29f408e81a300ee21ba081c0cb01aa05dc09385f50e7a1c8c3e880fd099a022c0e381c3038a2e944b78a5f17422b5c1ee83f1024a2d6c46387ff011a125c04e810307fa29f2092c177024e1f740948ad7024a2e843e884cd025607441138ba5093e07ea113cad704ca022c4fa848b06be07041ac8351038a12449ba865317760a7415e84c083a305dc065812702522b5c06a85f50e7a03f4266808b22c212145dd9375174904ae0bb80cb024e04a456b80d50bea1cf407e808b092e45842428bbb09622e92094c08b0386071452f8ba5105e044a092c177024e070c0e2896f090a125c08981770196049c4fa826501aa0d7c0e08359038a2b5c0928803053204a2092c177024e0a0458840fd82ee032c09380d513ea070c0e281250256231c5ad81d112de1c8c40187dd04fa121424b80fd02322b5a0e8c1770196049c4fa81d10256231c5ad812501aa2e8436687230e5e2b5c3ee87d10f3e1fdc0fdcbbb22b6022c2eb838d117e125c2428ba48257022c0e381c3044e05dc0658127166627d409080d506b20d8c53e812b0e4e444411288a102ee049c04581c110ca10345d7821303e6243c16f8555152d04ae4fa81770242032c09380d5025507464fa81770242032c09380d500c201b40378a7d025702345d088650e460fc458540d381aa44a40694127899a223c2d785c100ce01bc3dc40d387be29fa065c177011627d40e381c1038a0084093812b0246230c0e8816b01a6032c5238a2700ce031c0628a53085e08c48a882df16fd07464fa8025038e070422c8aad1452019c0e880c482ef05dc037888e82ef022c4fa81c7038a07ec457817703f30094065816b155905de0fd806d0d9a07040bb81c303f20bfc55e83e1059227d406a808b038e071438786630e6e05ac57f84cb0752201c4c08481854a202a0fdc17701aa071c0e081c303f622140338a1303f2120439187d1018e10bc8e783df1789198e06a91cf17491206033808b13ea071c0e081c50042031c217848102d645d2240ca5512ea294a164c08b13ea071c0e28ad7110605ac0108a4283f705dc4fa81c3038a28840fd82c90cc62ab456b8ba5004a044c24b84808cc7288406a808b038e07140b580cb0cc6032c51081c3038a044c24b8481156229545e280d514ca2faa441c0d50cc7473c56f42c981aa022c4fa8a5f13a2154c5e48ad7153613c455e8acf004a2bbc16f8f3283f727d4510817701aa0b243318ba1155a2ccc012886303f5198e07b8a2101aa022c4fa848b038e07140b580cb0cc62a7455291cf054e2ac4561883389e22742331c1c50116071c0b580d50cc62cdc5238a651691198e0e2808b038e05ac0658a21011a20cc16f889b0cc520ce06a87230fa203dc0e381c1112a154c419888307be078c0558888906727d48f68832912b03544fa870f0eca132c0a3812f1106473c5e248838e461f4445483de8cc7035451089f5038a022c0e3816b01961c3c39b8abd0aa6132c0a38807054a167c54080d1101600da2cfc0d5239d132e06a91cf14a90b264fa8a2102ee035404581c70382070c0e291cb05fa2f248eb8061157a0a9440382c902d6295406591ce8593023406a89f517422ab45998a7d149e00944318a290fa20744591417781aa27d4164817717422ab4012805b0e4607ee3e886d907bd05de4fa808b0152297c0bb8a9107c207ec03689f105be231c0e281c702d6032c06a872f0f3e132c5ae892704d62f649cc84f126e9132e0458a9107c207140e3816b09961f2c46381c50116071c0b580cb01aa0f844fa872f0f3e0f7c217859f1492249c5168a628b3f0f8433189f483f7071404581c702d6220a0bbc1c50116071c0b580a914be16f42d7835f03820d642e0836306a202342cf8acd148605dc31d8a6b16ca22541068ac882ef022c0548a5f0b3e2b6c5798a9b038a071c0b58acd14420234065889b14d6223c0bb88ab046207ec45c8ace83f703540fd48b98116297c57e82b515c522ae06a89f5164649243e8488fa2d6022a2cfc08d0152167c5578b37111e29fc44dc061179d223e0e2808b038e05ac52989f514be21de8f680d110de083458948338b7a16bc0e381c1038617040e2863b117a21dc468807514fd167e4fa80d5038a022c0e3816b0196288439187d10b3e198e40382a5038a022c0e3816b06be0d8c478459f838a022c0e3816b1482198c1ef44cb81aa034c39342c9938602a207cc36b238502a69cb80f9038a022c0e3848b0b5e16f4447850102d616dc2ab81c10386032c05482c901f701440bd40a9838e071443b81c1119216bc2e080a9089a236a07cc1c50116071c24585af0b7a223c280816b0b6e155c0e085c101f2231c48d863b011a284c06580fb1066125c164848115022cec52a8b1501a2083444a448181aa473424042c981aa473c55840fb8b5e16dc2ab889b038a022c0e3848b0b7a223c280816b01f217040e0863b118e284c07d891b019603544fa91ed0e461f74265859f05922ac44f68a9a8b3f231c97044cb838a022c0e3848b0b5e16f4280816b0b6e155c48d80cb0b82070431d88c71426) (q (ReplayFast.packedGroup 6 0x5f416f8ba50a722f0413582fd16b5049607e80d500f2019c08180cb011602c452f87230fa21f7401b81c50386044c1bf849700da0fc42d785c1085e1d6402184cd09062cea03bc08b006e07140e180b100ee044a07ec0d500f2019c08180cb00de022c0588a5f0e461f740e281c3022600dc1bf849713ea16bc2e08bc51392120c5d084cd074102c603c806700da01bc0468135011627d40e381c501fa02c459b8aaf024a2e840b5887714a5049603c806f00ce03f40588aaf00da2cdc2e08103026a032c06a89f50b5e070c1b18351071e1c9c224875304822f4436c823524be23e41d640b1816201e403680671542035408180cb0e461f4401b83f107b610e45a440b181aa01e4033810301961c8c3e8872f0f2a00dc09a83f10382070c89380430a6605f416f81f303ea0844106820b153e15fc04589f5038e07040db81c3038a10c421a8233016202ac43688790292051c0a5855f0d1228d40b58a2e81fb00dc03c806f00ce040c03683f101aa2b3456d8a9b10c61f442f78042815348943f540a7819602a203ccb99006e0fc405380790b6e170421480fd006e01e406a89f5014e00a406587230fa20fc44b2853307ba27d401480cb01aa0e3c59b81e3166e16bc2e0844714322f4411a8aae81fb022c06a89f50052032c39187d10e5e1e7c46386cd0bfa27c416f80fd16ba249c1358bd9023a4e6207eca910a66032c1ee40798382070c525808b014e03f43018079023a1b4203cc8c7114203544fa802901961cbc3cf81c1038604944498078824b2d845f79133162904761b585d7064d03f60458037081a228406a89f5014e00a406587230fba1cbc3ca81350382070c0bd85330d36032c5f292171675029e0e081c3014d034e2fc91848153227c5ae407786fe0e8a01bc037038e070443a807680f327d426c80cb0b3d01de03b807900da01dc1e9861a80f3040c06580d513ea01e417f9285157a2f1429991cf09b2027203cc06d0382070c03c80a79126027203cc06d0382070c449838f0b5e170403c844f085501e64fa8bc509b202a203bc8c700da032c06a808b13ea07040e188a114be2a440bc853305be0274014872f0e4601e43cf87d100ee029c06980fb95b609ac1408b1281a727d45488533013a00a406580d50e461f4491d40a7813a032c91d8b5c80f32a44299809d00da2284092407793ea2a44299809d0382070c036817905be022c52f88c7019603545528bcb0f3e1d8c135403781fa00dc50e803701fa040c06580d513ea122c2de85af038e070c2e0807714fa28c408e81a1014e2a0428084d900f21c8c046844914fe1ef441684350d520e744b88901114e119428d81a2814f29f453a8a310206032c06a808b13ea16bc0e381c1038617040e288a114be112453f8a6b086a034c39787230a661e543e8817d00860b7c0f181f3014e21cc43e80fb02960c2422e8580823b00dc03b8a7d14ea28c407e81030196035404589f50b5e071c0e081b7038617040e2811d1142297c046844914fe29ac21a891d121a034c44388eb0e4e0924184855d0ea604dc05c88c5068a08cc0a48348823b00dc03b8a7d01fa27d424585bd0b5e07042e08a810a02136403c844914fe10d44904079806e29f44fa84d901fa040c06580d510fe229203bc03701fa022c24585bd0b5e0d642e0836300ee01bc45088a50a0214cc03c822b089e1c0207dc0cb01aa27d4090807b8e461ef41ce4079813a032c06a89f510ca01ec03c812101f501de2d785c1011a112436c807680f727d4432807b0242071c0e1887a806f03f408180cb011603540e381c1038607141c7816b013a14cc0be82df024e00dc08e812903c614cc452808d10ca07040e1817d019603544fa8b37148e14e40688b5300f60bf4090811f0aca2caa094c38f013a14cc452808d0b5e1704094411d819603540e081c3071e0274299817d05be2c3453a4037824e0e3c04e85330382070c0be82df038a022c0e3816b01fa040c06580d513ea00dc5408a75147a297c535814711161c3c0f187670e6e08c40ec81d5054a076c4c6812c806f049c1c7809d0a66229404681c1038605f416f81c50116071c0b580fd01aa16bc2e08865006e047452388ff089a01da08ec08b14be0e3c04e8533114a023409381c1038605f416f80fd0206032c06a89f501a201ec0a38acd0256078a03dc1c7038a0c9403d811c825716bc2e0838f013a14cc45280fd024e0234094c23111ed00de1c7809d0a6607040e1817d05be071404581c702d6040c06a89f506be0d6459d8a5501a223f44a9823103b207540ed80370076051c1d48adf16060444137829a824f0e3c04e8533114a071404581c702d603f45338a410252049c55841298206032c06a872f0f3e1e545198aa10382070c299817d05be06dc557808d0a7214d44328ac703c607cc17e8243065606a41088aa5060619c413582bf04d9049e04589f5038e07144508a5f011a2a6c0a384a28207022c4fa81c7038a00a40fc40fd8382070c03380fd02f501e619280790f1d01de0e188a3112201e403b88f281fb03f42998103013904961c7917482070e3c9d240fd80ce07040e1817900ce4a144b2853306a216bc37d8359060227d404e848b0b5e2e4c2de81c70382274c28080cb01aa4e1c5f980fb83e2282204ec09d01970f840e081c301f502760bb80cb024e) (ReplayFast.packedGroup 6 0x21de0c7919e90e71544037836107d2172c220843d09261254199851f0aee03ea437c0592535062637781888d33054c02442cf8bae0b3a1e4c3c90d32056c07881e500992016007880490db0dc48ec48658e921ecc041837d0306296219ec33d125920de2d485b111591d2e2ef8ea08b23001c2c8435d8e0e0d7435e45a584c21912231c45d0ac2118a0c5c5610a2616943a5818a8d9336141078d2e8c2f15e430b86c88dab1b544db482f8cb60acc416c7ff04ed14062d585b90a01206e32585d3262d202e32585f926911ffe2448afc8fef12c49bd47e7887a1b820fdc441087a07ea244c30f17024e343f34405831e04420b7c48902de0462124c495092613ac25580fa81bf092406f4149881610142208149248a03ea3f3c9eb01a91ec615a91d68d57171c2e2876b05fa09f435543d986f21ec41ec46ff874a1bfc1d147b98b36030c5bc479787620044011839d07be1334299837b092e123a3b2c153027912f62e3849088130c4c0cd438991ea0e241d141bd897a04520dcc153022a0a5c14a8408825f06f40dc802909b21c3c3b2812e8f1f0a4c4f747638022005c3b18781a6ba30aa3b1c0610ec51df62ed8cd08ed33fac9c680d48ec70074008917d227231c23acc23f13991d162ef8cd88e57000c17189068e0332f42ee8cb48ddb177462946e980be22d2274c36f2401058e09e84e902c51b669768fee8da3384c2ed8e0e8d9f3eb42ed8fa88d9b016c4be40b580a6007c06880b50e1d1b0e1c383e307451afe1ce847f07bd1ac62788537892a149e24883a714ee16342b5852701f512963748537094908662fe8218838701940e146af8d9e4672351c58d08d203ea12dc59304b504c63b3912d02611a6e294903c8d130064338c28113c519be2ff82448cc70fe440d41d38472074a31dc059252118de00d88d88713164c1c4461b8802264a308c283002a08343d345f188720fe48ea40ed84be03b22f7c19102210e261c491a508d2090a0abc3a505de04fc0ab83d08b871b0c4dc40f5818a03d406645c1939a0adc19e813c8a5f2e3408a811313d614ba277c07103810c660a984930922045408984ef063215c414d82d302ed16be5f081148a5f0c6414d433382f60ccc0bf42f58a6614ba101c06d040a080c17a82e90b5d16f627e82bb02821a8c35045b780de15544d4422b8b8e154411584948163171c27a80b10e3116be11b80d48b3f12cc4fd4581896a27ea115c5c70b8a1544037822b0925032e2e380cb092904961d38a77024915fe13d82750b96040c102456584f22934018454f8cb201b48eb820b8416168a181c2551381069e3b48303034d061e13082cd01a9037e0c3807501bd151e2dc8523074a113a28dc34b06ae090226ac3c10745132e2c6844c898310e402d8adc897312ac1c684ab096f171c24944a38512128442a448b953218ac11444798c9a12d42484465861a1bb2231c51306ea46421dcc5f107722b9216ec2dd0a6245b2199c3330369116602f863f063a025a22ac45508923edc10a8d4288ab3d7469682131e511126107820d1aed10ae23491a88853194c276849488430c3c19880d4881307e409e41278e02175454181270f2d0ff630191db0aaa0bfc49140f588de03d21f6c011002e307a1f0c53905c626ac24287d72222208c31b81f486bb0d7432243a189ee0e9a1c1c54d0dc50da6107861086cf083400a8ad481af0ecc06b436384ba19121a4c5db1a650d161a4834501ad0d7e2be847f0a161d14395435b896600da087c55323ae043c3b5417386e2194c15d84f5028605cc24a43598f761e2c3da911100a208343be4353835a04fa1a8c17b06260c02192c2f904f50c2617491fe842f085c11b81fe85df054c09f41e783ca079c06a4233870608cc1d242db8b260e24234825a859f19342588036859345ec13d42bf8222044c13e849715710a8602d843512fd00de01b8490853b09ec13b8b81061e0352125c5c70be613cc0654037806e092a138c03725a109be01b8bbc84b700dc4cc4243806e12e2119c03726f908b601b9378845700dc9b94227806e4daa108c0370f01082e01b8aaa83f700dc17741f9806e1ac20f8c03704b5074601b8420838f00dc1f641c5806e269a0e1c0370811070601b854e836f00dc5ac41a9806e12da0d0c037045905de01b8478829f00dc497414b806e24a20a4c0371271051e01b86ae826f00dc1384135806e24ca018c037006104b601b85c2825700dc2a34129806e118a093c03706d1049601b91bc820700dc1b340fd806e0d6a07dc03706a5035601b82a0819700dc1d3858d14ee12445c88b1881630aec0eb86a105b619bc35f40a780222cfa04ec40d0e61025629c8972811b019c0d987e6811706b42168079827e0b3c0b1407787822fda01bc5c1038607040e385af0b7a0354065803700c2025c1f880770c7614cc39187d107ba00dc03081c70386022c04b83f1029e025404688c70382035403b80cb0e461f44053872f0f3e05e416f86cd01f501de04581c3038e00dc0a78061012a02340e08875020500de06580d513ea070c0e2807900ce040c0588113092e1c8c3ee8077139201dc07e80d500f2019c08180cb011602c452f87230fa201b401b83f115622cec21a804280ef049403b80fd00f2019c08180cb01aa022c0588a5f0e5e1e7c0e281c3022209f40e0809d0a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8162e385c500da2fc410242d18cb612449c1867b05a21a5c38d45bf8e4e1c8c3e587bb13d1106620c83868913136c2df4277891209da09ec03f02790c7e18f861d1531033603380cc8ebf0184574847f035a2262313c5d30cfe189c24b8b068153100410a80a914711cf60f381d48e5701849b2472186ce1dec5454709887208d48a844c5842624da1c4c2b5053b4e342e384c50539096e1c4825a8e0f0aac06a46d7877e138c1d2416d8a7205b43ca879f272a1292191c01911ea133419146d58b62149433080868d8b003c00a8c228647127c144885b01ba1f540ed875f23320c8a06ec0dd0f9e216a35ec3bf24891ade92c8dc885b30b644dd46a383b246b48c9834f05791a8628d91928d3f007c2ca4693883a0e1a33bc01f0b490d361a681e88cc717847ee46418f86190c1d145158502006440a84130f0e0a9428a46218746164c239844c8c3f083c39587a48b57177482545a580324a3a2cec281226e47422cbc4a505c6190214dc9eb0a360a6a2cac0050e5e44d45a045838bb63baa2b4c5dd20f1041609181048ab7176c82a4559802a33ca2a3c5db1c25115e22b88210f1114c622b88050f1114b683285e120c1148e3d0919a8a3306dc31f451391161cf49bb450989c23d42280c5e11ea513862ed8f4c894b017491a4489891209ea23fc23905221da223dc2bb0285096e47a83c108e6096c1d1447388d61b8222dc05707f24aa222bc1e1001e07321f0c05d07c10d9e02a83668857007c4d0442580b2497a1e4c5b90791108629685468837015c331430d80222e9a05ac00b016902362d5808c806701a4019430b8bf20c2a06bc30d01ad0e261e0838887db017494d43cd80ae4ada1dcc2f12709095e07b8256876f0b4c8c74391906e0cd21bdc0591049085e031821686bf00741f6435d8ada10aa1a0c5d510d50cee00e837a862b0c5436a43358ada1a8a198c59d22c90c2e32592ce85ef1a842ca869e85bb01748a94219846e086216bc7f103a90a661f2836f001201240328a0285171a9434f8c030a02165c29180fa850f0fec02b85392255098e43f820d041e33f212ec20d042a37ca12bc01900364862077c0ef009105de00e86a882eb14641dc40f189ca03ea077c0fb0a4a03c4077825f02ed05860ba900b02c23ce2116c6ef0cf108962ef90f882cf160c0b340d793fa15a406b417582ea0a041418e8282eb4b1472a41678a1a0e4422b813f89c21c8206fce3f19fe1004709408f867e0cc436e4035806a1ffa03ac55b06bd00d640d8035062e192c2e986ef0cee0b5c2fc80750c3e023c06f81670c56075418b813f0205059e19f8030827f001c1a7833506820894049817881bf0dac1b785f90dde192c36e880b05ee15b40db8424811f1bbc2fc85d30c9619dc40d82d7006a0c5c03a861f0836023c36e82ff05ee461c06f408f8b720b5c047810301bf00c40ea408f85ae1c2435e40758bf21bbc325825d0252035436e87090c8a16e435e40358c96174c37786770bf20eec3108473011e05d42ce8341006a1b8c3d780fb0d6e0a2a01ac08f07761ffc1b88175068216742fc85d30dde1884284813f0c9619dc239836d050e0dac40d82d70c0e1974360830f0dae0354130826305ba459402586b70d2a03ec0a081670ab21b1407b8075006a2114420883d108e20fc23f85130616129201ac3b710b2217c42688491076116c01a80de80eb212c430883900ea210a0bac5f90dde192c0ba413f811e17e4377864b027e05d636e8175101504fe04787ff000e17e42e986ef0c42192c33b881b05ae14244ee813f0252095c4b1413f8c961bbc1dd85f90f5e1fac371408f8c96174c3778677077617e431084730ffe0db41b8828710360b5c09f808f045a1b8c36e858f06762aca116c30f065e08b40c381d4827f11cc0a1813f0a620a64405856d0a9a03ea14cc33b0d2a1c1c37e42878a4603cc4058693050d03ce2b6858b01f5023e40d864b0ba61bbc33b82d7077617e431087ff011e0a64079408f86da0dbc23985f90dde192c1ae808f0dba0f342c68446879b001c06680c704aa1082047c47306de0dac2b68425000e142436b80c7011e05e21aec007101629a4284830f066a0334063825501a90a661b8836d0a0a148c5438693101503ce1ae91d7079a192c2e986ef0cee0eec2fc862108e61ffc1b6836b05ba0a6407943cd877617e42e986ef0c4211cc2d242dd8a5a0f2a14cc04b009a11ec29881d081e71ffc1b5800706de0eec2fc85d30dde1884239864b0cee206c16b82dd049a0f342b6842501e621dc14c43cd8ffe174c377864b0cee206c16b8a69061e0a64089818f22790d761dd85f90ba61bbc31084730c9619dc40d82d70b520d7435286bc80eb01d41e647ff8bf246d21aec5a906b91fae32585f90ba60eec377862108e619dc2c780fb0d6e4c8c32247078a9a16a44058707140d1afe10987ea8d1f12cc32d80368ceb09242a4c54901f5159632d87d10e6a1f2489a820f0d1d0b269b482b50ffd081603682f908ce159410241d38566019c0d6898b0cea0b2417880d503a608e412f80c48ceb0644172817885731c8c3de87d10d7e2c82148c2b9055e0352146c28d052203520d5c55313f61dac17e91d70cea1b7c19d81ab160105be14988d508f205bc0a8487f99da084c6ee487da3ce45044a8487b8ca6125243cc2f904e9) (ReplayFast.packedGroup 6 0x188e65585db194d0c2e4058599061513d602e81f489ab1a7438e86a4897b13cc03c429990de452c3f4419f89aa0f0447a8143087a067c14c436189ea0d82221ca5106c10efe2fd86228287135447a84410285044e25983bf070e0f040894143887a0e7c12183868227050c25984eb09e60e1c1c683bd073e171c12480fb0ae2044a1dfc4b3097a0e321c2c06f0aa20d841f4910f0885049e32d853680cb0194093414389520efc5c8838480f301e40a14549874a0dfe2b9847106fe0efc2a4848e8ae715b42b9848e8af3172c1f7451f924e425a246c4b10c9a123224ac495091e19345be43cb88e20f2a27ac5cb092512de25b8d91041a3dd225bc2130cd634c2221c44310e51066290851f0da9105e2598086882311bc26a44078bae19349658579117d021e1e0893110560e1c04385c70cc90f1e25584b7078d03a627184f309d60f0420380fb083203a4259938f02d5101e2558692878f12ac3f64211877a0e1423486e081e313dc07841c780de08442fd806f038e0faa108c5fb0822101c0798210831b105c1e3818c85eb1c6427a849705ea21ea34bcdf3003e3232346c025004230da16ac013002a002c6254113822e0b54089468b803a4aba335c215041e351a334c18300fd199e00f83668cbf177468746378c6e00540058c6e8c6f34ac0078c2485ab0b54582434f803e4722131cd39093634aa12ec26319de09746e743378502484a197c337065e0d3c1a5938103fd0576155815c8bdb015488c87208aeb083402a878b0e6a46fa22cc0e108b112461fb861488bf14e4171868b05c614e4915868d08bd12061be91f10f6a09f488887ef15f5100e14988d487cf48741ecc72316410f3e37a86f10bb10c662f08d6c862b36c42f08dac860f34ec2f08d368583482c6b941698b26031a01ec2c102d200f41c4926485a720741d1917d0d3202ec8fd425387864dc2127c5dd034905a616081690349092e24d84db1061073624d9346834b176c6d541698bba0b0208fc11f1ad501ae2178314807b00f4035801d05a500f601e806ba50601ac2ea85db1ad9047e2ee8d6e807b00f4941806b0ba6176c6d4403d85a601ac1328283079e00f40ed81e1023e20643cc85f7242a125c24d92a50bba05a468583071a2505a60eb87fd03aa0c1c125833718660af44f5824e823f120401ec03d092e069201ed28300d60b4c1e7803d050607343c3873f0f12174c0b485ed0b8e124c24883b507520994250837504a6309c18c811f1a35094e27883a30bba14cc89091e722fa01441f383d91b1505a6941806b05a60f3c01e83b507520a0c0e6878916d20a942e9826502d20696941806b05a60f3c01e8283039a1e1c39f85ec82d3128424d8d0d1ae630a41d284030a5e347a01ec5d305062da40e687830f12479c28e81a50c6e0994952803d0ff9047e2e4800900a21cbc01284d319e900f624b85c70926124439b82a503ae0764278824b09c6094c35d85dd1a26349401e891322fa16bc02880450e5e0e8c01280c11a0500f66928497186607a45ca802113d60b6401e8119023e05a44fd891715c2197c48c440383b2075c489917d0b5e0144022872f074600940608cf88633171c12583191a150f3e2ef806a85a749fc035416585a60594088431584620f3a168c5c70926174c13c831505a10d1e2ed8da28687196413d89d50dbd0b9e2ba831b05cd0a3e1478a92858f01bc0e042c1858235d46cc85d51ad607bc6c182c71b1e05dc24d8d33003a01ac6ad82051a9201741a185330a723684355887d10190d0e24287d506861f62163c32105820c1c6ba42c180d6356c2f2834680d701ac20185c90cce02c68e18cfa80d734cc6cc85d51ad600740bb879f225a0b043348cfb00d6360c02e85f5016235d443e89c31b1d01ae160866919f636642ea8d6b1a6605dc3ab801d0b8a01ac34b42c19a6605dc6cc85d51ad6352416082c71b050b066998d990baa35ac3cf801d05821c5439742c18cce0b02201cd331b3217546b5801d0cd61e2439786eb1a92100c6c1871580b60b02201cd990baa35ac6998177058f0b1c20146eb9b3217546b58d33003a1e2439780510f1605dc2e2805d1b061a5e11587f31b1d19ae0bb8d33050636642ea8d6b003a278a334cd331b3217546b5801d02ee0a0c02c85950ccf34cc6cc85d51ad600740bb8283004e00946ba8d210496363c43e8b448c3f0a0c30f44d38b92470a201c22b1b1d0d1e1c48d9e8643367c2f08d9a860f13c406540b182ee00a490e80b11b1d0b0667d91951a9102c669080b10bca367a154c66906420b0415441bf88060fcc4f08725232e47d418381bf068e0b0c375866a860f19a433383070dd5100e38987150ccd0e4e15c8375164105de0bb8b4f0d2d05de38d922f21e60fe41c9817725190e4e91b90f30e3648bc26987a1080505de38d922f072638d491b817721e5134e0ed81d50462134c201c4031c71134e38d922f21e60fe41c98e3500b648dc10683cd09a61e5421a88dd25190e4e8ca8e390e3648bc91b90f3003a172488a869707f21f0c94687eb23ce44843d283790726010a3f5c7890f2a2a2c3e7c77b07991f0e1fc805d0f4223740ed879503aa08c41e647a58e3648bc2e491150d2e015c3d247af803a24fa3d2d23721e6007439747a180ba0fe45ff8a8a8e3717248fe4697a1ca366230ec2b30539)) (q (ReplayFast.packedGroup 6 0x138c26686b1105e196c02e83d304aa05bc02683b708d2044c29f416f80ba07ac1e98127073e138c35d86b105620aac275882f0cb6276c226894d08de11b4291816f02be0b940f3825282bf196c201815f009105be15284cd0c1205ba291c2b10486148c13c87410c4a09c408181d484ab1ac435d82a5024e138c266882f0cb601740f583d307460574304847704aa05be0b7853f8a7e178478b8ea1100e336a29fcf131146335a23bc12709c6196c37083b78cea14fc12442558562090c1e885b308e211dc29182790e822a3c13883b703a9057635d82b10556049c09d84eb09c61ac4417865b078603ec29f88e3271215dc0be82e503421cf412a815c8a470aac17281a10d6a189412c825103a9090e2ec824289730dfc25c44bd846244b4291437f87a613cc1d283a7035e03f627980770dae0dfc08984bd0b3603f20d7c4f3074e0f4c2798a77099611342d481af092a216c4dc44b9914e12e47c38ddb1d6a0b8c0128720915f009493648ad9d6e00946ef44b9914e12e435888ad16ea009495c48ad8e4a178488048ab98ce007c6e644b98d62017478984b9004a38ec71e82a7138a0b8c356820d19f512e639290fa895f064c25744ad8a7e12b207ec0fd0a7e12e2454d3271e85229e81486b125a51f3e3e78c39004a31723e7c01f0042370a3d0c3f90f4223843e748a58bda357a21fc43f0dc1228e4038e9c81cb039406240bf817e364a450c281093a2f4a44fc01d0fbe02fc821489b8bae3f2244cc36d238522164428ffa912b007400c8e6e90cb0074432433186621b72449c20d07f247c2448c3f10085223e4a88d6090cb21940e7488980ce063c2a54887892e0e5a442c5e11ff9220e6ab80bf20011bde10680570ded1986070916f0cc121fe39187d107f223bc9b74631892e18c243ecd110e1a39d243dc05b00a6359a439c50708a121ae3ba8d8a86870bfc1a1862a90cb14343c446fd82aa0352286d1e72282010419d84830a1a12122aec38b12ae1d7229dc19d26c114362be855d0a1a117429d46f787f2206a2a6c0050e921c8c3fd83fb042a185488b80830506035a1fac27d028a49ea1a1c75d0e5615345bc42e78a66454a165c2471ff906fe1fa81be8087010c88f837c85471bbc32585f905fe18ac1c186dd0dfa17e432586ef011d06ae4e8855303561dac8eb82fd021e0d0c16582a30dee0b9a430c4171a0d04b6259812c8b5716ac821485f87f22db242dc4f305dd14f632b853c831b19640c68244827f10dc09f48599ada141c823484d8bca4062425d0c70dde433a0c5c45d031521263288bde908f17e4122474788561d1c4d1481b9036001206dc2150802036a422c49d09363a422dbcfd10bc63eca049d2850b6e024c31a46df98f60ff62ed8c76867f4bfc765431f8aaa4a1417f862b0c6a0c7c1fe833f0dbd210e3358424908301bc8be483f893a0a048f845018a023d4241ecdd3002e33b241dcf53002e34ea41bcd370026396a416c2d5183e0034682482b8032397a412c01d18251c4624e84290e212086397879f05062b2c899481d8bca3ff240dd11704fa21923efc01d002a35aa351c6ef0c4d179e3c4879f116d114600e80151a810cbe0318008825b24c409642cd841a1f7a15ec99116c5053e25d85e7047a01a4166814e856f0e8c37f85930b7211320a7c6a3057a0ce4228832e806712ec01985e7047a01a415682b7029d205e11d81e68fe7076c5e147d985c61f621f6c7890f2a072c3bd83ec8e770b8c007873a8a5f008c39044f9856609da144c2890a25090e302862881d30f041d188f502a6012429784f908de090a026c6bb024e1b5c1b580f30782002446083a30092013412f80bb01d22bc2293c6570a4d1fc629c91528fdf00943ed42f38fa24dba15cc3f12689082e1d882b883fb17e432c82fb16d60bcc396820b055607f23f6c01f00b61f6a3ecc01f001e1c823dac283001e1a7a3d7c53909811e9629c84db0042473a3c3c3f724851dde4af8b448ee700a4390473b80421c8239ac3f90d511c96171872180ba24ec38ec9f903c51b4e15a8b6a8ccb01748e3453d8a7a238a168c293096a0b42100c2830cca2d120fec1fd03aa040c10041fd846e07f437b80d48c670a0c153805b1005163e1538025100513b6237844c895718cc97e44298f161d5c45b418d8bae12fc14986d3080500de2ea818d006e12ac25480fb09da10a42c784d48e370a0c24d914484d30a041344719842a1cec3bb466580b645ca1f3c49b07cd101e1fb87ae878f009c33240f3822612cc16d88f51262021c5c884eb01e60f1c07d42db91ea0f0416d83a284230844203471580ae23722b2c3f711191206107805d07ee00742b2848107ba125c2999388853b0a748b84131892e04c237ac14103b61dca1c4c38922a911d614880d508ea0762378c655056a09da375c281093a2ae236ac355136107361d881cc89e3205c57c44b187620cea246c2b10e0d101e24688bf0dae0cd41d3421189e213ac27185d70962101c10880fa8be7196c293c4f30a4e17ca35dc65b10591ac632986b08c2f0a0450f446595ea0122073c0e703ca011a1d9c5ff0c2d05c60b883b308c91aae4c786a5217e10d484e46a5887610e4841469d85020b8c5d6435186a206020d2c1a51b3d1a6602a820d002a277a349c20d141519ae107820d1ab9199602d843500f5) (ReplayFast.packedGroup 6 0x5c32f8d128027032c02489c5042217746b580131ce508466b780131ced05760ae801d003639720aecf53003239da025c82b1e4d01260ae80030a7a195c29b852709c613ac07d83c3074611bc024804b009e07940af821084a3160c773421193f6154c094810b02f9057e0da813b069607e20aec0cb138a057c3b1831900160572001c6b10005081641286868357394c12b839b1a11000e1bf80028343007400d8e5082df05bc00e801118d905be79b800f1925000e0b7800301e70f041e983a507461b5c07984eb09da1192001c0cb0006271441e801d0ab105be00180cb138a05bc0078015183105be61a800b19d9057e0af8cad002e30ca0afc00b002235ba08fc11f02be30cc0098c5682bf002c0068d12823f057c3768013023d057e005800d0cbd05762ee8ca68007032c001932900320054007801d07a6057c0ae8e4f01e6319a0aec01d001e00540af801907a605742f080f31c990576624815d1839057e4e28d1882bb12cc089838b17ea2f5c2a44003800622a41e980cb000605744e2815e82bb22a400e88848007032c001815d138a032c1e9816f1a76004c0058e5d082e31fa0b7c0cb07a605bc20b85e1106d05be06583d3105a12bc089854909c613ac07d894d0dc1057606580030196006400a800f138a0f4c0ae811f082e197a08fc5e1185d000e08f80031eaa005c4e28d3c80072714001883b054e45f4036844305c619b411a8f51002e34da08fc9c5003a005408f415f8032005443086c482bb344c20b8c32824f15a429f40eb80ae33b2065c16f01d6032c32d82770556049c27584e30be61ac4256815d01f60e8c129846f03ca057a0b7c0eb01961ac42f981a126aa05bc95980eb03424d540b7836d0196196c58f86b1026609dc1528127099a06ac102805d16dd08161cf8bb1100e178462241ab8cb609dc1528127099a1ac412841a1819606ac075821101961ac432d85f307a605bc4368605040a06842ee8eef1d72120478d42058196049c32d82770d6221b40b780eb02660a942668251040a0e7c02e8df8840b032c32d86b1024e133413b82a501d604cc0b7886d04a20a1402e8204850b032c32d86b10be6049c2668277054a03ac099821102de21b412882e505e20a142df42f19b76201c621425180b60942075c0eb0356032a149c25903a903ae07580cb07a60132128c5dd0bb633944038ea8809b049c32d827709d617cc358886d04a201340ae83a3089a25344ed846d0a450946093865b04ee21b415884eb09c609441d1847707a10946226894d13b611b412840eb82de032c32d83d310da090c3ba825501d60a4a168c3570d410a4e35885f32565095602b805b00ba33ba075c0cb0cb60f4c09382770d6221b412184e3076e03ac23b842f0eea17cc026816f054a133412a85dd073d095632d83d30be6090c0268277054a049c26686b10bba095401287230fa219d4306875b1a9d04ce25a847909c6196c168878f052619f2075c11322b20cd437040cb81d620cc06540ab8eb60fec07f80ab12a9032e07580cb02662dd2142c021115e1a3494e8c3a826704cc10893550a4e195c142802525650a1602d85db0bba41e42df910482674afc5ba852725664c8431b40cb81d6032c5ba821126aa149c32b886d02663d34773906b20d218247d4413380b643d424a84b90b7d032e92780eb16ea149c32b80cb17be21b417890f5048e3e1478b932107d9032e02d8527019641b47a68ee7050615da065c5270cae0db420d82f1092a132c0bb92b5019613342ec805b0cae009499085f510fe1e7c8f78767068a3e142c782a7124e0a1409982df1cb2067439544cb8cae17442fc90f4892b016c94e85bf004a3ad220dc05b0a4e195c1b685ad0bb2181c8d9803d10fe009495a40eb8d6203ac5ba41af80421c920abd12123dd03ae33181af01d605ba07ec9b90b521132075c3d301d647142798a77089a132c2cd80fd02ae1252075c02507a6177477788ab06da1b5c47a83c101e613ac1d18465236611340758af0835f198c012841b035d1ad62ed8ce4883717742ed836d1e3a2fdc8e291b3075210bc7c8841b1b5506be01292b506e606ba331c663257e05ba331c66302de257c31b82110ad3176c2b446758bb61774882466382de198c95f805b0c9a16fc2ed85dd0cea1c9488646758c9a0db488285d312b23fa2331d2bf12be18de2ed85dd1f2247bc884403b8bd217ac01d463385c61c2230bc3f90e090fb610783ec82af29dc0ab44af8b6212ba2c3c0172419161600b874683fb1b4c0fe44b78032185a228c1eb096d10ae03085848733005c215400180020e62221c451240510662dc8418884316a4210439b803a0e6a1afc55108850d16303803c834f0d7c31b41898bf206220a6c36d262104862c38121034e05320ddc1bb0689182602c926081fb13cc1d380fd074915de01285948a7f41bc2f0906a85e30bc425ccdf1004a3b1a178cdf11e5e3b1c7ee86331fb505be0b786b110da0a363318fd8840b17846fa41a18c5208149928eca82df05bc25c415f82be2bf49c182f10519057e0d0815e84a314fc28d824104a2245229fc1d5231a0d5c12c891487a3090c1e885b30aee07548c6825906ae14fa2bbc3d10b66146c12082510a7f1ad4547439f988e201c6de42e59b8a36cc4038c3a84ab3ae463f88071cb905be35d82a5024e))) (q (q (ReplayFast.packedGroup 6 0xdb48d9801d253a02fc1a38d9901a6470c6d08d9b19f614e43194347803a02fc022836d23660d1c44c83a10e4a176c67f80251a450e862ed8dac868f007405f929d06da034c1a34307874201141b691b322fa470c028806d060e110c9858d26874301141b691b3003a2ff41d083c50d820eac0698d491fae015c2a691c309710e861d083c5808a0db48d9917d23860144036801d078a0fe4142893f1bf6009476843c59aa2345467785390fdd0e86022836d075600741b691b322fa470c0288d4b0bb60fe46fa89cb1d9506ee0dd83a100ba0db48d992531f0a34cc1fc83c507920a147c343c9848e4d547bf43c591663e0a1d0c1bb06da46cc00e9211253a02fc1d08d991b3e36749aa83b788be36821d0c36d236606ec00e80bf049d0dde6d793551b4d06ee0dd83768737015c1424377a2fa01b414642858a720fe4142894f012906ee8be806d26b104d60938509026a01141b681bb1dce46cc3ef8d6b238617b40128e0e837704d4022836d2386151c1c785db1dd606ec42c435f802a17b20ffc7890f3e176c3448e74826b45f403686ce8177101c1db80032546000c1b691b30d1602ec1d080bf80ba1e8205dc36d000646cc05d938b1fd60d7c05f83f90e2a019c3c48fcd047a12ec17481db265607fa05fc0031b1e176c05f40bb86da000c8d9868b008a0e841fc80bb1f9a04d41cd85db127e38c40128f0c860b2d5440741bb802a04e601285ec826b01b481a85fd038a04d2051c1390376028a170c5eb0c2506ee269836d03760b8418286072366109c044836d2366011419fc607045209541fb86412502005c49f88e1060e084c07f896b0c5a22b2183cdcf004a3ab2182c1bb06da46cc18342e1837614220eec02524924c8400287d10f2a1d2405541bb86da46cc0448255037600740ee83f7253a4a5449f87890ff209fc10a8a390c26076c2f59169097109fe1b691b31a950776908836d2366171401e817723e6176c7f385111fbd06ee1b691b304aa0cfc30385d90cba1b3c1078377002a0fec3f581090bda104c3a69121054a0204041875b07ba1e9c35687c50abe0c1406b80a504fe0b8438c8aa91c1e07740dd437786da46cc1c78418867f09542e2836d007a005419f820d0bda1ca415282bb0c223bb40128e110a22385219fc5c70b8a0db46f48fab2376144414185bd168a4c8475f40a39132028a183c03d00ae0fe41bb849b255a176c0bb40a381120db409c91b304aa0cfc1e28607084e08a428083f7060e005c49f88e11e62084c07f81f304620b8c0ea81e50c8e25ac0518f85048e3e1a051c5dd0bd2378c051874e878b0db48d9803d0a020fe41bb849b02ee17747c585d31f290cfe1b691b304aa0f2430385d9024e00741fb929d252a24fc1bb87890ff22d145ba849704fa00946a58a39042a076c248833f03ae1b9c1e28a070cf510666b584118bb621621e4c03d024e48448f983f902ee10449ab413986da0edc8e181388743000c94f413980060db48d980bb027237647a58d310d160fe449f80251d660116022898482730db48d985c50792011409c806d026a07141848b790f720e82022d169057601144cb43c986da46cc2e283a3130a04e40368135038a1ee41844139800602ec09c801507920fe48f9893f1bde009476243c9802a38347d38ee526421faa09cc0031ad2351c94e803c81df14942d880ee8177016c02b8cf8810b0db4001800907820e9405d86ff010a0f22060c44d01d211aa05dc3c100060db41d283a30b2610640048503018202ec0ec813902d512a62ed9050892b156c82844818006120485a448f81aa08ec4e6448180064bba23cc7eb22421d6a23bc639098911b600192a680bf017c2b685710a9510f600b89ac8837000c7bb90e3253a3f4220bc00325e507ee0fd907a8737000c1cd8f0a8823007446e87890f3e176c5a58176880f000c88e43d1a5564c721e1cfe70bc23fb2073c5c101ce03521dbc00321c2000c2f0876c873f2414876439b800638b486d8f73004a101a1c2c3f725990dfe7fd85db1fed0d7e14881e703ad0d7602e80571a9d0d5e2f092f6850b005c142434d802e14aa1a5c05502110cd639d8cd68633177408992d721e10a26250828885e3017402a8d8a85cb176c88040039386000a121c24318fd0b562ed902c850b0fe4892936e84874a7467041fb8bb641c2001c00303f613cc121835e84af17842ee8f1283f7000c2a8838504ae158c2b981fb091d095e001806f070a154427184eb066615ec07d843d08e20e8a129c2d922d904b60f1879f2729000e09680030d620922043c087074d09269a990c284870e9c1f1917c8423014c3da41a180e245f2099d31f1e3904b600181138bc2044a095c5dd20a1047e2ee90fa8227177485f410f8bc2176c8614109841a1ca41528a0a81fb36c42f68fee81e70b8c98d40cba45a359c00a8f4880ef4e340eb834d1401013616c81088097177478240038196012c4e28003009201dc07940038006012c34785d50cb645644e2811306ba11da025c003019627140d5917d00da012c358865b07a604cc02682428097000c06589c5021e06aa009c1a10095000e00188330025021e53b80fc8027032c0018013138a021c2cf811e810f149c1e9812d0782021c2548465082212a432b812b0491012641682d5001e006460d40138092032c4e280130036) (ReplayFast.packedGroup 6 0x26fa169c3f907ee36a43ff8da285870834183424f85c6093a151c2350ccd09567d787ff1f55093e29c870307021eac255402f850212741ea802e8427084c1e98265009e0db40858127003a2dd4114805b003e24fc1fc91b3049e0c82114d3150bba1ad2109c14f024e4844283836d25ce1f0c94e824f1b3a367c6cc87ff076d07766ce8da10ffe36620ddcc8b0f8630aa0cdc3d304ca013c1b691b3034d05f6174819b02f505ae00f895e82af180449a414f811200b2085c10b029d04361fc8584821712ec11e919304be06b443a40f581ea0752016c00325460434085816b005a1dd402e8003253e003c001820d02120c1c2f687290042055c15d8e42805b000c3ba8451001e017439482a50c321dd435687a905c605f40dd85ed03ba0fb41fd874d0102020c01680d70e31077607c8e2e83771dd407c8cf882fb003c02e801f100a17b41f68d9082eb01743668439046a4d8c31d416b821a042c001836d02ea05ac0be905d0f8646cc6c7417d82ea0db48d9800f000605f43e192a482fb0174001836d1ad2083408483070a5a419c83180d282eb000c94e911c82d7000c82f90db0bb6106a0afc057003e02d429d9152821b0f4c132804f0219055e0018f1126aa3c3a09cc4bb047a06b407a413185021a7a086c003199a000c3be410b80063f3206cc20d00aa00542ba91c708021eec3fd874d0c2a020c020849d01ad00ae00b8085202602145f68017802e0db4004806700da1dd41e080850006096c1d283a30baa164c2178229026217542eb83c1010a00ac001838f24ce1134321894d08a616e4235893108de042c06c816b0d061c2c086927507f6084c4b3895d12d625b4161817482633c9469f8f9d1f3e005410a875b07f61f2489a87f505c2072a095c36d001201b493440179132005a051c1530bdd005e051836d2366005a074c3f91581005e04280e9008a04ac9338017017e3cfa095cf371aa637f47fd8ed3041a005421240a39132022405140e9810a4bd2051c36d236602147928f9710e6379c12a8d3f07f2028c02289cb1d79028e7d18085809e4c2404280a306da002403388f50782000c31040a3809e021405183c106da46cc581916b23860144074820d05a604ac1838e2a825708341af8025060e3c1a085c3c105a603ba074c04f06da46cc060d25b1b05028e042804f06da028c06091d90006398c12d832311350306027808507820db48d98b0322d6470c028806d1bda35147e48015050603a42ca80251d85028e001836d23b23f02042c04f010a028c060810b261212541b691b3003a470c09590c31c4a360c02281391e0904ae8be805106da46cc00e92110262496c084812b02ae435c06990c882af00748be836d242246cc028925b0256042410686490aea1ca492a85db054a125c3d3827d0cfe212c869413180a200746c590d5021204ac86c93552195042e027811281970a9c26d80250bea04c441840c18146021402780c1261212541b691b30196134c085820d02ae430c71280451e0a109485f415786da46cc065917d00a2042c0849211025615d492a85db092e433c863803521a504ae10684010aea0d641bc87fb0bd2184a085d17d00a2134c1b691b31b1633dc01e8045238e4a2c68e40c1809e45dc042804f01460db48d980cb025648445fe917d00a217746c181770aea08340848401238e1fec30a874d01ae161a051c089009e1a02042c481009f055c0dd81dd00ba028c1e0800306da096c1d283a30bae13342178593001225d4033853301820db4004806707820e941d1859300e60214226807306da000c12d800900ce266c02683c1074610bc02e83a5099a25fc2c985d50bae171c498846f092e03640b5804f09060794385810b02be11d43eb914102fa0bb43e587eb0eb63e320eec1bb02ae017405183c100060db412d83a50746175c266842f0b2600244ba80670a6603041b6800304b646cc0048067010a266c026803d07820e941d18593099a01744a6844d25020e1c237820f092e05ac02784830216057c3eb883502f906ee0ab81dd037503be1e0800311ea03bc1d141dd80ae01cc05183c106da0e941d184cd085e002403381dd1336011402691e90545013600183c1074a11cc232804d14050a8e1b6800900ce0f041d283a30b261134022899b06da000c12d800900ce01b41e083a5099a015c1d1842f12fe164c2ea85d70b8e24c4237849701b205ac027848303ca1c2c085815f0fae11d40be87cb05da1d6c7f241dd86da028c001825b0012019c1e083a50746164c2eb80c1010b000c1e083a5010a01342398a0302d506ee1b68009236601b46a541578376055c051836d23860b6c039805d06e6000c2eb85d508a20a8c02281dd060e4a8a0eec05d1c663de48318f0f002a0772151c05d00060a8c7bd8307802a1f0430842a380060e7a0ddc00306da46cc94f4157814606ec1b691d90782000c796825b074600542eb85d5085e3f4c7e781570eb506ee001836d001246cc0368d4681df164c37f85b901dd04d617f862b0c6a18041518a9906121bcc19840bb80ba26ac8e080af0fae444425240a3814602ec09a81bb008a0c1c1a3833f1d6a0db48d98d3307f2005c8e1925d1bb50cfe1a3805d03d601141b691b323860cfc1d0801707f20a1449f8ebb004a37921d0c36d236649fa19fc36d01a6109c19f9276868f)) (q (ReplayFast.packedGroup 6 0x23c950802b0bfe250427092db00364ac42f085db1f0a3cbc6ed804524923ad2047c017001a0c940159205011300ac3f383e5078217fc12d83a50746171c2c9917d07c61b0c0cf823303b2023c5004047808e0b6406a400d864a022495d839b04260ff400680ce849f0b5c130897a819f0174594843902d608d400f8795063e1c3c9c9837b0ea20fc410483ad019e46e4940421383de3da20b1c1ad057611ec4c58162802f005c55181ff80063d6a006c00d25b506f60a78f66802f0c940448016827301b409c417d98de34ac0a0c01f063d02de2c6855680d701b40be8180809308c4217831e802f2a8c1d0801700d6012428383a8802f0f4c00b8e551e723d947ac8f290a720b8c1f08709093a375407c8f4680d701ac1d081bd016e3cf47a28c6d060e374205bc14f016e3cd463583071b9d02de0a780b705c6093c29c87250e1222bc1688de31b7e0aec27e8140816f01746f28c81003e10e411a816b0e1e07fc9c987950ea234f41f8837b260202da0dec89900d70e845518e551e723ca45518f591eca0f8424f8f6118e201ac0d78eb080d72a8c7b282e31eb214e43848dd500ba06f47b1821300d60f5a1d0caa3074207bc7ab8e570056003463943a99caa003463843a195460e6c0f7839f9eae3cac79d8dd71ee200ac079801f18e50e6e44c832595463d6a081c23d064a168c9bf82b1020612ea075c05b01d5050623d814105b207e21c6c60300650e1e0058d2e8607107c342821f11620c0c2dd431f80a607fa049c093063d0d7e2c585570b6213fa1adc7bd0fa21eec3cb4241a69a02e20f2c15305762ba48b481e50b821d940d6824086b317ec288407b80461c3c03d8737099a0aec37a9168866306b44c4842c85a70fc439842bd8ca22f7c7c442658baa034a128c06102e9084e1718703095507fe00584a683eb015469741bd8c922ba415d916904720af20d4c79505c607d425e85f48337175c326835a832f12fc398412580de45aa04dc4bf0719013e04f804f00a245aa027c19b029e02c404f812507a6099402786bd037607740cb81a9004210fc22280fb00ce06f472592f11d8e1864104820d013634820dec0b1087e1af422280fb00ce06f497c85db1c9a1864104820d0136348a0ded2f1234506a621f8445001e1f6c29c800f0e5e1e7c3c486bd01f60dcc4f185a504fa0a0c0de8e9f1d4646ac32481a8832f0f4c132804f032e003c3ed8539001e1cbc3cf878906e60db44f185a5050606f46dc8e9d2356392c75183ab109239943048e9a837b1e243f285db04123aac42486351d4a1fa4733412586da470c0cd80b107a60994027809f0d7a06ec0ee814f024a065e010801f032d049600787db0a721c8c3ee872f0f3e1e2435e89e304fa0a0c0de8115092e12fc24184cd024a1354328910b0bb643fa0cbcdcb0d6d026e20e8197013507ee1408776835306a454a41dd8576265a0cdc36d2386066a0ddc25305b20aec5c491688337027c05883d304ca013c0cd81bb130a13f435983bd110211ea0ddc1bb0bb631040128c62837731140128c648337027c1e98265009e0db45a391b30336176c615835f1915066e617835f191d027e04f805122f904267538eab006a3a9204fc14f033648441e98265009e02c407e809f001e06ec00f80210162053c1e98265009e0db48d981dd1a421adc14287c31e32042476341dd8bb6348c1fc82850f8645e478f92c31d9506ee1b687db127e14e41fc83f7236607742ed83f905a636b20cdc3d304ca013c05880fd013e06ec0cd809f001e1cbc3c4879f13c60a040ff8e7283370f4c132804f016203f404f819b03770084128419b813e003c0a787db0a7207ec1b6814f013e003c8d9872f0f121e7c4f182830fb614e407b819b20da35ac3ff854d20d1066e00787e50bb608246b686350bda3eb204fc09f00ae0f4c132804f06da46cc3c040fd930a13f415d85c2813f027c1b691b307a60994027814f033606ec2ed80fc837733741cd8c2a81fb339c1cd8c2e813f02c41b691b301fa0f4c132804f03360f4c04f81bb0bb630bc62287c30212323a0ddcc41021206ea04fc09f004a021c27e8c630bb631920cdc3d304ca013c31141098c02468207ec14f07a6099402780fd021214e43ed87630c4504261e98265009e33742ed8ce681fb053c1e98265009e0db40cd91b30212176c07e4109994e4c2c61540fd87a6099402780fd242232aa07ec36d19560b4c49f40b1866202c410983d304ca013c1c380fd073e0d6407c805d001e391c08487751a0503f61c380b10662003c109814f06da007c3f6853923662d1c07e438784260e1c07c8b74873f0f4c132804f02162dd21accb6f1fba176c1ac438781620cc4007821306da007c0b58379168e4ba42f683ed23660dda1acc10b1fd10d1e0b585e686332e0418040b181620cc4109814f0bba0c642f085dd029e0f4c132804f068e117c87d4319801e0db400f87ed0a7246cc5a38da10bda1b62058c33104260d6402e85e10bba0f4c1b6831921ee0b0c3da91b301610e0600f85ec86b317842ee833104260f4c132804f06320d6487b43198bc20db42eb935509ce0c621acc35906f3016c3da435984ca0d1e7ec810b1c6d0cfe1d4898286630f4c132804f04510c8e24d93048643016c065418584d6061436543078a721fb2174cd4d1bee0fe4170c01d00b6) (ReplayFast.packedGroup 6 0x4f406280f502d208c411f82390186067401183ef07d217142e583f1172a03541d989eb0192048e7dc8f5f21560d2c6bc402380463ee48438f5f020b42ac77d873b1971008e0d38aa3073604141538fe900464342082c39b09b200a497185e505e23fa2064c1a715460d941cd923d09b21d8424b85e50cfe4422062c067018a031e00480338b9a00ca062c06700260f9413c8feb018a00249c580c701c2063c43b8047062205fc2c8805f0aad031e033832522d6178c2ed889f0209031613c8feb07ca03141928013018e03248d9818f023305c42c885570b6215ac1298bf4819302dc7f5806722d6069c04685570b6216cc0c9856d0ade15ac129811904fa27ac064823904e219140f4862503ae0a942f184550f4d031e13c8feb018a004c063875d031e05c2063c32500ce45ac0d38122817b031c0d98556816f44bc05b409782e21cac2c880bd0aae15b404b417186020c3c36a408d8b1a023207ac1d9173a0ce407a404783ce011a0b4c06706a208fc07a41238bc6176c082cfb51aea0d2c851410183b20a2c061857881eb019c07a40c5802606b406281e500d503161f281ad00260314071c13d06be0bba062c01307ca06b403387591316031411c80d5032205e40bd82df061e0402062d193018a038c07a41018a6606b4033916b06be10b417782a504da44ec3cf879b224245048888485092e0e2c07a8231020213d40828fa526de350a082c4d708660d741ef41018bc64cda035cae922d2262c11c81e880d32ba428b82310f261292009c01300d2005c8be806a81170a74804406b80264d7c009838d00d208f430581ad225e031423784470b5216342c9806b01c2022a009c899002501060279226807f013c340401387ca004c01f86f100823d6484c8fb3210239ec801805d05020b8c083826b120e08c43cc820d03aa44d46b981db141a1c34820404187ca004c0208fb1007e1bc44bc8e611f323efc29c809901f23e9204cc28100324cea020c3e5002600fc4bc809918121bc402081d903ae08c40ed8101020a1504083c2810b2d041602e81d703b607641188019201e3c0414081051afe1c34826849d13ca1ca428983f1041218fc65f4105841a07241e6410180324234800828105c61324135404180321bc47f582a5055e010402e81050a72041c0b481a30e1a040424e8a3f10ae22743ee913f07e21d5c4458269192a146480341018a7200647f89047050246dc171872504d248ac1f0879f0f36048c24f8755104604040b886ca834735e46aa83e1093a03e46b241699daa3bec68d83e10e1a127477141078de21a4c2a041058032403c780828104d2200c3cf875501f2413424e81050dd5010600c908d17464004779828104d21e7c3cc875523ce450489a86931ae21c3481f849d0dd61e44020833b020e134422e81a30afa28fa01fc3c5002700fc8f081690de200fc033916b00262a8c2f18e671f5a0c4c7d04169807e4cfa0b1c5e51ddd05762f290b8807f2a8c03383e5007e05740b4916b05a21bc48a191e3005207fc0b1801d1ce107fe02e90eb20ce3a648128433003a0a049c98337222e0fc46038d9682d3057401f83e500ce0f3c630914305a21bc470e81638e4a47720aec03f07ca0264168413d835a019c13a863c807f0f945518067007e1bc404c916b027a01740ae801d002a00642f1887c82bb05a42f18edf1dd60c4c726413d8bbe2254809905106263a2a04ccfeb00ce06b40b182bb22d211ec0f3813d09f6031c223912f08d2155c04c81fe807f0f94033803f22d601e402e83a102d217940ae416980520ca439185390fba178c4e4907b093a3aaa072c5df21f501e6089934e807f00fc8e185cf09f100fe0d683e51546019c03c803f0472039201fc06722d606b44c5803f046208cc198842d03ae04f40b4403f835a262c0ea803f03b101e60d6806707ca01e4109863d03fe05ec0ca83188743178c1d042678bca3c22011c2a503ae076c02e802300ba0d4c0f182672235008e29c87e30e4a0ca4219802318c90f562f18dac86a7008c0148c6884670a94119853306a600741ea83d7109a01742f185e5164a3aa21ebd1d30626135c3a543d587aa0c4c41443d58bc63aaa1a9c353103a0b8c8e9866d09ae017482c4353a0b641fc83d843300ba135c4ba403f80ce06b411980c506be00fc1a943cf80120dac102435986de0d621e4c5e30bbe3f621e2d0a108c10ef62ef9068876f244484b43ad804217b21d4c6f1074b178c112c5e504490e6e1cd8eca85a3178c16843a18bca3c721cdcd2318ca0e2601185ec86cb35b483d834b1f590c4e1408b5523d50be683d8e751f5a46dc83942d7914a3e82168c5e521d10a762f2903884f3178c850425f9fea35642ba8f9a819307548c9825f0191033640080cc84eb05ec1898318846706041b2817a84270d7c2ab85a9011507fe0d680670c7a10240bd40798b4e16c427f807883fb180432c82fb06da18a414e81ff127a0f3c13c81fd0ce624aa0fac05d03e9081e26d92e30a764b7a0ffc36d071106ae0cf81370c06081c52b8147046e09c43dc887906121c1a0cfc06d05f20acc3d181d7047615fa081c18326cd033e27481aa811f0acc3d18a011702457413a400d801a1bc496a401b856601dc3d14017847a040c2e58466801b2a8c0ff8017001a0c9400d80930055006e192800d002e)))) (q (q (q (ReplayFast.packedGroup 6 0x35d43ae8e7c808f4114123904a8003011c00883a50ca22f7c05b8aa300020f2402e85df0bc645fc87b801d07cd031617681290522244a000c3c9006a125c3288bdf00ba45fc000801d07b102de1f29220808f011c1e44067857606b423d938d099a207c0d680c50c79011e1f28aa300220e947f58067016e03e49c580c701c2011c1aa82ed032a11643af817f233e15145f484230b7211c4232855d0bbe178c8bf9141217e199487840c781f21b04910805d0bbe178c8bf87df1b3643c41f380d8816f031c38680b7244201742ef85e322fe335c8788f130fa61992066c01d001e3292064c18f080a0b644d840c7818e017407c85df0bc645fc66b8d9b07f20c32063c06722d6069c2f18cc70712361a062c98b0251030e24b84b0812b107c0cb408d801a3d42045c45903d101ae7cd814f1f8100a60898248802f176c6ba40138bda0c52008c89900221bc400983b70de20b42009c0130022074c045806722d603140d3801700d60f940618029012a031c37893310de24cf4378808c818f3bcc7608d1b00ba14e4106878d26dd02566bf8fbf1e020eb465f402980260044045806722d603140d381d3002e031c37880c909b200a49a1921b07f2015c04a4029805217b49a040c98de20e82063c35307aa17b434840c580ce00242e7938b04ee0a3c24640c387ca01ac00980110116074c378801700ce45ac0d380c31f4a3594651904b209a3b8c81f80550f49030e009806722d6004400b86f103a6022c0d38163005247e42f691e4817b179483f408d8bda0084380408b80ce46cc0c785cf077209dc14782ab01aa08e414986e880d700443788aa3128d017e0a792288023017c033917d0021008e0de8f3c8023008c009806722d60f940088009271601ac7cd900320223fd479e801d011603840c7888910ee0fc4104866102b60564080838b092e0df402191e7085e19940d881b7203d022e7cd805d1fea356412f83f90fa227dc810406b8022019c0098009271602341f2802322d601ac070818f111221dc1f88209011602f4330801d02b60564080838b092e0df43dd878b133a076c1e58812817b39a4820406b802601ac05e868b018616dc1a58d7305c60d2c6c087731a3d030e84c8fd521763c446cb80290ded02f68208fa7209e3b948338d6905c600a400a872080d73d647be8f2d1ece3d2c75982e30d161dca008c02307ca004c033916b0022400c8088c991fea3cf41d8806b0bca408c7f580972366063c06240979fea356412f87bb087901ae01180b70bca408a008c06b00220f94011801300ce45ac05e91b3031e030c04b8feb023102f60d380bc8023008c1f2806722d63d647be8f2d1ece31d47a582e3002214ba05ec0bd0b6e0d2c16040bda1323f546cb83530bd901ae0d6802300d60b441db408b95463d62011c06722fa008a019c5db1b05008e009806722d6008c045800906de00cc04680bd00e60384444887707e208240638f991e72403c7f88883003a0332063c0e110ee082444483f1031e4e2c019836f00ce45ac06480c7003a19840ad815901c61364080838b092e07da080c31717d203540e88b810b21038e75e8ee11dae033629c805d17b9031e7a28f251d5e031c79d40c99f2e3ffc7698ff3018f13643f040bd817a3e6479c900f1fe235548008575019902f62f180c7019202f4014801d05ad02f67708d171dae02f4066c53905e503267a28f251d5e34a479d81f509b20fe404a40c79e6e3e5c7ff8ed31aa63fcc26c8029002a015429c91ce817b3af42ba8d16811b0404046408b8046019c8b5808b006646cc09c80bd2342180c9048ff1192a355476a900508b6400205ec10b0117004c0458feb017a46cc0c7836f016e031608c80c2817b019c8b58023017a40240b78d5f1e82327c1c48fa0817b022c033916b004605bc2f18f991e7232546aa820d00aa1ca415d83ad1da9025e8d9836f012e030a045c0230116178c80640238046017e03380c68047019c009802300120dbc06480c501c2222402f839101790316009802301c6040403380c5019a35e47dc8f5f215603d600a834a819b45ac06640c981c63fac011801327160324070875d10ee0c4402340c980ce038c7f583510366004c011810100124e2c2e780c50df60a2c1528291032205fc16f830f04da045c3cf8497228203d455189c9019104060d682bb0ec9038e0118013018a0234033800906de08948548efb1f7242ac84384db054e48aa066caa3019a007400a8d6c811b019c004836f035a038a011c0c50026008c0468feb020246cc0c7836f016e0462080c06722d6069c05b81231546033606680290bbe3f642f68d9a819b348c765834b1e3d03266918ecb0d263c7a05bc1ad00d502360118533002602348d9836f06be032404bc0b723660dbc0c780670362025c06640c9835a1d64216872b054a0b7c180830f04da0e2c318879e811b008c062808d01923ee47af90ab1af242a434982a7054a0cc477d40c9818a0892011c0c50026019c8b5813d0186069c01180c902023ee4082908682033d947948c711d6206bc7ab40c9804604f40628aa30bbe3c4c85f8fd9066a43ea011c067002604f406180231fd60d440d980c50df6040415280c901eb3ee47af90ab0d2635e2064c2a5027a030c55185df1fb2366c34990fa8187063c3ae8b8102e1008e033916b034e) (ReplayFast.packedGroup 6 0x6547d9801d1bd613a47d8805b01623b04012932101961c8c3c4879f1f7a1f744f1827d0aba0b7c06280c184da0a949c640b182a602c47dd806b052e0662058c1530cba126c0588771090a133429983af080a1d741568bc681630a0c00e923080ff01fc1b680312366036c0608cf3012630941b68d6710f602c43da83ab1ada176c90740c186da46cc90880c10236024c08880e71a01044631a862b0c024d542458087067a0c22073c36d186236246d480b10bb60eac17083f702ed03061b691b30126039c07e80b10181039e04f8d1c81b70db48d9814f0126360203fc07f1c0e036c08d834326b5036e04980db00ce0bac3158635031e08ec11b82710dfa0442033c01d1ae233d4613816b0f120de46bd864b0c6a082409a8067133901fe03f8d6505d601ac1a1407fa40a180400e807f01ce046c1a1862b05fe06446b88cf5064235f2073c0db26b60bac03540db8686346a03fcd731c320bac0358ef5004a4814840805b003a4c84393879f0f9601fc84883f7259a424a03fc8b10c5e071416f851e80d7054c95e80e680430654010807f06da045c0358de91906014c3da880504aa1e2410a87e51f5101ae00a80f700d604e406d8c911bee051406880530236252c39c806f0aaa476c942844107e219a419940dba6aa40ec06d840124864c1a06dc053002a323434b80db1fad051676680fd078504e69088def04223222035c0150d8201ac90881390d1a05149aa815f1bda37cc02b854c82bf014c0cb815f190d065e00a80050f66153421e8c8d076a3f5a0a2c0731f920ba4648413982724d540a280fd0162321c6f6815fa48e3f120a2cec31b82316c3c38ec882733f2476680fd0161045e03f80a3908200aa03fd24b004306540518021006201fc04980a99c16329402988050f6a1e2482b935520a621c4828407f812601fc7118c3f242238ac9aa8e2701523892059c21522f101fe00a8053261a007c06888050e4e1c3c39187890f3e1ce439b8399216249544f1827d092e045c08a8183028a01fc1ba80388063068401540218062005409c80210166040e0498e168167005402987270e721d4c049805319620344036862b0c6a0bfc11882090166040c03e4139823618049028e172102014c065908b0c560bfc0c840318062481481f40dba3060e62018c031240a385a054c3b503c2036a018c3c50c0200c404980a881ab007c65940a98ca2014c00a8ef3196245a400f88050f6a076c0028789211202a488d899d0f66421413e82090d4500c69028ef315d24af411d820300620352051c09f032a015c00a80a30272057c70490410196412a0afc01500e60fe40af8e191c42122470f864b0269057e31a820902bd04e605185ab014618ac31a823b04e22d7c10483f90e0a3bfc38080d582a64af40f881108147015c300801501ee1b0432880a3032e3824012854d00da18ac82288210432252411d904901aa174c35c8138832f046c02b8601002a0fe4315863505fe08240c880211035064611d806d038a002418481910b2206d20afc3f900ae0054012881a81472ce400a81971dc62ba4823823b087201b431a82ff04e2057c65180a30389065e30083f900da18ac31a82ff04760824382819700120714138830903221644088815316f1065e62f8cb922d217c40ed895b0f9106560ca800310da0b1c7d84195832e05e400a81950cae000c0d1886d1f4a37ac1fc800305ea21fc0128ec0804300940108c3c8347195c8ac8bdf0a660054001927307f608541ee87c90e9244d404181cf030609f48984197800627144368d42832b000c02d886d1bd5064e2fa912d0bc6285c7524001938600020c3c01d002a354a0bcc003078905c6171859d0ef6041a0b4d351215d058e2f2815b8bc644220abc0792671052e7fc8c930fd23fda008d04f029e3fd2000c8990022055c000413d802a003c6134139852a08b208cc3ed238e413a000c0010232048e37883c482330ea4000410b841e1852082c0d3078903e601a83bb092e2242000c001211e000489140e18aea0fe45d540c78412088411182910e51022e00e857510bd0006000854100024822033c1db22d10006063800107ca004492680e1249619444bc8607011603e400e80670203176c853828309362d542fb87dd101e1e643534067803a1a0c3608ba9213e0a0c24d8b550fba1eec4078067090a1dc41be8ef70a6a13440df40f98ca22f7c703408b80ba19445ef85f90ba600d437784971c0e007407c85db011619e413e87bf24a2224c10482a5020235e2045c035092e01747f586b901160bb423f873d15d232e46028efa81171ae401a84970dde017432885f914d21b7429986950a5622740eb938d0ed2022c6bc40f9803a194401a84970dde174c02e85f901f219e413e87bf24a2224c10482a51aea04061dd869b05ee074207ccfeb0d7203e4176847f0ed207540a58187031103e635c8035092e1bbc02e86510bf229a436e85330d2a14ac44e81d7271a1da46ba808b87e2022a070c0010789031e00083e500221b0406380e124961b044bc80f9016f381c939801d00ba083c05b80e385061efa070cf571f622e8c5cf90852112083c14180f9207e126c43240c7a49a492c32e86c112f203e47039273016f007402e820f238e14541fb80d90e52448415291270d5a14cc16f80b70bb63a043ae8d78816f)) (q (ReplayFast.packedGroup 6 0x27c05891b3003e01640d3816b000a1c8c3ca87490fa202ac49f83f907ee34d2055cd2b01563d3a058c09f003e01641b68f491ed61d8c0028749236634bc20086be813f01646378c7318f21d8c12383f7048624fc07e802518b1020e0f7808500b20db404191b3003e01640d38723013e02c400f80590e46027c7a88723127e49541fc82628163007c02c81a70e4608d421c814102fa098c92a409f9e92150c7b74083810a0db46378c7318fa126c98291b3183d015e006807f03de021404180570a0e027a054c3ed1d49027e9aa8059034e027c00f88050bda361c1f68da2813f30bc65587c3198d015e042836d2366015a04cc3b5092e1eb41a7405780b2069c02b801f0f6a17b46d44093a0ae36241cc90c080af013c02b4083846a01640f580870042013c266813b054a033433682df01264d540418061030214cc8e78487003e450465291c71989020e0418cc28127016402b87b525c900f602c88050f2a08d4151886f007902363da90b680ff000c00681eb0112049403f86df003e01640468f811eda1dd469b800b0e461cbc39387d10f2a1ce42ee80ab057a3e42046c775046a3da421c8141069101fe03f800f008101fe020801f00fe4d543ba804f010617b46c3408380b220143ca837b05461b2203fc0590f6a1dd403f804f219d01fe02c87b50546013c6c44077809e331a038c04f19850106027930c804301dc0ec400d801a1504095800d804249e44bc836d168e00340208031236633b40498dd701d601c4325811101fa04d2038cdd3000637641918de080832d1c0018093004602141b680932366069c036862b0c6a0bfc118820900824c240338f510c2e34da033c01f00b61c9c3a98a65087214cc1204041834e1b046398c1f18de31ec02d83f90be21f243e687490f661fd489f808312a2035c63e849126aa31e2006c0f7001a377c5a380030126008c04280f7040a00340468f6d18f6016c00f872312c21f743dd8f8912a24d547c7402f870e31ca010c02f004207bc9258041009e398a020c08506da032c03f804f1bd900be049802f00061804010808500820914033804f1b6e38ac7118c3f1c4a127c8ab81e1096e371c06e877915cd019e300824506da013c0338c511d2228ac3da4067a61a0db403f4041804200bc042804100ce013c6db40678006013c61f8e0b1c4622847124041805e0084020804f0502489a02bc00300ce3292020c08500ae0db4020807100ff28ac33b4071800601c40a78cc080e32ff42088ca680cf33049088cc880af015c02986770006013c0548bfd1981015e0298057003e08142ca4057813e3142017cb470126008403882050c0200bc7368e09207e328c0b580570162359202bc16b0f3e09a4152904703b210e41188140805f008430086c100ae01fc436802f21022e7c5d18d71093a018c28685e6805f01fc02b8071040a1804017805b0132019c031834700c618046598cbb093a10a43dd876f06fa0ae465b40678502309c6b9849d00ce144c68d40998c0201c402b807f005e081432e829f098e0262017ce19187a33d401780b180c6179a04cc4a10502180402d809900c6208400f844b018a32e204ccc270512019c68d407f80ae01c41028e791b6a342c627805b003e1c9c3e584dd1cfe0e14740405780e201fc43680571c2e32c4058867680af0a04102805707f218d4104883f222e035470c407f9cf236d4627810d1cf901c6300809900fe13bc27480cf1ae6342c0388d6480ff026403f8e6d1c1240fc6b2828105d60cbc949844b208e10e4429407f80fe026443680c1181e0a043158635047608243c8878923ce032417581e72512075a064c62b0c9635c46b981350ede071481a8d768183058414f8d7b212a131c1978c0b10a90266049809880e301c4388409990da01cc03f80c10c9602647368e09207e0a0431586350476112c8238135087207141389035084e41141fd89ae8133192c03986010c5618d417f8209026a071418486f30dc60e0c299856703ae076c4ce878922424dbc84080991cf103067419049211242541fc92c3107d01fe32e829f0126197443684c700fe36d47048e1709460cbc67a83f92586444a03fc28310da1974263807f018240fc6b88e7909460cba060c44b01820cbc6b98d0b1aca35e424e80c5887226ca060c85310aa10e47409047093a424a03fc86d0cba131c141807f210240fc73c844b181626cc5d18b9f00a600541418b5502ae16943ee87bb0d0600943b8851d06fa0ffc0b3407f850600545aa87d100da18ac31a82ff047608243d482a503ae079c18e817f0a664dbc7034021832a0084064807f0182022406280db09d219bc6a640db809e3f247e182450bb63f1a062d16b00a203142748cef0f6a3082062c0cb001e0312065c04f190d03260108195002a01fc060916b00a20224062804f019237b43378df6819303243379262819300546438fc91f86007c0688b0303c20cfa062c28322d6014498387b51be2115c0f08dc116d20a940eb938d03d2262c0aa8164818301fc92540b180a6040a03fcb4700430654010807f04fe0654010807f1f4a37ac7d98d43016232140608061031e03147d8855523b605ec2cd8332818b3214060801d02d61e243cf934b0191030600f801d09d23ec402d816b0e461e243cf87dd13c609f4202855d02aa0b7c06081288163) (ReplayFast.packedGroup 6 0x43146658531001e078409887b504fa08bc74990d7041a083c6c690cd012a416c04c80b0807f07bc016800d046a021402c81eb009e0084152860f25b900ce4cd84e90fce23d407884fd0816050c026402d806600b401f802d009e38a201fc04f24dd00b601f80491bea00c462280031c6213a467f860306e600b41b68e3716ea144471f80df016501260d0926a807f01246fa8e130fce051c220803f16e90126368926b0fce051c22085e125d600fe35e814915da03ea019c1ef0006017c0f78085007e00cc0248057009e0172022c01f008901761b6801f003a42fc1da81e1236601146c34057810a01da024c04f20a900ce0248071009e015c1b691b30065015e027801f2422007404384cd06da01cc0298727000a473c39c87430a66043c2ed809301fa13dc3248fc300da0ccc58f81830b0e42f2024c04f09510116029808c807b007c01e404384620c7a020c4e91b3500fe0f78043007e02140208045009e0214020804900a6361c18190c680931ed486390cf029a00a2022c04f008a014c93e8303006501161b687b50052176c85e93112181010e0f7836d0086011402491b3009e361a024c00f00a60854921822f07f642fa022c36d009e01148d9804f00650116007837300a6490c3da81310bb60fc491c8e8b01364302021c08500ee0214038403d826e01240a3401186da17ec2ea840d013a0d0416283be801b00340088f3e801b00340088540801b0044399804326aa004402b800d00b2000c01e901f203a3fd4107929d2022408411a8639126e10042748d58807b010c9aa801100ae003402c803d07a600ac0b7804501fa1f3c4af88630f120fb43dd814b204e327476e8af90a620ed40f08c4d092e09f41a787ad1cd50116819929d059500f69aa836d0d824bd402e901b202a3fe4193801d206200f402284e910863b7201ed03106da32748d9803c80bb4bd402c805d0056325c7f9816f003e4cd202ec20f01120114274818700ba10947698d170802024476d405d80b23b7c012805c8113083c02c816f01fa1f3c4d2805da66a3fea02bc00d03d6000c044804300424d54008866f00ae017415d9275041e022c64d8edb2052003c212408b80b2176c76f8e1b193d017693a824705aa40e202bd015202e325c11a82992025010e1b68011001a010c02b805d1bfa4a743e18e0319e217e45a7918516e101761e9802b1872003c02e8e0116e2212435e8e0303761fa40ee91350f9e001202bc01100ae11b2040d01d00064a1a02bc0430022003404080570d7a010c1e9802b001a00440dd81dd0f9e212428383d300561b14335895f0f120fb40e5902703c23272040c3d3005605bc2838081003e218c2f687dd0f76223c6a9408187a600ac64987c31845015e0218011001a141c02b407f87a600ac960405787a600ac36280470bba32841c08d62808f1b1464d83811ab5010e0018011001a010c80884170ca2273c2de8ed9008e3fd400e8057049e000c6ff8025204208d42128367041235640e18a1115b2105421084e50d5e189202bc5d9139d011e00190211bfe07ac04484e9007a3262021c0110e6600440068043108200ac80b8c97003e178480c88491fe6007402388630bb61f743dd89512055011e64f9037003e495a021c00d00b20044021802b202e325c02b90148087010c4e781250bb1010e97a8011808600444bc404380222ce40218047002227148474043802201fc05581ef001a0044023924d00fe020402c80432366381c1e280c7011600d41dd81890f8e232c920408b878a173c22581eb0202427c84e86ab050608d4427829b10a5010e03085f908fa016404585d3006a125c703809f01f2010c1f8932d049a0d8c2d985b926da130a04fc4390d5602c465c408b80b2457c00f880510c61c9c3ca879f101a381c1e287dd0fa21d4c0ba86510d4e429a040c6c1016d01fe3ba804783de0044006807f0182011c6b983711ae2022c1a28104808f003400880c100fe07bc023924d041a02041b887ff0189020682080e92125011e106808300b2027c3f587290e9a4c8402383f901c20204052895e813f40fc84290830802421c048c059046a11da03fc00d03de0044060807f26b5022e6b2808300b211246bb82471afa1ca499a82bb004a346a03fc20d00fe192c04180590f7e09f404585f90ba600d437786790a521ca450382a50d2a0cb4048408b80b20834041807f0f7e0a0413e865d0d82027c06480cb0bda1ca401280470116036424b8e7f130e3be2023c04705763b8a065ccb701b2328a064d03f01b2421203fc0c51af6359414180831aea01fc2ee87990faa35f432883050d4d031604180590bda0094106808305861ca484f8efd0bba0aec85640c183de004400680c126b60dac00a85ed004a083400a80590ffe1ca406285db0d4a420c23c909a818b421c8528efb048e0aec85440c1801a00440608d75002200343fe80c1841a005402c80e3182102c600f84f081570074703409f80b220143c484490fca35d482192d92135023606889828107007400a8d6480ff35d46b2849b0bed015e4028235041e2022008c01103de2cb40279270805b384c9088e408023000c00681eb00b201fc0f7808500ae00b400880231982033400f808326aa4cd48594083800607ac01680851982008c02c808c80af003403f81ef010a0db402b808326aa))) (q (q (ReplayFast.packedGroup 6 0xde8638cc7018600d2017c49b096100b602c85a4805731547478e75086a0d6a011c027219e41dc8738ce3086a082a00fc5e30005005e1b7907d064e02f2006c5df19ae41ac923804080172cf4001c01712f2005c79f85070146007c0018017001a00ac0f78023006e00b40178d371eda002c183402d9b9e00b46eb402f807600bc00585390c66349a01dd2fb073d00de6398c6b005b03ac0b6402b803e005c015814f01d614e45a381a7005a1fb467682851ba500b60758c1f050a31ba015c01726121b7c596803d2501007e00b800d1bca34f46408f9300a6002c00f872f0f2a00ac79a8235028203fc21784391f1a0e8c1d38f710a42071a015c0530016007c39187d1007a3dc42f88b471ea90066171871d2335005e015854100562ce4015802d001a006401d886d009200fc02689c5002e011c00a804f0106350c0cd8d7b0bba187c6be80371aed011e4e28fb905c603d46ba8721004a17740238d1a802f271499980f5002d013643689c5009a01540b88fb880ab018c999404d9cc203d468540378ca600da024d08d1f6203d44e28d70807700641b8802b007646cc09e403b801a00ac01680190076015402480570fb200ac00c803b001a00b4024804d00aa015c7dc816b101a007c02d80f314ca17842998fbd02a2194c7dd84930506162424b86c680af00340158019007601541b88c85069646cc61340559f7e32fc007801f06e2015a026c049009a017c7308c4f001e007c0798e80809b3efc8468cbf1d0e0164007801f05020cdc88b8d7f009a0b7c0f6806100ce42aa026d31b2155011e0b98d7c807700641b8802b009a46cc01d813d008e016c00f87b5168e01548238d79214e193443f405580b6007c39187d114ca14cc0a88d7b0be24122023c13d184e016c5a38ca3197217c43e885e10e4632f4012817318bd00ee8af805b001e04c46044019803200ac8474019807e0154015802d008e006402e805905c603d492685390e1200ec6bc8069031e298488887cb03e601c48934069803a00ac3ba8e6c807714e417180730076063c530872522221f2c25280af25f900ee29c806105c639f43ba803b0e4a17740048e83004a02ec74285c90b9e392424b806880e703d4685872508be009405d8d7d1a36125c0a992bd057606e42d7407187e229ba02ec0470056492a00cc01900b20b8c4eb40199f623ed402d85a5004a14e459a8b31050200645aa85dd0fba1f4428791c107be142c24c8431027d015e2f691b31afd015602b800d005600b4023804900aa32cc3ec8fb280ab015c006802b005a011c02480550a72016c8af801f02d64bec39187950f3e209c5d98fb90fba1f44252919b05c647041ee818513bd015e006802b005a011c02b80491d0e32fc7df805d215501ae37c862680bb003c02d801f0e461f440b58795259a0a8c1bd83f114de35fa024d08d196201247d8405780ae017c02e4063846a041a02fc05b003204c40b88c8480bb016c33b8cbe80af00648468cb11f62007c02c869c809f00546ba4047807e00ac0168047009e015c847924d00be007402e8b47208d01762ed805c80bf14e402d8c0f00be10e436689ab0fa2125c1cb8b5480bf018c19785cd00be3bec0a9806b04362fec0cc405f80b6009499087230f121e7c3ee89e3031e296c8e040578056423c0158057002a4d6a02bc02b005a011c027924d007e015c73e909d0a72016c21c86cd098226ac3e8849716aa09f408a81531ded01765a3904280af14e402d802b0bb635e47408b47208e0d349b784970fa21c8c5aa802504fa261c77d404f8056013c02ac00f22bd013e006802b008e305c0268057211e016c015853922be007c0b592fb0e46473c8a98e8117662edc3ee87d1086210dc02a804f090a0f7485282830a1615841fb919080af423c09e805b0a72457c00f92fb0e4635e43ee87d1050e47049b783dd214a125c169904680ab018c10c821f0855013e3cf8789039e09ac10482df042e10aa026c02d00564932023c02d005600fc036924d211e14e48d8912122821b3451f916b208d00fe006802b182d00ee141871b228a127c736403385c6083c4ef402d89d200b4015800d0066428c07a8d7480670034015802d182a03d43fe4031a57a123a016c02b005a48147dc402da40a4cca015c02d0e66141c018803f03d600b4001800d00660dcc420802b008e40748088097076a3262019c003006600ac3628047203a356464c80d1003e00ea023c059009a011a01dc20d0fca1e0c3c28737222200ec507823103aa464c076826104b2225a026c01f00561b1402c93032026355c106822e808f00ac3628c971846083403f872919420aec3e785ec80670dfc12780110cd600cc94c86c500b208bc023403380664bd2018c031005a1cca018c031000600b40404031805a00fc018802b005a013c64f800f0099013e0159297001e176c97d9012809b01341839016809b00ac64f403189d201340189268809b4a64933803d24d100fe006902f005b0034016803f009a013c938805700aa017202bc057003a0d2c02ec4e919fe176c67d4057849e0b8c0f5805700420a94356869309d209740088cf280af2dd401986d0809b00fc0068e451c79012600f800f00b220140d4403f805a00340f7804905c6016401f800f003e2014096403f809e07bc01f8085198d01260428059009e) (ReplayFast.packedGroup 6 0x1e243cf8b450f762d2c13e8037000e01e421a803505a100de02191470bc6439c01ac0270e460e4c354402f806607bc00f800d00060e3c01a802f00a2016c10c903500560a440ab402f8bfa009c8b98723168a1eec13e8281006e001e9888649000e0864017821d00d500de2f185e51d5100d601981ef003e000c013800d006a45044af917300a2086481a802b00620a440ae88451392099a01ac7890f3e2d145a5828122c500ce00b917f000500be148802b83ae205c0ec401f8076007c001801703de48cc436802f0066009c8b98723266a1e243cf87d11696278c14080350aca3f2425a802a806b1594731403380b2016c02989c51a8900be1de802d10da009c8b987890f3e177c5a589e320a20a0421a915307da397c29981511f5d00b64e2887a8057177c3c4879f13c609f47e193350bda3a341c58d848047016402d921e803f000c89181ef0006007c02d9220803f000c0f78027002e1c8c3e89221086a22341c9917e802f00ec0018b3d0006012400b82cf0402469a00bc003167a000c00b912306d646cc00f85d5004e178c1b585df044a366c0698b470bda00ba00fc36b2366016c01387230fa210d42f185df07b643c41fd8d9a8033014c6c3401780060494910400d8006005c006801d001e453200bc36b001a003c00a80030bc646cc617400d8076002c00f8003002e003400c802700b6257c3cf87890e4610d41e985e322a614cc0a886710055006621a805b004e0b9c3fb400d803e005c001800d004e0164167802322e61e7c00c805922e61e2401388630f760b3c01185810bc600dc40a8e8e804719341b8822b0aa217440a885fb00de07040f5802710c6178c3dd82f90082460200bc003003e008c00b8033005a009c2f1872521d500ce001801f0046005c016843500b2009c32e886322e64e4c16e87bb07e214cc01a8033007200f46678be717c6417c1d883f3096201d41e3403d87a6046201cc02703f500ce0138059086a4e4c1f882dd0a6600d44ff8e9500b245cc3c4881523bd00b6019802710c6179421a82dd0a7214d49c983f10fba178c02c865d005a0e4c01e8b9b20fe2e5c65780391de201ec1ca8463090500f64ff8eaa8067009c02c843527260fc416e8533006a00b4019403594d20eec16f8e048067178c02c8027006610d49c988630726179416e85350ff61f748b9865d006a00e401e82dd0a6a4e4c1f685ed170641d4774807b03160e54241403d87da32a201cc4d9025e272423183c6806b1c5c3898369170d00ce013843527260fc402c9173108e27fc05440178046000c00f8045002e009c02c886322e61e2401a879f0bc600cc8a185d30f760dbc2fd83270bca41948778cd501ea0b8c258826b1b2a285c24b827d07163a5a019d0eb0066438a01ac7bb007200d424b803d209e12c4660403d8ba60dbc2aa91db01a60c2a01cc7bb0072413c8598cc10c36083c40a84b11b02445c4438e888073192c3fd8555250a17fc1f885df009a436a00bc05922e61e7c013803d002e006600c932e802f00f42f1805922e61e7c3ca8789004e218c32e836f007e174c2fd8327003201bc2f2836f002e33ac01c91b31b6100fe01f910720e603d417181931642368c443826a807b178c02c91730f3e009c43187bb0fba192c01e86070ba61bbc01a85f9092e12142998a6910160b7c135827d0cf214a40238037806e4152023c06f163a089a01ec5e300b245cc3ca8789004e218c3dd8047007e414c662830d076212c41f88497093a3a3401e8d850716103c13e8bb8808f192c3fd806f0aaa476c94285ff14da0fc4023404d841e042c40889de808f0e3c22785990db61b9c0859073061a337a022c0030046007c2f1805922e601142f188470bbe011c1ac9222808f0e3c2f2807902d2019407a8daa808b1e243ca803f008a431c88380f509d2368a022c66f218d00fe107877e8047000c0068023079100be013805b086a454c29c86908047000c0119123004e016c21a85e322a614e40724023886a009c02d870f0ea218ac11880b9033a0bfc036936122a50036001922100060f2400f80030bca178c2ef860306de197487c8327023a00340bb401f8016000c00f8201234e000a00fc003005e007c0228053004607bc4e28d86805f07bc00f90ce8047002c00181ef007e009c017804700b6178c011402fa28e450c2f19055005e331a01fc03f00b2000c01381ef22e61e7c02682832266445c2f182e3041e177c10090c506d6431c2ea80d300f1013601f8003004e01648b981ef228e10d42ef82dd009a437c29c90fe809b0dac2f185e50bbe0fb40bb910301a643f201fc03f0006009c023804983de4884001404792be47ba01fc36b2366000c0f7803f008e009c8a384350bbe459c2f2804902b60134118831f1b3901365748f148093178c26c82a12215011e0138cc919a633a402d84350fe100fe1b58745007e09940b14043887610d4867403f804e00fc8648fe11b4a10d4021862a807f00fc92183fb228d01168b991ee80830ec42a884b10b42125c1f88360805f0ec414185b5005e126c05381cd13b207843dd87b7099e1d5c39f91330552206201cc3b1004e014c0688045000a1c8c18681df0e861ef48f583f100720fac21780b502820e741958120807f178c6d4403d800a1d243a180d1041a484c03e83f5007100ee001801f240d)) (q (ReplayFast.packedGroup 5 0x5c7de80050059005e0018007003a07bc01386f1002e42a484587af0a9e42ba00bc0250de20dcc1b681fd065e005c02d9319261636c200bc02521b2362c0298016805b00347674005804a0db43788fcb00b64c642fa80051fde24fc89f87b307ee25447f187ff1fd900ae37892c680531bc484540278de2067c099401b86ae001c0f780030036000c0cf825680371a0c1e28683003a0dcc0fe811300b6178400d400fa312003c38f40238d06390a010c655002b0ad400a401f8f3a4c4a00cd10526aa4422003c0070752000a00acb2704f6003e13e82df0031001e00381230005001e00186f1024e001c00186f1001e0054006801f0de208a200ac0030de2003c00a801f0451001e00380030de22dd200fc0ef078223d427482b68033078c88d82310fe5002e7df90ab211a3c0402c8235004a4924387895f06ce1f443a8879504a235fa003c011078a000c378800b000e007c0938e43001a00840068018803f049c72180150016001c00f8021804204cc0128023002e4432011c025002e0b92010c05b00a621aa00fc00b000e005400cc5e100324c4c00dc025002e047a00cc05b0eea006200bd303005100560cf80028017001c005812700231bc4001400d8006006c3d182b31226146c04781f90ec9002e00186f10016390c00186f103d600340089312801b00340014011849e00440f580030de213a408d802501de008400a85ed03490056152802500b21cbc3ca806f040e0b7c139863b0d3218346d1400b80061bc400592e6801b006c30e82da801706ac001400783de001c00187b1024d001e00380030f620f12003c00700061e743d8800b256a19645ef8059004a1dd4166860d1b31002e959865917be0164012876b0eea0b34306827d01de115c61640078006001c12285d7031a180412d8fcd00420a94001879d0f62002c7e18ec71fba3994645805b13e5002e00187b126b1001e001865917be1ec4003828d000619645ef87b126b2001e32c82fb0c022dac49e82b10dca0c6c39640038006001c551400980b60022003c0070006003400380030eea002a006c01d22fd002e00a91f6800f002c01d800703de000c00b800d2442177c2f1837123661cd46cd400d804e00b48b987890f3e452421a91530a66178c5a591af20ee054473a4009886a00d2003c03303de000c003802300124882003c03303de007c0068003000e00ba004c4350bbe178c01a90dc800f0e3c225800700a2016c10c9035001200ac0188291054a141401c803710ba10ec05080ad003220e4428818f04de056415f4039871e141485c90b51e0610ec26f885c806f136426b8f08800f17f401391730e46) (q (ReplayFast.packedGroup 4 0x1bc400290e10046001600186f116ea001c00e800500120044002838f03de055a002c0030de2000c005802b0006001c0058013000a003c00a81eb000600343278277056604ca006c05b003a005c433800d1e45005e0068f20802b016c00e80250042007400a90af0f5e42a200ac025003a016c387875126421e5492487d10f864c6488680151b61003e00186f10006001c0058013000a007c32c805b003a009430682cd002e007415a800e802f009402d870f0ea24c843ca92490fa2005c85480151af9005e012805b0e1e1d44990879524921eec3e887dd12a20ddc00c8015804a0942009c00b000e07bc00e8003000a0164009802906da1bc478482b30e5208348d98d8a8027004c32a80148027009400e85ed002500560128059003a0b3400a8013a116141c6c5400b8bca005c341800703de006c013800b078a005c0038013001a007405f836d0bc246cc691401386da07bc02c8007003a000c02582b30bc21ca4106802c80170164341801d0236009496f8013001614e40ab4013803a00942f0868306da17b401693192366004a016d1b31b0d009e00d80070006009c341801e804f19643608059003a009426d824b25be1784418860d0a66125c24e810905fa1dac201886904fa484c6d440178bca07ac002c00703de0074001801b0de2) (ReplayFast.packedGroup 0 0x100061bc41e88003000a0b241d28003000a0b240bc40058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31171 : (runProg 6 (evenMask 217) (s31171,get4 s31171 0) p31171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h73 h77 h82 h83 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s31171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,Z7697,(R u1 Z3 1)⟩,⟨(R Z1090 u81 81),Z5815,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1943,(R Z6672 u116 116),Z1943,Z1943⟩,⟨(R u113 Z2725 113),(R Z7122 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z270,Z4767,Z7769,Z270⟩,⟨Z1315,Z6074,Z1315,Z1315⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6805 u82 82),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2998,(R Z7261 u119 119),Z2998,Z2998⟩⟩,⟨⟨(R Z480 u9 9),Z5166,(R Z7842 u116 116),(R Z480 u9 9)⟩,⟨Z1514,(R Z6280 u119 119),Z1514,Z1514⟩,⟨Z2237,Z6898,Z2237,Z2237⟩,⟨Z3210,Z7369,Z3210,Z3210⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5520,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1750,(R Z6548 u116 116),Z1750,Z1750⟩,⟨(R u48 Z2405 48),Z7009,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3488,(R (R (R Z7553 u82 82) u116 116) u119 119),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R Z7714 u119 119),(R u1 Z90 1)⟩,⟨Z1137,Z5865,Z1137,Z1137⟩,⟨Z1970,Z6719,Z1970,Z1970⟩,⟨Z2782,Z7143,Z2782,Z2782⟩⟩,⟨⟨Z304,Z4853,(R Z7785 u116 116),Z304⟩,⟨(R Z1358 u82 82),Z6122,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2156,Z6837,Z2156,Z2156⟩,⟨(R Z3049 u115 115),(R Z7281 u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z519,Z5286,Z519,Z519⟩,⟨(R u32 Z1573 32),(R (R Z6388 u82 82) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),(R Z6926 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3317,Z7395,Z3317,Z3317⟩⟩,⟨⟨Z742,Z5584,Z742,Z742⟩,⟨(R Z1812 u115 115),Z6570,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2462 48),(R Z7026 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3561,(R Z7639 u119 119),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z185,Z4164,Z7734,Z185⟩,⟨(R Z1198 u119 119),Z5958,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2014,(R Z6742 u116 116),Z2014,Z2014⟩,⟨Z2866,(R Z7167 u119 119),Z2866,Z2866⟩⟩,⟨⟨Z342,Z4924,(R Z7805 u116 116),Z342⟩,⟨(R u32 Z1420 32),Z6160,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2183,Z6856,Z2183,Z2183⟩,⟨Z3105,Z7334,Z3105,Z3105⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5389,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1608 96),(R Z6472 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2329,Z6972,Z2329,Z2329⟩,⟨Z3341,(R (R Z7518 u82 82) u119 119),Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5652,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1848,Z6598,Z1848,Z1848⟩,⟨(R u112 Z2485 112),Z7056,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3653,Z7660,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4688,(R Z7750 u119 119),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u96 Z1245 96),Z6020,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z6772,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,Z7229,Z2959,Z2959⟩⟩,⟨⟨Z380,Z5053,(R Z7821 u116 116),Z380⟩,⟨Z1477,Z6208,Z1477,Z1477⟩,⟨Z2214,Z6876,Z2214,Z2214⟩,⟨Z3155,Z7352,Z3155,Z3155⟩⟩,⟨⟨Z616,Z5437,Z616,Z616⟩,⟨(R u96 Z1654 96),Z6506,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2359 48),Z6989,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3417,(R Z7536 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z1005,Z5750,Z1005,Z1005⟩,⟨Z1899,(R Z6632 u116 116),Z1899,Z1899⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7092 u82 82),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3710,Z7679,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3842,(R Z7701 u119 119),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1095,Z5836,Z1095,Z1095⟩,⟨Z1954,Z6688,Z1954,Z1954⟩,⟨Z2748,Z7128,Z2748,Z2748⟩⟩,⟨⟨Z277,Z4779,Z7773,Z277⟩,⟨Z1327,Z6082,Z1327,Z1327⟩,⟨Z2110,Z6822,Z2110,Z2110⟩,⟨Z3009,Z7265,Z3009,Z3009⟩⟩,⟨⟨Z497,Z5192,(R Z7849 u119 119),Z497⟩,⟨(R u32 Z1533 32),(R Z6354 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2241,Z6907,Z2241,Z2241⟩,⟨Z3250,Z7375,Z3250,Z3250⟩⟩,⟨⟨(R Z694 u13 13),Z5564,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R Z1761 u66 66),Z6552,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2410 48),Z7013,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3495,(R (R Z7557 u82 82) u119 119),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3872,(R (R Z7719 u116 116) u119 119),(R u1 Z103 1)⟩,⟨(R Z1144 u82 82),Z5870,(R Z1144 u82 82),(R Z1144 u82 82)⟩,⟨Z1974,Z6724,Z1974,Z1974⟩,⟨Z2786,(R Z7148 u119 119),Z2786,Z2786⟩⟩,⟨⟨Z309,Z4878,(R Z7792 u119 119),Z309⟩,⟨(R Z1385 u19 19),Z6131,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2164,Z6843,Z2164,Z2164⟩,⟨Z3054,(R Z7288 u119 119),Z3054,Z3054⟩⟩,⟨⟨Z531,Z5311,Z531,Z531⟩,⟨(R u32 Z1579 32),(R Z6400 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2280 112),(R Z6948 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3322,(R Z7503 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R Z748 u13 13),Z5610,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1818,(R Z6577 u116 116),Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R Z7031 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3614,(R Z7646 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4308,Z7738,(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1215 32),Z5986,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,Z6748,Z2025,Z2025⟩,⟨(R u113 Z2921 113),Z7179,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4932,Z7809,(R Z349 u67 67)⟩,⟨(R u32 Z1432 32),(R Z6178 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2187,Z6860,Z2187,Z2187⟩,⟨Z3121,Z7338,Z3121,Z3121⟩⟩,⟨⟨Z568,Z5410,Z568,Z568⟩,⟨(R u32 Z1642 32),(R Z6478 u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u77 Z2334 77),(R Z6976 u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3372,(R Z7523 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R Z904 u17 17),Z5700,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1859,(R Z6606 u116 116),Z1859,Z1859⟩,⟨(R u113 Z2509 113),(R Z7062 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3661,Z7664,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4732,(R Z7754 u116 116),(R u65 Z232 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6032,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6778,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7239,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z392,Z5064,(R Z7828 u119 119),Z392⟩,⟨(R u77 Z1500 77),Z6216,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨Z2225,Z6882,Z2225,Z2225⟩,⟨Z3181,Z7357,Z3181,Z3181⟩⟩,⟨⟨(R u77 Z648 77),Z5473,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1658 96),Z6516,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2364 48),Z6994,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3432,(R (R Z7540 u82 82) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5765,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1919,Z6636,Z1919,Z1919⟩,⟨(R u51 Z2634 51),Z7108,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3758,(R Z7683 u119 119),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,Z7705,(R u1 Z39 1)⟩,⟨Z1103,Z5851,Z1103,Z1103⟩,⟨Z1958,(R Z6700 u119 119),Z1958,Z1958⟩,⟨(R (R Z2756 u50 50) u53 53),Z7132,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z289,Z4805,Z7777,Z289⟩,⟨Z1340,Z6090,Z1340,Z1340⟩,⟨(R Z2133 u73 73),Z6826,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u51 Z3019 51),Z7269,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5230,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1547 96),(R Z6366 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2249 48),(R Z6913 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7382,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 Z703 77),Z5571,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1770,Z6560,Z1770,Z1770⟩,⟨(R u112 Z2431 112),Z7017,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3521,(R (R Z7562 u82 82) u119 119),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3878,(R Z7723 u119 119),Z158⟩,⟨Z1148,Z5879,Z1148,Z1148⟩,⟨Z1981,Z6728,Z1981,Z1981⟩,⟨Z2796,(R Z7154 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z320,Z4897,(R Z7797 u116 116),Z320⟩,⟨(R u83 Z1397 83),Z6142,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2170,Z6848,Z2170,Z2170⟩,⟨Z3075,(R Z7311 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R Z536 u9 9),Z5363,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1600 96),Z6457,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),(R Z6952 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3326,(R (R Z7508 u82 82) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u77 Z764 77),Z5624,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1822,Z6584,Z1822,Z1822⟩,⟨(R u112 Z2477 112),Z7036,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3620,Z7652,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z4400,(R Z7742 u116 116),Z194⟩,⟨(R u96 Z1229 96),Z5996,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2029 u119 119),Z6756,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2930 113),(R Z7203 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z354,Z4961,(R Z7813 u119 119),Z354⟩,⟨(R u96 Z1446 96),Z6192,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2193,(R Z6865 u119 119),Z2193,Z2193⟩,⟨Z3139,Z7342,Z3139,Z3139⟩⟩,⟨⟨Z591,Z5417,Z591,Z591⟩,⟨(R u96 Z1646 96),Z6486,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u77 Z2339 77),Z6981,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3384,(R (R Z7527 u82 82) u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u83 Z967 83),Z5714,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R Z1870 u116 116),(R Z6614 u119 119),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7084 u82 82),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3670,(R Z7669 u119 119),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4742,(R Z7758 u116 116),(R u65 Z239 65)⟩,⟨Z1284,(R Z6046 u82 82),Z1284,Z1284⟩,⟨(R u112 Z2067 112),(R Z6797 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2989,Z7250,Z2989,Z2989⟩⟩,⟨⟨Z403,Z5089,(R (R Z7833 u116 116) u119 119),Z403⟩,⟨(R u77 Z1504 77),Z6228,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2229,Z6890,Z2229,Z2229⟩,⟨Z3190,Z7361,Z3190,Z3190⟩⟩,⟨⟨(R u77 Z658 77),Z5482,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6532,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2378 112),Z7001,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3437,(R Z7545 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5782,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1924,Z6644,Z1924,Z1924⟩,⟨Z2645,(R Z7112 u116 116),Z2645,Z2645⟩,⟨Z3763,Z7688,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3862,Z7710,(R u1 Z43 1)⟩,⟨Z1125,Z5861,Z1125,Z1125⟩,⟨Z1963,Z6713,Z1963,Z1963⟩,⟨Z2770,Z7138,Z2770,Z2770⟩⟩,⟨⟨(R Z296 u66 66),Z4812,Z7781,(R Z296 u66 66)⟩,⟨(R Z1354 u82 82),Z6100,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2143,Z6832,Z2143,Z2143⟩,⟨Z3041,Z7277,Z3041,Z3041⟩⟩,⟨⟨(R Z511 u66 66),Z5245,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1557 96),(R (R Z6380 u82 82) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2259 48),Z6922,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7387 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z714,Z5579,Z714,Z714⟩,⟨(R u51 Z1775 51),Z6566,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2435 112),(R Z7022 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3553,Z7634,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z163,Z4028,(R Z7728 u119 119),Z163⟩,⟨(R u83 Z1180 83),Z5926,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1993,Z6737,Z1993,Z1993⟩,⟨Z2841,(R Z7160 u116 116),Z2841,Z2841⟩⟩,⟨⟨Z326,Z4906,Z7801,Z326⟩,⟨(R u83 Z1404 83),Z6152,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2177,(R Z6852 u119 119),Z2177,Z2177⟩,⟨Z3082,(R Z7318 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z548,Z5371,Z548,Z548⟩,⟨(R u96 Z1604 96),Z6464,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2312,(R Z6956 u82 82),Z2312,Z2312⟩,⟨Z3333,(R Z7513 u82 82),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5645,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1843,(R Z6588 u119 119),Z1843,Z1843⟩,⟨(R u112 Z2481 112),(R Z7047 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3639,(R Z7656 u119 119),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4584,Z7746,(R u1 Z206 1)⟩,⟨(R u96 Z1238 96),(R Z6008 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),(R Z6765 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2937 113),(R (R Z7209 u82 82) u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z360,Z5030,Z7817,Z360⟩,⟨(R u96 Z1456 96),Z6200,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,(R Z6871 u116 116),Z2204,Z2204⟩,⟨Z3150,Z7346,Z3150,Z3150⟩⟩,⟨⟨Z605,Z5429,Z605,Z605⟩,⟨(R u96 Z1650 96),Z6496,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2348,Z6985,Z2348,Z2348⟩,⟨Z3395,(R Z7532 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5744,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1893 u33 33),Z6622,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R Z2574 u82 82) u116 116),(R Z7088 u82 82),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3703,(R (R Z7674 u116 116) u119 119),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z263,Z4751,(R Z7764 u119 119),Z263⟩,⟨(R (R Z1305 u73 73) u81 81),Z6058,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),(R Z6801 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2994,Z7257,Z2994,Z2994⟩⟩,⟨⟨Z471,Z5107,(R (R Z7838 u116 116) u119 119),Z471⟩,⟨(R u77 Z1509 77),(R Z6270 u116 116),(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨Z2233,Z6894,Z2233,Z2233⟩,⟨Z3202,Z7365,Z3202,Z3202⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5505,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6540,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),(R Z7005 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,(R Z7549 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z1071,Z5792,Z1071,Z1071⟩,⟨Z1931,(R (R Z6658 u116 116) u119 119),Z1931,Z1931⟩,⟨(R u113 Z2712 113),Z7116,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3816,Z7692,Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,Z7698,(R u1 Z4 1)⟩,⟨(R Z1091 u81 81),Z5816,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1950,(R Z6676 u119 119),Z1950,Z1950⟩,⟨(R u113 Z2726 113),Z7123,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z272,Z4769,(R Z7770 u116 116),Z272⟩,⟨Z1316,Z6076,Z1316,Z1316⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6819,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2999,Z7262,Z2999,Z2999⟩⟩,⟨⟨(R Z481 u9 9),Z5178,(R Z7843 u119 119),(R Z481 u9 9)⟩,⟨(R u32 Z1523 32),Z6284,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2238,Z6899,Z2238,Z2238⟩,⟨Z3222,Z7370,Z3222,Z3222⟩⟩,⟨⟨Z671,Z5536,Z671,Z671⟩,⟨Z1752,Z6549,Z1752,Z1752⟩,⟨(R u48 Z2406 48),(R Z7010 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3489,(R (R Z7554 u82 82) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3869,Z7716,(R u1 Z92 1)⟩,⟨Z1141,Z5866,Z1141,Z1141⟩,⟨Z1971,Z6720,Z1971,Z1971⟩,⟨Z2783,Z7145,Z2783,Z2783⟩⟩,⟨⟨Z306,Z4868,(R Z7786 u116 116),Z306⟩,⟨(R Z1359 u82 82),Z6124,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2158,Z6839,Z2158,Z2158⟩,⟨(R Z3050 u115 115),(R Z7282 u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z521,Z5287,Z521,Z521⟩,⟨(R u32 Z1575 32),(R Z6390 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2274 112),(R Z6928 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3318,Z7397,Z3318,Z3318⟩⟩,⟨⟨(R Z745 u13 13),Z5585,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6571,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),(R Z7027 u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3566,Z7641,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z186,Z4168,(R Z7735 u116 116),Z186⟩,⟨(R u32 Z1203 32),Z5962,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2016,Z6743,Z2016,Z2016⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7168 u119 119),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z346,Z4925,(R Z7806 u116 116),Z346⟩,⟨(R u32 Z1426 32),Z6162,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2184,(R Z6857 u116 116),Z2184,Z2184⟩,⟨Z3108,Z7335,Z3108,Z3108⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5393,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1628 32),Z6474,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u77 Z2330 77),Z6973,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3351,(R Z7520 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5658,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1851,Z6600,Z1851,Z1851⟩,⟨(R u112 Z2487 112),Z7057,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3654,(R Z7661 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4692,Z7751,(R u65 Z226 65)⟩,⟨(R u96 Z1247 96),Z6022,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R Z6773 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,Z7230,Z2962,Z2962⟩⟩,⟨⟨Z382,Z5055,(R Z7823 u119 119),Z382⟩,⟨Z1484,(R Z6210 u116 116),Z1484,Z1484⟩,⟨Z2217,(R Z6878 u119 119),Z2217,Z2217⟩,⟨Z3156,Z7353,Z3156,Z3156⟩⟩,⟨⟨Z617,Z5442,Z617,Z617⟩,⟨(R u96 Z1655 96),Z6508,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),Z6990,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3418,(R Z7537 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z1015,Z5751,Z1015,Z1015⟩,⟨Z1901,Z6633,Z1901,Z1901⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7093 u82 82),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3716,Z7680,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3847,Z7702,(R u1 Z36 1)⟩,⟨Z1098,Z5837,Z1098,Z1098⟩,⟨Z1955,(R Z6692 u119 119),Z1955,Z1955⟩,⟨Z2749,Z7129,Z2749,Z2749⟩⟩,⟨⟨Z282,Z4798,Z7774,Z282⟩,⟨Z1333,Z6084,Z1333,Z1333⟩,⟨Z2121,(R Z6823 u116 116),Z2121,Z2121⟩,⟨(R u51 Z3016 51),(R Z7266 u116 116),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z498,Z5213,(R Z7850 u119 119),Z498⟩,⟨(R u32 Z1534 32),(R Z6356 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),Z6908,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3261 u119 119),(R Z7377 u116 116),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z695 u13 13),Z5568,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R Z1762 u66 66),(R Z6554 u119 119),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2428 112),Z7014,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3496,(R Z7559 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R Z7720 u116 116),Z141⟩,⟨Z1145,Z5871,Z1145,Z1145⟩,⟨Z1975,(R Z6725 u116 116),Z1975,Z1975⟩,⟨(R u51 Z2792 51),Z7149,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z310,Z4889,(R Z7793 u119 119),Z310⟩,⟨(R u83 Z1388 83),Z6132,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2167,(R Z6844 u119 119),Z2167,Z2167⟩,⟨Z3055,(R Z7289 u119 119),Z3055,Z3055⟩⟩,⟨⟨Z532,Z5312,Z532,Z532⟩,⟨(R u32 Z1580 32),Z6450,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2281 112),(R Z6949 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3323,(R Z7504 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z749,Z5613,Z749,Z749⟩,⟨Z1819,(R Z6578 u116 116),Z1819,Z1819⟩,⟨(R u112 Z2474 112),(R Z7032 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3615,Z7647,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4348,Z7739,(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),Z5990,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2026 u119 119),(R Z6750 u82 82),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u113 Z2924 113),(R Z7182 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4951,Z7810,(R Z351 u67 67)⟩,⟨(R u96 Z1440 96),(R Z6180 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2188,Z6862,Z2188,Z2188⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7339 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z569,Z5411,Z569,Z569⟩,⟨(R u96 Z1643 96),(R Z6480 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2335,(R Z6978 u119 119),Z2335,Z2335⟩,⟨Z3375,(R Z7524 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5707,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1865 u116 116),(R Z6608 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2515 113),(R Z7064 u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3665,Z7665,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4733,(R (R Z7755 u116 116) u119 119),(R u65 Z233 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6034,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),(R Z6794 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7243,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z398,Z5065,(R Z7829 u119 119),Z398⟩,⟨Z1501,(R Z6218 u119 119),Z1501,Z1501⟩,⟨Z2226,Z6883,Z2226,Z2226⟩,⟨Z3182,(R Z7358 u119 119),Z3182,Z3182⟩⟩,⟨⟨(R u77 Z652 77),Z5477,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6518 u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2375 112),(R Z6995 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3433,(R Z7541 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z1042,Z5767,Z1042,Z1042⟩,⟨Z1920,(R Z6638 u119 119),Z1920,Z1920⟩,⟨(R u51 Z2635 51),Z7109,(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3759,(R Z7684 u119 119),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3859,(R Z7706 u116 116),(R u1 Z40 1)⟩,⟨Z1105,Z5852,Z1105,Z1105⟩,⟨Z1959,Z6704,Z1959,Z1959⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7133 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z293,Z4807,(R Z7778 u119 119),Z293⟩,⟨Z1343,Z6092,Z1343,Z1343⟩,⟨(R Z2134 u73 73),Z6829,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3031,Z7271,Z3031,Z3031⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5235,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1548 96),(R Z6370 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2253 48),Z6915,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7384 u116 116) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u77 Z704 77),Z5575,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1772,Z6562,Z1772,Z1772⟩,⟨(R u112 Z2432 112),(R Z7018 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3522,(R (R Z7563 u82 82) u119 119),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z159,Z3880,Z7725,Z159⟩,⟨Z1162,Z5883,Z1162,Z1162⟩,⟨Z1989,Z6729,Z1989,Z1989⟩,⟨Z2797,Z7155,Z2797,Z2797⟩⟩,⟨⟨Z321,Z4900,Z7798,Z321⟩,⟨(R u83 Z1400 83),Z6144,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2171,Z6849,Z2171,Z2171⟩,⟨Z3077,(R Z7313 u82 82),Z3077,Z3077⟩⟩,⟨⟨(R Z538 u9 9),Z5368,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1601 96),Z6458,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,(R (R Z6953 u82 82) u116 116),Z2295,Z2295⟩,⟨Z3327,(R Z7510 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u77 Z765 77),Z5625,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1828,(R Z6585 u119 119),Z1828,Z1828⟩,⟨(R u112 Z2478 112),Z7043,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3632,Z7653,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4440,Z7743,(R u1 Z195 1)⟩,⟨(R u96 Z1232 96),Z5998,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,(R Z6758 u116 116),Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z7205 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z356,Z4979,(R Z7814 u119 119),Z356⟩,⟨(R u96 Z1450 96),Z6194,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2201,Z6866,Z2201,Z2201⟩,⟨Z3140,Z7343,Z3140,Z3140⟩⟩,⟨⟨Z593,Z5422,Z593,Z593⟩,⟨(R u96 Z1647 96),Z6490,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u77 Z2340 77),Z6982,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3385,(R Z7529 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5715,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1871,(R Z6616 u119 119),Z1871,Z1871⟩,⟨(R u113 Z2553 113),(R Z7085 u82 82),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3675,Z7670,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z247,Z4743,(R Z7759 u119 119),Z247⟩,⟨Z1293,(R Z6048 u82 82),Z1293,Z1293⟩,⟨(R u112 Z2070 112),(R Z6798 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2990,(R Z7251 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z404,Z5094,(R Z7834 u116 116),Z404⟩,⟨Z1505,Z6230,Z1505,Z1505⟩,⟨Z2230,Z6891,Z2230,Z2230⟩,⟨Z3191,Z7362,Z3191,Z3191⟩⟩,⟨⟨(R u77 Z659 77),Z5484,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1712,Z6534,Z1712,Z1712⟩,⟨(R u112 Z2385 112),Z7002,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,(R (R Z7546 u82 82) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5785,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1925,Z6646,Z1925,Z1925⟩,⟨Z2646,Z7113,Z2646,Z2646⟩,⟨Z3764,Z7689,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3863,Z7711,(R u1 Z44 1)⟩,⟨Z1129,Z5862,Z1129,Z1129⟩,⟨Z1966,Z6714,Z1966,Z1966⟩,⟨Z2779,(R Z7139 u116 116),Z2779,Z2779⟩⟩,⟨⟨(R Z298 u66 66),Z4817,(R Z7782 u116 116),(R Z298 u66 66)⟩,⟨(R Z1355 u82 82),Z6102,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2144,(R Z6833 u116 116),Z2144,Z2144⟩,⟨Z3044,(R Z7278 u116 116),Z3044,Z3044⟩⟩,⟨⟨Z512,Z5262,Z512,Z512⟩,⟨(R u96 Z1558 96),(R Z6382 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2260 48),Z6923,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7390,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z723,Z5580,Z723,Z723⟩,⟨(R u51 Z1785 51),Z6567,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2436 112),(R (R Z7023 u116 116) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3557,Z7636,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z164,Z4044,(R Z7729 u119 119),Z164⟩,⟨(R u83 Z1185 83),(R Z5930 u116 116),(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z1996,Z6738,Z1996,Z1996⟩,⟨Z2852,(R Z7161 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z330,Z4912,Z7802,Z330⟩,⟨(R u83 Z1406 83),(R Z6154 u119 119),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2179,Z6853,Z2179,Z2179⟩,⟨(R Z3099 u116 116),(R Z7319 u82 82),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z557,Z5372,Z557,Z557⟩,⟨(R u96 Z1605 96),Z6466,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2319 u13 13),(R Z6957 u82 82),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3335,(R Z7514 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5646,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1844,Z6590,Z1844,Z1844⟩,⟨(R u112 Z2482 112),Z7048,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3641,Z7657,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4620,Z7747,(R u1 Z207 1)⟩,⟨(R u96 Z1241 96),Z6012,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6767,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2939 113),(R (R Z7211 u82 82) u119 119),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z366,Z5031,(R Z7818 u116 116),Z366⟩,⟨(R u96 Z1457 96),Z6202,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2205,(R Z6872 u116 116),Z2205,Z2205⟩,⟨Z3152,(R Z7347 u116 116),Z3152,Z3152⟩⟩,⟨⟨Z606,Z5430,Z606,Z606⟩,⟨(R u96 Z1651 96),Z6498,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2349 48),(R Z6986 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,(R (R Z7533 u82 82) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z989,Z5745,Z989,Z989⟩,⟨(R (R Z1894 u33 33) u53 53),Z6626,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2576 49) 51),(R (R Z7089 u82 82) u116 116),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,⟨Z3704,(R Z7675 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z267,Z4754,(R Z7765 u119 119),Z267⟩,⟨(R (R Z1306 u73 73) u81 81),Z6062,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2076 112),(R (R Z6802 u82 82) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2995,Z7258,Z2995,Z2995⟩⟩,⟨⟨Z472,Z5133,(R (R Z7839 u116 116) u119 119),Z472⟩,⟨Z1510,(R Z6272 u116 116),Z1510,Z1510⟩,⟨Z2234,(R Z6895 u116 116),Z2234,Z2234⟩,⟨Z3206,(R Z7366 u119 119),Z3206,Z3206⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5508,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6542,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),Z7006,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,(R Z7550 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z1077,Z5794,Z1077,Z1077⟩,⟨Z1934,(R (R Z6660 u116 116) u119 119),Z1934,Z1934⟩,⟨(R u113 Z2713 113),Z7117,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3817,(R Z7693 u119 119),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3830,(R Z7699 u116 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z1093 u81 81),Z5832,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1951,Z6680,Z1951,Z1951⟩,⟨(R Z2731 u119 119),(R Z7124 u119 119),(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z275,Z4775,Z7771,Z275⟩,⟨Z1317,(R Z6078 u116 116),Z1317,Z1317⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6820,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3004 51),Z7263,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z483 u9 9),Z5189,(R Z7844 u119 119),(R Z483 u9 9)⟩,⟨(R u32 Z1531 32),Z6288,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2239,(R Z6903 u82 82),Z2239,Z2239⟩,⟨Z3236,(R Z7371 u116 116),Z3236,Z3236⟩⟩,⟨⟨Z689,Z5561,Z689,Z689⟩,⟨Z1759,Z6550,Z1759,Z1759⟩,⟨(R u48 Z2407 48),Z7011,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3491,(R (R Z7555 u82 82) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3870,Z7717,(R u1 Z99 1)⟩,⟨(R Z1142 u82 82),Z5867,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨Z1972,Z6721,Z1972,Z1972⟩,⟨Z2784,(R Z7146 u116 116),Z2784,Z2784⟩⟩,⟨⟨Z307,Z4870,(R Z7787 u119 119),Z307⟩,⟨Z1360,Z6126,Z1360,Z1360⟩,⟨Z2159,Z6840,Z2159,Z2159⟩,⟨(R Z3051 u115 115),(R Z7283 u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z522,Z5298,Z522,Z522⟩,⟨(R u32 Z1577 32),(R Z6392 u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2275 112),Z6930,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3319,(R Z7501 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z746 u13 13),Z5586,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6574,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2471 48),Z7028,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3579,Z7643,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z187,Z4172,Z7736,Z187⟩,⟨(R u32 Z1209 32),(R Z5974 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,(R Z6744 u119 119),Z2021,Z2021⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7169 u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨(R Z347 u67 67),Z4929,(R Z7807 u116 116),(R Z347 u67 67)⟩,⟨(R u32 Z1430 32),Z6164,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2185,Z6858,Z2185,Z2185⟩,⟨Z3109,Z7336,Z3109,Z3109⟩⟩,⟨⟨Z565,Z5394,Z565,Z565⟩,⟨(R u32 Z1629 32),Z6476,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u77 Z2331 77),Z6974,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3352,(R Z7521 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5661,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1853,Z6602,Z1853,Z1853⟩,⟨(R u113 Z2507 113),Z7058,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3656,Z7662,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4720,Z7752,(R u65 Z227 65)⟩,⟨Z1254,Z6028,Z1254,Z1254⟩,⟨(R u48 Z2048 48),(R Z6775 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R Z7232 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z385,Z5056,Z7824,Z385⟩,⟨(R u77 Z1498 77),(R Z6212 u116 116),(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2223,(R Z6879 u119 119),Z2223,Z2223⟩,⟨Z3157,Z7355,Z3157,Z3157⟩⟩,⟨⟨(R u77 Z646 77),Z5455,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u96 Z1656 96),(R Z6510 u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2361 48),Z6992,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3424,(R Z7538 u82 82),Z3424,Z3424⟩⟩,⟨⟨(R u83 Z1021 83),Z5760,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1906,Z6634,Z1906,Z1906⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7094 u82 82),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3735,Z7681,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3848,Z7703,(R u1 Z37 1)⟩,⟨Z1101,Z5847,Z1101,Z1101⟩,⟨Z1956,(R Z6694 u119 119),Z1956,Z1956⟩,⟨Z2750,Z7130,Z2750,Z2750⟩⟩,⟨⟨Z283,Z4799,Z7775,Z283⟩,⟨Z1337,(R Z6086 u119 119),Z1337,Z1337⟩,⟨Z2130,Z6824,Z2130,Z2130⟩,⟨(R u51 Z3017 51),Z7267,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z501,Z5214,(R Z7851 u119 119),Z501⟩,⟨(R u32 Z1535 32),(R Z6358 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),Z6910,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3262 u119 119),(R Z7379 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z697,Z5569,Z697,Z697⟩,⟨(R Z1763 u66 66),(R Z6556 u119 119),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2429 112),Z7015,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3512,(R Z7560 u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z147,Z3875,(R Z7721 u116 116),Z147⟩,⟨(R Z1146 u82 82),Z5872,(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨Z1976,Z6726,Z1976,Z1976⟩,⟨(R u51 Z2794 51),(R Z7152 u116 116),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z316,Z4895,Z7794,Z316⟩,⟨(R u83 Z1394 83),Z6134,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2168,Z6846,Z2168,Z2168⟩,⟨Z3073,(R Z7308 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R Z533 u9 9),Z5342,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1581 32),Z6452,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2285 112),(R Z6950 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3324,(R Z7505 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u77 Z761 77),Z5614,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1820,(R Z6580 u116 116),Z1820,Z1820⟩,⟨(R u112 Z2475 112),(R Z7033 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3618,(R Z7648 u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4364,Z7740,(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z5992,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2027 u119 119),Z6754,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2927 113),(R Z7184 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4953,Z7811,(R Z352 u67 67)⟩,⟨(R u96 Z1444 96),Z6186,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,(R Z6863 u116 116),Z2189,Z2189⟩,⟨(R (R Z3131 u53 53) u57 57),Z7340,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z588,Z5414,Z588,Z588⟩,⟨(R u96 Z1644 96),Z6482,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u77 Z2337 77),Z6979,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3378,(R (R Z7525 u82 82) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5712,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1866,Z6610,Z1866,Z1866⟩,⟨(R u113 Z2516 113),Z7066,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3666,(R Z7667 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4734,(R Z7756 u116 116),(R u77 (R u65 Z237 65) 77)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6036,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),(R Z6795 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2978,Z7248,Z2978,Z2978⟩⟩,⟨⟨Z400,Z5068,Z7830,Z400⟩,⟨(R u77 Z1502 77),Z6224,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2227,(R Z6887 u82 82),Z2227,Z2227⟩,⟨Z3184,Z7359,Z3184,Z3184⟩⟩,⟨⟨(R u77 Z653 77),Z5478,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6520 u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2376 112),(R Z6997 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3434,(R (R Z7542 u82 82) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z1044,Z5778,Z1044,Z1044⟩,⟨Z1922,(R Z6640 u119 119),Z1922,Z1922⟩,⟨(R u51 Z2636 51),Z7110,(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3760,Z7685,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3860,Z7707,(R u1 Z41 1)⟩,⟨Z1114,Z5855,Z1114,Z1114⟩,⟨Z1960,Z6708,Z1960,Z1960⟩,⟨(R (R Z2759 u50 50) u53 53),Z7134,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z294 u66 66),Z4808,Z7779,(R Z294 u66 66)⟩,⟨Z1349,Z6096,Z1349,Z1349⟩,⟨(R Z2135 u73 73),Z6830,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3032,(R Z7272 u116 116),Z3032,Z3032⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5241,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1549 96),(R Z6374 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2254 48),Z6920,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7385 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u77 Z705 77),Z5577,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u51 Z1773 51),Z6564,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2433 112),Z7020,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3524,(R Z7564 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3881,Z7726,Z160⟩,⟨Z1164,Z5919,Z1164,Z1164⟩,⟨Z1990,(R Z6734 u82 82),Z1990,Z1990⟩,⟨(R u51 Z2805 51),(R Z7158 u116 116),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z322,Z4902,(R Z7799 u119 119),Z322⟩,⟨(R u83 Z1401 83),(R Z6148 u116 116),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2172,(R Z6850 u116 116),Z2172,Z2172⟩,⟨Z3078,(R (R Z7314 u82 82) u116 116),Z3078,Z3078⟩⟩,⟨⟨Z544,Z5369,Z544,Z544⟩,⟨(R u96 Z1602 96),Z6459,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2306,(R Z6954 u82 82),Z2306,Z2306⟩,⟨Z3328,(R Z7511 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z775,Z5638,Z775,Z775⟩,⟨Z1834,(R Z6586 u119 119),Z1834,Z1834⟩,⟨(R u112 Z2479 112),Z7044,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3635,(R Z7654 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4444,(R Z7744 u119 119),(R u1 Z200 1)⟩,⟨(R u96 Z1235 96),Z6002,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),(R Z6760 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2934 113),(R Z7206 u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z357,Z4985,Z7815,Z357⟩,⟨(R u96 Z1451 96),Z6196,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2202,Z6867,Z2202,Z2202⟩,⟨Z3141,Z7344,Z3141,Z3141⟩⟩,⟨⟨Z594,Z5423,Z594,Z594⟩,⟨(R u96 Z1648 96),Z6492,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u77 Z2341 77),Z6983,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3393,(R Z7530 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5716,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1880,Z6618,Z1880,Z1880⟩,⟨(R u113 Z2554 113),(R Z7086 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3697,Z7672,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z261,Z4745,Z7761,Z261⟩,⟨(R (R Z1301 u73 73) u81 81),Z6054,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),(R Z6799 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2991,(R Z7253 u119 119),Z2991,Z2991⟩⟩,⟨⟨Z405,Z5101,(R Z7835 u116 116),Z405⟩,⟨(R u77 Z1506 77),Z6232,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2231,Z6892,Z2231,Z2231⟩,⟨Z3192,Z7363,Z3192,Z3192⟩⟩,⟨⟨(R u77 Z660 77),Z5487,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1723,Z6536,Z1723,Z1723⟩,⟨(R u112 Z2386 112),(R Z7003 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,(R Z7547 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5787,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1929,Z6652,Z1929,Z1929⟩,⟨Z2647,(R Z7114 u119 119),Z2647,Z2647⟩,⟨Z3810,Z7690,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3864,(R Z7712 u116 116),(R u1 Z45 1)⟩,⟨Z1130,Z5863,Z1130,Z1130⟩,⟨Z1968,Z6715,Z1968,Z1968⟩,⟨Z2780,(R Z7141 u119 119),Z2780,Z2780⟩⟩,⟨⟨(R Z299 u66 66),Z4821,(R (R Z7783 u116 116) u119 119),(R Z299 u66 66)⟩,⟨Z1356,Z6106,Z1356,Z1356⟩,⟨Z2145,Z6834,Z2145,Z2145⟩,⟨(R Z3046 u115 115),(R (R Z7279 u116 116) u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z517,Z5277,Z517,Z517⟩,⟨(R u96 Z1559 96),(R Z6384 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2261 48),Z6924,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7393 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z724,Z5582,Z724,Z724⟩,⟨(R Z1787 u33 33),Z6568,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2437 112),(R Z7024 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3559,(R Z7637 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z165,Z4132,Z7732,Z165⟩,⟨(R u83 Z1186 83),Z5954,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z2004,Z6739,Z2004,Z2004⟩,⟨Z2864,(R Z7162 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z334,Z4916,(R Z7803 u116 116),Z334⟩,⟨Z1409,(R Z6156 u119 119),Z1409,Z1409⟩,⟨Z2180,Z6854,Z2180,Z2180⟩,⟨(R Z3103 u116 116),Z7332,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5374,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),Z6468,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2327,(R Z6958 u82 82),Z2327,Z2327⟩,⟨Z3337,(R Z7515 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5649,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1845,Z6592,Z1845,Z1845⟩,⟨(R u112 Z2483 112),Z7051,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3651,Z7658,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4628,(R Z7748 u116 116),(R u1 Z213 1)⟩,⟨(R u96 Z1242 96),(R Z6014 u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z6768,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,(R Z7213 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z378,Z5041,(R (R Z7819 u116 116) u119 119),Z378⟩,⟨(R u96 Z1458 96),Z6204,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2208,(R Z6873 u116 116),Z2208,Z2208⟩,⟨Z3153,Z7348,Z3153,Z3153⟩⟩,⟨⟨Z612,Z5434,Z612,Z612⟩,⟨(R u96 Z1652 96),Z6502,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2350 48),Z6987,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,(R Z7534 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z1002,Z5748,Z1002,Z1002⟩,⟨(R (R Z1896 u33 33) u53 53),Z6628,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7090 u82 82),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3706,(R Z7676 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z268,Z4760,Z7767,Z268⟩,⟨Z1307,Z6066,Z1307,Z1307⟩,⟨Z2083,(R Z6803 u82 82),Z2083,Z2083⟩,⟨Z2996,(R Z7259 u116 116),Z2996,Z2996⟩⟩,⟨⟨Z475,Z5139,(R Z7840 u116 116),Z475⟩,⟨(R u77 Z1511 77),Z6276,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2235,Z6896,Z2235,Z2235⟩,⟨Z3207,Z7367,Z3207,Z3207⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5514,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6544,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z7007,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,(R Z7551 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z1082,Z5801,Z1082,Z1082⟩,⟨Z1937,(R Z6664 u116 116),Z1937,Z1937⟩,⟨(R u113 Z2714 113),Z7118,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3823,Z7695,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3831,Z7700,(R u65 Z30 65)⟩,⟨(R Z1094 u81 81),Z5834,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1953,Z6684,Z1953,Z1953⟩,⟨Z2734,Z7126,Z2734,Z2734⟩⟩,⟨⟨Z276,Z4776,(R Z7772 u119 119),Z276⟩,⟨Z1325,(R Z6080 u116 116),Z1325,Z1325⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6821,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3007 51),Z7264,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z484 u9 9),Z5191,(R Z7845 u119 119),(R Z484 u9 9)⟩,⟨(R u32 Z1532 32),Z6292,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2240,Z6906,Z2240,Z2240⟩,⟨Z3249,Z7374,Z3249,Z3249⟩⟩,⟨⟨Z690,Z5562,Z690,Z690⟩,⟨(R Z1760 u66 66),Z6551,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2408 48),(R Z7012 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3493,(R (R Z7556 u82 82) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3871,(R Z7718 u116 116),(R u1 Z101 1)⟩,⟨(R Z1143 u82 82),Z5868,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1973,Z6722,Z1973,Z1973⟩,⟨Z2785,Z7147,Z2785,Z2785⟩⟩,⟨⟨Z308,Z4877,(R Z7791 u119 119),Z308⟩,⟨Z1376,Z6130,Z1376,Z1376⟩,⟨Z2162,(R Z6842 u116 116),Z2162,Z2162⟩,⟨Z3052,(R Z7287 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z530,Z5309,Z530,Z530⟩,⟨(R u32 Z1578 32),(R Z6396 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),(R Z6947 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3321,(R Z7502 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z747 u13 13),Z5592,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6576,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2472 112),Z7029,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3613,Z7645,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4184,(R Z7737 u119 119),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z5982,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2024 u119 119),Z6746,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2892 u116 116),Z7172,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z348 u67 67),Z4931,(R Z7808 u119 119),(R Z348 u67 67)⟩,⟨(R u32 Z1431 32),Z6166,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2186,(R Z6859 u119 119),Z2186,Z2186⟩,⟨Z3115,(R Z7337 u116 116),Z3115,Z3115⟩⟩,⟨⟨Z567,Z5402,Z567,Z567⟩,⟨(R u32 Z1632 32),(R Z6477 u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2333,Z6975,Z2333,Z2333⟩,⟨Z3359,(R Z7522 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5693,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1857,Z6604,Z1857,Z1857⟩,⟨(R u113 Z2508 113),Z7060,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3658,(R Z7663 u119 119),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4728,Z7753,(R u77 (R u65 Z231 65) 77)⟩,⟨Z1255,Z6030,Z1255,Z1255⟩,⟨(R u48 Z2050 48),Z6777,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7234 u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z391,Z5058,(R Z7827 u119 119),Z391⟩,⟨Z1499,Z6214,Z1499,Z1499⟩,⟨Z2224,(R Z6880 u119 119),Z2224,Z2224⟩,⟨Z3158,(R Z7356 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z647 77),Z5464,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1657 96),(R Z6512 u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2363 48),Z6993,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3427,(R Z7539 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R u83 Z1023 83),Z5764,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1912,Z6635,Z1912,Z1912⟩,⟨(R u51 Z2633 51),Z7107,(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3756,(R Z7682 u119 119),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3849,Z7704,(R u1 Z38 1)⟩,⟨Z1102,Z5849,Z1102,Z1102⟩,⟨Z1957,(R Z6696 u119 119),Z1957,Z1957⟩,⟨Z2754,(R Z7131 u116 116),Z2754,Z2754⟩⟩,⟨⟨Z288,Z4804,(R Z7776 u116 116),Z288⟩,⟨Z1339,(R Z6088 u119 119),Z1339,Z1339⟩,⟨(R Z2131 u73 73),(R Z6825 u119 119),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3018,(R Z7268 u119 119),Z3018,Z3018⟩⟩,⟨⟨Z504,Z5217,Z504,Z504⟩,⟨(R u96 Z1546 96),(R Z6362 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2248 48),(R Z6911 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,Z7380,Z3264,Z3264⟩⟩,⟨⟨(R u77 Z702 77),Z5570,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1765,Z6558,Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R Z7016 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3517,(R (R Z7561 u82 82) u119 119),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z150,Z3876,(R Z7722 u116 116),Z150⟩,⟨(R Z1147 u82 82),Z5875,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1977,(R Z6727 u119 119),Z1977,Z1977⟩,⟨Z2795,Z7153,Z2795,Z2795⟩⟩,⟨⟨Z319,Z4896,Z7796,Z319⟩,⟨(R u83 Z1395 83),Z6138,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2169,Z6847,Z2169,Z2169⟩,⟨Z3074,(R Z7309 u82 82),Z3074,Z3074⟩⟩,⟨⟨(R Z534 u9 9),Z5345,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1599 96),Z6454,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),(R Z6951 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3325,(R (R Z7506 u82 82) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u77 Z763 77),Z5617,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1821,Z6582,Z1821,Z1821⟩,⟨(R u112 Z2476 112),Z7034,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3619,Z7649,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4392,Z7741,(R Z192 u67 67)⟩,⟨(R u32 Z1221 32),Z5994,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2028 u119 119),Z6755,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2928 113),Z7186,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,Z4957,(R Z7812 u119 119),Z353⟩,⟨(R u96 Z1445 96),Z6190,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2191,Z6864,Z2191,Z2191⟩,⟨Z3134,Z7341,Z3134,Z3134⟩⟩,⟨⟨Z590,Z5416,Z590,Z590⟩,⟨(R u96 Z1645 96),Z6484,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2338,Z6980,Z2338,Z2338⟩,⟨Z3380,(R Z7526 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5713,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1869 u116 116),Z6612,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2518 113),(R Z7083 u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3668,Z7668,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4736,(R Z7757 u116 116),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1281,Z6040,Z1281,Z1281⟩,⟨(R u112 Z2065 112),(R Z6796 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2986,Z7249,Z2986,Z2986⟩⟩,⟨⟨Z401,Z5087,Z7832,Z401⟩,⟨Z1503,Z6226,Z1503,Z1503⟩,⟨Z2228,Z6889,Z2228,Z2228⟩,⟨Z3189,Z7360,Z3189,Z3189⟩⟩,⟨⟨(R u77 Z654 77),Z5480,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6524,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2377 112),Z6999,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3436,(R Z7543 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5781,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1923,Z6642,Z1923,Z1923⟩,⟨(R u51 Z2638 51),Z7111,(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3761,Z7687,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7708 u119 119),(R u1 Z42 1)⟩,⟨Z1124,Z5859,Z1124,Z1124⟩,⟨Z1962,Z6712,Z1962,Z1962⟩,⟨Z2768,Z7137,Z2768,Z2768⟩⟩,⟨⟨(R Z295 u66 66),Z4809,Z7780,(R Z295 u66 66)⟩,⟨Z1352,Z6098,Z1352,Z1352⟩,⟨Z2136,Z6831,Z2136,Z2136⟩,⟨Z3035,Z7276,Z3035,Z3035⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5244,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1556 96),(R (R Z6378 u82 82) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2255 48),Z6921,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7386 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u77 Z706 77),Z5578,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1774,Z6565,Z1774,Z1774⟩,⟨(R u112 Z2434 112),Z7021,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3525,Z7633,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z162,Z3884,(R Z7727 u119 119),Z162⟩,⟨(R u83 Z1175 83),Z5923,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z1992,Z6736,Z1992,Z1992⟩,⟨Z2807,(R (R Z7159 u116 116) u119 119),Z2807,Z2807⟩⟩,⟨⟨Z323,Z4903,Z7800,Z323⟩,⟨(R u83 Z1403 83),Z6150,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2176,Z6851,Z2176,Z2176⟩,⟨Z3081,(R (R Z7316 u82 82) u119 119),Z3081,Z3081⟩⟩,⟨⟨Z545,Z5370,Z545,Z545⟩,⟨(R u96 Z1603 96),Z6462,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2307,(R (R Z6955 u82 82) u119 119),Z2307,Z2307⟩,⟨Z3331,(R Z7512 u82 82),Z3331,Z3331⟩⟩,⟨⟨Z777,Z5644,Z777,Z777⟩,⟨Z1840,(R Z6587 u119 119),Z1840,Z1840⟩,⟨(R u112 Z2480 112),Z7045,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3637,Z7655,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4512,Z7745,(R u1 Z201 1)⟩,⟨(R u96 Z1236 96),Z6004,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z6762,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),(R Z7207 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z359,Z5022,Z7816,Z359⟩,⟨(R u96 Z1452 96),Z6198,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,(R (R Z6870 u116 116) u119 119),Z2203,Z2203⟩,⟨Z3147,Z7345,Z3147,Z3147⟩⟩,⟨⟨Z595,Z5427,Z595,Z595⟩,⟨(R u96 Z1649 96),Z6494,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2342,Z6984,Z2342,Z2342⟩,⟨Z3394,(R Z7531 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5743,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6620,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2556 113),(R Z7087 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3701,(R Z7673 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z262,Z4746,(R Z7763 u119 119),Z262⟩,⟨(R (R Z1304 u73 73) u81 81),Z6056,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2073 112),(R (R Z6800 u82 82) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2993,Z7255,Z2993,Z2993⟩⟩,⟨⟨Z459,Z5106,(R (R Z7837 u116 116) u119 119),Z459⟩,⟨(R u77 Z1508 77),Z6254,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2232,Z6893,Z2232,Z2232⟩,⟨Z3193,(R Z7364 u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u77 Z664 77),Z5494,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6538,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2387 112),Z7004,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,(R (R Z7548 u82 82) u119 119),Z3454,Z3454⟩⟩,⟨⟨Z1070,Z5788,Z1070,Z1070⟩,⟨Z1930,(R Z6656 u116 116),Z1930,Z1930⟩,⟨Z2648,Z7115,Z2648,Z2648⟩,⟨Z3813,(R Z7691 u116 116),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3866,Z7713,(R u1 Z89 1)⟩,⟨Z1131,Z5864,Z1131,Z1131⟩,⟨Z1969,(R Z6717 u82 82),Z1969,Z1969⟩,⟨Z2781,Z7142,Z2781,Z2781⟩⟩,⟨⟨Z300,Z4850,(R Z7784 u116 116),Z300⟩,⟨(R Z1357 u82 82),(R Z6114 u82 82),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2146,(R Z6835 u119 119),Z2146,Z2146⟩,⟨(R Z3047 u115 115),(R Z7280 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z518,Z5278,Z518,Z518⟩,⟨(R u96 Z1560 96),(R (R Z6386 u82 82) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2269 112),Z6925,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7394 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z741,Z5583,Z741,Z741⟩,⟨Z1796,Z6569,Z1796,Z1796⟩,⟨(R u48 Z2457 48),(R Z7025 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3560,Z7638,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z184,Z4152,Z7733,Z184⟩,⟨(R u83 Z1191 83),Z5956,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2010,Z6740,Z2010,Z2010⟩,⟨Z2865,(R Z7163 u119 119),Z2865,Z2865⟩⟩,⟨⟨Z341,Z4920,(R (R Z7804 u116 116) u119 119),Z341⟩,⟨(R u32 Z1414 32),Z6158,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2182,Z6855,Z2182,Z2182⟩,⟨(R Z3104 u116 116),Z7333,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5381,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),(R Z6470 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u77 Z2328 77),Z6971,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3339,(R (R Z7516 u82 82) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5651,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1846,Z6594,Z1846,Z1846⟩,⟨(R u112 Z2484 112),(R Z7054 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3652,Z7659,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4644,Z7749,(R u65 Z221 65)⟩,⟨(R u96 Z1244 96),Z6018,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z6770,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,Z7228,Z2958,Z2958⟩⟩,⟨⟨Z379,Z5042,(R Z7820 u116 116),Z379⟩,⟨Z1466,Z6206,Z1466,Z1466⟩,⟨Z2209,(R Z6874 u119 119),Z2209,Z2209⟩,⟨Z3154,(R Z7349 u119 119),Z3154,Z3154⟩⟩,⟨⟨Z614,Z5436,Z614,Z614⟩,⟨(R u96 Z1653 96),Z6504,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),(R Z6988 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3412,(R (R Z7535 u82 82) u119 119),Z3412,Z3412⟩⟩,⟨⟨Z1003,Z5749,Z1003,Z1003⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6630 u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z7091 u82 82) u119 119),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3708,(R Z7678 u119 119),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z269,Z4762,Z7768,Z269⟩,⟨Z1309,Z6070,Z1309,Z1309⟩,⟨Z2084,(R Z6804 u82 82),Z2084,Z2084⟩,⟨Z2997,Z7260,Z2997,Z2997⟩⟩,⟨⟨Z478,Z5157,(R Z7841 u116 116),Z478⟩,⟨(R u77 Z1512 77),(R Z6278 u119 119),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2236,(R Z6897 u119 119),Z2236,Z2236⟩,⟨Z3208,Z7368,Z3208,Z3208⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5518,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1749,(R Z6546 u116 116),Z1749,Z1749⟩,⟨(R u48 Z2403 48),Z7008,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3462,(R (R Z7552 u82 82) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R Z1089 u81 81),Z5813,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1942,(R Z6668 u116 116),Z1942,Z1942⟩,⟨(R u113 Z2724 113),Z7121,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3826,Z7696,Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31171 ok31171)
