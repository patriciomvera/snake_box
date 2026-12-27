import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s20547 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 1157532865769537548) (lf 1122313) (lf 1122313)) (node (lf 34638307581975) (lf 7305658328797149446158) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564270233) (lf 8560181070686570725444) (lf 14564270233) (lf 14564270233)) (lf 3424565)) (node (node (lf 46182978224149) (lf 107762944606234) (lf 46182978224149) (lf 46182978224149)) (node (lf 8523341871) (lf 1044928579017981972) (lf 8523341871) (lf 8523341871)) (lf 2105567) (lf 7600977371862391160848)) (node (node (lf 11544101029) (lf 137449758998610) (lf 11544101029) (lf 11544101029)) (node (lf 99135754527527676485861384) (lf 111056177938454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 138554573144268) (lf 7896125283639350624284)) (node (node (lf 11611234445) (lf 1044912086343401484) (lf 11611234445) (lf 11611234445)) (node (lf 113813078204559) (lf 7453367401470543560740) (lf 113813078204559) (lf 113813078204559)) (lf 2040041) (lf 9371783754641110941742))) (node (node (node (lf 1155085) (lf 747686058359308302) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 7453376396575170412558) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967399051466) (lf 1044943972181098566) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3539285)) (node (node (lf 32437673631771) (lf 1071946882073083940) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 130849266352148) (lf 466993) (lf 466993)) (lf 15638257863) (lf 7527046284777389129752)) (node (node (lf 22542605918217) (lf 909801896485797896) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 1125990074983677978) (lf 50033081294923) (lf 50033081294923)) (lf 132507191861423) (lf 6862963501421172195358)) (node (node (lf 61026049777679) (lf 7231889365801174908940) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 1125990074984054820) (lf 7583965257) (lf 7583965257)) (lf 1135045110511911098) (lf 9372026953419035902006))) (node (node (node (lf 25840603766799) (lf 107762944606228) (lf 25840603766799) (lf 25840603766799)) (node (lf 16845873339) (lf 91262015422484) (lf 16845873339) (lf 16845873339)) (lf 14832853149) (lf 3539315)) (node (node (lf 103364831715468) (lf 882798996258062378) (lf 103364831715468) (lf 103364831715468)) (node (lf 1450145) (lf 765702099425329174) (lf 1450145) (lf 1450145)) (lf 136905372803303) (lf 7895918118056491204636)) (node (node (lf 8560118009301034123428) (lf 7305676339897124077576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132458639373) (lf 107757643005978) (lf 51132458639373) (lf 51132458639373)) (lf 16175145169) (lf 9371783745845017919518)) (node (node (lf 8781505959783715618958) (lf 9224281840953506480140) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972369477) (lf 8560181054193896308774) (lf 48933972369477) (lf 48933972369477)) (lf 1056895) (lf 9372081013107238862932))) (node (node (node (lf 26939175837705) (lf 107762944606230) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685107373) (lf 882795691481792532) (lf 12685107373) (lf 12685107373)) (lf 14967070879) (lf 5829873768000938803216)) (node (node (lf 1318945) (lf 1126007669787672644) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 909820588183601174) (lf 47834058006599) (lf 47834058006599)) (lf 16846282987) (lf 6862999529118679597084)) (node (node (lf 1417261) (lf 1044909887320637448) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1071984262045827098) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16711868599) (lf 8855220874082240544808)) (node (node (lf 16174686353) (lf 1125977980355657742) (lf 16174686353) (lf 16174686353)) (node (lf 14967038151) (lf 9224254835848416624682) (lf 14967038151) (lf 14967038151)) (lf 3490065) (lf 765686706262515720)))) (node (node (node (node (lf 21991843299337) (lf 88520081948684) (lf 21991843299337) (lf 21991843299337)) (node (lf 12416639143) (lf 9224119712466432475150) (lf 12416639143) (lf 12416639143)) (node (lf 67626206978075) (lf 8781560013969997512772) (lf 67626206978075) (lf 67626206978075)) (lf 3375425)) (node (node (lf 47832447000599) (lf 17247649818) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325087) (lf 1044942872669356052) (lf 12819325087) (lf 12819325087)) (lf 2105565) (lf 5829873772398985314328)) (node (node (lf 3087335463) (lf 9224002615577585745928) (lf 3087335463) (lf 3087335463)) (node (lf 110514274869385) (lf 127550328815638) (lf 110514274869385) (lf 110514274869385)) (lf 138554572898476) (lf 8043744272225569259548)) (node (node (lf 103915460010125) (lf 891789696731136012) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 9224254832549881741348) (lf 131405532684431) (lf 131405532684431)) (lf 2056315) (lf 8043708253324154880046))) (node (node (node (lf 42334217805837) (lf 891801246435426318) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622745) (lf 909805195557945358) (lf 12416622745) (lf 12416622745)) (node (lf 6241869901) (lf 9224416980828165046342) (lf 6241869901) (lf 6241869901)) (lf 3440993)) (node (node (lf 31887850700827) (lf 765703206922960934) (lf 31887850700827) (lf 31887850700827)) (node (lf 1564861) (lf 1126030756914511892) (lf 1564861) (lf 1564861)) (lf 16040911015) (lf 9372026936926361485336)) (node (node (lf 57727112224777) (lf 7231862342004387381256) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 91264968343578) (lf 120410416455883) (lf 120410416455883)) (lf 131407143362735) (lf 8043564129339985739806)) (node (node (lf 97318524477583) (lf 7453367388276404027404) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 7231889380094826070054) (lf 14027448521) (lf 14027448521)) (lf 1711438235534327868) (lf 8043699252721969889338))) (node (node (node (lf 42882966880271) (lf 127554154201108) (lf 42882966880271) (lf 42882966880271)) (node (lf 16845856939) (lf 5503107092) (lf 16845856939) (lf 16845856939)) (lf 14832738461) (lf 3506553)) (node (node (lf 990895282853224588) (lf 93463991631905) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1613893) (lf 90165456699414) (lf 1613893) (lf 1613893)) (lf 136905372803241) (lf 9297870667660967264284)) (node (node (lf 8560118009301034107016) (lf 7453367386077380771848) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027432139) (lf 909835981346619418) (lf 14027432139) (lf 14027432139)) (lf 16980582613) (lf 8043708244528061857822)) (node (node (lf 3288702993) (lf 8781695091172493295628) (lf 3288702993) (lf 3288702993)) (node (lf 12544200349672429731860) (lf 8560199068592405823526) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2105599) (lf 9372081028500401651824))) (node (node (node (lf 82209907429036952849072136) (lf 5503197206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058205) (lf 1044925280483049492) (lf 12685058205) (lf 12685058205)) (lf 17114587343) (lf 6346391609265000529936)) (node (node (lf 270353) (lf 1044943976006484038) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 1125993373518610454) (lf 118211393167559) (lf 118211393167559)) (lf 16846250155) (lf 7896026204447548293148)) (node (node (lf 26941055082509) (lf 9224416946743304585224) (lf 26941055082509) (lf 26941055082509)) (node (lf 43435743043599) (lf 7305658340891777351716) (lf 43435743043599) (lf 43435743043599)) (lf 15503909047) (lf 9371765736944066543656)) (node (node (lf 1482805) (lf 909805195020681230) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 8781541985277836836906) (lf 8120901717) (lf 8120901717)) (lf 3424537) (lf 88519813513224)))) (node (node (node (node (lf 110511187435657) (lf 1071945231396356108) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819292327) (lf 765690007481827342) (lf 12819292327) (lf 12819292327)) (node (lf 67626072694811) (lf 1126007667170099268) (lf 67626072694811) (lf 67626072694811)) (lf 3506497)) (node (node (lf 13745439023113) (lf 141304022384666) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226783) (lf 108857154650132) (lf 12819226783) (lf 12819226783)) (lf 1777825) (lf 7526974227183351070744)) (node (node (lf 127005338443943) (lf 738665108095533064) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147913) (lf 1126027458379579414) (lf 128106595147913) (lf 128106595147913)) (lf 62129856700463) (lf 9371927859933582409756)) (node (node (lf 1433647) (lf 1125976880844062732) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 8781541981979301953572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8523833403) (lf 9371927869829187059758))) (node (node (node (lf 41784394874893) (lf 78073983287310) (lf 41784394874893) (lf 41784394874893)) (node (lf 16711622809) (lf 1044913185855520782) (lf 16711622809) (lf 16711622809)) (node (lf 8389369941) (lf 1126010965704982602) (lf 8389369941) (lf 8389369941)) (lf 3539297)) (node (node (lf 1286173) (lf 91264968343585) (lf 1286173) (lf 1286173)) (node (lf 2105535) (lf 107756703137814) (lf 2105535) (lf 2105535)) (lf 1908841) (lf 6420178592157042720796)) (node (node (lf 128104984289447) (lf 8781388844198808289288) (lf 128104984289447) (lf 128104984289447)) (node (lf 128656686547147) (lf 891806189405683738) (lf 128656686547147) (lf 128656686547147)) (lf 8855513644349823500462) (lf 8043600158137004769310)) (node (node (lf 131403384971407) (lf 9224254819355742208012) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948557) (lf 7305793449980110340134) (lf 16174948557) (lf 16174948557)) (lf 2072765) (lf 9150566947541339553850))) (node (node (node (lf 95668115996815) (lf 10804740118) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124061) (lf 90162369609748) (lf 4094124061) (lf 4094124061)) (lf 6376087583) (lf 3416479)) (node (node (lf 52228882915351) (lf 1044928579017981985) (lf 52228882915351) (lf 52228882915351)) (node (lf 5637767237) (lf 882796790993436694) (lf 5637767237) (lf 5637767237)) (lf 1117024664621465768) (lf 8043537106642709839900)) (node (node (lf 3892674603) (lf 7453376393276635529224) (lf 3892674603) (lf 3892674603)) (node (lf 14832738507) (lf 1126008766681628698) (lf 14832738507) (lf 14832738507)) (lf 16913465556) (lf 9150566932148176764958)) (node (node (lf 11879702697) (lf 891790796242714638) (lf 11879702697) (lf 11879702697)) (node (lf 120960776315076) (lf 1125991174495682598) (lf 120960776315076) (lf 120960776315076)) (lf 3416479) (lf 725156514947497992))) (node (node (node (lf 97316511015049) (lf 141302814277654) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564735) (lf 909818389160312852) (lf 1564735) (lf 1564735)) (lf 761945) (lf 7379454313390888255504)) (node (node (lf 1319057) (lf 1044946175029739594) (lf 1319057) (lf 1319057)) (node (lf 126458200178887) (lf 1044942872669356054) (lf 126458200178887) (lf 126458200178887)) (lf 16175161517) (lf 7527109337371195686940)) (node (node (lf 11068316684945203691532) (lf 7231763265011608305676) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61028197523471) (lf 9224119724561060380708) (lf 61028197523471) (lf 61028197523471)) (lf 136354878636214) (lf 9372080988917983051816)) (node (node (lf 12416622757) (lf 1125977980355690510) (lf 12416622757) (lf 12416622757)) (node (lf 8120901657) (lf 8781559999676346351658) (lf 8120901657) (lf 8120901657)) (lf 3440925) (lf 1071945231127920648)))) (node (node (node (node (lf 109961364504713) (lf 88520215674894) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825639449) (lf 882783597793673230) (lf 3825639449) (lf 3825639449)) (node (lf 138003676356811) (lf 909835981883523142) (lf 138003676356811) (lf 138003676356811)) (lf 3457357)) (node (node (lf 101165808427144) (lf 90165456699425) (lf 101165808427144) (lf 101165808427144)) (node (lf 516153) (lf 1044946171204288532) (lf 516153) (lf 516153)) (lf 1925351) (lf 6862900447727854010392)) (node (node (lf 126456052433063) (lf 891787497707847688) (lf 126456052433063) (lf 126456052433063)) (node (lf 7969930299079227113608) (lf 891802890870751258) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192058063) (lf 6862945487022662680606)) (node (node (lf 61026049810471) (lf 7231871351402665394188) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465169) (lf 8781559996377811468324) (lf 5436465169) (lf 5436465169)) (lf 140204578791611) (lf 9372080995515052818484))) (node (node (node (lf 112161729937549) (lf 10804707348) (lf 112161729937549) (lf 112161729937549)) (node (lf 67624193450011) (lf 9224416950041839468558) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369885) (lf 1071984262045827154) (lf 8389369885) (lf 8389369885)) (lf 3506545)) (node (node (lf 33537051025421) (lf 1044926383820439590) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105533) (lf 127550328356886) (lf 2105533) (lf 2105533)) (lf 66527500509225) (lf 7379409283991684235292)) (node (node (lf 97318121808009) (lf 7453232278088559411208) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921925) (lf 1071950177184858138) (lf 44535388921925) (lf 44535388921925)) (lf 1974385) (lf 8043618172535514284062)) (node (node (lf 7010555477762724118670) (lf 8781541968785162420236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107603027) (lf 8781532975879558823974) (lf 6107603027) (lf 6107603027)) (lf 17114816735) (lf 9372026963314640552008))) (node (node (node (lf 113261375897743) (lf 141298384551958) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094009373) (lf 5503139860) (lf 4094009373) (lf 4094009373)) (lf 8523603999) (lf 3539325)) (node (node (lf 122056529404046) (lf 891820489163980868) (lf 122056529404046) (lf 122056529404046)) (node (lf 13691846853) (lf 1071947978161569814) (lf 13691846853) (lf 13691846853)) (lf 1958123) (lf 9371720694350722990108)) (node (node (lf 102266259734699) (lf 909801897023062024) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027432077) (lf 1126010965704917018) (lf 14027432077) (lf 14027432077)) (lf 17114800359) (lf 7379472340983537303592)) (node (node (lf 11879686289) (lf 738668406630432782) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 7453367404769078444074) (lf 52232641470487) (lf 52232641470487)) (lf 3547567) (lf 141296371154952))) (node (node (node (lf 46732801155093) (lf 141298250317850) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341883) (lf 882798990016725012) (lf 8523341883) (lf 8523341883)) (lf 106390194915959185433296928) (lf 7600842263873569800208)) (node (node (lf 3489988645) (lf 141302814277714) (lf 3489988645) (lf 3489988645)) (node (lf 40136939708425) (lf 108857154650134) (lf 40136939708425) (lf 40136939708425)) (lf 16980517069) (lf 9150422815860589019164)) (node (node (lf 95119232770189) (lf 1044912086343385100) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 765702102109732900) (lf 114912858300559) (lf 114912858300559)) (lf 1693423836756508728) (lf 9372026947921477763116)) (node (node (lf 1482917) (lf 738668409717555214) (lf 1482917) (lf 1482917)) (node (lf 14564384921) (lf 1125993373518938154) (lf 14564384921) (lf 14564384921)) (lf 3506477) (lf 88520081489932))))) (node (node (node (node (node (lf 22541666230281) (lf 891801246301208588) (lf 22541666230281) (lf 22541666230281)) (node (lf 1396149973103861782) (lf 7453232281387094294542) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 16711884953) (lf 9224263857341322543172) (lf 16711884953) (lf 16711884953)) (lf 3473719)) (node (node (lf 46182978256917) (lf 108862456250394) (lf 46182978256917) (lf 46182978256917)) (node (lf 8523341855) (lf 1071950177184858132) (lf 8523341855) (lf 8523341855)) (lf 1826977) (lf 8043708236831480463376)) (node (node (lf 12080971941) (lf 1157562558757945448) (lf 12080971941) (lf 12080971941)) (node (lf 114912455614661) (lf 1044946171204288534) (lf 114912455614661) (lf 114912455614661)) (lf 138554573144236) (lf 8043699236229295472668)) (node (node (lf 97318390243469) (lf 1125976880844029964) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439694991) (lf 882795692421578788) (lf 122609439694991) (lf 122609439694991)) (lf 2040025) (lf 8855337970971087274030))) (node (node (node (lf 24740957921293) (lf 765700456868823054) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 891790797048430606) (lf 12416639145) (lf 12416639145)) (node (lf 137453719216330) (lf 1071965570347974726) (lf 137453719216330) (lf 137453719216330)) (lf 3359067)) (node (node (lf 50029859676187) (lf 1125990077601628196) (lf 50029859676187) (lf 50029859676187)) (node (lf 1056825) (lf 137447141425172) (lf 1056825) (lf 1056825)) (lf 15638257831) (lf 9371765728147973521432)) (node (node (lf 57727112241189) (lf 74772293828616) (lf 57727112241189) (lf 57727112241189)) (node (lf 5235114059) (lf 882796790993436698) (lf 5235114059) (lf 5235114059)) (lf 140203773485263) (lf 7527046288075924013086)) (node (node (lf 91277957943850287122169870) (lf 7305676342096147333132) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416017) (lf 8781695104366632828964) (lf 5436416017) (lf 5436416017)) (lf 1711438235534573660) (lf 9372062982216054931510))) (node (node (node (lf 43432789811215) (lf 108862456250388) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001394393259) (lf 93461307113492) (lf 138001394393259) (lf 138001394393259)) (lf 14832804045) (lf 3408249)) (node (node (lf 120957017759884) (lf 891806189405683745) (lf 120957017759884) (lf 120957017759884)) (node (lf 2105521) (lf 882795691481792534) (lf 2105521) (lf 2105521)) (lf 132506789404873) (lf 8043492070646436053020)) (node (node (lf 8560081976655523119240) (lf 7453250292487068925960) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249052440094493458444) (lf 1044942872669356058) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 9445818464106941382832) (lf 8043681222930297585694)) (node (node (lf 8781505959233624260750) (lf 1044912086343893004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 8781541983078813581350) (lf 51132995625029) (lf 51132995625029)) (lf 1056893) (lf 9372081014206750490710))) (node (node (node (lf 44531361882121) (lf 108862456250390) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107357) (lf 891802890870751252) (lf 12685107357) (lf 12685107357)) (lf 14967038159) (lf 6420169578360718196752)) (node (node (lf 270367) (lf 1157562556342026308) (lf 270367) (lf 270367)) (node (lf 5235081287) (lf 93463991631894) (lf 5235081287) (lf 5235081287)) (lf 16040943819) (lf 8043591149838238384156)) (node (node (lf 26941055131685) (lf 1071931485487513608) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1126027458379579418) (lf 1695823) (lf 1695823)) (lf 17114652887) (lf 9150368779262130241576)) (node (node (lf 1499317) (lf 738668406630465550) (lf 1499317) (lf 1499317)) (node (lf 122060287959238) (lf 7453376411968333201450) (lf 122060287959238) (lf 122060287959238)) (lf 3522833) (lf 891801246032773128)))) (node (node (node (node (lf 39585103085577) (lf 76974471659532) (lf 39585103085577) (lf 39585103085577)) (node (lf 12819292327) (lf 7231889366900686536718) (lf 12819292327) (lf 12819292327)) (node (lf 52232909840411) (lf 9224281871739832057924) (lf 52232909840411) (lf 52232909840411)) (lf 3408193)) (node (node (lf 47832447049751) (lf 127554154201114) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325179) (lf 1071964470836232212) (lf 17114325179) (lf 17114325179)) (lf 1810593) (lf 6198808653873847435288)) (node (node (lf 3624206375) (lf 6051171642093026263048) (lf 3624206375) (lf 3624206375)) (node (lf 128107132035271) (lf 130849266352150) (lf 128107132035271) (lf 128107132035271)) (lf 1957999) (lf 8855419025868775440412)) (node (node (lf 12684992677) (lf 76971317084172) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125297862) (lf 7453376408669798318116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69827377979483) (lf 8855364992568851546158))) (node (node (node (lf 24191134990349) (lf 909815644944941070) (lf 24191134990349) (lf 24191134990349)) (node (lf 16711622837) (lf 8560199055398266290190) (lf 16711622837) (lf 16711622837)) (node (lf 8389369947) (lf 9224444002425929318470) (lf 8389369947) (lf 8389369947)) (lf 3473761)) (node (node (lf 49480036745243) (lf 1157518573862993958) (lf 49480036745243) (lf 49480036745243)) (node (lf 1564857) (lf 90162369609750) (lf 1564857) (lf 1564857)) (lf 1892551) (lf 9372080980121890029592)) (node (node (lf 101716168335525) (lf 7305649318299359805448) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314784459) (lf 1071947978161569818) (lf 129207314784459) (lf 129207314784459)) (lf 140203773255855) (lf 6862999530218191224862)) (node (node (lf 105015105904807) (lf 882782498282045452) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948559) (lf 7305676356389798494246) (lf 16174948559) (lf 16174948559)) (lf 2072827) (lf 8043708259921224646714))) (node (node (node (lf 42884040622095) (lf 127552006717460) (lf 42884040622095) (lf 42884040622095)) (node (lf 1126004373065261226) (lf 127550328324116) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 16980353181) (lf 3539321)) (node (node (lf 1302559) (lf 93469293559850) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1044925280483049494) (lf 46734412161093) (lf 46734412161093)) (lf 132506789159081) (lf 9371657643955939688476)) (node (node (lf 1400875) (lf 882780299258789896) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 108857154650138) (lf 114912724082829) (lf 114912724082829)) (lf 16980582581) (lf 8043735266125826129950)) (node (node (lf 3288670225) (lf 9224416948942327840780) (lf 3288670225) (lf 3288670225)) (node (lf 12544200349672429617172) (lf 9224281855247157641254) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2105597) (lf 9372081032898448162936))) (node (node (node (lf 82209907429036952849055752) (lf 10805198870) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091061) (lf 1071946878649925652) (lf 16980091061) (lf 16980091061)) (lf 14966972575) (lf 6862900443329807499280)) (node (node (lf 1319071) (lf 1071965573770756166) (lf 1319071) (lf 1319071)) (node (lf 127007486189767) (lf 891820483057057814) (lf 127007486189767) (lf 127007486189767)) (lf 15772246187) (lf 8043600157037493141532)) (node (node (lf 33538124849165) (lf 9224443968341068857352) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104534031) (lf 7453232293481722200100) (lf 52232104534031) (lf 52232104534031)) (lf 139654621610198) (lf 8043618178033072422952)) (node (node (lf 31339638464533) (lf 78070828711950) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 9224263843047671382058) (lf 5973385241) (lf 5973385241)) (lf 3490073) (lf 74775448403976)))) (node (node (node (node (lf 110512261177481) (lf 1125988426924900364) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655861) (lf 8560054940210190172174) (lf 3825655861) (lf 3825655861)) (node (lf 67626072629275) (lf 8781695121958818873412) (lf 67626072629275) (lf 67626072629275)) (lf 3522881)) (node (node (lf 84628054252200188107210772) (lf 747687708901818404) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325167) (lf 1044943972181000212) (lf 17114325167) (lf 17114325167)) (lf 2105553) (lf 7895909108658213191704)) (node (node (lf 127005875364007) (lf 891787497707831304) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 1126030756914511894) (lf 128107132035269) (lf 128107132035269)) (lf 69276749652046) (lf 9372026939125384740892)) (node (node (lf 26941189316623) (lf 7231862344203410636812) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 9224263839749136498724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69827243499579) (lf 9150666020136072118318))) (node (node (node (lf 112711552966797) (lf 1044923633766301710) (lf 112711552966797) (lf 112711552966797)) (node (lf 1531963) (lf 1071934784022396942) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 8781695125257353756746) (lf 6241820701) (lf 6241820701)) (lf 3408241)) (node (node (lf 15944730714125) (lf 91270270304294) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548473) (lf 108856348983318) (lf 1548473) (lf 1548473)) (lf 66528037642313) (lf 6641539521041959993372)) (node (node (lf 101716168335497) (lf 9224110701968642834440) (lf 101716168335497) (lf 101716168335497)) (node (lf 128657491853515) (lf 909820588183601178) (lf 128657491853515) (lf 128657491853515)) (lf 9372026984762365821102) (lf 7379535385880762466334)) (node (node (lf 105015105872015) (lf 7453376395475658784780) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948553) (lf 7453367402570055188518) (lf 16174948553) (lf 16174948553)) (lf 14093889002893577273406) (lf 9298140900131284402234))) (node (node (node (lf 113260302041231) (lf 90170758299670) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107771) (lf 91262015455252) (lf 8389107771) (lf 8389107771)) (lf 8523604055) (lf 3441021)) (node (node (lf 52228882915343) (lf 1071950180607967274) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 891803990382395414) (lf 117111747322053) (lf 117111747322053)) (lf 1080992019110232232) (lf 6862963500321660567580)) (node (node (lf 3892690987) (lf 891787498513547272) (lf 3892690987) (lf 3892690987)) (node (lf 121509793849485) (lf 111056177938458) (lf 121509793849485) (lf 121509793849485)) (lf 16913465524) (lf 9298140884738121613342)) (node (node (lf 11879702673) (lf 78070828662798) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 8781695105466144456742) (lf 1761367) (lf 1761367)) (lf 3449251) (lf 725157614459142152))) (node (node (node (lf 7674638256168252850312) (lf 130852689133590) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341815) (lf 91264968343572) (lf 4228341815) (lf 4228341815)) (lf 761937) (lf 6420241635954756255760)) (node (node (lf 1351717) (lf 1071967772794011722) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1071964470836232214) (lf 1646665) (lf 1646665)) (lf 16980467917) (lf 7822257242551085383708)) (node (node (lf 97318390292645) (lf 639588118403596300) (lf 97318390292645) (lf 97318390292645)) (node (lf 61029271330831) (lf 7231889378995314442276) (lf 61029271330831) (lf 61029271330831)) (lf 139653413519542) (lf 8043618180232095678508)) (node (node (lf 1515701) (lf 7231862345302922264590) (lf 1515701) (lf 1515701)) (node (lf 14564384981) (lf 9224281857446180896810) (lf 14564384981) (lf 14564384981)) (lf 3490077) (lf 725157614727577612)))) (node (node (node (node (lf 109962438246537) (lf 141296773808142) (lf 109962438246537) (lf 109962438246537)) (node (lf 3825541145) (lf 8560172033800502018062) (lf 3825541145) (lf 3825541145)) (node (lf 1126021967399051466) (lf 8560199086184591867974) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3490125)) (node (node (lf 118757994471560) (lf 90168611192868) (lf 118757994471560) (lf 118757994471560)) (node (lf 516145) (lf 1071967769371164692) (lf 516145) (lf 516145)) (lf 1917158) (lf 8043492068447412797464)) (node (node (lf 1384489) (lf 1125974681820774408) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 909817289648668698) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507192058031) (lf 7379454321087469649950)) (node (node (lf 61026049810447) (lf 7305658327697637818380) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448841) (lf 9224281854147646013476) (lf 5436448841) (lf 5436448841)) (lf 1144052860663447770) (lf 8043618185729653817398))) (node (node (node (lf 112161730035853) (lf 10804740116) (lf 112161730035853) (lf 112161730035853)) (node (lf 67623924883483) (lf 9224443971639603740686) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832853205) (lf 1126027458379579474) (lf 14832853205) (lf 14832853205)) (lf 3539313)) (node (node (lf 51129237069837) (lf 1071947981584711718) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515697) (lf 130849265893398) (lf 1515697) (lf 1515697)) (lf 65978214719528) (lf 7526983236581629083676)) (node (node (lf 101716168319113) (lf 747672310437429256) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132458688581) (lf 1125993373518610458) (lf 51132458688581) (lf 51132458688581)) (lf 13577380161132323012656) (lf 8855274911780210950174)) (node (node (lf 8781505959783715651750) (lf 9224263826554996965388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 9224254833649393369126) (lf 6107619411) (lf 6107619411)) (lf 17114816703) (lf 9372081006510169096264))) (node (node (node (lf 1187857) (lf 93461307203606) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 127550328356884) (lf 8389107757) (lf 8389107757)) (lf 14967070935) (lf 3359103)) (node (node (lf 122058542678175) (lf 909834887673495620) (lf 122058542678175) (lf 122058542678175)) (node (lf 14228717765) (lf 1125991174495322134) (lf 14228717765) (lf 14228717765)) (lf 2056427) (lf 6862972507520915324956)) (node (node (lf 128654538801323) (lf 8560199052099731406856) (lf 128654538801323) (lf 128654538801323)) (node (lf 14832738501) (lf 127550328815642) (lf 14832738501) (lf 14832738501)) (lf 17114800343) (lf 7379481348182792060968)) (node (node (lf 16174686381) (lf 765690004797308942) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 882798990956462122) (lf 47834326425623) (lf 47834326425623)) (lf 3375377) (lf 88519813054472))) (node (node (node (lf 46732801187861) (lf 91270269943834) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309039) (lf 891806189405683732) (lf 4228309039) (lf 4228309039)) (lf 1827037) (lf 8043564121643404345360)) (node (node (lf 3490021413) (lf 130852689133650) (lf 3490021413) (lf 3490021413)) (node (lf 57729259986953) (lf 1044943972181000214) (lf 57729259986953) (lf 57729259986953)) (lf 16980517037) (lf 9297996768450533867548)) (node (node (lf 11611234469) (lf 1125976880844013580) (lf 11611234469) (lf 11611234469)) (node (lf 114912858267791) (lf 8781415881189735350308) (lf 114912858267791) (lf 114912858267791)) (lf 1693423836756377656) (lf 9372080991117006307372)) (node (node (lf 12416622757) (lf 8560027918612425900046) (lf 12416622757) (lf 12416622757)) (node (lf 14564368585) (lf 8781695107665167712298) (lf 14564368585) (lf 14564368585)) (lf 3522861) (lf 141296639623180))))) (node (node (node (node (node (lf 40133852274697) (lf 909815644810723340) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639143) (lf 747675608972312590) (lf 12416639143) (lf 12416639143)) (node (lf 1794139) (lf 909834882371895364) (lf 1794139) (lf 1794139)) (lf 3506487)) (node (node (lf 30238650343447) (lf 111061479538714) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325111) (lf 1125993373518610452) (lf 12819325111) (lf 12819325111)) (lf 1810649) (lf 9372026932528314974224)) (node (node (lf 12081004709) (lf 1126030759531855982) (lf 12081004709) (lf 12081004709)) (node (lf 119310502125765) (lf 1071967769371164694) (lf 119310502125765) (lf 119310502125765)) (lf 131957100478636) (lf 8043708243428550230044)) (node (node (lf 11879686309) (lf 765688905285713932) (lf 11879686309) (lf 11879686309)) (node (lf 131405532717199) (lf 8560172045895129923620) (lf 131405532717199) (lf 131405532717199)) (lf 2039993) (lf 9150485876150976970798))) (node (node (node (lf 42333143965709) (lf 882794047180668942) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 8560181040999756775438) (lf 12416639129) (lf 12416639129)) (node (lf 137453853434058) (lf 1126008766681727046) (lf 137453853434058) (lf 137453853434058)) (lf 3375457)) (node (node (lf 50031738724379) (lf 1157562554194542628) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056817) (lf 1071984262045827092) (lf 1056817) (lf 1056817)) (lf 1958119) (lf 8043618169236979400728)) (node (node (lf 57727649128487) (lf 1071931485487054856) (lf 57727649128487) (lf 57727649128487)) (node (lf 6040420427) (lf 891803990382395418) (lf 6040420427) (lf 6040420427)) (lf 131407411798191) (lf 8043555122140730982430)) (node (node (lf 97318524510375) (lf 7453250294686092181516) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965201) (lf 9224416962136467374116) (lf 7583965201) (lf 7583965201)) (lf 1711438235534573628) (lf 9372080996614564446262))) (node (node (node (lf 43433863553039) (lf 111061479538708) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819325099) (lf 108856348950548) (lf 12819325099) (lf 12819325099)) (lf 16980353237) (lf 3424633)) (node (node (lf 120958896832669) (lf 891806195512819754) (lf 120958896832669) (lf 120958896832669)) (node (lf 2105505) (lf 891802890870751254) (lf 2105505) (lf 2105505)) (lf 132506789404841) (lf 8855148809891132719132)) (node (node (lf 8560118005452542083208) (lf 765686708946944008) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249052440094493409292) (lf 1071964470836232218) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1007699) (lf 7600977379558972555294)) (node (node (lf 3288719405) (lf 1071933684510769164) (lf 3288719405) (lf 3288719405)) (node (lf 46734814781461) (lf 9224263840848648126502) (lf 46734814781461) (lf 46734814781461)) (lf 1056889) (lf 9298239996915272777818))) (node (node (node (lf 82208726765350394861289480) (lf 141300532297750) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980091067) (lf 909817289648668692) (lf 16980091067) (lf 16980091067)) (lf 17114587351) (lf 6862891436130552741904)) (node (node (lf 270365) (lf 909835987185123398) (lf 270365) (lf 270365)) (node (lf 5771952199) (lf 1044928579017981974) (lf 5771952199) (lf 5771952199)) (lf 16040943787) (lf 6863008536317934354460)) (node (node (lf 33538124898341) (lf 1125974681821265928) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232104534087) (lf 1126030756914511898) (lf 52232104534087) (lf 52232104534087)) (lf 17114652855) (lf 9297942731852075089960)) (node (node (lf 1532085) (lf 765690004797341710) (lf 1532085) (lf 1532085)) (node (lf 5973401625) (lf 891806190211219498) (lf 5973401625) (lf 5973401625)) (lf 3375385) (lf 909815644542287880)))) (node (node (node (node (lf 39585103151113) (lf 141296640081932) (lf 39585103151113) (lf 39585103151113)) (node (lf 1564855) (lf 7305676343195658960910) (lf 1564855) (lf 1564855)) (node (lf 67626072694859) (lf 1044942872669470788) (lf 67626072694859) (lf 67626072694859)) (lf 3440961)) (node (node (lf 29688827412503) (lf 130852689133594) (lf 29688827412503) (lf 29688827412503)) (node (lf 12819292335) (lf 1126007667169984532) (lf 12819292335) (lf 12819292335)) (lf 1777873) (lf 6715317487938654404632)) (node (node (lf 3624255527) (lf 7453124191697502322696) (lf 3624255527) (lf 3624255527)) (node (lf 128107668906183) (lf 137447141425174) (lf 128107668906183) (lf 128107668906183)) (lf 69826572574799) (lf 9150566931048665137180)) (node (node (lf 11611185293) (lf 1044912086343434252) (lf 11611185293) (lf 11611185293)) (node (lf 8191291231262545068174) (lf 891802891676336164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69827377979451) (lf 9150512897748741242926))) (node (node (node (lf 41783321034765) (lf 78070828769294) (lf 41783321034765) (lf 41783321034765)) (node (lf 12416524441) (lf 8781559984283183562766) (lf 12416524441) (lf 12416524441)) (node (lf 6241869853) (lf 1044946171204354122) (lf 6241869853) (lf 6241869853)) (lf 3490145)) (node (node (lf 49481915793435) (lf 891803996489564198) (lf 49481915793435) (lf 49481915793435)) (node (lf 1564849) (lf 91262015455254) (lf 1564849) (lf 1564849)) (lf 1892519) (lf 6198817663272125448220)) (node (node (lf 92919941079177) (lf 7453223270889304653832) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314800843) (lf 1125991174495322138) (lf 129207314800843) (lf 129207314800843)) (lf 9372026984762366017742) (lf 8043591150937750011934)) (node (node (lf 96218744414351) (lf 8560172032700990390284) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 7453250308979743342630) (lf 14027448465) (lf 14027448465)) (lf 16980598973) (lf 8043735281518988918842))) (node (node (node (lf 42884040736783) (lf 141302814277652) (lf 42884040736783) (lf 42884040736783)) (node (lf 4094124085) (lf 130849265860628) (lf 4094124085) (lf 4094124085)) (lf 6376087639) (lf 3375485)) (node (node (lf 17044242358287) (lf 93467146076202) (lf 17044242358287) (lf 17044242358287)) (node (lf 5100863557) (lf 1071946878649925654) (lf 5100863557) (lf 5100863557)) (lf 136904835670185) (lf 6862945485923151052828)) (node (node (lf 32438747504683) (lf 8560172030501967134728) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980293) (lf 1044943972181000218) (lf 13758980293) (lf 13758980293)) (lf 16711852213) (lf 8043744273325080887326)) (node (node (lf 7583703057) (lf 9224443970540092112908) (lf 7583703057) (lf 7583703057)) (node (lf 14564368581) (lf 1044926379995054118) (lf 14564368581) (lf 14564368581)) (lf 2105593) (lf 88520082333708))) (node (node (node (lf 79724190736521) (lf 8657715222) (lf 79724190736521) (lf 79724190736521)) (node (lf 12684992669) (lf 1125990074983677972) (lf 12684992669) (lf 12684992669)) (lf 17114587295) (lf 7526983229984559317008)) (node (node (lf 1319069) (lf 1126008769299300422) (lf 1319069) (lf 1319069)) (node (lf 126457663258823) (lf 909834881834975254) (lf 126457663258823) (lf 126457663258823)) (lf 16980517099) (lf 9371765730346996776988)) (node (node (lf 90671650296583557193433100) (lf 639588114242846732) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028197556239) (lf 747687703600218148) (lf 61028197556239) (lf 61028197556239)) (lf 139654621610166) (lf 7896107275837910876200)) (node (node (lf 33538661720085) (lf 1044913185855062030) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901705) (lf 909820588720734250) (lf 8120901705) (lf 8120901705)) (lf 3522841) (lf 1044923633363648520)))) (node (node (node (node (lf 110512261243017) (lf 1157562552583929868) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825655849) (lf 8781415869095107444750) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357961290) (lf 9224416979728653418564) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3547567)) (node (node (lf 84628054252200188107210760) (lf 765702099425329185) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325151) (lf 1071965570347876372) (lf 17114325151) (lf 17114325151)) (lf 1712289) (lf 8043483061248158040088)) (node (node (lf 126455515512999) (lf 1125974681820758024) (lf 126455515512999) (lf 126455515512999)) (node (lf 128106595131529) (lf 765702099425329178) (lf 128106595131529) (lf 128106595131529)) (lf 61580100878382) (lf 9372080982320913285148)) (node (node (lf 61026184060967) (lf 7453223273088327909388) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092016033906830) (lf 909817290185850916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8255135803) (lf 9372026949020989390894))) (node (node (node (lf 94568470151309) (lf 1071945231530573838) (lf 94568470151309) (lf 94568470151309)) (node (lf 33539064422427) (lf 1125977980356149262) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389369933) (lf 9224416983027188301898) (lf 8389369933) (lf 8389369933)) (lf 3457393)) (node (node (lf 33537051025429) (lf 91268122820646) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548465) (lf 111055640674326) (lf 1548465) (lf 1548465)) (lf 66528037642281) (lf 6715326497336932417564)) (node (node (lf 128105521160359) (lf 7231871349203642138632) (lf 128105521160359) (lf 128105521160359)) (node (lf 128657491869899) (lf 93463991631898) (lf 128657491869899) (lf 128657491869899)) (lf 9372026984762097385646) (lf 7527109338470707314718)) (node (node (lf 131404458746023) (lf 891789697536802828) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027399313) (lf 882796791933206566) (lf 14027399313) (lf 14027399313)) (lf 115457138711704186097745982) (lf 9371927876426256826426))) (node (node (node (lf 113261375783055) (lf 141298250317846) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094074925) (lf 108856348983316) (lf 4094074925) (lf 4094074925)) (lf 8523604047) (lf 3473789)) (node (node (lf 52231030431771) (lf 1157555957527330858) (lf 52231030431771) (lf 52231030431771)) (node (lf 116561924391109) (lf 909818389160312854) (lf 116561924391109) (lf 116561924391109)) (lf 1117020816129196200) (lf 8043555121041219354652)) (node (node (lf 102816082665643) (lf 8560181037701221892104) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980237) (lf 1044946171204288538) (lf 13758980237) (lf 13758980237)) (lf 16644735156) (lf 9371927861033094037534)) (node (node (lf 16174686383) (lf 1044913185855012878) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587159) (lf 9224443984833743274022) (lf 48934106587159) (lf 48934106587159)) (lf 3482023) (lf 88519813005320))) (node (node (node (lf 29139004497941) (lf 141303216979990) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341807) (lf 1044926379994693652) (lf 4228341807) (lf 4228341807)) (lf 1056861) (lf 8043555114444149587984)) (node (node (lf 29140078370853) (lf 1126010968322555978) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 1126007667169984534) (lf 44535120453701) (lf 44535120453701)) (lf 16980467885) (lf 8043618171436002656284)) (node (node (lf 11879686315) (lf 9224011624975863758860) (lf 11879686315) (lf 11879686315)) (node (lf 100948774286038799349235726) (lf 7305676355290286866468) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2039929) (lf 9371783753541599313964)) (node (node (lf 12685058213) (lf 7305649321597894688782) (lf 12685058213) (lf 12685058213)) (node (lf 14564384969) (lf 1044928579018309674) (lf 14564384969) (lf 14564384969)) (lf 3490079) (lf 88520081440780)))) (node (node (node (node (lf 109962438312073) (lf 88520215707662) (lf 109962438312073) (lf 109962438312073)) (node (lf 8120639529) (lf 8781532962685419290638) (lf 8120639529) (lf 8120639529)) (node (lf 122060556427466) (lf 8781560015069509140550) (lf 122060556427466) (lf 122060556427466)) (lf 3457359)) (node (node (lf 118759605141657) (lf 141298250694692) (lf 118759605141657) (lf 118759605141657)) (node (lf 499769) (lf 1126010965704917012) (lf 499769) (lf 499769)) (lf 16040927463) (lf 7379454317788934766616)) (node (node (lf 26940786663461) (lf 747672307484540936) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 90165456699418) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203907735759) (lf 8043537107742221467678)) (node (node (lf 34637770711055) (lf 7453232280287582666764) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965261) (lf 1044925280483426340) (lf 7583965261) (lf 7583965261)) (lf 1144052860663447738) (lf 9371846809433940754486))) (node (node (node (lf 918828892453732493) (lf 90170758299668) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11585104751533025091626) (lf 1745010708) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14832853197) (lf 1126030756914511954) (lf 14832853197) (lf 14832853197)) (lf 3391859)) (node (node (lf 85837127663781805736280076) (lf 1157562554328760358) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 137447140966422) (lf 1515681) (lf 1515681)) (lf 61579698176040) (lf 7600770212876601507868)) (node (node (lf 128104447385737) (lf 8781397851398063046664) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 891820483057057818) (lf 42336231399437) (lf 42336231399437)) (lf 13577380161131920359472) (lf 9150422816960100646942)) (node (node (lf 8781442908838841073806) (lf 8560199054298754662412) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 49483795300435) (lf 7453376409769309945894) (lf 49483795300435) (lf 49483795300435)) (lf 9445881521099197104318) (lf 9372081008709192351820))) (node (node (node (lf 9346855575561) (lf 93469293232150) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107741) (lf 137447140966420) (lf 8389107741) (lf 8389107741)) (lf 14967070927) (lf 3383707)) (node (node (lf 999903581619609742) (lf 107762944720964) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14228750533) (lf 882798990016725014) (lf 14228750533) (lf 14228750533)) (lf 1925323) (lf 7600842270470639566876)) (node (node (lf 128655344107691) (lf 8781559980984648679432) (lf 128655344107691) (lf 128655344107691)) (node (lf 13758931085) (lf 130849266352154) (lf 13758931085) (lf 13758931085)) (lf 17114800311) (lf 7600842277067709333544)) (node (node (lf 11879653521) (lf 882783596853772302) (lf 11879653521) (lf 11879653521)) (node (lf 52232641372183) (lf 8560172049193664806954) (lf 52232641372183) (lf 52232641372183)) (lf 3440913) (lf 738678858701897736))) (node (node (node (lf 28589181566997) (lf 93469293232154) (lf 28589181566997) (lf 28589181566997)) (node (lf 4228309023) (lf 909820588183601172) (lf 4228309023) (lf 4228309023)) (lf 1827033) (lf 8043618164838932889616)) (node (node (lf 99517413531813) (lf 130850541650002) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745221) (lf 1071965570347876374) (lf 57730333745221) (lf 57730333745221)) (lf 16174915757) (lf 9371783744745506291740)) (node (node (lf 103915460059277) (lf 747674506507763724) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439695047) (lf 9224137738959569895460) (lf 122609439695047) (lf 122609439695047)) (lf 13872528070709319761976) (lf 8043618181331607306286)) (node (node (lf 1499191) (lf 9224110705267177717774) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 9224443987032766529578) (lf 16711885013) (lf 16711885013)) (lf 3457327) (lf 765700456734605324))))) (node (node (node (node (node (lf 40134926082057) (lf 76971317141516) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515703) (lf 8781397854696597929998) (lf 1515703) (lf 1515703)) (node (lf 51133398212635) (lf 8560199085085080240196) (lf 51133398212635) (lf 51133398212635)) (lf 3359035)) (node (node (lf 47830836387863) (lf 10805198874) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325103) (lf 107757643005972) (lf 12819325103) (lf 12819325103)) (lf 1810641) (lf 9372080975723843518480)) (node (node (lf 1368103) (lf 1157562559160598638) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 1126010965704917014) (lf 128106595147973) (lf 128106595147973)) (lf 138554170245292) (lf 8043735265026314502172)) (node (node (lf 11879686285) (lf 882782497342177292) (lf 11879686285) (lf 11879686285)) (node (lf 122609439662223) (lf 8781532974780047196196) (lf 122609439662223) (lf 122609439662223)) (lf 16712016089) (lf 7600977388355065577518))) (node (node (node (lf 42334217707533) (lf 882783600947789838) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622761) (lf 9224263827654508593166) (lf 12416622761) (lf 12416622761)) (node (lf 6241869909) (lf 8781695123058330501190) (lf 6241869909) (lf 6241869909)) (lf 3408225)) (node (node (lf 50031738740763) (lf 765703198936973345) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 1126027458379579412) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16040911047) (lf 7896107267041817853976)) (node (node (lf 57727112241161) (lf 1125974681820807176) (lf 57727112241161) (lf 57727112241161)) (node (lf 6040436811) (lf 909818389160312858) (lf 6040436811) (lf 6040436811)) (lf 140203773452463) (lf 6862972508620426952734)) (node (node (lf 97318524510351) (lf 765688907970199564) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448525) (lf 9224443983734231646244) (lf 14027448525) (lf 14027448525)) (lf 14020102025499227422780) (lf 8043681238323460374586))) (node (node (node (lf 43433863667727) (lf 127550328414228) (lf 43433863667727) (lf 43433863667727)) (node (lf 16845889723) (lf 111055640641556) (lf 16845889723) (lf 16845889723)) (lf 14832803997) (lf 3449251)) (node (node (lf 990895282853224588) (lf 909820594022334506) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9445588753034933305504) (lf 909817289648668694) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 128108608430249) (lf 9150296715071022415900)) (node (node (lf 8560118009301034123400) (lf 8560054936911655288840) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082885) (lf 1126007667169984538) (lf 114912724082885) (lf 114912724082885)) (lf 24831279186) (lf 8043699237328807100446)) (node (node (lf 3288719377) (lf 1125976880844521484) (lf 3288719377) (lf 3288719377)) (node (lf 48933972254741) (lf 909818389697478694) (lf 48933972254741) (lf 48933972254741)) (lf 1056881) (lf 9372063014101892137072))) (node (node (node (lf 82209907429036952849072140) (lf 111061479538710) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 90165456699412) (lf 12685058221) (lf 12685058221)) (lf 14967038111) (lf 8043483056850111528976)) (node (node (lf 270361) (lf 108862456348742) (lf 270361) (lf 270361)) (node (lf 5772001351) (lf 1071950177184858134) (lf 5772001351) (lf 5772001351)) (lf 16846250187) (lf 7527091322972686172188)) (node (node (lf 24741897609229) (lf 8781695088973470040072) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 7231871364596804927524) (lf 61028197556295) (lf 61028197556295)) (lf 17114521783) (lf 9371729708147047514152)) (node (node (lf 12483739828) (lf 882783596853805070) (lf 12483739828) (lf 12483739828)) (node (lf 5973385289) (lf 8560181056392919564330) (lf 5973385289) (lf 5973385289)) (lf 3408153) (lf 74772293885960)))) (node (node (node (node (lf 324281165013975049) (lf 1044923633632083980) (lf 324281165013975049) (lf 324281165013975049)) (node (lf 1499303) (lf 7453250295785603809294) (lf 1499303) (lf 1499303)) (node (lf 50033349713947) (lf 1071964470836346948) (lf 50033349713947) (lf 50033349713947)) (lf 3473729)) (node (node (lf 47281013456919) (lf 137449758998554) (lf 47281013456919) (lf 47281013456919)) (node (lf 12819292319) (lf 909835981346619412) (lf 12819292319) (lf 12819292319)) (lf 2105561) (lf 6862891440528599253016)) (node (node (lf 100617059377319) (lf 8781289765007005958152) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 1071984262045827094) (lf 119310502125705) (lf 119310502125705)) (lf 69826572574767) (lf 9298140883638609985564)) (node (node (lf 6936768500368374268044) (lf 1071933684510310412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 8560181053094384680996) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 68727731871803) (lf 9298140893534214635566))) (node (node (node (lf 41784394776589) (lf 88520216166414) (lf 41784394776589) (lf 41784394776589)) (node (lf 16711622825) (lf 9224281842053018107918) (lf 16711622825) (lf 16711622825)) (node (lf 6241820749) (lf 1071967769371230282) (lf 6241820749) (lf 6241820749)) (lf 3514795)) (node (node (lf 49481915809819) (lf 909818394999078950) (lf 49481915809819) (lf 49481915809819)) (node (lf 1564833) (lf 93461307146262) (lf 1564833) (lf 1564833)) (lf 15503777959) (lf 6346391615862070296604)) (node (node (lf 128104447402149) (lf 738665111182671880) (lf 128104447402149) (lf 128104447402149)) (node (lf 119860593524939) (lf 882798990016725018) (lf 119860593524939) (lf 119860593524939)) (lf 9372026984762366017710) (lf 6863008537417445982238)) (node (node (lf 105015105904783) (lf 8781532961585907662860) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432137) (lf 765703201621360678) (lf 14027432137) (lf 14027432137)) (lf 2072797) (lf 8855419042361449857082))) (node (node (node (lf 113811198713999) (lf 137449758998548) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124077) (lf 137447140933652) (lf 4094124077) (lf 4094124077)) (lf 8523604059) (lf 3391869)) (node (node (lf 34636696870935) (lf 141298653347882) (lf 34636696870935) (lf 34636696870935)) (node (lf 5637734469) (lf 1125990074983677974) (lf 5637734469) (lf 5637734469)) (lf 1117024664621465800) (lf 7379454319987958022172)) (node (node (lf 3087368235) (lf 9224254817156718952456) (lf 3087368235) (lf 3087368235)) (node (lf 112713566560397) (lf 1071965570347876378) (lf 112713566560397) (lf 112713566560397)) (lf 16980287669) (lf 8855419026968287068190)) (node (node (lf 11879702701) (lf 738668406630416398) (lf 11879702701) (lf 11879702701)) (node (lf 14832804037) (lf 1071947978161930278) (lf 14832804037) (lf 14832804037)) (lf 2105585) (lf 137449759055994))) (node (node (node (lf 114908697059469) (lf 127554154201110) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091037) (lf 891803990382395412) (lf 16980091037) (lf 16980091037)) (lf 778333) (lf 8043492064049366286352)) (node (node (lf 1319065) (lf 111061479604298) (lf 1319065) (lf 1319065)) (node (lf 126458200129735) (lf 107757643005974) (lf 126458200129735) (lf 126458200129735)) (lf 16175161549) (lf 7379535384781250838556)) (node (node (lf 11068316686594672508940) (lf 639588114645499916) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 61029271330887) (lf 8781397866791225835556) (lf 61029271330887) (lf 61029271330887)) (lf 139654621479094) (lf 9372026945722454507560)) (node (node (lf 1387141674337476628) (lf 1071934784021938190) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 5973286937) (lf 8560199070791429079082) (lf 5973286937) (lf 5973286937)) (lf 3391773) (lf 1157552656710696968)))) (node (node (node (node (lf 92369178460297) (lf 88520215658510) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825655833) (lf 7453367389375915655182) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139083) (lf 9224444001326417690692) (lf 138003542139083) (lf 138003542139083)) (lf 3490121)) (node (node (lf 84628054252200188107194376) (lf 765702107411333156) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516157) (lf 1126008766681628692) (lf 516157) (lf 516157)) (lf 9445732885817342951584) (lf 6198817661073102192664)) (node (node (lf 126456052383911) (lf 738665108095549448) (lf 126456052383911) (lf 126456052383911)) (node (lf 8560262142083443769540) (lf 882795691481792538) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69276682272814) (lf 6420223629252828135454)) (node (node (lf 25841409253391) (lf 738667310205927436) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465229) (lf 8560199067492894195748) (lf 5436465229) (lf 5436465229)) (lf 139105067032763) (lf 8043618184630142189620))) (node (node (node (lf 112160656195725) (lf 1125988427059118094) (lf 112160656195725) (lf 112160656195725)) (node (lf 34638576050203) (lf 8781695092272004923406) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 9224444004624952574026) (lf 6241755165) (lf 6241755165)) (lf 3482023)) (node (node (lf 51129237069845) (lf 141298384912422) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548449) (lf 5503139862) (lf 1548449) (lf 1548449)) (lf 62129453998121) (lf 6862900449926877265948)) (node (node (lf 128104447402121) (lf 7305658325498614562824) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 1044928579017981978) (lf 1679437) (lf 1679437)) (lf 9372022478413690945710) (lf 7822257243650597011486)) (node (node (lf 131403384938639) (lf 8560181039900245147660) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948497) (lf 8560172046994641551398) (lf 16174948497) (lf 16174948497)) (lf 17114816751) (lf 9298239979323086733370))) (node (node (node (lf 927837191354318991) (lf 91270269943830) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094074909) (lf 111055640674324) (lf 4094074909) (lf 4094074909)) (lf 6375989279) (lf 3506557)) (node (node (lf 86441664369572614550765582) (lf 1157562554597195818) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 116561924391109) (lf 91264968343574) (lf 116561924391109) (lf 116561924391109)) (lf 1117024664621220008) (lf 9297933718055750565916)) (node (node (lf 129205167055019) (lf 9224263824355973709832) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432133) (lf 1071967769371164698) (lf 14027432133) (lf 14027432133)) (lf 16913170612) (lf 9372026940224896368670)) (node (node (lf 11879686313) (lf 1125977980355641358) (lf 11879686313) (lf 11879686313)) (node (lf 48934106488855) (lf 7305793452179133595690) (lf 48934106488855) (lf 48934106488855)) (lf 3514795) (lf 88519813021704))) (node (node (node (lf 46731190542357) (lf 137449758998550) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341791) (lf 1125991174495322132) (lf 4228341791) (lf 4228341791)) (lf 1056849) (lf 7527055287578597376016)) (node (node (lf 2953117733) (lf 127554154201170) (lf 2953117733) (lf 2953117733)) (node (lf 57729259987013) (lf 909835981346619414) (lf 57729259987013) (lf 57729259987013)) (lf 15772262573) (lf 8855274910680699322396)) (node (node (lf 103915460059301) (lf 891789696731086860) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300615) (lf 7453250307880231714852) (lf 114912858300615) (lf 114912858300615)) (lf 1693423836756508760) (lf 9371927868729675431980)) (node (node (lf 1548469) (lf 7453223274187839537166) (lf 1548469) (lf 1548469)) (node (lf 16711885015) (lf 1071950177185185834) (lf 16711885015) (lf 16711885015)) (lf 3391789) (lf 88520081457164)))) (node (node (node (node (lf 900812294652559497) (lf 738678859104550926) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639513) (lf 9224254820455253835790) (lf 8120639513) (lf 8120639513)) (node (lf 137453853442267) (lf 9224281872839343685702) (lf 137453853442267) (lf 137453853442267)) (lf 3391829)) (node (node (lf 972878685320454280) (lf 1044925284308811812) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 499761) (lf 127550328815636) (lf 499761) (lf 499761)) (lf 1908967) (lf 8043537104443686584344)) (node (node (lf 31338833174565) (lf 891787497707880456) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 1071946878649925658) (lf 1663051) (lf 1663051)) (lf 140203907735727) (lf 6420241643651337650206)) (node (node (lf 61027123585063) (lf 747674509460684812) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436448785) (lf 1071946878650302500) (lf 5436448785) (lf 5436448785)) (lf 1144052860663316666) (lf 9371900852629469298742))) (node (node (node (lf 1171471) (lf 93461307203604) (lf 1171471) (lf 1171471)) (node (lf 12685107371) (lf 90162369576980) (lf 12685107371) (lf 12685107371)) (node (lf 16980353243) (lf 9224444021117626990696) (lf 16980353243) (lf 16980353243)) (lf 3424627)) (node (node (lf 85837127663781805736230924) (lf 882798990016725025) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 747687700647411734) (lf 2105529) (lf 2105529)) (lf 65977744687144) (lf 7822131141761518780444)) (node (node (lf 6789194545579406164104) (lf 7231889363602151653384) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535388872717) (lf 909834881834975258) (lf 44535388872717) (lf 44535388872717)) (lf 16175194345) (lf 9297996769550045495326)) (node (node (lf 8781505959783715651726) (lf 8781559983183671934988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1744981) (lf 891803991187963942) (lf 1744981) (lf 1744981)) (lf 2105473) (lf 8043744299713359953998))) (node (node (node (lf 26939175854089) (lf 141298653020182) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107381) (lf 765702099425329172) (lf 12685107381) (lf 12685107381)) (lf 17114587355) (lf 7526956208386795044880)) (node (node (lf 999903581619609742) (lf 1157552660737228868) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630279) (lf 891806189405683734) (lf 1630279) (lf 1630279)) (lf 1925291) (lf 8043564128240474112028)) (node (node (lf 128655344124075) (lf 9224281838754483224584) (lf 128655344124075) (lf 128655344124075)) (node (lf 14832738445) (lf 137447141425178) (lf 14832738445) (lf 14832738445)) (lf 16711999671) (lf 8043564134837543878696)) (node (node (lf 16174686377) (lf 891790796242731022) (lf 16174686377) (lf 16174686377)) (node (lf 14564384967) (lf 8781532978078582079530) (lf 14564384967) (lf 14564384967)) (lf 3457297) (lf 747686057956655112))) (node (node (node (lf 46181367611413) (lf 141298653020186) (lf 46181367611413) (lf 46181367611413)) (node (lf 8523341879) (lf 93463991631892) (lf 8523341879) (lf 8523341879)) (lf 1827025) (lf 7896107262643771342864)) (node (node (lf 98967590600869) (lf 141303216980050) (lf 98967590600869) (lf 98967590600869)) (node (lf 57729259970569) (lf 1126008766681628694) (lf 57729259970569) (lf 57729259970569)) (lf 16980222125) (lf 8043681221830785957916)) (node (node (lf 12684992683) (lf 891789696731103244) (lf 12684992683) (lf 12684992683)) (node (lf 131405532717255) (lf 7305793448880598712356) (lf 131405532717255) (lf 131405532717255)) (lf 13872528070709319761976) (lf 9297996778346138517550)) (node (node (lf 31339772698647) (lf 7231871352502177021966) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368537) (lf 7453376426261984362564) (lf 14564368537) (lf 14564368537)) (lf 3391797) (lf 882794047046451212))))))
set_option maxRecDepth 524288 in
private def p20547 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ed437e80a301b61d020acc2b918b6122416280c70b921aa438881590bd11aa615c82c3031e172c2e482bf0562029438a86d90b1e235c40a816711451a1615c82c3031e172c2e487fb10fe224443c81670ef61ddc2c787748c9f172c2e4859e8c1b172c2e48489090210842fbc4db0b3917ce63f853c8bd3029405087548ba308ec0a843e98956126a003c5c90b9e0b14003848905720fa4064871287d317242e785cb0f9210e412e83e90d5217343e383f1043e16fc2e885a88ba7174c2f945d780ea07ba2e9c5d70cae16a22e8cc9f0c9d096e24f849a800f001c0bcc5cd0b9231120b6c6470bd1056624082c50562036a019c60d054d001e1f480070b92173c3548c510b9e172424082c50562078c01980db010a1d5a06fc4a109a1001e16182b1000e037c0b681590382129c6454159800e037c2e485cd0b9e1f1c1f486a9043e0fc4073802105860afc01f8159000201b404a8685002e00642f483110ba605042ee817900ca07243bc4159800e037c26f815902e3128424d41598fb221642e785c905860afc438814702b105b600380df029621642e485cd0b9e1f1c1f486a9043e039c01085cb0f9216fc3ca817110ea06840cf81951036336466b80f302f21de412d816c82e3173c2e484a71971037e42c85cf0b92217c06f881b02e21e5462683890a6505c642c885f01be206c2e485cf05860ac40dd8389094e13642964159824e1dba06fc5cf0b920b0c158803f032e06e43ca400790b2173c2e482c30562336c40d80070372335442f40078b9217342e787c707d21aa410f83f101ce16fc0038001012a17ac2eb8649199617242e685cf0f8e0fa4354821f07e2039c0038001012a179c2e885f710b20b0c15f887101be0504663885481bf052c2e485cf0042172c3e480f302f21de412d8170800f17242e7848105620b1466d80df0eae206c43283e909260b0c039800702b21a140e08043093a31ca66dc85907d2336c0c88ce119ae337c0bc8ce399ba0402670c3e900da337400b4cdf85620b0c0dd819110b2173c2e68007093a134466ec11b0211336e42c85c90b9e0fa43ca8cd9000e0564626849d0a5f13642974cd9807e17242e685cf0f8e0fa4354821f07e2039c010800100da025434285e9038e174c2ee806482b3335c0bc810503ca056266bc7d910b2173c2e482c3057e04fc42a81210edd33560cb879499a7127c26746ed8dda01aa665c4b10af93326073809700d61ee62f486470bb9001e249848f05860afc0a3831b000d1e9631785ea8f47097405f47a185860afc65a479f8b9e172c28145df88f217a432386288bab17542ef44d7877e0b3a003c5cf0b9a135c2e487c70d521dbc3dc84b9000e1fba3cec3e30add178e18a82d88bb317642f146ed8dda17723b4c2a70c1a1bb62e986450af518d62ea863487d3123c16282bf013900ce66485c90b9a1e8c2e785cb091e1224280803307d20fb43cf879d05a60f42351c1cd074a14f2019c5cf0b96332428085030b92122416282b90d4600cc37646a3999617242e687a30b9e1e842e587a50b7e123c16282bf087209742d48cd10c9e0a8410e821f0ba21da43518633013e14f400a83a10f39334612e84390afe16a43218ccf8ca2193a666c1e90aa5332e66485c90b9a1e8c2e787a10b96124c24784b1096a12cc3b4879d0a0614042a88ccb05a60c5a2f6c5d90bd9332e2e685cb05860afc24d8553095e03f40a04cc98b9a12642e4856c8a6b0b4c2a845338a6a12642994cc782461dba662c4a705e1330e048800c91ff151447f4cc183ae03f409f46d79982094c12786d699831b4c12d86fa86330ebc18c4ca988f232a41e5462588f216cc652862484d309a465dc0ed0189196e32d865d0c990c66169831899670ea422e8cbb1966125c19483fb05b920063ff8801058d32fe2408483058d32f6169844306c1131e263849a997710ec21e82dc99731394297460b8c160a9a659c3a91966125a65bc4a30231329e2d98ca7054d32d607e8148899b13342b64cb3860a0e32658c5d90c6132be2e9864482db0a9c0b6860b195b19442fb4cab89c6126a019c033018d32a6313861f8ca2187a316c5d70c5a11e230dc62f0c35329e3048ca58cba196a651c329083932865d0840f173517fe32885fe993f1744321857a8417091c10581e6993b12bc24d4c9b89b6141a64cc4db192f12b424d48a39146229416346018c8e180264ac4e9093502660778098915722a445582c6992707e40f34c91866e0c8a647c4e1190d3236253849a811b07f40464c8b89ca126a644c4e5190f129424d43d989d60cd21eac3d907aa11e2642c5b7094a15ca641c4e91905181e32e8606990709240af4c818b0215c22f7c6510bdd31fe15386350c6e183a63ec18d020931ee1ed83d7082a11e4311865d0c4917c60bc803488eb17fc30085d10ba6182c2f882a708ea02fa63cc19702a531de06580ae98eb03340574c738b9e17342678c7185e60b8a637c4db093531b61a782dc98d702cc0564c698332053a633c1a10219319617b82e298c702cc0414c6180da015262fc1970211317619b832498b717342e581f90aa531660b0814e98af15b462ac1fd0219314e059803098a317342e58552989f0d9c1734c4d90ea066442f4c4b8332054a624c367064d311e1e983bc988b083c621c4ad0ad9310647f8199116d) (ReplayFast.packedGroup 6 0x136c063852f09121204107841b0ade22743548906913b031c2b784890902106c0fe86a911ae22f40cc810c8d53031c2a282c3057e22dc4678c5b188222740a081230d511e3e2c6878e8017016c0054c5183320422626c16701ed3116096811491f31a1c63748df89ba0d5419848a389ba1c4a297c6870b9e1724297489189ba0cc2444c6570b5121fe0de81bf03a2045a43cc2f309a521d61b3832290e311a41c5486590e221bc163485f893a126a3bbc77702a1216613381cf058d203625382ec9013203440482c690ab222444382c6909b0eac176481b866e0b7240ac31505b51fee0c881528f231e4416647ef83220fe23ecc3690cbb197417147cb880a31723c8c2f30f211f2602981d303751f1e10f86128f8b0c0c17647c389420c1c17647c1824203da3dec19b029d1e8e25087a28f7717d415347b5819601623d1c30705dd1e8617983bf05b51e760f4823303cd1e6620283248f2b065c0a7479385f60b920fdc369064504ae0fd812b02050326225826f01911e463b882ec8f1b046c07b478b825203da3c2c36305e11e0e0db81148f0304643bdc191029d1de602e802e8eef0584082477589c232323b8c36306451976191865185e60cdc16c464786120062320c1e901f518fe1b482e68c7b14ec31bc6350c5118be2268c7a8ba703942e946158b86334223ac0e508e90f561f583d48603170c180457d8b8a15f205ec0e5017916ce2e085b28b6b17042da406581d201922bdc5c50af516962e185a480d703a4035406781d2019a29ec5c70a79025e07380968127039c049409581ce02522d4c5c30b51168e2e185a28b4f170c2d3453b8b8e14ea2fdc6150bf517d631785f48c3b18dc30e46198c6e18622fec6370bf918ae323862a8c63194431846238cba188a2a3c6410a8d18c631e85468c5718fc2a344798c6211e2314c62b08f1189e31484788c23189c23c42a78c220a9a307c60f054d01a6074806881af038c06b42c581de0b1200ac0e900291a8e2e386a286330fec18c476f844e33021d7c3af197901ce0788072818703b406140c181da030206dc0eb01b5150e2e78542813703bc04d409d81de027206cc0eb01b1037607580dc8b7b17242de43a181e20e823b2c44104d1184e15384791962184a304c609054d1d8e15386150c250e56253838905e10e3e036803883870e5423f838e837b06f415681c28ebf03343a4475d89be06040ae475b835a04623abc50d0f691c5626f849a8e271a1c24d4711824603da355c5cf0b9a1d743c684b50f1515be2b789028973173425c86ab0ec612cc3ad40078b9e172c00387c50b1a1eba2b7c54511f1123e24085cd0b96172424783e30add1bf620983268ddb02cc01544b98b9e173425c46d987b60b9a343c5cd0b961724343856f8ade078c2a946878ad21a1a365c54518811aae25a84b70f091aa62e585c90ece1d942c5875e89731e4c3b084b90f051a1e25585cd0b92123c240879c8d0b08ec0a9468186c60c9a33dc3d305cd00462c9858f002119160cd81528c2f066c62c45eb8b9200443c8858f0f01178617b82cc8bbb04b408045bf8466054a2bfc23302a1011e33b8681008e19b22bcc4ad038115de022866f008e19ea022c043008a1ca229ac545119d124e209832487f3033402643d581ca01dc10d809687430edc0f08072873b0ebc21e8496819303b4064430184ba169a05fc0e504b2008c05f42c587f20272038c0710272006a10ec1ad02bd031e2e785cd09420c1c26740c5869e00da04fc62f0bc100560e683a500cd004600a85cb0b9a123c0088489013e0c1c1e88550813f123c008848107c617342e4849f0ad500562e680110b9e334a008c2c509120ae406285c90b9617343e580070926123c008809f063a1eec2598014813f00442e485cb0e2a03942e687cb000e16fc249848f0002027c10f83f1043a12cc25a87bb0ee20c5c00980c70d0e00840e683a50dd908760088014813f172c2e482c5091e0afc04e86aa802b172c2e4848f09120f4434287c0802317242e585cd0f96001c2df82c900221eec1d084b307da005400083010c2e18bc3248576802b001c2e585c90b9a1f2c259884d058a123c15f809f0fde087435540118b92172c35487990e2a17343e58007058a124c24782bf0022027c18d86ab018e005401d87a10ee212d442687ef043b024443840158b9a172c29a40118b9617242e687cb0022087410f8771002a1aaa008c0010b9617242e687cb000e16fc00886ab07e20e7425a877100261a1c2bd8007074a07342e585c90b9a1f2c1f880e50c8a1924323862f0bba17ac0358097004a01dc3de82d30f810e762e585c90b9a1f2c00886ab07e20c2400080e5000e16fc2478481109a23e42bf80770c8a19243e086470c5e0b4c31485eb0f7a02541ce843707aa0f8c3e14011800203942e585c90b9a1f2c00385bf002200543438771039a0e9425a85790c8a154432382d30bba1ef4012806a8d5317342e58ccc8d0b213446f83c511f1174e21c85d30f45193e18482d88bef0efc2a840df8b9e173406f45e989d6126a063c0c70b9a172c0f2855286570cac38886fd014e1b2a195c5e90e82028c3da40c7818e056626f83e8818f031c2e585c90bee0ae41618c5b031e12242e785cb09021084284832b0f3d031e24482b9058a031c2e484810562193c62d868502b2)) (q (ReplayFast.packedGroup 6 0x1b2412985a58b4a352e247864c9a9303ac07780ed0d1215242a586bf0d661ec603c884e8e1703ac076870b01421d3a3cdc4950582160469f85428e5f120c15785bd0ab20ac2386cd450e1a1ec229acd4501d603b429a470d81d603b438646e59a8a03ac076879b0e5e028c3724d478322015a33ac0f101da19d401286d49a8b343c3a8478986d20c9a341c0f101d61d2434180410f11350e26c885e9a0b0e14682451b892a0b04157851b0a86128c0dd4d41839a14ea69fc4d9190d18f60e683a50c791f1e1f887c69a7b137469dc35506651d4615b888f057a0b0415787509a5f04f40804cd78b02133a268c58109a11d462a288548b1f0db4191450f8a1e163c2c687548a1f143c39c40d58c5a192466b40938bda1764697401581aa0e940e68613054e02dc05d809f0f4a0054066809281ab073406a80d301a20a9c04f87a50ea134e6075873901da0a0c13e832b0aba1e6a698c7a5013e0fbc6984d3781d608642a6872c9a6703ac32c85491a6534b607580ed04e609e4398855d065533be10d81cb00060a9c677809f1a5934d624182c1055e16f40dd84e90b4134ce2d387529a6300141d18d2f812e34b6059806a9a57139c24d4cef8006072c67780969a530fc466b4d278a9a1c1a692c0f101d619ac0e6873a8df303ac076873d01461be2346c0eb01da1a32347c0eb01da03bc34780a30d311d4600a80b301251c3638680a10ea1348e05084390ea51a6e07580ed01de1a6c05086948f77021410b87bb01ad1cfe07580ed0b26163429a458b81d603b42c5868d8d1a1cfa690c4e11a3f12a424d4d1d869e12e41998cd30d960b622bcc2930a4e15e2136c44104d9346e07280e3015534660d681149a2f066c28a4d1589d60cc2689c3cd079e125a688c34d0665331627281b102bd2036662839d1019343e26d85ab0b41146628c83ab0a85343618482ee9a1706bc0d382c69a13154411585569a0f0d3c1974d0589c60cd2681c72508ba0cca103c20703e6079a680c4a1060e134a67fc0f101da00da67ec20f120533ee2a288ec99f307e4081471b81e203ac029469d8d3a021c38d4cf781e203bc00b4cf581e203ac1c0805299e716042a94cf183f2155a677c16d006533b619b82cc99d70b3c03c80f899d301dc1674ce7893e33962c084d499c30bfc17b87e28443089c110811699bf0c4417643f58442040a1dac01d002e0fd41da849699b70dc463247b9843e0fc404a87b900d10cee19c833b0c4d336611181d1021e051a66bc21f0af5062e1a782d883130fec1f982ee830b062c0c282c68307060c0c482c699ab137424d4cd387020cc2299c2f10ace14ca668c3b3109a150a3bfc4af0efe0bc41fa831c8f1f07543c783b30efd1e0e25487829997138c1c2833080fb024403e4cc7889632ea06ec29508da0372660c49f192932f6252849f0d550e7622d839c996306440ad4c8b82ba056c08081051916097c6584cb989ca056a659c33d05a132c614381d1058d327e19b802c99170414113810098ff04ec0814c7b85fe0b32639c4dd0662140c1a4854287670ecc2a14c59825a316262ec4a9036e046262dc443092d31660808267020511a623485bc9883098c01a490785f20b32481c4af023123fe17b82ce91f304dc08a439d87ea0e72471c17f0487090c0ae48d7830200e246ac15f114a056a467c36d064d22f6235846d0a6d22de275815c914b075c13082c69147214c3eb889181e203bc448489d81661f52448c12d002d216607880eb0f6f06b402847a9866e0b423cfc12102111a5e07580ef05ce042c044808b0d2d1e3e1d5852103aa150a3bfc4af05d91df623380d88ecf0a2423080da8ec301b41c7803704db09b465d474189c2217a05ec439199e17bc65685a7017a08ec0b74725869a2242390c1f703cd100e201809c8e270d7416c470f82b60a1c0ae46fb893a14fc29841d9807600dc0ec8072826b04d41048116800f001c42c439d800e0e72365c0071965125e0038496858f001c16346ab8a860754354c17502b51a4e19b8363066118162fa86048a6b14d43a9468d81461bea343c3810669183636080850d2517de35a80870d1917ae381874701421ea22e7c6af0e4a029439045cd80da00622e5c043064517261b382e28adf0d8c17145358f660284387452f83220b0a296c1370375143e2c5874089730d3c198448f994a16ca161c123021105e60c08360800f001c26f8712800f05e4003848e8563136424d4007800e1a1c2e785c905860ac40dd81b909b20e2429644818702237a15fc1230215001e45180068573068408440078d0e1c5400340df89be06040ad400791f2316c24786870b9e173416182bf000e037c2678311027e031e1078118800f316c00388a511ae0ae424786870b9e17342e482c3057e240c06388bd0282066409184b90ec21d9c28686ab05d215aa063cc5b0d0e045408d8007114a173c2e580c7066e14240b080f6818f001c06388e30b9a172c2fb82d08573001c29785cb0b92235448384db0b3a08cc3cf801182c20542003c0070a5e23fa003c4810b12173c2e582b90562092c30680070022162c3db850f0efd001e2e580070a1e15bc3be44818b120ac415c824b09011226667861089031a1c2e685c90ada14d4297858909121204107841b0d9617aa2b7c50f0f1d031e34385cd0b9215b424786870936) (q (ReplayFast.packedGroup 6 0xb4c470406581da005407586c31a8a019c1958065016a11bc37a853504a609dc2d2406781da03ac00a86c301e2199c24182af00ce1c1405c80410dbe14ac69a8c990b7902e600a80ed00ce1c1429a806508621c1c0758d45086a17ac23786f504a6170c02286c304ee03bc34a80f10cce03843dd86eb0aba1c3410f860f054e17542fa806901ae000400280870dfe1c24174831880cf03b400a853500ca10c438380eb1a8a10d42f5846f0dea094c2e180450d8609dc077869501e2199c07080430f761bac2ae870d043e183c2ea861d00d2019c000800500421bfc1d78319063e0b7c1ba40b58a6a03ac07680150dea351424182af0b1216342f6832a80cb03b400a86f50a6a094c2e1804501d61b0c13b80ef0d2a03c43338d4501c201942c6832b01421c1402184570f761f1c375855d0e1902862c48483055e03ac0768d450a6a005437a858d065616f425285230935019607680150dea094c2e1804501d61b0c13b80ef0d2a351407085a70cae19643b18217043e0864375870d0dc6157419584590c5a0fac693404581da005437a80eb0d8609dc077869501e2199c6a280e1058211dc239839f074a0e642f5870b0e0a13f427784f90a6a1b5c02285a70cb21d8c10d821f0da21c34264857c808b351424180eb01da0abc2c4858d065614742de40159a8a03c407580150d36028433780b50172011414c823904ea34b438683f1017a14d469183010ca6195432c816d0baa02fc04b8093012a02cc1cc83f900c902fe6a28015014203ac078866f0d3602d405c8045053208e405e8d230a6a0c0432b8d310e86195431a82750e5209cc398800100061c7466c84b109961a8c38540bd9a8a005434d80a1016a02e40228d2d0e1a0fc407580ed04f20cac13a872904e61cc411b80f10cde094424180e1092a02f438583a5017e173c27f8747004a10dc12c8639013e186c316806706860dac01f831f0e9214ac1c8425981e203ac33783a509060b04157853d1a8212d4285871d04af16f40878565192a06ea05fc3a5004605bc2fc8cad013e18cc035853d0002000c2588cd90e3902f607580f10cde120c076849505820abc27c851f09f61d1c01e85430b7a009424f8c950ff902e607880eb1a8a0054050866f01da171c2e1870b0ea613e427d8747007a00943e640b581e203ac6a28015014219bc24180ed055e07240e381cd0b9e1ca438584f109f602d405bc51f0b4216f205ac0f101d6351400a80a10cde073438580ed0392173c27e8747004a13ec29a84f1038e1ca42cf850f10261d7428d849a808b03ac6a280150142094434d80e101da011423883e507d60fc43a6874b0e1a156c69b832b0ec634cc2a4873e808b03ac6a2801501421a6c0768045042e087c10c87310e1a1cb42ae832b0a9614d4691873f0602193465285b308a615843a6404581e203ac6a28015014219bc128869b0922038407684950c1e1d8c30582a70c3218d432c85ef0f4a34c43a180b519de02e402286131a4610dc05b84330bd6025c3a584f900020b4c385831d096217ca022cd45002a0284075871d0e8603c43378251092a0b0423780bd0a761c2c2658543017e14d42d3850f0a3a147c0228748817f03c40758d45002a0284337869b01da13ec27c85cf0e8e008c05f8ce9068902f601f80eb1a8a0054050848301da1254157850b06e61d241c982e905d61d34229832b017731bc2de40b981c20054128860b016a1d8c32c860f0c6a175407880eb1a8a0284337848301da0abc05d806708de008c01285cf0bd613fc27e85350e16169c6a085890a1e142c2de40b581e203ac6a28015014219bc12880ed073e0e942f5870b09f213f429a85cf004602f200acd4501e203ac07080ed092a0b0407787390d4a19f405a80b904ae1c342e283f11a1e18441958283002a1ebc12c84b10a86136415187ab0afb146424d42a381c23514075873901e219f407786a504ae1c342e283f1017202d40768d0f0c220cac14180150f5e11641cc8043017607243b984fb0a6a10e431688888177183c30985d50176019a12cc5c50c2a15f43d9864b09f61d8c0e4877284af351469c80b9016a03c433e80ef0d4a03ac39c80e101da343c308832b0b821e6c3d781cd002a1d8c23883eb0cb21eb42d485490f6502e605a80f10cfa03bc35280eb0e72351407080ed0546085c10f82190dca1c343cb855d065611642a5854d0a6a1eb421c83eb00ee16a42e986570046009431687730bd60e9427e87ae816b351414e829f04b202e412b80b504ba1dcc3cb87b309f61ebc31b80f10cfa0e9407786a519920fac1f887ad0a9a1c3231bc77309ea1e5c078867d01de1a9415e82c10002000c002876b0f4e131e07e84c7029112262d4839f091117ce0e683a50be5188607680f10cce1bd46a281c9039a1b5427d870a8c23120c15785ed9a7e16f22d1c4f90b150f261d286370d45018e07580ed1a8a343c6a4807901461cbc195844f0b8203c4335842d0d1e03842a4854b0e6e1cac1f580770432018a03ccd451a921a3c68780f101d6038407686650d6e1cbc228832b0b82168c2a4854b0de61b8421383eb043201e4031c84f0826104442283c909ba34ec310861f0fea17b43088063012d168e07580ed0d6e0a0c228868d0b1610ac6a585a29a93343c6a280eb01da0294053872f0656164c22782791a92) (ReplayFast.packedGroup 6 0xb4c63784ab062d019632c80eb01c203b423c85a7000a1b22031c0ed01e203ac33080e100c611e41cf83a50d7613f4362406381d603b403240618066351400a8001014a03ac07780ed014e1a2410f80f10cc2171407080630b9e0184032c42b08521b2427f86ba80c3351407680eb002a000405380e10066171405280f10cc203bc344821f00c6173c1f882bd0582018436480050c5218d427a84fb0d8a07341e480790c2612c4356824d0d6603f424d84ad0281018e12781c90ec501860198d45002a000405280eb01de03b40538689043e0fc407886610b8a038412985a70ec6195c0e681c90c5a1b142e7839f09fa1aea02fc0331a8a005400080a501d603bc07680a70d12087c1f880f10cc217140708593089e09e402f86c90856094c2d386570cb218b43b1839f074a072435d86c509fa173a02fc00104f2005422785930066351405280eb01de03b40538689043e03c433085c501c2017c21486bb09f213fc36285cf039a093c653405f9a8a005400080a5014e001413c844f0b2600cc07580ef01da1a241f885c501c21892002c0ed01e203ac330839f074a1aec27c86c4800300cc2e280151a8a03c407580e101da1a3c1f8821f1a1e017c051842d0cd61844195844f000200141d1806500c618b414f81c90cae16a42e784fb0d19000600a80eb01da3514687805f01461844195844f01e219ac21680330d1e0fc42e280e100020e7c06a4001802a351402f80a301d61ccc0768d0f0c220cac227842d00661a3c10f83f10b8a124424a82c10e6a000403082c900c613bc27c868d0c2a12c418b8c8d0a85018e07580f10cd6038439d8d25074a018a030c0eb01da3514687801500be028c308832b01e219ac21680330d1e087c1f882bd056e0b0415780610e6e0b4c47084130b16236c27984ff1a76173c011880080c301dc04b83cb0c3e179a000c0eb0e6a1ccc078866b07e2171424884950002000c38c82cd00c234a418e864305a6187c39b80770795017e6878d45002a1a3c07880ed0cca017c00286ef00d210a421384090de20b3403386f280d300546a280eb01da1adc07886650d1e343c308832b05061144019821f07e2171407080691a521924325862d0ec60e7c1d286f10dee13f427c86d680d303b407886651a8a0054347805f000a1bbc00186cd039a07240e386f70da61b6c26584f100d1017e07580ed1a8a343c308832b002a1adc22880f10cca00cc347821f07e217140708095013e1bdc02f829f03921b4c27e84fb0de21224346405f81da038434780f10cca03ac35b8451013e1bdc141805f073e024c2d186f0813f07341d2805e812b03b46a28d0f002a10a4213840708121bc447a834d05a22382034c2bd058200040a381110935017e02f84790bb201a2049c0f101da19940708473073e1bc427e84f90dae1a343b186590b4d01e625a86a280c303ac078866b01c212c4265806080cb00141d18063812611e2030c3c90e7500ce03080151a8a00cc05180eb014a1cf421680ed092a0b04687861100c60cac346844f0b1609742d4864d194a019414d8d250b6a1324285854280cb00cc6a28015014a028c075873d00c61a3412e842d0b52193465280ed1a1e1844195858b089e019414c85b280cb00cc6a28015014a028c075873d00c61a3412e842d0b5219640768d0f0c220cac2e0806101c21d8c032827f0dc901962e080eb01c20b04157876305021c9c087855f1a7e1c540dd4061802a351401980a301d6029439e80ef0d3203c4335842d0e32086c00180630d1a09742d4865302da18041ea87370a9a175c3954033802a351403c8032808b041c07580ed05820abc01f81a103821ac2019c0eb01da1be405386c6802b351407880ed002a1bd43338033039a1c2c022879b0e19011600a80331a8a03b437a80f10cce0734385804503921b5427882a101d61b0c077869507e2018404a8085010e1bac38485690935018600a80330c4214d407680f10cce072436a8d450dea073438584fd0e0610d41cf829f054a03ac36180e10bce05b466786270b4e115c050870480bf033406985df0129011607680f10cce072c36881c70dbe072436a80ef0d2a0af424a82c100020014030805f0dfe132c0a481470a8606340db87f2806703ac07680150d8603bc34a80f10cce1bd46a282bd0582019402280cd00660a74127824d0daa1b8c27a854b0e1a0fc404f80950002000c00286d1098e1bfa04fc0ed002a011401f80eb0d8603c433380410dbe010c38280b50dea3514195809f01a609dc24785e4816b120c16082af0a5615e405d40338066027e076801501d6351404f86f4808b03b400a86f51a8a03ac022809f8b1218442c8832a808b019407680150dea3514077869501e2199c022800100061b44019824f046a093436a80f70dc613d43b780fd103e087444b403381de03b400a869500ca027c386821f0b8a1bd407586c304ee03840198caf01de03b400a8695013e34a4386409f81de03b400a86951a1e152c2a486e30f621c1a022c0ed01e20054333804500d2176c652809f0dea03ac361827701de1a546a280b50e1a1ee4042808701a21bac38485b30ace0caa05ac06501da005437a80eb0d8609dc07080b9017e0a9c12680b4817f03b46a280eb0b821f3c19584db017b156424d40b981de03b400a8695043202d62a586e280cf)))) (q (q (ReplayFast.packedGroup 6 0x7e463e45e78b560ff22f2c11b10f1177e0cb8a3287fb155c2a9824f07f914ee1df853a8bbb16bc28045db98de2e6a1efc5390a29050e1ef853f028517660b085048baf16ac2ab45d38466343a2e7c4051a1d16ce26f85b28b87059c0a845b382f6322a1fec3fd07a116a659a8545167514be2978c828b4f323c54d44238246108a2b5c23b18f113e607c827709f111162c085750aa611141e8421985da086417843a5874a15aa2d2c3c30782184a0ecc44703b1168e27383348b3f15145e5412d912204b2097c12f11ea30d4096807912bd164e2a28b208b171514536457d8a8a2c4a2bcc545149d15d62c08554843333d41c0821919a515be202832e8acf07e40824565991e2c122b1c1e90101025667c811b021607f404a456199ba040a2afc4e902bd15762a28ba68ab715145cd412f825e153608b81e30205152608d8cf88a8f1fec481453d8ec6151a096cc59188a04b42ee81170206073c1468221058d0e261c480a282870e240db814318b90a66273829884bb138c12e453b83d2155a29ac20f0a67240c295c1910d09149e2ba83bf0aa9148e0cc8c6902c2338a28fcc93041a0b1a28ec36d09e5143e2558c9489f70d8c19b8d1486b3048c15c4263832e0fe2060c26301810a761ac829c89f307a40f344f383360fe2278c2ff19850e1e1c3837b092d13461f0838705e113261b68c22878f0bf41e382ce898f119c02944c5832e0b0a25ac40f06860f4c3c2832688130db41fc4275834a09d21cac30f059e0bcc1e5425381f607a41294275835609d21a3c39507120f841a3429b80da00da14cc2990832105c14d43df871206dc3c183df081201521efc389036e1e0c02a801380260bb214cc33505320cca187c3df061e0bba259c76700b10e961d28570861b0c34247c3df05dd122617d8091024e003223dc127021111de1b483d488e70cdc1c744718b8e171425d446f82be01641198c7688d30da41fc445998820a82229c16701f5114623580da889f0d8c33d444d82463132224c3a3066910e611980ae81ff051c07f443786e210d60d083f888671fbc6414431824203e2216c3370bc10dd61b1837488570f6c212c37105cd108e07b8243058510260ee83f4802f01b400b440385a21a4c173440183d203e21fac1150232088c0a4416f82de006216bc3db06860efc10f82e5066e0b5a1f8c2f906950f2e03683ca87d709240ae43e585f60b8a1eac40f064d0f2e2e6806980d2006a1e4c2a5002d0ebe17c82e2874b083423443a380da0d1c230805287431514601439f841e083406d87c900b10e76107875a87330f1403c437785f60c421bac19118c10dae1b186d886a70bec0948cc285af0bcc16b40978ade025a033c0670492320c1038d0a86970f14167434780da318402982918522036a1a2c3db0687103c1de4097812e0b32195c20f0f010c6617b85e1066e15bc19842a787b60a9c173431187b60b92180c9f513b227ec4f982e987b60932102c20502310a9e1b18335080a0ef2152c099013a100400d42a388f612141f142a1806a00e42248cba853f0b1c65f849107c50a761af84968537087424b837706610a661be821c852f14241d08038850b03b40788034850702c405642818662117420f427f8eca00ea13cc2930ad908761a5821c84ef0a14143890284cb142401d8265198d09d61638209026704cc08b407383a601ca139c2930b79007609b801c84bb0dfc19a880d066109660cc82c284af08ec625425398aa079a127c43b08860cca126c2f705c9090e0b08cb084730d8c051423186220bba10fc40f064905f6170832680cf05f4033421d86a6125a10dc41f000108661ce8334842f0d8c46f41cd880a0cdc19941cb8162058401d41c9866e05be17982cc82db171c1e4414581d217ca0a1c4a70a6501961d38064808b142c022413584460fd2088c34d1a05043e24c8cbc81fb127c66b40e1893e134206ac3ff0139034e26e8d10817f051415d81428177136437d40b9893e04d205bc4e911c502d621c8300814b13ac19940a38942337a050c2310805027e275815e812f0cdc198409583f2324c1198776812705ec082407985fe0b3a034c22d0139019e274824280cb0ea416c4063847e342a030c42508f6108a02fc1cf037100ce0ef84c50a3100565128a3706ce28aa002c499068e0b641d48330800303ac0768d4500be0cac00a8001014e02940198005089a1b042b18c6f0c2100ce2c48610800b03ac0768d4500be0cac01980150002029407780a70d120fc407886610b8a120c07082af00c20a5c13982750d6a1ac403380050d92169c32b862d073e0e9435d86c509de02da002c0330b8a351400a8001014a029c07580ef01da1a241f88061052e017c19582730d6a09d4358806700ca17ec11b829b01e2198424180e105820abc00286290c6a018c35d80690b9e13ec362863d00f2142c12b86ac80d3009c0b74063800a03ac07684f909e613fc03186c480cf03ac076842b08521b2435d84f300ce149c24d406789060abc2de856518dd018e07680f101d6198416082af00f214ec356850b021e05740dd406181d603b46a2805f065600cc00a8001014a03bc0538689043e0fc407886610b8a124424180e1092a0abc030863b00c6173c12781c900ca11cc2158429084e1b2435d86bf09f21b142f9853b096212cc28586b90b7a) (ReplayFast.packedGroup 6 0xba05bcc97025a0ba41ed8343016e020c647825b086a0b9c1688363066e0cc45e48c330a462e5a21ac25b025a0f6c1a180b705ce0b441888363066e0bdc19885fb086902de64b812d07b60d0c0418403016e0c4417b83bd080a323c12d8c331792174c62540b7825a100c1ed834304b610d405b82e9179110d61748bee816f108c041825b191e04b41ed8343086a23c46198249190602dc21b82071a1628aa21ac12d08070f6c201412d992e04b21fec2470b761672096c12d00de10d45d5808304b62f0453783c500f224dc6478bc309360b2421c8a010a3a0ff45de443980de29bc1e2808308722ef42078325066e0cf42d585010a0e266c0ed85f30a8510e624d82c907fb29bc2d581ef07fa0fc44cd443581060bf4096808300de320c6478a6f03222f0c1e2843514020fe4168836306da0cdc1988bbc886b09241038c83115a02dc68543f183d2318a17ec4ad192904b6041806f025a0f14647825b15260bf453d8a950a4606641618a6285fb096c54983eb0492320c42182070322073c1618a6302ee147a0f7c8df06aa16ac280850703b61462096c2cf025a0bf417f806f01060b4419b8c8f07e207bc25a8439099a02545c88c6902c210d2266cbe316ea23144a0833d0306268a21ccc83087206441a181090a922e2a25ac71102c2020c21ac5ab0a0d07be041806f03de298c4898843151e060c19e897683df0cdc091871101f2042c0b0825503fe07bc2ff86430af612ec29c850487e3020c64782cf025a0bfc03782d1066e0cc41998363080a0ef41f88435087212d425b8095172112de0cc8109096e145225ac2c916ea11d60fc85e6887309246418191021a07f4044856303cd10d609180f9021607a40fe808b0872079a1f8c33706661014198836305920fc45318cf903f2244c54a884307fa04ec21a85230b5a165c4e88a7b1a16157a1f8c1230e220b0c07c810b04f6071412a81ff011607bc055802908e904b6037808305a20cdc16782f304b623a464784cd025a0fc41988c1b07aa0cf41b689b70b56289403385f517cd0fc61b183f1086a2892096cb8f0a4604b21f8c36307e22f9c239c1990a2a14e40c243f181e6041c1f582491906058410381cf009e1f040a0801b12a90e7e1ed82e705a20c841de40e581ca039c03f434b89be2eb20d9c21103660462096c4f517cd020e037854509f604b42d48b51157a297417483f106962d8c49382f3093e096c2c084d5026e13745ac84d9010504b62bc812d05d20e7a1d2c3c505ce0b441b183370ade0ef21cfc12d0af215141cf8aa704b634fc26e8aa90b162a721cfc579025a0f6c2a283c507e20d2c1a182f3073e127c24d84dd12be03f42c084ed09aa0ef42a9811b027a1004650439f986a137420141e389c6321a096c54509f601bc5f58a97078a15e469f8c2b03c630a403c8957073e2f14256812d09362e4c26e832b096a307c0b081670a3a0c944dd8473144d0e7e291819905862e4a0f1c54500de34fc6158a97078a13ec5f585790592096c24f858109ba307c28e8a2706860f4c1d2857103c60e7c23e84448af315140378aff0af20f143008d3f09ba2c4c583860f86ce0f5227dc54500de13ec5a88abd19120f6c1748b6516c617bc6278b588b170d9c36c44fb8a8a183c27d858b109e16ca27dc4fb0c21183e308854509be126c27d825b095a2a9c2118a7689f7137c24d860f07b615141e282e90686127c61a82d109f60b9a308c54500de23b426f85b304b6126c5c98c29095a108c5e2460f8a8a01bc2bc8aff078a137c300c25b11fe2c422fdc8f10b662e5a2f7c49f0bd113d647485b3171d133612d8c26896b10442078c1e872b104460f406f895601ba0c2c5ab0a0101be38a84ab00de151424d8c6f16762a141e284dd096a2fca037c4ab00dd03d62d585f480df01bc2a2849b09b6137469f818501ea2f2c54e8c37078a066429185db059e042416182f30236339461a40f58936136c69f808301ea17ec1ca8545155229dc2c581990a3a31a43cf89d70f2205842398914872b17ec2a28aa914ee25ec2c5826582ce31a207ac49b03f2041427a8cf1077e12d2041c54514ba2d9459683c503320b446348523066e0cf40b08b21132200ec08480b101ea020a0c2c5450936136c26e8d3f0bde2c1c5898abd15b60f140cc840f064a0cf44c185eb159e1e7c48d839513c204be1b683d480df01bc10781170236046424d84dd09b634fc2a282c9099a0f140c2812f11ea176c195816702c209944e041858a8a01bc0c282c91a7e126c26d84dd041e13342fdc3c50969061610781170236046424d84db1a7e223c0c28b210656059c0b0899104cb099427c887e8bf310040f34265822e04640e884d1036616f42b6822f0b02160c163878f053a0994390418583f204140958c9304ee0612266c1170232074452e8a9d1552213c28e89d709a206cc2de856d045e16042c182c70f1e07dc2d887210aae09841e884430a1101be10781170232074424d84dd09b634fc2a282c9160e2af42078325066e0cf44c1832b02c200e401d806f10fe0aa41498cbb0ada121c2d785810a861422037c119022e13441c781b3009e01bc2de82ed099a1dfa0c1c1f919f2041409d8183048e08361068c928beb31a41688161066e141a2f9c4870ec117be2bc85ed895631ba13fcd3d06aa063413f8c7c8bd7)) (q (ReplayFast.packedGroup 6 0x16b41c5871b05820abc0dd816101e203b427684f50b8e23ac45d883510220da40cb85d28b8f13d416082af037603c4076857f0b8e20843f981990ba71b7401286788b8f166c0a745bb89ea231a2d6c5ed0ac5169625582b08b370af415b82c1055e16921e8c2b70582063c1e88cfe8987130c2cd45a583360684455459b8b5605ca2bbc0f101d615dc341457f86ce0db4414456f8afe00022b1c483091610842b743d187a2058419b82b70582063c1ae88db0ac6230229dc0f101de0b34179878d003d0f461e8859b09d6126c2d2853b07a205ec15e82c1093e050467b45a587a2165e25687148a770f442cd84eb02f60cdc29d85a50e2a327425185968b4b169438a849f18f6227a2d2cc7b0bde22e40b087c08a770f440bd84ff066e1f740b080fb0a760b422cdc3d1059205e624a848b02f1165e27b82cc8b1f04a409388928af7120c24a84a1093a0e4a2bcc4830916107a1e8c4b5056e0b040c784ff09160b2424883d119e112d60c684b48adf000415b82af049513ee45988cb189623ea27bcce10fda0be447444b589f60cdc1aa84f709fa12d227dc4f7192e13ea2b1c32502a2157e20282330001147e439858f103113ee245849505920c7c1b084fd09ee06040c68337055e13ec28f805f0ee214c625285308a3f03c4075805306c6324227dc0f101d60b0415781bb00a2058428f816f09f5147e450858f103d13ee27d858f0fe21f0445d44fb8fa61f0441044f589ea23ac2c7882889eb07ec43a8834896b05bc25a44ed915e1e54415416f81e203bc0b744b5896a32743f2890711c912d63f282bd058204fc16682f305fe0be447884b511c9134e0eb8146899f0a2c12544cd86120c1c0a342c5845a0b1225ac4a109a511e608188a5020911d6256820f08e7045c0e88118872b11cc5a48395183111ce2398c2508262d2a239c40f081a2d42237c4ab05e105ce24c8500827305cc09c810088a3103c68d443b8b56136c687859d08be10ec20e443993d628a42098a348807100c21ac435081e104460544359822104c6024403968e2d042068b3e87d70f0c5908b1d081a2c6a1e1cca1082610445ca43c189d6056a1dcc20f095a15ca1dbc05108a201521d2c3b70a850e7e0908ceb001902060488080873b10ec1f9845b092d0e6616d82d907e6316a185c30b109a133a1b7c41118e9090e09087c104860422194c1670f2909d625682748287129c0a1416d81d205b20a2c5c7028906ce25681b2861f12b41ce430d89560c3a17ac4a106190ba627483ea822313740884231894208c210cc06d0035081626d8c9c835b06442af417d8b56166a041c4ad035a21641028082826f128c09b8116817706441b180ba810734640d681b311a901be1c08218805f05f40178a3d078a01bc559808311fe2ae2041c08305c3136c12d40b787be02da0f7c5ab1935060e194850482fb020c64c82f505c207bc0c1802f01060ba41b783c502f90dbe56a85230ac90ba617081ef005e0ba404142f58106326401782e103de060c04182e9078a05f456a8565158e31bc24f819905862c0a0bec40f059e05f41de42e9948e103c6478c4914990b860f7802f00de0b8457b840f0bd60c9419e897e85c3020c037802f191e29140f78ac515ee2bf420784db0b560c9464b825b066e0cf45698afb0a02141c4bf83590732076c1d989df1232150c24683ca83df020c2738c97010600bc0c182f505d234ac1b78c8f078a020c273802f05920b840f780f507e225f2170c3c50106139c0178097074a0b4417b82e1066e11cc587436f8106139c12d42f58106139c017806f059229141e28d2b04b603d40f781e918c625fa0c1c02f010601bc0c1839f06de020c27482f486df060c017808300de0dbc1cfcadf15c2183c6478ae686df00bc04184e907720e7c12d8c9706de0f04563436f878a00bc041840f064a0b3c19b833d05ee0dbc4c043c195aa108c581439f810613a40178c97073d0ee60418249005e01bc57b8a45078a1d74659897e86df13a42d5836e873f13a451f8a4104b6108c525436f8302141a0c1c0830592060c0fc80f485eb05ec1f54183810600bc0c182f514860f14273825b11fe2b9217ac083005e139c1f5816104b6139c17a831915950bd6164864101e90ba6273825b0632292a0c1c02f010601bc56f82fd00de00bc04184e704b62b4c562852f15f503d627385e6816f0b8c2f28108805f020c26d80f505d200bc0c183c5016d060e12d8a5a816f03d405b802f04b60e7c5aa40f58106136c037802f14aa0f1405b8b490106096c5a680791106247c07a8b19030632cc4c440f580de00bc0418c97164a096c5a68c8f169e29541e2852f01ea2cc205bc0b705d202dc04184e7005e096c52d83c508050836122820c816f020c273802f00de323c12d8c97169e2c945a680b7163204b62978259166102de27382c908e900be04184db005e02dc096825b06220f1417b82cb043e2a62017c0b7078a04b4041825b005e0c441df82f714d216ac678402f825a0c440418c9704b6323c05b83b907820f0c1e2812d07b60bdc17a82cb108e212c53a8aa5005e2a041738199189631a41b7810d046a08dc0b181ff0b4900be12d8c9714ea323c552843713aa2124425884700ce25e4173836306de0cd42378479083206440d780db021a0424029820103fe047402d876302d6) (q (ReplayFast.packedGroup 6 0x2212011c0f101de1a84011865e8063055401980eb01da03bc17f831d0006108419e803102f6205c05986bb0d22021c0428c950e0215a4373417b80660334014817b004910860198845105602cc1e8c0cd0152157c0c1403187a2205c0598031081b05840f743d1806603ac07680cd00521aec3bc80b30faa14ec41e402981e203ac07680290d76008c336402981e203ac0768029004e198218ec16f02a90bfe0aa816f02aa000c17f8033063a1fcc63a84050b590c7607880ed08190bfe119815b8002120c245841c82ab03c407682ff063a0554210815b07a2103401980f101d6204c402841318ea1fcc2bd86fc8843056c0aa831d01e203b41e887f9081b060401e43d181e203b41e887fc82ab056c0aa8421110a223c19e8325081a221a210c15b02aa14542108493043e2402210c15b0841145619e842191ea1514477441b883600cc21088ef07ea2402210c03318ea0dbc20788f4883720dc2a2882e87eb104c63a415b89060adc24582af0226107c0ad4155863a0bfc241848b118233fc3ff8155083e02920aac88111c2120c07880eb0916236c21084130002147c1938325015a0d8c014805702aa19d2012c0f101d603b439186af004a19a218ec14b056e0abc125811285ff08cc089421b90fa066444641b98166060e06680aa822715e4000405f8906122c206841b0aed00ce0198861005e21aa019c11309060adc24582af0066092c10d403380660cdc16c805f022600cc19b816f808207ba089c033066e33fc3fb886b005e218416e83bf0b1e07a42a28877192a092464181e7032207f4089810d10ad056e052824a80bf0bcc019833709ce31bc198836305d60b8c43140338066219c26e805f190e21ca02fc1831032017c3fb803310ce142c0b781910336068442e885702b605840dc886105fe03cc3bc88a285ff120c0788495058203bc1a682d90e4a0e4c2578647060e0fd20dcc05f0fee1de43eb853b114505be28581831032017c3fb803310ce03c416082af01de06e4431816f069a191c3eb805d009619dc1b18d15037d05be02f87f7030620640dc886310c205bc3eb805d00960d8c0b88491092a1dfc18e831b05fd0c8e0b3814e837303c4077837105c6012c179805d00321f5a0c1c0f101d606e43db885d0066219c02881b710e6014c1b181910a2a054c0a78539046605840c18000837300cc4338cf510c603c407781b90e3614a400c41b990ae03c407587d706460d8c02b81910212049c0dc432387ca06e612d886e80bf00cc43380f101da031425a8860806700cc2e9831f00820a12019c5d310ba03c4075803300be1dc43bd805680bf00cc2b1831f00be138468f8819063e174c020885d01e203ac16082af10ae06e40cb86730b961c7a019c7f70ac6174c42e831f008203c407584950916059c42984db0b56140c28383610936171c28d803300ae20642f283228ac70c7c2b185d3864a10142e98001049221da2f2c36906da218c25388728ba7104c42845c78202171c02045bb816600b2191c34d0646219a2c7c83918c62142294c36318e1147e440882518ea2182282c4e9192e000c16082af19061dd40e042ff81e203bc00f82bd056e0b0415787d710ae21943fb881905fe049c02e867085ff0af415b82c1055e1f5c43282ff10c10c6e15e80f1058203bc00c8146800703c407780030e36325418d82eb00310c6e07880eb000601440d88495058233042a187b709d2124415e80ef19ee14a40a08019062e05ec1a6850485f713a40b8400382b2163c07880eb0f6e13a415e80ed056e0b0415785bb0636000c42b8cc1028e219417d81270ce21b3c28f88530be205ec3fb80230eb1147e16082af057a0adc0018cc110ca03c407587b70a5e215a001ccc10b1e16ec00180f101d61edc15e82c1028e011428f80f101d61a5c08483631a8d147e15e82c1028e147c2e3c17b0201000e274831b0b1e03c407587b7057a0b0466081470b8e000c2e98cf90a3d174e07580ef0d39000e07880ef0cfe1a9c001876c8b8f124424183e28637124424a825b063516ee2c780f101d61edc4568c83032204240938cc111d114a624180f101d61254029852900a1163e2c785ad849200022c7c7e90906122c20e87d719ea1f8c1ed80f101d60b9c2bdc36300a515be272885e8a630cdc10f452983620e2a021c0431106210c05988028a3f147c2c788b88a4b15ec24d4045915a01143ef40478b36011a28fc121024e227a27ec605040513d626e825a896b03c40768285096a00da276c3bf188d0f46020803c871b0d3416c404585f622e2021c8ad11d6120c07880ed092a0b041578829072607040d080450cc6010c36e40c7895a031a020c041095a31bc2b1405f8a3e219a023c19711a5010602080f101d601441e880530a4a14a424d404189060104245841d02c215ba020c5ad090612541c682af00be0f4407880ed118e2314411804109fa23141b480f101d61ff42768047067a230463882d889db1364276404189ea0da407580ed00821af429887fd09b2009427687448a6303c407684fc89eb0da407880ed09ea13f601b833703f513d6078867901da1b743fe84d9004a1e1c276c4fd0a610f462d683d109060af407880ed056e125416082af071606ec38d818d09da231c46988ab10461ff42bf81a10dba19e401285ba89db0f440c68483092a) (ReplayFast.packedGroup 6 0x140a148c0530522015218bc20f18b90c4e5c182eb8a8a2e2215bc929170a049c5b3429987360f9c217829903da184a136c1210246251a10ec26d043a24f2136c1210246259a12ec47f091a0f8a0bec4e702df12e40c58c6d07520ada09fc4ab02dd04462c0849901fa13540ef813e81df136c0be4039822203141bc8724806f00dc136803881cf19042ab40e589560972071c2ef05da03bc000400f9192039c42d80e3001e230c1ed885a801f039445f82eb0612003c3f042eb8956216c17583d305dd0bae07380e381c6023a137c3bf00fd003e07380e905e60c1c00788d10236049c09488a704de2252027c3ad009d039641f83c501c90b4e25681b308e60102163c37109e50b06571846917d9056e17887c502b508c626f86a880af0a1c02b400188c60002051c231102a193c05183f30886118c0778042857b0b4c3b042b789ce0314169841906650abe1798cc2803b0c5400e881481030d742f14073820a04040f4811b01021e846614027804e034a027c04f00e50aa62578116852b048c07c4275852a09d20d6c4e70359035e13e845701ad0a7e15482b5037d0a760ef84cb07650a661f382cb19510a162c3804284eb11b406d425f84be0a1c020426f895e1532069c72501a6011c1c6415b98da056c683425d87c20bc210ecbd302522dba10dc3cf05b906b620b8332831f14040ed818e82f713a427285bc82f3112c1378cba81df0e9c02fc31305b1004e077805f0026014a0b7c4e700dd0006000839882b700041ce4155800211e20a7c0010539044e00085b281e3000413a40ef80020e1a076c001053103ae000821c81ab000412e40678002019a062c0011a2502960008d1c80c70004031405f80020ed202ec0011a15015e00088a4800f0004003404780021b2a021c001092d010600082c68067076c1d9402787021c9200ec137003a089406a402586e2066c68b814f0a72176200fc2eb05b1000e30686e8800300940018887000200a400f85ed1105007e01983db05ce22341b183710e362072000c003110e00cc0128885191e2234000858b1105000600180250906122c20e8c8f0002092443e823302a6064410d8cfd10f5000e01284910906122c00f8003083a000464782330492232c27d84ad008d000e01285ed003e0094273802911f600cc16082af11ce325c00188b3037610dc013882e8053139c643401f804a00a42738c87004a00a416082af008a000c0dd8027004a00a40208045080a007c07680f1018a31bc255801f0066010c1ed83110f420ef2022c4e7192d000e27382c1055e000c12481c102bd0106012802909ce096c000824909360004119803301e203ac16082af095a12ac0dd8045008222a446283db05ce10dc1b180571045011601988eb07b60b9c1b18334808300cc62588ad06220bcc02080448053009424180f101d6125424582c1055e107400082330492323c02e84ad095606ec1c58057005220ac463864511e50176000824904661244241805d118e23cc62588af008f083c023854707c5017620786810002092438d8028808f0ee42cc849a805300cc0008233081e31d415e82b705820abc0df8823106a312c410820f12060a7c2bf882907b61efa012c483056e125415781130466092c6448025093617a40ab80270722106c4478887110a017c40e4025855e0adc089824b191212ac24f8751055e0adc12584830916107c012802911ee23ec480803111de0f641b183e505c61fa4179804080630d9c37e402980661b641ed83630a8a0f644828c4f11e9009667d88e680470d3426e8500803f00a402384dd02e20174014801f06aa011c67a8025101e20cc01180b31091009602e8029003e0d540238cf5004a0cdc63d803105e601043e887d3113a008a02ec0f101de02943ed805d003102960238025003e0cdc63d888b09423354014405d804a072400f4047805213d400f8025066e0b34012849509220c5c27b804181e203bc00c4031804a33b400f40298916125400f8361096a0092013c0f101d60142012c8dd0916125400f802500420d8407880eb004e33d446c805306d600ca013c027004b007c3ff8025050a05e402040258ffe0d5400fc01f004a33fc3ff4025803e0094013c8251102008c0598840804b007c012803319ea1c6c46c83630db22372012c01f02aa00940148824804b007c44081550066033401280410492056a012c01f01e203b401e80250ffd008e1e88032803f00c4052816f02f6008c0aa84e7066231bc01980cd007e139c241849506c614941fc804900ba007c6478392803f03c4077837f193a0bac18d80470b36007c49e4023814a0554018887d02de05ec2738033055e0adc15e82c110aa0cc41998363080a06b41ed888306fe22340cd87bd009601340b08027010e008a0d6c2af056e0af41608855077a0f1441d416f814a055401884e701e203ac16082af01de0cc41b1802f105e33d466588e705c60bcc17c82f70fd223dc00f852d00a102960aa8031014a3454001840506c605bc017882e82df00cc15e82b705820abc0b788550a0a1b64441417b896a0af415b82c1055e00bc404416f98ea0fe411981ac806303c4076803102de1fe401e8181008105be018817b067a2212014c00302dd00960148024804703b407780230d2105ee0aa817b02dd0bfe0c885be82f7055401885ad0f32))))) (q (q (q (ReplayFast.packedGroup 6 0x27ac4c5835d071d0eb610782b107571604098439f807a075405b431598de16a2186cc61131d0c2e01e80b702762aac1858b210a8a2c72185cd21163e2c741f981d581c607520fbc4e9193900f609d81f7007a02dc1858b3d055a3484558858b16890c2e05b81f7007a327426d82ac85eb160462141f7805e00f65a08715016e2c740fb8b5b02762cd401e8b4b05ee0ac42e48b5c807b2c746378b5f041e34fc154878116ba046c0b0816713162adc52c803d1246053c4f58223919e1654322414f861a0e9c0a7838e83ef04ec38a8b35041e04dc49181f716960ac41c38b5c83ef083c15489030236064407c879d02a502de05b8c6f165a151405b8b28822316dc270810b021207f40c88c85089e14da05bc111016e31bc11181f70b250bbe2a28b6485db15145a842238a8a2d8a0fbcd3f0a8a0bb41114111816e2c7408882b116b904465ad82590e2a2cd205bc13b03ee02dc63780a3022215bc2a28b5116ca162c55e41119a7e0bbc2a28b510b162d9205bc1f7014604ec5a582b10e2a2d7405b8b348147028c183811085df2acc55d80b7155d0bb612c8b6483ef31bc0fb82ad005e07da16ac2f9073d07de38a8b1d03ee0ac459a82a196b609645ae41f798de2c740fb813b166a34fc1508b5e85472d7c59a82a196ba08845a541f7827634fc59a8b5d05ea2d7c0cc844518d2054c19181e903ee05842ca898b08620a84467892300da27aa13cc2f709ae02f2139c36718c909ae0f48cf2816f0d9c0cc80b6844f151459642238e2a2cea110c19906ce312c2c8851684130bcc10c413b96a604ec2568c6f0839075610784ad055211d41d68c9702920acc110822f02be079a098c4ad0ada0a8c13981188113160425687a301120c2c05c83e1026205ec062826a81131f0c3d18463060e12bc08a8d0109aa075429083ab011203141ad82d482f712b4104804104f2240a09dcb53083a05ec6478b57044e2c9c11182ef02760ae44f481f9020a31445998c8302ee0172113c54902f5088e5a9841d02f6323c5ab8b2705da0bbc0fc810503ae051c1118227166606642b042ed96a62484176841d19822ccc5938c8f18a22d5a176c2ed16b215145a942ef99f205ea176cb27024e0b845aa417b96a62c9c58d817b16aa048c2a28b59191e2d5c62883fa848b12ac176417b893e0ffc24d817b062a178c27780fc82f72c6c55a817b16aa24845a9824506ee2d22122cb53083a12ac5938775192a2d5c12c8b32800312ac00082ee82f72ad45938b1b1242048452b82af0223160424f849b022213541598223040e057e151817a800f001c0af423180c60914118441d8a8a2d6220dc1e9077e15d21ffcb53005e2cfa1fdcb33051709241a4417b8ada0a2c2cc817b099d0fce2c58b18844f0924174822703cd01a6034801887cf0ffc1fd8018802b00541f38c3306d2309a1f3c37106da306a1f2c54517e50df62a2894e86df0f34636432f92762584091892e81370de41f940998136026423e82ab01b50ade612823b16950846179871281bb037412e41af8a8a2f82094c211056e06bc0948bb6859715144f042ad8a8a2d1a12fc23b06dd08fe271825a835f048415b403d81221e4419b80f7198600240b082cb00b601fc058803c834f0d3401c82dc82bb15144d84007834e06bc003825f02b906960d2823f008108c611f8231008107762a289ca83b30484628418982ce1f0204bc2f9012d056e15681dc814b0d546654011802200d200fc34f18da062c052832f0c9e007c0c4830307020df40ec8042814b029424c832d02b50a9e1f282a7093e2e12153c41b07c60a9c17983e7093e0c4456542a785b60efc20d849907c6127c5c782a71595106e24f8b9c882f31b40c584b907fb093c1fd83f38706010a1f3c49f171d0f9624f802f17390f8e2558cd487b3049c62841dd83ba0eda182c305091d03663be80d908d60bc21e8c2ab02910f162a28af487730d8c1ea428980da0c741448050876b0bc426382908767049c15c43b1877e02f2147c28f01b502d6286858d016a196c2da42d38352082416943ad895e0bb6686830900030eb400082ec875b01943e24349887602f210ec0f30439089e11383488753128c47c43a789561342135c5810aa209ac2ba42a38ae211942b6410186ba06340808c7c853b1e3c08a410182020b7416c854f0a12141c26c829c81c71284071425d8ae615b4151825d08ce0fdc02143a58a8a287a1cec54516e10d860de81d30e1e0702142ca8b033229e2133c585008107860f083a48457130428c41db85260a1c2ce40bd817a0a142eb82670b56154411581db0082136c1fe43518b42117c2ce434983ae32d2142c5ab09b614042eb80bd04ce1544115858306920a141fe804086930d241a8804308320e62142c5ab0aa2160c26d85010bae0a141ad8357008616e41ce42858b56136c28080bd030e16ac2a884db09360e9c21e841d08fe0d82044c2850a85000e00185f70116022434443a78ab203ba1cdc43d08ba328a05ec1ef09b616ac28183b10aa2175c05e843d0736010c22f839d83ca16721cdc5ab0b06154205ec4db017a03ba1ccc5b901dd084615b894d024624d2104c211041201021c8c1f303ee01021c3c2f90b910dfe06282dc863b01b41db4115895e0452071c30701c5009626e834d004900ce2d582d903de00cc280431b8b56) (ReplayFast.packedGroup 6 0x217c4f740eb805227942738c6f04b61294075410d83822612075cb3906b22cda026c197009902966478b908053008c09480a51706069c01440a5825203ac014802309ce043404d848d014a105c56183db0f2624a412982e6821b00a40948023021a069c0b7410d804600a4094813f0332312c086823303fa079c0f481a7132629841d88c6282df34fc5c3413f805203ac0948023027e0ba40b081a71326298456186d906c6345419b8c52827f139c01180eb0252126c5b98ac1000a0f6c18882e705e60d8c16d8111066904a601780eb0046139c0948319173903ae0758028824b31445b940eb827e008c07581a716fd03ae011802f027e2e32037c4a100dd00a601184e7005203ac170812513f205bc02389f282df008c16f82c90601049607580290046139c092816f008e2e0a0b7c02309ce011c56183db084a06b2092c2e101d6008c0178b9d19b603b66478b9e81d700a401180eb13ea27e4076802f06de27ca075c029004603ac0f18b9f03422b2410b83f881d7008c273802f18de011c2558b7e805305bc011802901a627ca014c16f024a00a4075818b0046034c0d6cc8f170d062e1b884b705c503ae01180ea8053041c0e0802316e6008c0c5802916f5062e1b882e305e60e320b7c2e1024a00bc01182791739049608381c10bda049401180d316fd049609480230b120c7c0178b9d13f2265c5bc81e3173e065c44d889914ce317c6338645042a04940fe8233046e08d40f38609159207a431183f90372318c1b98427082904a601184b101d7139c052c2a7093500e603683e6804700e40b78067007205bc094802305c2139c075836b17b6303409181090332029460740eb85c2026c24284e7012e10141aa87608137139c04d8331066a1064075409b8706026c07581ac82df05bc094802305c2139c211841c82df008c01c812905c211142738379031605bc50c437989ce05bc577418b89ce062c131819706c60b0c25c8c0c8317139c5ed8bf507fa062c1bc444589ce0c6420ec41d1461101618c896087fb284421b8bf684a70d8c2244129807204a4033803909ce094c011812907fa00bc170852f1436323c21b8c1287fb139c170802f08462bc21b5c4b900ca105a142c35915cd05f66478a36825300e40be812884a7062c24d41298072008c08384e704a60b84142802f07fa0f6c1b582e706c60cd4224840502520ef408480f901ee01ec0a680ac86d70f6c2738bdd0f2624fc1b5844886eb0f6c173837505850ff601c8add014a2bcc12c8af0850b0b840178a890246323c142810884a700e4011825307e3085c36c425385c200bc4ee8add032e0b0c57840398072061e12482e9190605840c88252822310640624039822200e4088802307e20ff44d589a705c2270c12c85e1030e27121fec3f1005e268417089ad04b2323c4d743f187fa0fc422981e901e910f60c8805487e329fc07a83b107e10ff601182e109ce0ff4017843d089a2b7221ecbdd02ce31a4217cc8f18250ff61ed86d906c6076e19a840507620ef2088c10703820b840ed811107fa10bc0698970885f059c2268c6903c628da1fec0d31415076e170802303b60ff40cb8c8f0586272421b898087fb0ca40edc1db069b0b8464784e7069a00ca0edc2e10222323c0ed41118222041c0e0cc6f094a0702088c02f05c204441fe43ff991e30e2088c02307fe044420ecb09191e10dc61c43ff946211344b943fd85c200bc0118a1117ea0446091835907fe12940884379824604421a7c4ab00dd076e5ef8a0b06b22f72011cc6f0956008a0e7c94714260ae45fd4187866e332a011c4e70936061c011849f03b6129427381ce83b7127c2528be91372113461341cf8846309a011c49f069e076c0e7850b09ce0ff439283790d5616ac01143fd89ce108c600434f83b6073c0c3849f069e2f5c01cc0390179076e017842e839f142c0c3810707fa070627382e91906073c0e085ab03b50ff624f841d069f06641918259136d062e1fe804783160d3c25c804706650ff60c58c6d097200141fe442f98de12ac21743a387020e8a1ffc3ff17ed10be21089b505c23084297844d17c91086637818789ce0d54198849f0b5607bc0b981870a310ae609082b8883b28341ac8be687ff131451943f3836232e2151c3f3054602dc09d43f385460bb6096803d09560bb2151c13b025a0c5401e8b1d07fe107416f8b5b0a16126421182a2861b12ac01e412d862a00f409d812d084210bc21d83f3094a2d8455d81230a5e0f6c59c87930c7e24944f781090e220b9c0c8816706c60c3221dc4a5163d10be2528b5c884312ac2528b4e87c30e440f3412d827600f418a812d016e2c741f0841d895a2ca21f0cb5b04b214bc59a412d862a00f420e842107c212ac096442189562d3220ec4ab16310ffe01e84ab16950fee59484a916b90eb61d68b2b095e2d3a1f9c4ad094a2caa1f0c4ad09562c921d6c4a9094e2c9218ac49f007902de1b3832707760b9a01ec03d191202dc01e8315073f31bc078c20f073e046464b80f102ae1c821cfc20f08ea045c098822f02910c5605b8c6f007a3224185c20f075500f61cf8c6f016e00f409d830b041e15145a883db0c7e0b9c4f8836718ba2d92185c545157900f655b839f02760c54637830b007a02dc1078b4b075a2d6c52c835312461e043ec816102ce)) (q (ReplayFast.packedGroup 6 0xafc0e2809680cf2fd403389c28117008c023803f05c2162404587110a5e0afc0b58169001e23340ff8097840214f2045c28b17e901d60b08c52808f00fc1708b091492048c08482bf04f603dc0e280f903d607b42c4886910da14f201fc0a7004604b4045803f008e0b8404d8097015e01d416b8c8f035902be2078c49005e323c16b8a8a812f103c624802f05ae10ba045c187007e011c04d8023012e04b4091840f019603e40f482bf03fa079c11980ad015e01ec04583428197103c0ca8c8f029a2a0a04bc04705c2008c096802f081e025c065821f064e0cdc1b182dd077e0d0c1e9846f02dd032e60087751825025e207802f043e0c9c19b8363012e0b741df834307a611bc5f3840d18d1025e2f68c00807f00fc02382e10a5e025a053c0230515025e053850f15f500fe02382e10136008c04b80a7025a048c01f840f0196065407c810903d6053407b82bf038a09ec10181a30bfa180a053c02f15e206f406b4097808e0b840118097014e05140c7812c829b048c193836301ee0b0c0c8814d18ee01620c7c40f043e0c9c19b836309560b7427682f0828b2b7c12c819e8197290c12c818e814f025c0178add15d61dd412c8af2812f00bc5788ab9081e087c193833706c60b741df83bd07a611bc57d4047808e14bc04b4047812e048c04d8023014e011c0a281cf025a01d61ed812305861c4436c80f9032205341b18059019602a403a808e839f073c04b81230046029c0238145013604b41ed879312860b0c36c831106ea06441b182f3134a015416c80b300b6327a0e7c023012e048c023814507b61e4c017809b17b225242268375135105165708c510ac9011e01180970246029c0a281cf03de048c104844d18a2011c3ba8cc3042226fa104c5ed17c507be04b8123039e048c01182c301f206440f482bf03fa079c12381ef12862544628877512b907be04d8023063a07bc22685ed136507be1228be2839f00bc0118bd917fe1dd46288c08828b048c0a28c5115c1029e53e8c510b4d025e170802305162c0c0178c0717de025c1ed831105e6323c16d8c33077e312c1de82330b9d025e04b819903b20c8c0534097812e306a01cc0390795070602d86ec8253058409441bd86ce21d432882e2835b00bc2c58bde8343016c2dd419f991e2bf20cec11b0411064e19e879082fb0d645fb416f991e309a09fc4db07be0c6a094c2331a1e1f2c0f7409b8136008c09640d5893e035206bcc8f161d026e17080230136035c09440eb991e2a8206bc58901d6035c418882d1462274c09182bf058603e407b821304f607140f6853c81af00bc307845102fa048c15f852f058603e407b821304f6071406b831107b61b64179834306ca087c1df829905b6209a075c36901d6013423b816f08d206440c9852f027d064e6418bf48253008c170809b0252064c5118a310eea28cc12c852f1421064e0c9819d0246103c07c80f70586042c0b082130a5e035c0cf844d064a053419b80af015a022c0588343007601ec4b6419f941a1dd450a40d784f6103c4ed8327029a02bc27e80d6833b064c0cac123081e03e419380f70586042c2288255033e06542888213097612f42e283ed0ed1064e2f68a248253008c170809b01d604a40c981230a5e317c5f2877517ed064e6108775187105be58481230a5e317c571412985c2008c04d80eb0b1200bc20784510252060c63a825102de048c16182bf18be06740c981ff047a181c238860882df323c1708107184e304c2558245192a036410e80bf02dd04a607581a10246317c29781290eea2b7a0d0cafb0eea2c3a075c12f06b20db40d083f91611026e075809b1456048c2978a0f18a231bc2528a2c8137026c21b8359160503ae0758a2114561dd40918a2d18a214bc50740eb81d6026e6478c330a5e026a0a2caf70eea2c12075c50b06b205140758c2d005e0914603418f991e29320c5c1a1081105be08381cf161e06f40cb80cd0e2d051615c835912b504a61428ae481d730741ac8c1a81ab160462b40a7937a306c603895b06121c4a026c197064e0134053815281372fc42628c32812f1dd4619406f820e04841974047991e3072014c34909b607bc2d582410492063a012cc8f14d5008e011802500522c72011c0470046009403781a7168101be0118025008e139c0758b350252262c04d848500de2d2c04b892304b61d842168b5a80df0354037868707462d745ad83d9124504a62738129169609945ae8ccb066e1d042f08b5a8253035403782a081d7008c0128144808f03ac0118025008d043612d8bf4808f27ac08684e7008e2d02086c12909ce05bc5a5810d06322d746a18b5a82df078c5ae835902e22d6a0a2c52f0bde2d6a09fcc8f17ed04a62738b35023f108c12d8b5a812f139c04b402588420092086c37103321e540268c5f06b2319c0b2827d023e345c0a2804a804b00940d3813e804f127c38a4025805204344f18129027e009c63780250875009e09f810d0052009c58c413f805204340178b168253041c014810d03822c52086c0eb034e03ac01484e7021a261c1a7898909ce0b8418c898c821b00a4086802f02ce31a42268b450e822d0a086c02905c200bc597852f168503ae01480eb020e04344b784e718be048c12d898c81d700a4273810702520704075412982ce0ca42268c6913da) (q (ReplayFast.packedGroup 6 0x4a098c009170d03b60048ba6810700bc07683a1010603b418b802f0a8a302c60b858b15e903b618783170a8a06040768beb095a11d41078117023204c411782d30e420eac1308149004226ec0b381b681db151407641ad895a00f2076c317010603b40d1860f05ae2c4a076cb9b17e62a74583813b07b60b9436c82f306c60b64015835d1381020e04181ad0302069c2a2802f17c2300c5468af5168e1b641b1802b11be26c2015c16701660c8c076802a815b08ec2e881cb015906de256832a835b06dc2548c5d070a138c02c88bd051d06a64ac803112c506963078c1683470a8c5b241a182b62e320cfc0090ab9065602289c4831b0a8c1fd803c830f25ac3c98c3e824f01b41e4404582ce1742004c0090a16049a004c50b008a17b4004412782b20022022c04517422de458e8127008a2de40048ba10a6a2c72093c25716d901160228009022a05342a28b71048a24cc62880e3024e2e92022c009005e0754175400982b606040228b6900120b845c7404582b601145c58b8d030e27d40978b18830f06040afc20f036612b464b84750722079c120826702bd01160ad8181004601145b4418182b605145c64171895e0a740ef8cd082cb104c3c4415b82b605c40b2416b89d606041aa80df06c2235a0b2c15b159a2c7c5cf8b8702ca0b5c5cc416582b603e45c3415b82ca06540ad82a3030e05ac0c68b9513f20fe40c88c8307861e220c3c15b054605940cf8b9506ce0c9c1e184e9030d067e0ad82a302ca0b7c187860f000a096c274855a832b2b24555819502b7059416f831f09d6325c2f7815a810713ac04141958c1e2b1a0c6c16b0db1062e256830b01e1061e64b825b173a00245b6416b86ce0dc44fb416582ca061c0b2816b031600bc0c68b9506ce31941708b9c83172e0c58b860f03162e020c6c02309ce325c5b6418b8046139c64b8b6682d705940b58187970e05c60178b9e82d705940b4816b005e2e8458e82570d0a2db4063c191018d05ae0b2831282d32dcc0178b7882cb05a40b2816b173105be0048ba282d72e7c56682d7163d05a60b2816916ee2b042c58b7882d306f40b282df172a04ec0b48b6b000a127c12b85da82d3151464c8b9a82cb13d416f831f000a058e2568cd4800b00140f18b950a8a323c5cd4111882231aa002c0050222056c5cb854500122e6a0adc005022203e4011814d8a8a00bc5c441458a8a2e4a092c54513f904562a28b7c82232e545c68005173e03e45c18b9d163a008c5d0831909d6095c5bc40f9834e034a076c05b087900165b58b6916da03b45b68abf07b615145b88d2b000a0b9436c82f306c60b6c08885a281db00bc5b340eb9a7e2a8206bcc6f1469032e1028b0c818700f415183ac816b0a8c5ae40af8012005c5ce403580da063463e838f006a0d7c134407d816601f2052c2bb0375028e209809b847631aa04cc1a900ce0452039c16100e5025e26e8170811711cc15483d110fd022608184d3020901be19e849280d3115405a406783a2056a02ac089014501460d581a4808f12ac182403f8882030a00bc0f3002d00ce26d80328073104c467402984760fd2012c37b0f89002600b800900462e540178b81004a24b40148245171500a60118017004a24b40968ac7191e2e6421b89f714ca00bc5c0831105e60b6416d833700720f344ca81a100d100960118017158e049c1bb8b8b0eea143c5cc8c5116ed002600b8009004a299c0178a6114a228fc16b805514c500960048017004a011c56440258052002400b8023004a00fc096802f002e01544f98775025e2e1a01fc12d005e103c01f878905ae27ca01fc9f5119e0292012c017004616244fc889b113204b40128b83007e2e343ba818b173d011e0178ac31556011c02a8ac4808f2aac3078046805301440178017004600a40968c8f170e183c2f68b7e805301440048023025a008c01440558a62193a014c21f066e0b741e787610051014600480170b12226c44c8ac9004a2e0c01f85ed171900fe1e3824d0bc20f74315833a804b005c01282451719009600b81bd01d9002600b8009007e273c48883b3004900fe0048017004600fc497890b005e24a4096891705ae04bc4958775126100fe01f847b0322049c028403f824e005c0118055007e0ddc03382af0001019e4fa80a5025e04b2004c0170012299c4888017005e29845288a3f05ae298c647850f08f629ac0cc8a5e8013002400b892f005e24a4011812d122e0b5c4958001074e0c0c10f80c51035002600b800900aa2b240178ac280ab049c00b8055005e0ddc5bf8c8f0a1e04945c3405589e22e0a004c127001211ec0c88051802e320c5608c51008f323c5664009807e024409384b1020e02fc011812d081e11ec661800903220bcc02d805100aa0b6404c839b0d3d00fe0938017198612241798001171900860368458802f011c01f809b0b12019c010801702461c4412c82bf058603e40b2816303fa07fc100819103d2079c12383b700b603ac318806f051200243f387eb0c150026048800880df201c405860a802f0084033803f05c2026c4e1808b023601bc00b806d054a089411482ab03ce0bfc18e408b98a20ffa010c023025a019c01f82e1004211340b38a9f18a60cdc0144067808e00fc170809b0b12022c03381230a5e003c53f88cd0e2203e412a81eb0212) (ReplayFast.packedGroup 6 0x2fb459a8ae30166042420981b90dfa064450883630f6a02aa063c3e517d9030669f8c368117092c159824b03ea022a057cc030d0a2cf2023c04715b9029e1ad821a81170ad413080fe808f00bc57140438332177a012c3a70956011c012804280a301445f5405f86ae017a041c12d034501ae26d8184802b2db4009c013002901462a28be4805300a44fc802900d627d40ad8c8f00a101ae2f68051824a00a602881a7005216945c6405180d600a400a80510bda2da2035c015073a01460148051028a01ac0538b7480d7008c0358b8a80a3169402880090106029c5bd4083804600245cc806b832e054c094879480a316940cf4049992a129c00482fb02dd00a600a804916da00a40ad82df00a20c7c1f5878880a32e54002c23f000901260ca804902b60b7c00a8741000901260248015073901260ca815b05be0054024802300a22ddc0cb80050b6e0352028c15b05be001424e8c948093056c0f1855a8053056c3a080ae802b00a400a81d5010600e60ad80da805300a400a89f9005200540d38029002a32245bc803900520054690820f171a2e842998b1c807300a400a8ac90052005401c831f095a00f40ad820f00d500e60ad815f172900a600a8029005e04c2014cd210299007614380510495005600e8029002a28d4256803914663224508814913d500e6014801d02c628a400a8a3500720d9c37e89ea807300a400e8015146a058c5148a23095e083c64e890313d610e403084d90e2a28cc045887f142205c413b829304761bf43ab87ae802b3484014801d0072288c0b18a29002a28cc1b382fd18ca022c51840398b12007401484af01ad00a664c8039005200740b1810716022c340b2818c807300a400e8163020e00e402480c1041e0634035c4a900d611a2060c4a9186232245f6814916a501260838163003a0054014803900920634063846880d7064408c4049986230bc1b881ad07f231941718191185a0be41d481a880733484014801d02c600540838039031a0da40668469064e101c20581fb00920cf419c81c701d2319417383af07ae01ac0b685d50c52170428988fc807330bc2568371035a13cc64a8bec805300740b180c1019630646128af9007232245f28029169500e660c8c25184600e45a540cb8196136464e40cb82ae083c23a8903055206840df40c1803a030457c8589019503066908163003a030406e80d9040a04fc61140dd820e07dc06181370865036600e820517c903061028c1880d31514517401d805e0056083801502c6007450c8c0500d232246908aef17b63044014818c80d301a400a801d1432058c6028c0f095a2bbc0c18bdb1682233c64a8434803b058c00a8069003a285c06080dd1439030630789e6803b058c00a8069003a030423b81ac818332246908c0b15da2f6412f81ac803b058c00a8069035a11dc604842b15d9005603480150182007406c8a11095a083c64c811913d614ac51a40d981b212a400e8107041e11d4099811903c606440da818d058201040a982330e41036600e81168183020c00a806901b2058c0608a33037a28a2060cc99041e05ec060896316160eac5508353187103060608183858e06b20bdc20f128a2b8c1d58a7f06a62fd206cc18b09d2096c06c40158106005408bc4ad041e11d408c8117037e046c14385f8802b005400ec01d01b10056041859700d2058c0bd808b19320b2c1ed8183002a02dc487418394561e4c486417b82c6022c64c817b0a8a2c1c05b8b1282f70f6c2128545030d005616f82e70f26005206cc4ad19120e7a034c06901b2288c64c80f18a8a289a06ecd2107490366034820503aa02e650f8545143101a604180688117083c23a8cb7037e0a4c17a406980d202e40e1808b0946326406c8c19026e083c57c80dd062a01841ca875e81b302e4045806919320c542a28c2b025e307a05cc4f5011701a464c84ad011603c405c8c25184630641118be4817315145f58c2b183e2bfc28e8b50811701a464c808b017230946118be503361a145a540b98a8a034c601408b895a03c2034c069041e02e423a89030552046c0db80510bf101a60d984af1932041c0b8820f08ea0754481819100c2030c20180d902ae022c43f829f026609c413b829302f6079c2a58069078a2bba034c0cd07f231d40c187530e9e01a43aa4157841e240c23a8c9d0356055c1f041b7853e16040bd41b3895e327410784eb12060aa443f81a1823613e20cac369064e0eec31f41819a8628e20afc4a9195504fe1b6819b0c2e04fa045c4af0116240a09bc4c91445036e0048b9081832c040de8b0a807f0324060803f0b4102661e782bc8027057c009405789b602f42d583510189004e1878013062e015c04c8bf7166a2f945fc84ad006233545f6409980ae068404c810702c6063406d81811849036e09b8c3d185e104c06d8194826f12b4107811903221a146188c1106ce0e1c6328965026e30ea04cc1d50131069e0048b9e81330c5c0838057034e063404c8bf917ca2fdc0188bec8133015c0d38107031a02640c0c4ad0293083c29581188287104c06dc493015b0cdc0564099984a30c40de8c3c810712a415840578106004e0a184af01320e9c0d9820f0b7a15b42b981b3041e0aa4117804107ee0b1448183a701b6050c257858107221c842d881710292015c28485570886)))) (q (q (ReplayFast.packedGroup 6 0xac2d281010086131402682390171010e5198257146900ae02a81430ad628a2012c0110016001401281e30056010c191402b812e00aa012c025003d004600f802f000a012c24080050096002c030801700a20d1c1868101002230f46348161029d0046036841304760042030c051061a01540a18257018d015600b8965024216946288c3c8097007c017801f000a0184012402b83c6271412c89c2804b0014005801700a20094255830d0b86064c11d8c30804b002c00b89c70136095c4c5401f8016001400f802b0096009400b8545168e2bd402a8a1f032e0b0c1318239182901562558b4700da03241da83b91815012e01280170a8a253c090801718a20252012c245004a012c0b0835d052e05e401d4025814e0092025c01700a21f0407b8123009500ae00f800b000a01540158245002e151450f832913610156002800b003e00ac122805502ce005c2a2844d18d230541c48c1680ab00ac1228080805700ac02a81890056020600b815c80ab005c1be402b8056020402a402b8b4a00ac00b8545031207644e6405580a2005c025c54500aa25a2015c0170a8a1134484401f800a002c2d28017003e09146088c0f04ae2d0200fc0050016169400f80dd181d007e002800b002e0144025802b003e038c05c830c805700ac040c01700a2062402a808a805700ac4b0811b060e339a025c0050016005c028804b003e0c34080825901fd012e091802b0312005c12c8098805731444b1400b800a00ac00584ab0a8a31bc022c05101d900ae02881a700171694002c0050056002c0178045002e078c15b8c4b1845011601780e8801701440178b8c800b00ac00280450102002c01780510046078c02580430f3e032a025c0510046078c021810902a6046c11982070792016c04982170095024e4f586851469002e0158045000a0204049812105f21f04218810b02c207a40fe81e700161162049c02f0126035c0178051004602bc05184f5017330e412b8c3a814713d45ad409380a2008c0f180ca810300ac0028051008a008c01780af0126059c63480a30ba20202051cc3b047e30f2049c0510046024a04cc9cd0a8a2712049c4f5011707744e1400580a2011418f8107000a056a022c02b005e01140458b531a7e0402022c02b0116005c04980990146151405b8aa7008a2aa2051c017154608840754099805e09cc07540938056022c00b8051012600bc05780db014602640a180d9161a065c2344093802e014401782d5015e036c05180990286259461d80931a8630f204cc099138d028e0b3833d18a502660518098815f0bdc0918295097e0b3c0f48526815b08640e4838e8117014469f815a808b14fc07e80e105e6046c17180bb021100ae0158045011602b427a80510052005c62f8123182a151460640ad80a200a400b80b88117011401580d280d330842a28c28808b01440158029002e0114201808b074a065c05780170a8a1e24605404580a200ac0148017008a03a40818069144215ac60f406980a200a400b85451a7e02b40978c2a808b01440148017008a04ec034819702a608ec58382c7018101163ec80510052005c02280d90a8a27c416b89e081b328d40a189ea808b014401481bd002e01142a28975147611340c04045946a25cc02289ea815b0144014801701e101a60348a288133088404d402b81b200ac04c80ad002e078c2a28c1704b213d460a40ad802e30445a0825703c6303a04cc0d90056005c04583a1002e0ab469f8545034a302a045c40318223014543808b1682124c05689aa805703e4015408198d2078c5ae402b802e020407481030056307c12b8d3f183900ae00b83d5043e151469f8363066e2a5c615802b05b20b7462889bb013204844ab410380a20bb2074c01718322d2c6128045028626d2040c0e91a7e044400b85450206066412c83230f3e30d44e0808112bd044602880170222183c16b857c82230a8c1774103802e151406040e980a234fc05a80e90203005c6178257186103a600b80e9037a03fe0a18c3c81d319740de8363154200ac4e2403d894a00f2008c283002103760ec894a81b70c545ad40d980a234fc01c40d789c60e1422440c9870201b41d38290818f34fc61740959a7e305a049c36703320b8c0ce810880a30144039c1f900e603e407a407383f216ac2a98349048e040c1178154808307e409c8073020a05dc106804080a307e4049805080cb01941c5405183f202540288cf9020a046c0b0827f09ba03e408581fd192608cc063802f14fe2cd44d38c6b039a314a063c9a117b629e45f08111165d018626e834e80a302540638051005e17ac04a8a7f00a2269c19e80d7077e33c40648bf903f2041459a806109fe02cc209870281af32cc028c09500a203560d78bda819725944b182571245026e69f89c4811730445a08403013501ce0f88c7e80a3041c065807300a233e40fc810503ae0352039c0cb011601ca06ac0e301aa154c27f864f0111022e045824501ad022e08380d701c602260fc808b0111035e2a285231a7e30aa039c0cb00e5035611784cd000101ce0fc810502c201cc12282b702a101ce67c81f9020a075c083807301c6051c045c2ab026a022c649407395222be44a982b700e60542065c10119f2046c04a80cb07ca33e408d8095019606f42a28d3f17f9032e53f89a717f2) (q (ReplayFast.packedGroup 6 0x40028003164a2ab40078c8f0b162caa001c013000600140108041191e003c01a800d05ae003a009c003001a003c00280f9008215143078d3f17a9000e000800f000a01b4002800114de004c006800f0b12323c5e180f900be00cc020899b007e103c02580b30076000c06280248007323c002800115a611f41cc846108b6016402981d3011206ec04e828d000500ee02f887100ca117407740138002003c00280130a8a136c5e24013801e001400980210082151456d8c8f006b183c56c402181f20032009c00d001e001407c82d700810036000800f005e00145918bb1001a137403e8040801b0014007802f15a22c8c0008bb11752126c252804d058e01741ed8055093e162c5db80410f260b9436c8097126a0bcc1b181610a8a01c463985ab177500060008005001e00bc00685ed177500362a2800e8003003412280f900010036007800501f2063c0204001800a2ab416f80050186294c48e800101220bcc2a4800c801f0014007800b0026046c5948ad71a7e2f3c01a801500760fa412d8bbf189a03dc05f82c7133e058402e802100ce081c0a04035965229cc56b8035127607e40828c7d02c2267c2e880b317a20ec404940359a7e2f3c0098b2914e62b5c09e8035133e02cc03a83370086021c13782dc80870cdc5da833d0082335426e833109560d8c0318bbe806b2b5c594827f006a010428e805c8027004c5df83e919f22ca401dc4db09ba2f44020823b028601aa009ca7319f200545948ad7002605840b3899f1a7e2f3c163805d003a2f341a9893b015a0e3c1ae8bb4803b34fc5e78b29093e31bc27a8bd100620102009cb2919f200540a885d104662f441038c8f179e004c49d878b05c22f32009cb290792016c53987bd00ba049c376899e801f00145d7800b803a004a002c005001e002c00b803b166a2b8c53f8bf900862fb4249833705b20bcc69f8bf700622f94071864f128a09b4661404381f2003a01dc0050016005c007854516762ba401d80f917e500ee16b83d5043e010c1b1833709561f14072837e80170014028800916f2002c5bd400f800a01440b48005002e03540178b3517f201dc00789a700de2fb427a84dd17ea0d3c0578be4801f003c1df8077002e001406a802f008e01e401d82f30b9a0864050811b0802155203cc3bf000a29fc0288107128a0484048843103d201ec2ba85570aaa02fc0bc80a10d1500ee03b8005002e03540178ced000a025401d400f802e001406a802f17f2233453f8b35008e003c0468079134e318c16882cf013207b40f5807f067e0d041f780cf01a20214309811d021501e603b8005002e0354017808f066e00ec0bc8095128a01e4218826b17e902560bc8761071e111c0b080e6811f005c16880d4811b01dc002801701aa00bc53f8b35016202cc4d387a9007700ec14d81610f82251203bc017000a03540178bf914fe2cd40238095142212640668099016202cc4d3807705a20b3c19b82f30076058407b87110236339c5fa407780ee0234047409981561654054408f80ee01ec047829507a632045fa409580a200a4002849b094a03540178a1102fa043202acbb1012a01541f88ad080ab078c4cc805517522d9c0b38ad1012f13741ed86d90ba20d8c0ed8bba80ab2ee4568842b00ba151402a8bbb03e603d204ac041176201f62a28bbb07620d1456840339a7e1c4c1ae8033178a15145df403389b6126c261803280bf017c1ab8c8f006501d65398c5302c2159a039cad714e602cc039893b00fa106c049407394e601d400a80730942314c0b38715175d01ce5398075002a314c0b38baf00e613d4020407580ea34ba043c337116222d416c864f05e62efc17282e3010e0d8c1cb80a9015610a4190862f008208ec68a8bae8127024403f408b866e0cf402085ab0b5e13740154073977e07ec02e816107e621d45e7406b802600542e1899e80af0cb464383928097233c02e4041978e006e0178bb300822dac00d804a808300bc5d980411792015c035404180e62ef40178bb3008224e41bb8ad4809703cc020804a80370b8400d8bca80d70d2c12d4057811626740a5816701262f240a8823300d60d5c02b809480d708cc0358095979608ec09d406b80d6150402b4093811626745d680411272059c3c5408b81162f1a020c09300822daa049cbc701262eb4145859e81272f1c049808b8a8a022c5e5409394e226740b385c30466081c07b811b164e07041e4408b86ba34fc170803280e715142f68bca808307e4593810502c201cc5e580410ba22eb2025cb6b00e6012a00dc545178d006600d822d0031022615580a4810309d412e406d8a8a2f12031c2e300c32ed45df82f717990176502854500ba0184504405d940a1514504806314060d3402e89fe80c7018c5028545191e2822031ca05016e281a030c5ed140101760178a0480ab013c118817f00ba027a027c3c100c622da026cbcf005e2ee200ec12b03f200741058155041e324a00ec1f9020a04ac10784ad19260464130801c8097044c044404380a22dd400b8bea806f06c4662838509663412015c2810665009605e8bc4803f037c1aa88df11ae05ac036804e8023108c60a400b991e0452002c01f005e002c00b8005004a00440f183551a7a137446f809708ba00dc20f81e10bb9004601280110016005c0028051061a) (ReplayFast.packedGroup 4 0xb40b08a3100b60064027401b87c6004a00ac0010026002c00a8c89003d00560058003000a0054000801309d6267c07c8bb500360cdc19887150116141c280816102ea03ec1158ccc8037002c001800d133e004c07c8bb5000213ac0398bcd063205645df40138002044c69f800b0026000c5e7800f0016004c0208003177e0d9c0de82e3003a0182009c0031a7e069c0078013004e0002009c003002630b4008c0110001004e00b80030026309461e8c3b04e606f46084013801a000c00086fd06c6004c09b8c2108460b0c15f8499032207f40408058802700340018001006230e4008c4df0845003e255871500010036001800b16520144006803d01690036001800b1652014458e800109d6047a001c00b005e34fc0018005001a16240078b2301f2020a007c001001a0014001802f0016003c07c850f00a9003e000828b001b000c69f800b000a00bc000800d0a8a2eec07c801b05ae05645e2400d80162c8c59580f90545001e0f28006800b044c00040039a7e00040288545000600e402480448007000426f8005002e000c2a28001084634fc12d8c3f186a183c1f48068800b014469f80030a8a020a001c0f90006137c0004003805e01440008c890262005c12d854500210006005800d000a000407c804080030014001800f044e))) (q (ReplayFast.packedGroup 3 0x15141458ada800b001400180010012322456640038002000c009801500a2001c0d380370051001e0038015002600042758003001a00642118c0c803303e4009400d89ea004a003c007066e0062003c007002a004c00084eb0006003421185ef12c100360098015000213ac12140078026000427583e900260004275801500a2008c006802b049e0ccc21f8487066211742ab8d09000e015a00cc013000213ac199801500a2008c015843f090e126c0878172801b004c1aa8001002a13ac001800d084617bc4e1400d8026000400d8d3f002a13ac166842305e617bc00a800d0026000c0008c21153e30e40598c53086e) (q (ReplayFast.packedGroup 2 0x13d40008005000e005c001800b0a8a2c42005c0050022001a004c009001e000469f8005000e005c00185450afa2c1c3078afe801334fc00280f300060a8c55d400180060004004815915f1002600280031a7e2c2c0038017161a2adc0008031160213ac2f784231611001e001800b15ae00bc568800101f2) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20547 : (runProg 6 (evenMask 217) (s20547,get4 s20547 0) p20547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h73 h89 h118 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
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
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s20547 := ⟨⟨⟨⟨⟨⟨Z141,Z6064,Z141,Z141⟩,⟨Z1377,Z7098,Z1377,Z1377⟩,⟨(R u112 Z2286 112),Z7735,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3566⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z6310 u77 77),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1581 32),(R Z7232 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2475 112),Z4868⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6650 u105 105),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1844,(R (R Z7370 u75 75) u105 105),Z1844,Z1844⟩,(R u118 (R Z2781 u114 114) 118),Z5159⟩,⟨⟨(R u118 Z1131 118),(R Z6926 u75 75),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2016,Z7523,Z2016,Z2016⟩,(R u123 (R u122 Z3080 122) 123),Z5541⟩⟩,⟨⟨⟨Z247,Z6118,Z247,Z247⟩,⟨(R u96 Z1440 96),Z7137,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2345 u77 77),(R Z7776 u105 105),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3715⟩,⟨⟨Z621,Z6386,Z621,Z621⟩,⟨(R u32 Z1636 32),(R (R Z7274 u74 74) u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2604 113),Z4957⟩,⟨⟨Z992,(R Z6785 u77 77),Z992,Z992⟩,⟨Z1873,(R Z7410 u77 77),Z1873,Z1873⟩,Z2823,Z5211⟩,⟨⟨Z1167,Z6972,Z1167,Z1167⟩,⟨(R u48 Z2047 48),(R Z7551 u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3156 u121 121),Z5704⟩⟩,⟨⟨⟨Z308,(R Z6194 u74 74),Z308,Z308⟩,⟨(R u89 Z1499 89),(R (R Z7175 u74 74) u75 75),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2378 112),Z3841⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z6454,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1655 96),(R Z7308 u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2659,Z5067⟩,⟨⟨Z1037,Z6820,Z1037,Z1037⟩,⟨Z1942,(R (R Z7446 u77 77) u105 105),Z1942,Z1942⟩,(R u118 Z2878 118),Z5267⟩,⟨⟨Z1199,Z7015,Z1199,Z1199⟩,⟨Z2138,Z7599,Z2138,Z2138⟩,(R u48 (R u32 Z3274 32) 48),Z5852⟩⟩,⟨⟨⟨Z365,(R Z6254 u75 75),Z365,Z365⟩,⟨(R u96 Z1547 96),(R Z7205 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2431 112),Z4751⟩,⟨⟨Z777,Z6566,Z777,Z777⟩,⟨Z1770,(R Z7335 u75 75),Z1770,Z1770⟩,(R u113 Z2718 113),Z5116⟩,⟨⟨Z1095,(R Z6863 u105 105),Z1095,Z1095⟩,⟨Z1972,(R Z7475 u77 77),Z1972,Z1972⟩,(R u123 Z3035 123),Z5336⟩,⟨⟨(R u96 Z1247 96),(R Z7067 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u123 Z2232 123),Z7651,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3397,Z5981⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),(R Z6074 u105 105),(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u123 Z1395 123),Z7106,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2305,Z7744,Z2305,Z2305⟩,Z3614⟩,⟨⟨Z522,(R (R Z6324 u77 77) u105 105),Z522,Z522⟩,⟨(R u96 Z1601 96),(R Z7251 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2479 112),Z4904⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6730,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1848,(R (R Z7377 u75 75) u105 105),Z1848,Z1848⟩,(R u118 (R Z2786 u114 114) 118),Z5178⟩,⟨⟨Z1138,(R Z6937 u77 77),Z1138,Z1138⟩,⟨Z2022,Z7530,Z2022,Z2022⟩,Z3105,Z5561⟩⟩,⟨⟨⟨Z267,Z6134,Z267,Z267⟩,⟨(R u96 Z1451 96),(R Z7145 u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2350 48),Z7786,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3760⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z6402,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1643 96),(R Z7289 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2614 113),Z5053⟩,⟨⟨Z1005,Z6796,Z1005,Z1005⟩,⟨Z1899,(R (R Z7416 u77 77) u105 105),Z1899,Z1899⟩,Z2832,Z5230⟩,⟨⟨Z1180,Z6993,Z1180,Z1180⟩,⟨(R u112 Z2061 112),Z7568,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3184 u54 54) u58 58),Z5720⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),(R Z6210 u74 74),(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u89 Z1510 89),(R (R (R Z7181 u74 74) u75 75) u105 105),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u112 Z2389 112),Z3863⟩,⟨⟨(R Z723 u74 74),(R Z6465 u105 105),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1712,(R (R Z7313 u75 75) u105 105),Z1712,Z1712⟩,Z2672,Z5071⟩,⟨⟨Z1041,Z6840,Z1041,Z1041⟩,⟨(R u118 Z1953 118),(R Z7453 u77 77),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u122 Z2984 122),Z5287⟩,⟨⟨(R u32 Z1215 32),Z7023,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2159 u58 58),Z7606,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u112 (R u96 Z3300 96) 112),Z5871⟩⟩,⟨⟨⟨Z378,(R (R Z6265 u75 75) u105 105),Z378,Z378⟩,⟨(R u96 Z1557 96),(R Z7209 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2435 112),Z4769⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6578,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,(R Z7342 u75 75),Z1796,Z1796⟩,(R u113 Z2725 113),Z5132⟩,⟨⟨Z1107,Z6873,Z1107,Z1107⟩,⟨Z1990,Z7492,Z1990,Z1990⟩,(R u123 Z3045 123),Z5362⟩,⟨⟨Z1307,(R Z7074 u77 77),Z1307,Z1307⟩,⟨(R u48 Z2254 48),Z7656,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3434,(R Z6002 u105 105)⟩⟩⟩,⟨⟨⟨⟨Z185,Z6086,Z185,Z185⟩,⟨(R u123 Z1404 123),(R Z7111 u105 105),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2314,(R Z7753 u105 105),Z2314,Z2314⟩,Z3618⟩,⟨⟨Z567,(R Z6348 u77 77),Z567,Z567⟩,⟨(R u96 Z1606 96),(R (R Z7258 u74 74) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2483 112),Z4912⟩,⟨⟨Z969,(R Z6750 u74 74),Z969,Z969⟩,⟨Z1854,(R Z7387 u75 75),Z1854,Z1854⟩,Z2797,Z5186⟩,⟨⟨Z1148,(R Z6945 u77 77),Z1148,Z1148⟩,⟨Z2027,Z7535,Z2027,Z2027⟩,(R u57 Z3118 57),Z5580⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R Z6143 u105 105),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1458 96),(R Z7152 u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2360 48),(R Z7802 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3764⟩,⟨⟨Z671,(R Z6421 u105 105),Z671,Z671⟩,⟨(R u96 Z1647 96),(R (R Z7297 u75 75) u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2628,Z5059⟩,⟨⟨Z1022,Z6802,Z1022,Z1022⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7425 u77 77),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2836,Z5253⟩,⟨⟨Z1190,Z7000,Z1190,Z1190⟩,⟨(R u112 Z2070 112),Z7588,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u122 (R u118 Z3202 118) 122),Z5744⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6234 u75 75) u77 77),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),(R (R Z7188 u74 74) u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2405 48),Z3875⟩,⟨⟨Z737,Z6469,Z737,Z737⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z7322 u75 75),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R Z2676 u114 114),Z5083⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6848,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u118 Z1958 118),(R Z7460 u77 77),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5304⟩,⟨⟨(R u96 Z1232 96),(R Z7044 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7617 u105 105),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3331,Z5954⟩⟩,⟨⟨⟨Z385,(R Z6272 u75 75),Z385,Z385⟩,⟨Z1572,(R Z7219 u74 74),Z1572,Z1572⟩,(R u48 Z2461 48),Z4789⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6606,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7356 u75 75),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u118 Z2764 118),Z5139⟩,⟨⟨(R Z1120 u54 54),Z6891,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1996,Z7500,Z1996,Z1996⟩,(R u123 (R Z3049 u121 121) 123),Z5417⟩,⟨⟨(R u89 Z1335 89),(R Z7081 u77 77),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2261 48),Z7663,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3454,Z6014⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6106 u75 75),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),(R Z7130 u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2335,(R Z7769 u105 105),Z2335,Z2335⟩,Z3675⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R Z6373 u105 105),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1628 32),(R Z7266 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2511 113),Z4926⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z6770 u75 75),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1866,(R Z7402 u77 77),Z1866,Z1866⟩,Z2819,Z5197⟩,⟨⟨Z1161,Z6961,Z1161,Z1161⟩,⟨(R u48 Z2039 48),Z7542,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3146,Z5652⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z6170 u74 74) u75 75),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1482,Z7162,Z1482,Z1482⟩,⟨(R u48 Z2364 48),(R Z7819 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3831⟩,⟨⟨Z679,Z6426,Z679,Z679⟩,⟨(R u96 Z1651 96),(R (R Z7301 u75 75) u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2648,Z5063⟩,⟨⟨Z1027,Z6810,Z1027,Z1027⟩,⟨Z1925,(R Z7430 u77 77),Z1925,Z1925⟩,Z2840,Z5263⟩,⟨⟨Z1195,Z7005,Z1195,Z1195⟩,⟨(R u57 Z2089 57),Z7593,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u123 Z3249 123),Z5785⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6244 u75 75),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1533 32),(R (R (R Z7195 u74 74) u77 77) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2411 48),Z3879⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z6534,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7328 u75 75),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R u118 (R u113 Z2708 113) 118),Z5101⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z6856 u105 105),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u118 Z1966 118),(R Z7467 u77 77),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u123 Z3030 123),Z5317⟩,⟨⟨(R u96 Z1241 96),(R Z7054 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2202,Z7644,Z2202,Z2202⟩,Z3339,(R Z5968 u75 75)⟩⟩,⟨⟨⟨Z475,(R Z6296 u77 77),Z475,Z475⟩,⟨(R u32 Z1576 32),(R Z7228 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2471 48),Z4818⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6632 u105 105),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1822,(R (R Z7363 u75 75) u105 105),Z1822,Z1822⟩,(R u118 Z2774 118),Z5145⟩,⟨⟨Z1127,(R Z6911 u74 74),Z1127,Z1127⟩,⟨Z2007,(R Z7505 u105 105),Z2007,Z2007⟩,(R (R Z3074 u58 58) u59 59),Z5505⟩,⟨⟨(R u122 (R u89 Z1342 89) 122),(R Z7088 u105 105),(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u112 Z2275 112),(R Z7672 u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3533,(R Z6042 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z6066,Z158,Z158⟩,⟨(R (R Z1383 u25 25) u59 59),Z7099,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u112 Z2287 112),Z7740,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3577⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z6314 u77 77),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1582 32),(R Z7234 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2476 112),Z4878⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6672,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1845,(R Z7371 u75 75),Z1845,Z1845⟩,(R u118 (R Z2782 u114 114) 118),Z5160⟩,⟨⟨Z1133,(R Z6931 u75 75),Z1133,Z1133⟩,⟨Z2018,(R Z7524 u105 105),Z2018,Z2018⟩,(R u123 (R u122 Z3081 122) 123),Z5547⟩⟩,⟨⟨⟨Z261,Z6122,Z261,Z261⟩,⟨(R u96 Z1444 96),(R Z7138 u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z7778 u105 105),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3733⟩,⟨⟨Z622,Z6398,Z622,Z622⟩,⟨(R u32 Z1638 32),(R (R Z7277 u74 74) u105 105),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u113 Z2605 113),Z5001⟩,⟨⟨Z993,(R (R Z6786 u77 77) u105 105),Z993,Z993⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7413 u77 77),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2827,Z5213⟩,⟨⟨Z1172,Z6973,Z1172,Z1172⟩,⟨(R u48 Z2048 48),Z7553,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3179 u54 54) u58 58),Z5706⟩⟩,⟨⟨⟨Z309,(R Z6198 u74 74),Z309,Z309⟩,⟨Z1501,(R (R Z7176 u74 74) u75 75),Z1501,Z1501⟩,(R u112 Z2385 112),Z3859⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z6457,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1656 96),(R Z7310 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2660,Z5068⟩,⟨⟨Z1038,Z6821,Z1038,Z1038⟩,⟨(R Z1948 u54 54),(R Z7447 u77 77),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2891,Z5272⟩,⟨⟨Z1200,(R Z7016 u105 105),Z1200,Z1200⟩,⟨Z2141,Z7601,Z2141,Z2141⟩,(R u48 (R u32 Z3280 32) 48),Z5862⟩⟩,⟨⟨⟨Z366,(R Z6258 u75 75),Z366,Z366⟩,⟨(R u96 Z1548 96),(R Z7206 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2432 112),Z4754⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6568,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z7336 u75 75) u105 105),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R u113 Z2719 113),Z5122⟩,⟨⟨Z1096,(R Z6865 u105 105),Z1096,Z1096⟩,⟨Z1977,(R Z7478 u77 77),Z1977,Z1977⟩,(R u123 Z3042 123),Z5337⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R Z7068 u77 77),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R (R Z2237 u75 75) u105 105),Z7652,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3399,Z5994⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),(R Z6075 u105 105),(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u89 Z1397 89),Z7108,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2310,Z7747,Z2310,Z2310⟩,Z3615⟩,⟨⟨Z531,(R Z6326 u77 77),Z531,Z531⟩,⟨(R u96 Z1602 96),(R Z7253 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2480 112),Z4905⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6734,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1850,(R (R Z7379 u75 75) u105 105),Z1850,Z1850⟩,Z2787,Z5183⟩,⟨⟨(R u118 Z1139 118),(R (R Z6939 u77 77) u105 105),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2024,Z7531,Z2024,Z2024⟩,Z3108,Z5562⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z6138,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1452 96),Z7146,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2351 48),Z7793,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3761⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z6404,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1644 96),(R (R Z7293 u75 75) u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u123 (R u113 Z2615 113) 123),Z5056⟩,⟨⟨Z1017,Z6797,Z1017,Z1017⟩,⟨Z1905,(R Z7419 u77 77),Z1905,Z1905⟩,Z2833,Z5236⟩,⟨⟨Z1185,(R Z6994 u105 105),Z1185,Z1185⟩,⟨(R u112 Z2064 112),Z7569,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u122 (R u118 Z3189 118) 122),Z5727⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z6211 u74 74),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R Z1516 u77 77),(R (R Z7182 u74 74) u75 75),(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u112 Z2390 112),Z3864⟩,⟨⟨Z724,(R Z6466 u105 105),Z724,Z724⟩,⟨Z1723,(R Z7314 u75 75),Z1723,Z1723⟩,Z2673,Z5072⟩,⟨⟨Z1042,(R Z6841 u105 105),Z1042,Z1042⟩,⟨Z1954,(R (R Z7454 u77 77) u105 105),Z1954,Z1954⟩,(R u122 Z2985 122),Z5293⟩,⟨⟨(R u32 Z1218 32),Z7026,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2162 u58 58),Z7611,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u112 (R u96 Z3306 96) 112),Z5872⟩⟩,⟨⟨⟨Z379,(R (R Z6266 u75 75) u105 105),Z379,Z379⟩,⟨(R u96 Z1558 96),(R Z7211 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2436 112),Z4773⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6586,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1797,(R Z7353 u75 75),Z1797,Z1797⟩,(R u113 Z2726 113),Z5133⟩,⟨⟨Z1112,Z6880,Z1112,Z1112⟩,⟨Z1992,Z7493,Z1992,Z1992⟩,(R u123 (R Z3046 u121 121) 123),Z5368⟩,⟨⟨Z1321,(R (R Z7075 u77 77) u105 105),Z1321,Z1321⟩,⟨(R u48 Z2255 48),Z7659,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3437,(R Z6003 u105 105)⟩⟩⟩,⟨⟨⟨⟨Z186,Z6098,Z186,Z186⟩,⟨(R u32 Z1414 32),Z7112,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2315,Z7755,Z2315,Z2315⟩,Z3619⟩,⟨⟨Z588,Z6350,Z588,Z588⟩,⟨(R u96 Z1607 96),(R Z7259 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2484 112),Z4915⟩,⟨⟨Z980,(R Z6755 u74 74),Z980,Z980⟩,⟨Z1856,(R Z7394 u75 75),Z1856,Z1856⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5189⟩,⟨⟨Z1154,Z6949,Z1154,Z1154⟩,⟨Z2028,Z7538,Z2028,Z2028⟩,Z3121,Z5581⟩⟩,⟨⟨⟨Z293,Z6146,Z293,Z293⟩,⟨Z1466,(R Z7154 u105 105),Z1466,Z1466⟩,⟨(R u48 Z2361 48),Z7804,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3827⟩,⟨⟨Z676,(R Z6422 u105 105),Z676,Z676⟩,⟨(R u96 Z1648 96),(R (R Z7298 u75 75) u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2645,Z5060⟩,⟨⟨Z1023,Z6805,Z1023,Z1023⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7426 u77 77),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2837,Z5258⟩,⟨⟨Z1191,Z7001,Z1191,Z1191⟩,⟨(R u112 Z2073 112),Z7589,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3234 u59 59),Z5745⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6238 u75 75),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),(R (R Z7189 u74 74) u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2407 48),Z3876⟩,⟨⟨Z739,Z6478,Z739,Z739⟩,⟨Z1749,(R Z7323 u75 75),Z1749,Z1749⟩,(R Z2677 u114 114),Z5091⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6849 u105 105),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1959,(R (R Z7461 u77 77) u105 105),Z1959,Z1959⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5305⟩,⟨⟨(R u96 Z1235 96),(R (R Z7046 u74 74) u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2189,Z7619,Z2189,Z2189⟩,Z3333,Z5958⟩⟩,⟨⟨⟨Z404,(R Z6278 u75 75),Z404,Z404⟩,⟨(R u32 Z1573 32),(R (R Z7220 u74 74) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2462 48),Z4799⟩,⟨⟨Z883,Z6614,Z883,Z883⟩,⟨Z1818,(R Z7358 u75 75),Z1818,Z1818⟩,(R u118 Z2768 118),Z5141⟩,⟨⟨Z1122,(R Z6894 u105 105),Z1122,Z1122⟩,⟨Z1997,Z7502,Z1997,Z1997⟩,(R u123 (R Z3051 u121 121) 123),Z5459⟩,⟨⟨(R u122 (R u89 Z1337 89) 122),Z7085,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u112 Z2269 112),Z7666,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3456,Z6030⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6108 u75 75),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1430 32),Z7131,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2342 u105 105),Z7770,(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3677⟩,⟨⟨(R (R Z613 u74 74) u75 75),(R Z6375 u105 105),(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1629 32),(R Z7268 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z4932⟩,⟨⟨Z989,(R Z6778 u75 75),Z989,Z989⟩,⟨Z1869,(R Z7403 u77 77),Z1869,Z1869⟩,Z2820,Z5198⟩,⟨⟨Z1164,Z6962,Z1164,Z1164⟩,⟨(R u48 Z2041 48),Z7545,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3152 u121 121),Z5658⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6174 u74 74) u77 77),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1486,Z7169,Z1486,Z1486⟩,⟨(R u112 Z2375 112),(R Z7822 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3832⟩,⟨⟨Z680,Z6434,Z680,Z680⟩,⟨(R u96 Z1652 96),(R (R Z7303 u75 75) u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5064⟩,⟨⟨Z1029,(R Z6811 u105 105),Z1029,Z1029⟩,⟨Z1929,(R Z7433 u77 77),Z1929,Z1929⟩,(R Z2864 u54 54),Z5264⟩,⟨⟨Z1196,Z7008,Z1196,Z1196⟩,⟨(R u57 Z2095 57),Z7596,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u123 Z3250 123),Z5788⟩⟩,⟨⟨⟨Z353,(R Z6245 u75 75),Z353,Z353⟩,⟨(R u32 Z1534 32),(R (R Z7196 u74 74) u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2428 112),Z3880⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z6538,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7331 u75 75),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u118 (R u113 Z2712 113) 118),Z5104⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6857,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u118 Z1967 118),(R (R Z7468 u77 77) u105 105),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u123 Z3031 123),Z5330⟩,⟨⟨(R u96 Z1242 96),(R Z7056 u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2204,(R Z7645 u105 105),Z2204,Z2204⟩,Z3392,(R Z5970 u77 77)⟩⟩,⟨⟨⟨Z478,(R Z6298 u77 77),Z478,Z478⟩,⟨(R u32 Z1577 32),(R Z7229 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2472 112),Z4821⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z6638 u105 105),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1828,(R Z7364 u75 75),Z1828,Z1828⟩,(R u118 Z2775 118),Z5146⟩,⟨⟨(R u118 Z1128 118),(R Z6916 u74 74),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2010,Z7508,Z2010,Z2010⟩,(R (R Z3075 u58 58) u59 59),Z5508⟩,⟨⟨(R u122 Z1348 122),Z7089,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2279 112),Z7674,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3534,(R Z6044 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z6070,Z159,Z159⟩,⟨(R u89 Z1388 89),(R Z7100 u105 105),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2295,(R Z7741 u105 105),Z2295,Z2295⟩,Z3578⟩,⟨⟨Z518,(R Z6318 u77 77),Z518,Z518⟩,⟨(R u96 Z1599 96),(R Z7237 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2477 112),Z4900⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6698,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1846,(R Z7373 u75 75),Z1846,Z1846⟩,(R u118 (R Z2783 u114 114) 118),Z5167⟩,⟨⟨(R u118 Z1134 118),(R Z6934 u77 77),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2019,Z7525,Z2019,Z2019⟩,(R u123 (R u122 Z3082 122) 123),Z5548⟩⟩,⟨⟨⟨Z262,Z6130,Z262,Z262⟩,⟨(R u96 Z1445 96),Z7139,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7781 u105 105),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3758⟩,⟨⟨Z628,Z6400,Z628,Z628⟩,⟨(R u32 Z1640 32),(R Z7279 u74 74),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u123 (R u113 Z2612 113) 123),Z5007⟩,⟨⟨Z996,(R Z6789 u77 77),Z996,Z996⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7414 u77 77),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2829,Z5217⟩,⟨⟨Z1175,Z6974,Z1175,Z1175⟩,⟨(R u48 Z2050 48),Z7556,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3180 u54 54) u58 58),Z5707⟩⟩,⟨⟨⟨Z310,(R Z6202 u74 74),Z310,Z310⟩,⟨(R u89 Z1503 89),(R (R Z7179 u74 74) u75 75),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2386 112),Z3860⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z6458,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1657 96),(R Z7311 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2661,Z5069⟩,⟨⟨Z1039,(R Z6822 u105 105),Z1039,Z1039⟩,⟨(R Z1950 u54 54),(R Z7449 u77 77),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u57 (R u49 Z2910 49) 57),Z5277⟩,⟨⟨(R u32 Z1203 32),(R Z7018 u105 105),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2145,Z7604,Z2145,Z2145⟩,(R u48 (R u32 Z3283 32) 48),Z5864⟩⟩,⟨⟨⟨Z374,(R Z6260 u75 75),Z374,Z374⟩,⟨(R u96 Z1549 96),(R Z7207 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2433 112),Z4757⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6570,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z7337 u75 75),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,(R u113 Z2720 113),Z5127⟩,⟨⟨Z1100,(R Z6868 u105 105),Z1100,Z1100⟩,⟨Z1988,(R Z7485 u77 77),Z1988,Z1988⟩,(R u123 Z3043 123),Z5338⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),(R Z7070 u77 77),(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R u48 Z2249 48),(R Z7653 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3432,Z5998⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R Z6076 u105 105),(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z7109,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2312,(R Z7748 u105 105),Z2312,Z2312⟩,Z3616⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R Z6334 u77 77),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1603 96),(R Z7256 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2481 112),Z4909⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6740,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1852,(R (R Z7382 u75 75) u105 105),Z1852,Z1852⟩,Z2795,Z5184⟩,⟨⟨(R u118 Z1140 118),(R Z6940 u77 77),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2025,(R Z7532 u105 105),Z2025,Z2025⟩,Z3109,Z5563⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),(R Z6141 u105 105),(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1456 96),Z7148,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2352 48),(R Z7797 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3762⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z6414,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1645 96),(R (R Z7294 u75 75) u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u123 (R u113 Z2616 113) 123),Z5057⟩,⟨⟨Z1018,Z6798,Z1018,Z1018⟩,⟨Z1911,(R Z7422 u77 77),Z1911,Z1911⟩,Z2834,Z5242⟩,⟨⟨Z1186,Z6995,Z1186,Z1186⟩,⟨(R u112 Z2065 112),Z7570,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u122 Z3191 122),Z5733⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z6212 u74 74),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1520 32),(R (R Z7184 u74 74) u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2402 48),Z3873⟩,⟨⟨Z735,(R Z6467 u105 105),Z735,Z735⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7316 u75 75),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,Z2674,Z5077⟩,⟨⟨Z1044,Z6842,Z1044,Z1044⟩,⟨(R u118 Z1956 118),(R Z7455 u77 77),(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u122 Z2988 122),Z5298⟩,⟨⟨(R u32 Z1221 32),Z7033,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u122 Z2176 122),(R Z7612 u105 105),(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R u112 (R u96 Z3309 96) 112),Z5879⟩⟩,⟨⟨⟨Z380,(R (R Z6267 u75 75) u105 105),Z380,Z380⟩,⟨(R u96 Z1559 96),(R Z7214 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2437 112),Z4775⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6598,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7354 u75 75),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u118 Z2762 118),Z5137⟩,⟨⟨Z1116,(R Z6884 u74 74),Z1116,Z1116⟩,⟨Z1993,(R Z7494 u105 105),Z1993,Z1993⟩,(R u123 (R Z3047 u121 121) 123),Z5376⟩,⟨⟨Z1324,(R Z7076 u77 77),Z1324,Z1324⟩,⟨(R u48 Z2259 48),(R Z7660 u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3439,Z6006⟩⟩⟩,⟨⟨⟨⟨Z187,Z6100,Z187,Z187⟩,⟨(R u32 Z1418 32),Z7114,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2316,Z7758,Z2316,Z2316⟩,Z3620⟩,⟨⟨Z590,Z6353,Z590,Z590⟩,⟨(R u96 Z1608 96),(R Z7261 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2485 112),Z4916⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6763 u74 74),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1860,(R Z7399 u77 77),Z1860,Z1860⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5192⟩,⟨⟨Z1155,Z6951,Z1155,Z1155⟩,⟨Z2029,(R Z7539 u105 105),Z2029,Z2029⟩,(R u57 Z3124 57),Z5583⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6154,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1474,(R Z7157 u105 105),Z1474,Z1474⟩,⟨(R u48 Z2362 48),Z7807,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3829⟩,⟨⟨Z677,(R Z6423 u105 105),Z677,Z677⟩,⟨(R u96 Z1649 96),(R (R Z7299 u75 75) u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2646,Z5061⟩,⟨⟨Z1024,Z6808,Z1024,Z1024⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7427 u77 77) u105 105),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2838,Z5259⟩,⟨⟨Z1192,(R Z7002 u105 105),Z1192,Z1192⟩,⟨(R u112 Z2074 112),(R Z7590 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3235,Z5746⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6240 u75 75),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1530 32),(R (R Z7193 u74 74) u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2409 48),Z3877⟩,⟨⟨Z740,Z6480,Z740,Z740⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7324 u75 75),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R Z2678 u114 114),Z5097⟩,⟨⟨Z1070,Z6850,Z1070,Z1070⟩,⟨(R u118 Z1960 118),(R Z7462 u77 77),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5306⟩,⟨⟨(R u96 Z1236 96),(R Z7047 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2193,Z7629,Z2193,Z2193⟩,Z3335,(R Z5962 u74 74)⟩⟩,⟨⟨⟨Z471,(R Z6280 u75 75),Z471,Z471⟩,⟨(R u32 Z1574 32),(R Z7221 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2463 48),Z4808⟩,⟨⟨Z894,Z6626,Z894,Z894⟩,⟨Z1819,(R Z7361 u75 75),Z1819,Z1819⟩,(R u118 Z2769 118),Z5143⟩,⟨⟨(R u118 Z1125 118),Z6900,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1999,Z7503,Z1999,Z1999⟩,Z3052,Z5463⟩,⟨⟨(R u89 Z1338 89),Z7086,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2273 112),(R Z7667 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3465,(R Z6034 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6110 u77 77),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),Z7133,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2343 u77 77) u105 105),Z7772,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3684⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R Z6376 u105 105),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1632 32),(R Z7271 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u113 Z2602 113),Z4942⟩,⟨⟨Z990,(R Z6780 u77 77),Z990,Z990⟩,⟨Z1870,(R (R Z7404 u77 77) u105 105),Z1870,Z1870⟩,Z2821,Z5203⟩,⟨⟨Z1165,Z6963,Z1165,Z1165⟩,⟨(R u48 Z2044 48),(R Z7546 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3153 u121 121),Z5671⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6178 u74 74),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1488 u25 25),(R (R (R Z7173 u74 74) u75 75) u77 77),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2376 112),(R Z7829 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3835⟩,⟨⟨Z695,Z6448,Z695,Z695⟩,⟨(R u96 Z1653 96),(R (R Z7306 u75 75) u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5065⟩,⟨⟨Z1031,Z6814,Z1031,Z1031⟩,⟨Z1931,(R Z7444 u77 77),Z1931,Z1931⟩,(R Z2866 u54 54),Z5265⟩,⟨⟨Z1197,Z7010,Z1197,Z1197⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7597,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3261,Z5816⟩⟩,⟨⟨⟨Z354,(R Z6246 u75 75),Z354,Z354⟩,⟨(R u32 Z1535 32),(R (R Z7201 u74 74) u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2429 112),Z3881⟩,⟨⟨(R Z774 u77 77),(R Z6542 u105 105),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z7333 u75 75),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R u118 (R u113 Z2713 113) 118),Z5107⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6859,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u118 Z1969 118),(R (R Z7470 u77 77) u105 105),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u123 Z3032 123),Z5332⟩,⟨⟨(R u96 Z1244 96),(R Z7058 u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2207,Z7646,Z2207,Z2207⟩,Z3394,Z5974⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R Z6302 u77 77),(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1578 32),(R Z7230 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2473 112),Z4854⟩,⟨⟨Z920,(R Z6639 u105 105),Z920,Z920⟩,⟨Z1832,(R Z7366 u75 75),Z1832,Z1832⟩,(R u118 Z2776 118),Z5147⟩,⟨⟨Z1129,(R Z6919 u75 75),Z1129,Z1129⟩,⟨Z2014,Z7511,Z2014,Z2014⟩,(R Z3077 u59 59),Z5537⟩,⟨⟨Z1360,Z7094,Z1360,Z1360⟩,⟨(R u112 Z2280 112),Z7684,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3540,Z6054⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,(R Z6073 u105 105),Z161,Z161⟩,⟨(R u123 (R u89 Z1390 89) 123),Z7103,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2304,Z7742,Z2304,Z2304⟩,Z3589⟩,⟨⟨Z519,(R (R Z6322 u77 77) u105 105),Z519,Z519⟩,⟨(R u96 Z1600 96),(R (R Z7250 u74 74) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2478 112),Z4903⟩,⟨⟨Z936,Z6700,Z936,Z936⟩,⟨Z1847,(R Z7376 u75 75),Z1847,Z1847⟩,(R u118 (R Z2785 u114 114) 118),Z5173⟩,⟨⟨(R u118 Z1137 118),(R Z6936 u77 77),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2021,Z7527,Z2021,Z2021⟩,(R u122 Z3092 122),Z5551⟩⟩,⟨⟨⟨Z263,Z6131,Z263,Z263⟩,⟨(R u96 Z1450 96),Z7144,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2349 48),Z7783,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3759⟩,⟨⟨Z634,Z6401,Z634,Z634⟩,⟨(R u32 Z1642 32),(R Z7282 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2613 113),Z5015⟩,⟨⟨Z999,(R Z6792 u77 77),Z999,Z999⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7415 u77 77),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2831,Z5224⟩,⟨⟨Z1177,(R Z6975 u105 105),Z1177,Z1177⟩,⟨(R u112 Z2058 112),Z7563,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3182 u54 54),Z5712⟩⟩,⟨⟨⟨Z320,(R Z6209 u74 74),Z320,Z320⟩,⟨(R u89 Z1505 89),(R (R Z7180 u74 74) u75 75),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2387 112),Z3861⟩,⟨⟨(R Z721 u77 77),Z6462,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1658 96),(R Z7312 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2664,Z5070⟩,⟨⟨Z1040,Z6823,Z1040,Z1040⟩,⟨Z1951,(R Z7452 u77 77),Z1951,Z1951⟩,(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),Z5280⟩,⟨⟨(R u32 Z1209 32),(R Z7021 u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2151,(R Z7605 u105 105),Z2151,Z2151⟩,(R u48 (R u32 Z3284 32) 48),Z5870⟩⟩,⟨⟨⟨Z377,(R Z6262 u75 75),Z377,Z377⟩,⟨(R u96 Z1556 96),(R (R Z7208 u74 74) u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2434 112),Z4763⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6574 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7339 u75 75),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R u113 Z2724 113),Z5129⟩,⟨⟨Z1101,Z6870,Z1101,Z1101⟩,⟨Z1989,Z7491,Z1989,Z1989⟩,(R u123 Z3044 123),Z5339⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z7072 u77 77),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2253 48),Z7654,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3433,(R Z6001 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z166 u3 3) u132 132),Z6078,(R (R Z166 u3 3) u132 132),(R (R Z166 u3 3) u132 132)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z7110,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2313,(R Z7750 u105 105),Z2313,Z2313⟩,Z3617⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R Z6346 u77 77),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1604 96),(R Z7257 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2482 112),Z4910⟩,⟨⟨Z967,Z6744,Z967,Z967⟩,⟨Z1853,(R Z7384 u75 75),Z1853,Z1853⟩,Z2796,Z5185⟩,⟨⟨Z1142,(R Z6942 u77 77),Z1142,Z1142⟩,⟨Z2026,Z7533,Z2026,Z2026⟩,Z3115,Z5579⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z6142 u105 105),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1457 96),Z7151,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2359 48),(R Z7799 u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3763⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z6418,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1646 96),(R (R Z7295 u75 75) u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2617 113),Z5058⟩,⟨⟨Z1019,(R Z6799 u105 105),Z1019,Z1019⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7424 u77 77),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2835,Z5247⟩,⟨⟨Z1188,Z6997,Z1188,Z1188⟩,⟨(R u112 Z2067 112),(R Z7571 u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u122 (R u118 Z3201 118) 122),Z5743⟩⟩,⟨⟨⟨Z336,(R Z6230 u74 74),Z336,Z336⟩,⟨(R u32 Z1521 32),(R (R Z7187 u74 74) u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2404 48),Z3874⟩,⟨⟨Z736,(R Z6468 u105 105),Z736,Z736⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z7319 u75 75),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R Z2675 u114 114),Z5078⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6847,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1957,(R Z7457 u77 77),Z1957,Z1957⟩,(R u122 Z2991 122),Z5303⟩,⟨⟨(R u96 Z1229 96),(R Z7039 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u122 Z2179 122),(R Z7614 u105 105),(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u112 (R u96 Z3310 96) 112),Z5951⟩⟩,⟨⟨⟨Z383,(R Z6270 u75 75),Z383,Z383⟩,⟨(R u96 Z1561 96),(R Z7218 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2456 48),Z4779⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6602 u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z7355 u75 75) u105 105),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u118 Z2763 118),Z5138⟩,⟨⟨(R Z1119 u54 54),(R Z6886 u77 77),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1994,Z7497,Z1994,Z1994⟩,(R u123 (R Z3048 u121 121) 123),Z5414⟩,⟨⟨(R (R Z1330 u25 25) u58 58),(R Z7078 u77 77),(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u48 Z2260 48),Z7661,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3452,Z6008⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6102 u74 74),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),Z7129,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2329,Z7765,Z2329,Z2329⟩,Z3658⟩,⟨⟨Z591,Z6354,Z591,Z591⟩,⟨(R u32 Z1627 32),(R Z7264 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2487 112),Z4921⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6765 u75 75),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1865,(R Z7401 u77 77),Z1865,Z1865⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5194⟩,⟨⟨Z1160,(R Z6952 u105 105),Z1160,Z1160⟩,⟨(R u48 Z2032 48),Z7540,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3141,Z5603⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6166,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1480,Z7159,Z1480,Z1480⟩,⟨(R u48 Z2363 48),Z7814,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3830⟩,⟨⟨Z678,(R Z6424 u105 105),Z678,Z678⟩,⟨(R u96 Z1650 96),(R (R (R Z7300 u75 75) u77 77) u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2647,Z5062⟩,⟨⟨Z1025,Z6809,Z1025,Z1025⟩,⟨Z1924,(R Z7428 u77 77),Z1924,Z1924⟩,Z2839,Z5261⟩,⟨⟨Z1193,Z7003,Z1193,Z1193⟩,⟨(R u112 Z2076 112),Z7591,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u123 Z3248 123),Z5748⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z6242 u75 75),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1531 32),(R (R Z7194 u74 74) u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2410 48),Z3878⟩,⟨⟨Z749,Z6492,Z749,Z749⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7325 u75 75) u105 105),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R Z2680 u114 114),Z5100⟩,⟨⟨Z1083,Z6855,Z1083,Z1083⟩,⟨(R u118 Z1962 118),(R Z7464 u77 77),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5309⟩,⟨⟨(R u96 Z1238 96),(R Z7052 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2198,Z7643,Z2198,Z2198⟩,Z3337,(R Z5966 u75 75)⟩⟩,⟨⟨⟨Z472,(R Z6290 u75 75),Z472,Z472⟩,⟨(R u32 Z1575 32),(R Z7226 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2468 48),Z4817⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6630 u105 105),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1821,(R Z7362 u75 75),Z1821,Z1821⟩,(R u118 Z2770 118),Z5144⟩,⟨⟨Z1126,(R Z6908 u74 74),Z1126,Z1126⟩,⟨Z2004,Z7504,Z2004,Z2004⟩,(R (R Z3073 u58 58) u59 59),Z5502⟩,⟨⟨(R u122 (R u89 Z1340 89) 122),Z7087,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u112 Z2274 112),(R Z7669 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3528,(R Z6038 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z6114,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1432 32),Z7136,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2344 u77 77) u105 105),Z7775,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3708⟩,⟨⟨(R Z617 u74 74),Z6378,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1633 32),(R (R Z7272 u74 74) u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u123 (R u113 Z2603 113) 123),Z4947⟩,⟨⟨Z991,(R Z6784 u77 77),Z991,Z991⟩,⟨Z1871,(R Z7407 u77 77),Z1871,Z1871⟩,Z2822,Z5208⟩,⟨⟨Z1166,(R Z6964 u105 105),Z1166,Z1166⟩,⟨(R u48 Z2045 48),(R Z7548 u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3154 u121 121),Z5692⟩⟩,⟨⟨⟨Z300,(R Z6185 u74 74),Z300,Z300⟩,⟨(R u89 Z1497 89),(R (R Z7174 u74 74) u75 75),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2377 112),Z7839,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3837⟩,⟨⟨Z697,Z6453,Z697,Z697⟩,⟨(R u96 Z1654 96),(R Z7307 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5066⟩,⟨⟨Z1036,Z6819,Z1036,Z1036⟩,⟨Z1937,(R Z7445 u77 77),Z1937,Z1937⟩,(R u118 Z2867 118),Z5266⟩,⟨⟨Z1198,Z7012,Z1198,Z1198⟩,⟨Z2136,(R Z7598 u105 105),Z2136,Z2136⟩,Z3264,Z5823⟩⟩,⟨⟨⟨Z359,(R Z6248 u75 75),Z359,Z359⟩,⟨(R u96 Z1546 96),(R Z7203 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2430 112),Z4742⟩,⟨⟨(R Z775 u75 75),Z6548,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1765,(R Z7334 u75 75),Z1765,Z1765⟩,(R u118 (R u113 Z2714 113) 118),Z5110⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6862,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u118 Z1970 118),(R (R Z7473 u77 77) u105 105),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u123 Z3034 123),Z5335⟩,⟨⟨(R u96 Z1245 96),(R Z7059 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u123 Z2223 123),Z7648,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3395,Z5978⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),(R Z6304 u77 77),(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1579 32),(R (R Z7231 u74 74) u105 105),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2474 112),Z4862⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6640 u105 105),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1834,(R Z7369 u75 75),Z1834,Z1834⟩,(R u118 Z2780 118),Z5152⟩,⟨⟨(R u118 Z1130 118),(R Z6923 u75 75),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2015,Z7522,Z2015,Z2015⟩,(R Z3078 u58 58),Z5540⟩,⟨⟨Z1368,Z7097,Z1368,Z1368⟩,⟨(R u112 Z2281 112),Z7733,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3564,Z6062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20547 ok20547)
