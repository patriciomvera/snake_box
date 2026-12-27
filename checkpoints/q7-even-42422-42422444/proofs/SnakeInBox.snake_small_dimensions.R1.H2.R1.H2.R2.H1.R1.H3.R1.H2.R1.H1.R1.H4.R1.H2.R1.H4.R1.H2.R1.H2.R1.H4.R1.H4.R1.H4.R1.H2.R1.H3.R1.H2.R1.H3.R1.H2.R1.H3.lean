import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s26168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954852741401444376) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 10805673996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1486230763086635018) (lf 7453223274187839537166) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 16980582613)) (node (node (lf 13624254603) (lf 918833290969448500) (lf 13624254603) (lf 13624254603)) (node (lf 11745419407) (lf 1157522972178006058) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954121427) (lf 9076599806370551054356) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 17114816759)) (node (node (lf 114908697059469) (lf 9371702677753190219800) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655861) (lf 9224038644374604775432) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844770185298) (lf 9224119724561060380708) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3326247)) (node (node (lf 981886983952547978) (lf 9371900852629469298742) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 8523341855) (lf 9076464693983683182604) (lf 8523341855) (lf 8523341855)) (node (lf 2105561) (lf 909824988243640370) (lf 2105561) (lf 2105561)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 756694358199435294) (lf 2483101701) (lf 2483101701)) (node (lf 6789194545579406164104) (lf 1157516373631746068) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432077) (lf 801718805977251854) (lf 14027432077) (lf 14027432077)) (lf 140204444672215)) (node (node (lf 81000834017446539126980612) (lf 1116992774085738550) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 1157562555134066738) (lf 11879686289) (lf 11879686289)) (node (lf 1777877) (lf 97867541135396) (lf 1777877) (lf 1777877)) (lf 3195139)) (node (node (lf 14161436819) (lf 9372080982320913285148) (lf 14161436819) (lf 14161436819)) (node (lf 12416524441) (lf 7748371176069194350600) (lf 12416524441) (lf 12416524441)) (node (lf 6241755165) (lf 9076689887159191650340) (lf 6241755165) (lf 6241755165)) (lf 3391803)) (node (node (lf 14966579343) (lf 9372062984415078187066) (lf 14966579343) (lf 14966579343)) (node (lf 1564857) (lf 7748371178268217606156) (lf 1564857) (lf 1564857)) (node (lf 8121098345) (lf 9076743951245441122378) (lf 8121098345) (lf 8121098345)) (lf 3506553))) (node (node (node (lf 13356032135) (lf 819747502097350696) (lf 13356032135) (lf 13356032135)) (node (lf 837764100167843978) (lf 11946696754) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122609439662223) (lf 93468420816916) (lf 122609439662223) (lf 122609439662223)) (lf 16712130777)) (node (node (lf 43433863553039) (lf 963883580894396494) (lf 43433863553039) (lf 43433863553039)) (node (lf 8929061901273685835922) (lf 1157562559697469558) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 108863060230186) (lf 135804116164807) (lf 135804116164807)) (lf 3178765)) (node (node (lf 954848893111279762) (lf 8043618178033072422952) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16845856939) (lf 9224173752363426136072) (lf 16845856939) (lf 16845856939)) (node (lf 6376054863) (lf 7453286337776762372134) (lf 6376054863) (lf 6376054863)) (lf 3408201)) (node (node (lf 1351717) (lf 9372026969911710318676) (lf 1351717) (lf 1351717)) (node (lf 14228750536) (lf 801717706465624076) (lf 14228750536) (lf 14228750536)) (lf 16107798700) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 900814494413422636) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349415) (lf 891802894830452772) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948559) (lf 9224110708565712601108) (lf 16174948559) (lf 16174948559)) (lf 1144052860663513306)) (node (node (lf 113810124955783) (lf 9371648630159615164432) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685058213) (lf 6051171642093026263048) (lf 12685058213) (lf 12685058213)) (node (lf 5973286937) (lf 115462277578826) (lf 5973286937) (lf 5973286937)) (lf 3375389)) (node (node (lf 14698143901) (lf 9298275998224501112872) (lf 14698143901) (lf 14698143901)) (node (lf 16980091067) (lf 6272532573176966791180) (lf 16980091067) (lf 16980091067)) (node (lf 778333) (lf 7453376411968333201450) (lf 778333) (lf 778333)) (lf 3277139)) (node (node (lf 1368103) (lf 9372081028500401651824) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 7453151216593801478158) (lf 57729259986953) (lf 57729259986953)) (lf 1657395039200477232) (lf 963859940119330832)))) (node (node (node (node (lf 155655) (lf 1116982327987077144) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 891801246301208588) (lf 31338833174565) (lf 31338833174565)) (node (lf 119860593524939) (lf 9076545759876487626766) (lf 119860593524939) (lf 119860593524939)) (lf 138555110080724)) (node (node (lf 1400971) (lf 981883685752750132) (lf 1400971) (lf 1400971)) (node (lf 3288719405) (lf 945849391041364010) (lf 3288719405) (lf 3288719405)) (node (lf 1089990970954113170) (lf 891794097059708948) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 17114783967)) (node (node (lf 7674638256168252850316) (lf 9371909843336049639448) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 97865662087176) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 765702103586127908) (lf 16846151899) (lf 16846151899)) (lf 3309867)) (node (node (lf 85837127663781805736230924) (lf 9372062982216054931510) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325179) (lf 97865930522636) (lf 17114325179) (lf 17114325179)) (node (lf 9445732885817342951584) (lf 1125997771565629490) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3482023))) (node (node (node (lf 1105927) (lf 819744752982736926) (lf 1105927) (lf 1105927)) (node (lf 828759099802173576) (lf 1157540562887917588) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14832738445) (lf 7748524301755060109326) (lf 14832738445) (lf 14832738445)) (lf 140204310421687)) (node (node (lf 112710479126669) (lf 927843788759089210) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 1157562556476244038) (lf 16174686353) (lf 16174686353)) (node (lf 14832803989) (lf 11006705700) (lf 14832803989) (lf 14832803989)) (lf 3293443)) (node (node (lf 29139004497941) (lf 7379481342685233922078) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 6567788562548890320904) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 9076707901557701165092) (lf 14832853149) (lf 14832853149)) (lf 3408193)) (node (node (lf 270367) (lf 9298122893429356281928) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 6567788564747913576460) (lf 1548473) (lf 1548473)) (node (lf 8121032745) (lf 1108000964973756498) (lf 8121032745) (lf 8121032745)) (lf 3244411))) (node (node (node (lf 40134926016521) (lf 927833893154439208) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 13557309514) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 115458653700116) (lf 1712209) (lf 1712209)) (lf 2056315)) (node (node (lf 81605370651179753903570950) (lf 963886879429279828) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 29140480991253) (lf 6051162634893771505672) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568621101266) (lf 135251339690026) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3244303)) (node (node (lf 10330573028833030774804) (lf 9371783751342576058408) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094124077) (lf 9224263824355973709832) (lf 4094124077) (lf 4094124077)) (node (lf 6375989279) (lf 7453376409769309945894) (lf 6375989279) (lf 6375989279)) (lf 3195211)) (node (node (lf 29139809902597) (lf 9371927891819419615318) (lf 29139809902597) (lf 29139809902597)) (node (lf 1630279) (lf 891789699013197836) (lf 1630279) (lf 1630279)) (lf 16175128751) (lf 734170311808974864))) (node (node (node (lf 900812294652502150) (lf 1116987276527599660) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 34637770743823) (lf 141298250874916) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027432081) (lf 7748380189865518874644) (lf 14027432081) (lf 14027432081)) (lf 2072701)) (node (node (lf 7600770206283894702214) (lf 6420241635954756255760) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638307680295) (lf 639585920856735752) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885015) (lf 14093713490) (lf 16711885015) (lf 16711885015)) (lf 3359007)) (node (node (lf 14698127499) (lf 7600959373956556062766) (lf 14698127499) (lf 14698127499)) (node (lf 12684992669) (lf 7748272099076415275020) (lf 12684992669) (lf 12684992669)) (node (lf 778273) (lf 909820590197129258) (lf 778273) (lf 778273)) (lf 3391829)) (node (node (lf 1324087980348203014) (lf 1157503178686709768) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14564270279) (lf 91268994875406) (lf 14564270279) (lf 14564270279)) (lf 1974449) (lf 1144003925214478352)))) (node (node (node (node (lf 1204359) (lf 756694358065217564) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 765700456868823054) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 7453250295785603809294) (lf 1679437) (lf 1679437)) (lf 138555109834932)) (node (node (lf 15944059559941) (lf 837769597188259894) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288670225) (lf 1157560355573907498) (lf 3288670225) (lf 3288670225)) (node (lf 12544200349672429731860) (lf 9224281845351552991252) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1056893)) (node (node (lf 3422724115) (lf 7600770212876601507868) (lf 3422724115) (lf 3422724115)) (node (lf 8120639513) (lf 9127657480) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675210) (lf 7453286336677250744356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195187)) (node (node (lf 14832345229) (lf 9298059835337991585850) (lf 14832345229) (lf 14832345229)) (node (lf 12819226783) (lf 9396092940) (lf 12819226783) (lf 12819226783)) (node (lf 16242229410) (lf 9076707920249398837318) (lf 16242229410) (lf 16242229410)) (lf 3277175))) (node (node (node (lf 2617368583) (lf 963859941058854942) (lf 2617368583) (lf 2617368583)) (node (lf 10994520702001000833034) (lf 11006148641) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12322848423588720590862) (lf 909805197034340366) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 9150697582724241866934)) (node (node (lf 918820095555379338) (lf 927851485340483656) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 32439284424723) (lf 1157560357721391178) (lf 32439284424723) (lf 32439284424723)) (node (lf 52232641470535) (lf 97867675353126) (lf 52232641470535) (lf 52232641470535)) (lf 3416479)) (node (node (lf 46732801122309) (lf 9372062969021915398174) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751533025091634) (lf 747672311913824264) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16980353229) (lf 9224317882944665042980) (lf 16980353229) (lf 16980353229)) (lf 3522881)) (node (node (lf 1319071) (lf 9298239987019668127816) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 7305676342096147333132) (lf 1515697) (lf 1515697)) (lf 62129453998121) (lf 3375485))) (node (node (node (lf 92918464454791) (lf 1080956280485314600) (lf 92918464454791) (lf 92918464454791)) (node (lf 95119232770189) (lf 2105448) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465169) (lf 6125057704176870785044) (lf 5436465169) (lf 5436465169)) (lf 69827243499579)) (node (node (lf 96216999387271) (lf 1135024764781297750) (lf 96216999387271) (lf 96216999387271)) (node (lf 12685058227) (lf 7305541231908302716936) (lf 12685058227) (lf 12685058227)) (node (lf 1777753) (lf 11946229810) (lf 1777753) (lf 1777753)) (lf 3457297)) (node (node (lf 119307280490633) (lf 9371900844932887904296) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074909) (lf 945830695518486536) (lf 4094074909) (lf 4094074909)) (node (lf 17114587355) (lf 909818391173873702) (lf 17114587355) (lf 17114587355)) (lf 3342667)) (node (node (lf 3557138469) (lf 9150666044325327929434) (lf 3557138469) (lf 3557138469)) (node (lf 1468220762355195910) (lf 945832894541742092) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 17114652847) (lf 783715955024183312))) (node (node (node (lf 2885787659) (lf 927837191689322542) (lf 2885787659) (lf 2885787659)) (node (lf 11879702695) (lf 1157518573862993958) (lf 11879702695) (lf 11879702695)) (node (lf 8855378520966094717072) (lf 7453250299084138692628) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1711438235534327868)) (node (node (lf 7600842271574514024582) (lf 9371765723749927010320) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 135802505322663) (lf 6051198663690790535176) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 16778215528) (lf 14564368537) (lf 14564368537)) (lf 3522847)) (node (node (lf 14698373279) (lf 9372080995515052818484) (lf 14698373279) (lf 14698373279)) (node (lf 4228341807) (lf 6051198665889813790732) (lf 4228341807) (lf 4228341807)) (node (lf 1827025) (lf 1107978974741200938) (lf 1827025) (lf 1827025)) (lf 3539291)) (node (node (lf 100616656707719) (lf 1157516372826439688) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399305) (lf 111060204470286) (lf 14027399305) (lf 14027399305)) (lf 1990835) (lf 774708756306296856)))) (node (node (node (node (lf 1335443) (lf 819744752848519196) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 9932382228) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679563) (lf 9224137726864941989902) (lf 1679563) (lf 1679563)) (lf 66528440148023)) (node (node (lf 42333143932933) (lf 954863187500105782) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702697) (lf 1157540564901183538) (lf 11879702697) (lf 11879702697)) (node (lf 14564368595) (lf 1125981278891212820) (lf 14564368595) (lf 14564368595)) (lf 2105597)) (node (node (lf 12013707411) (lf 9371765730346996776988) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 6272631650169745866760) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 9224173767756588924964) (lf 6241820749) (lf 6241820749)) (lf 3326259)) (node (node (lf 1288081174635479071) (lf 9150666026733141884986) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 499745) (lf 6272631652368769122316) (lf 499745) (lf 499745)) (node (lf 1892519) (lf 9224317901636362715206) (lf 1892519) (lf 1892519)) (lf 3408249))) (node (node (node (lf 11208302727) (lf 1144003926154002462) (lf 11208302727) (lf 11208302727)) (node (lf 1342104577880973322) (lf 17248337958) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 13893198023) (lf 1107963581578412046) (lf 13893198023) (lf 13893198023)) (lf 13872528070710259417144)) (node (node (lf 1171471) (lf 1117002669690388552) (lf 1171471) (lf 1171471)) (node (lf 102816485367955) (lf 1157562557281550418) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415315) (lf 11140923430) (lf 135804250415315) (lf 135804250415315)) (lf 3547567)) (node (node (lf 117108525703317) (lf 8855256902879259574312) (lf 117108525703317) (lf 117108525703317)) (node (lf 16845889723) (lf 7453286321284087955464) (lf 16845889723) (lf 16845889723)) (node (lf 6376087639) (lf 7305676356389798494246) (lf 6376087639) (lf 6376087639)) (lf 3227975)) (node (node (lf 1351843) (lf 9372081006510169096264) (lf 1351843) (lf 1351843)) (node (lf 2105521) (lf 9224137725765430362124) (lf 2105521) (lf 2105521)) (lf 16174915757) (lf 3473789))) (node (node (node (lf 110512261111943) (lf 783720904101576748) (lf 110512261111943) (lf 110512261111943)) (node (lf 12684992677) (lf 16778535034) (lf 12684992677) (lf 12684992677)) (node (lf 5436416017) (lf 7453223277486374420500) (lf 5436416017) (lf 5436416017)) (lf 140204713140411)) (node (node (lf 113811198713999) (lf 1144050655733727352) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973625493) (lf 9076428662987640897544) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401625) (lf 115462009143366) (lf 5973401625) (lf 5973401625)) (lf 3424537)) (node (node (lf 972878685320454280) (lf 9298140890235679752232) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107741) (lf 1125974681821446152) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 7748434245155675324458) (lf 14967038111) (lf 14967038111)) (lf 3490127)) (node (node (lf 99517413531813) (lf 9372063002007264231514) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035941177416278150) (lf 1125976880844701708) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 139654084739246) (lf 900809545336029200))) (node (node (node (lf 5033517067) (lf 1135002774548742190) (lf 5033517067) (lf 5033517067)) (node (lf 12819226795) (lf 1157540564095877158) (lf 12819226795) (lf 12819226795)) (node (lf 1522266157712302098) (lf 9224137730163476873236) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 2089087)) (node (node (lf 82209907429036952849072140) (lf 9372080975723843518480) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107986675685277862) (lf 7453151213295266594824) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9150562459341049888920) (lf 7305658340891777351716) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3211559)) (node (node (lf 981871590655541386) (lf 9150485880549023481910) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 4228309023) (lf 7305577262904345001996) (lf 4228309023) (lf 4228309023)) (node (lf 1810641) (lf 7748524321546269409330) (lf 1810641) (lf 1810641)) (lf 3440993)) (node (node (lf 127005875364007) (lf 945830697196208136) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 137448483930126) (lf 50033081294923) (lf 50033081294923)) (lf 16846315731) (lf 837759151089598488))))) (node (node (node (node (node (lf 90117) (lf 963859940656201752) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 747686058225090572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1486237360156401674) (lf 9224110705267177717774) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 16980582581)) (node (node (lf 1171595) (lf 927840490224205876) (lf 1171595) (lf 1171595)) (node (lf 12819226767) (lf 1157533967294447658) (lf 12819226767) (lf 12819226767)) (node (lf 981902380739747986) (lf 9224173758960495902740) (lf 981902380739747986) (lf 981902380739747986)) (lf 140204578889951)) (node (node (lf 97316511015049) (lf 7600842268271616311320) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655833) (lf 90169080578056) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139091) (lf 7305676355290286866468) (lf 138003542139091) (lf 138003542139091)) (lf 3195179)) (node (node (lf 1286173) (lf 9298140897932261146678) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 90169349013516) (lf 12819325111) (lf 12819325111)) (node (lf 1777825) (lf 9076707909254282559538) (lf 1777825) (lf 1777825)) (lf 3408241))) (node (node (node (lf 1409392645) (lf 774708756708950046) (lf 1409392645) (lf 1409392645)) (node (lf 828759099802173604) (lf 1157518572655034388) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1810637) (lf 9076599803072016171022) (lf 1810637) (lf 1810637)) (lf 140204444672183)) (node (node (lf 95117487743115) (lf 1135007172595253302) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686381) (lf 1157536168196784198) (lf 16174686381) (lf 16174686381)) (node (lf 14564368533) (lf 108862657576996) (lf 14564368533) (lf 14564368533)) (lf 3219847)) (node (node (lf 1220629) (lf 6420241643651337650206) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 738665112659066888) (lf 16711622825) (lf 16711622825)) (node (lf 8389369885) (lf 9224263839749136498724) (lf 8389369885) (lf 8389369885)) (lf 3506491)) (node (node (lf 14966841503) (lf 9372080998813587701818) (lf 14966841503) (lf 14966841503)) (node (lf 1564849) (lf 9076536751577721241612) (lf 1564849) (lf 1564849)) (node (lf 7584161865) (lf 9224317903835385970762) (lf 7584161865) (lf 7584161865)) (lf 3539321))) (node (node (node (lf 1122313) (lf 837761900606865448) (lf 1122313) (lf 1122313)) (node (lf 837765199679471754) (lf 17248436274) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893165199) (lf 97866467393556) (lf 13893165199) (lf 13893165199)) (lf 16712130745)) (node (node (lf 25840603750407) (lf 981897979403911246) (lf 25840603750407) (lf 25840603750407)) (node (lf 1482805) (lf 5239505895649074839560) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 111062083518506) (lf 135804653068487) (lf 135804653068487)) (lf 3244301)) (node (node (lf 954862087250813074) (lf 8855274917277769089064) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9224227824150620029098) (lf 7453376393276635529224) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523604055) (lf 7748434242956652068902) (lf 8523604055) (lf 8523604055)) (lf 3424585)) (node (node (lf 29140078370853) (lf 9372062998708729348180) (lf 29140078370853) (lf 29140078370853)) (node (lf 1671368) (lf 9076599801972504543244) (lf 1671368) (lf 1671368)) (lf 16913105068) (lf 3408255))) (node (node (node (lf 756688309946753158) (lf 954857689941966892) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26941189349391) (lf 1157536165915082788) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448465) (lf 6272640663966070390804) (lf 14027448465) (lf 14027448465)) (lf 1144052860663513274)) (node (node (lf 113811198697607) (lf 7379409277394614468624) (lf 113811198697607) (lf 113811198697607)) (node (lf 12148056213) (lf 7305550239107557474312) (lf 12148056213) (lf 12148056213)) (node (lf 8120901657) (lf 13556842570) (lf 8120901657) (lf 8120901657)) (lf 3391773)) (node (node (lf 12550643859) (lf 9372062974519473537064) (lf 12550643859) (lf 12550643859)) (node (lf 12685058221) (lf 6567680478356856487948) (lf 12685058221) (lf 12685058221)) (node (lf 778329) (lf 7748524317148222898218) (lf 778329) (lf 778329)) (lf 3293523)) (node (node (lf 30239724216359) (lf 9372081032898448162936) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101460473106039095304) (lf 7748299121773691174926) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 13577380161131920359472) (lf 981874338628845584)))) (node (node (node (node (lf 155659) (lf 1134996726496591896) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 909815644810723340) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263389532298) (lf 9224119712466432475150) (lf 113263389532298) (lf 113263389532298)) (lf 138555110080692)) (node (node (lf 1663115) (lf 1080962877555081268) (lf 1663115) (lf 1663115)) (node (lf 3288719401) (lf 1157540564364312618) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 9076689878363098628116) (lf 1744981) (lf 1744981)) (lf 9445881521099733975230)) (node (node (lf 7674638256168252850312) (lf 9372026936926361485336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 108860778528776) (lf 8120639541) (lf 8120639541)) (node (lf 14698569931) (lf 9076563786369625047076) (lf 14698569931) (lf 14698569931)) (lf 3326251)) (node (node (lf 10537312397) (lf 9372080996614564446262) (lf 10537312397) (lf 10537312397)) (node (lf 12819292335) (lf 108861046964236) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 9224480020227832070194) (lf 1990887) (lf 1990887)) (lf 3506545))) (node (node (node (lf 1006706695) (lf 837759151492251678) (lf 1006706695) (lf 1006706695)) (node (lf 828759099802157192) (lf 81370840047636) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1695823) (lf 891790798524825614) (lf 1695823) (lf 1695823)) (lf 9372063017957968363734)) (node (node (lf 112711552868493) (lf 963872585778118714) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855234388183685070992) (lf 945866983227408458) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1745045) (lf 135250937036836) (lf 1745045) (lf 1745045)) (lf 3318163)) (node (node (lf 46731190542357) (lf 7600869293167915466782) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487979) (lf 7305658325498614562824) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832804045) (lf 9224281854147646013476) (lf 14832804045) (lf 14832804045)) (lf 3440961)) (node (node (lf 270365) (lf 9371909869724328706120) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 7453232280287582666764) (lf 1548465) (lf 1548465)) (node (lf 7047028777) (lf 1126015363751673938) (lf 7047028777) (lf 7047028777)) (lf 3277179))) (node (node (node (lf 40134926082057) (lf 954855490918711336) (lf 40134926082057) (lf 40134926082057)) (node (lf 90671650296583557193433100) (lf 14094180434) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436465229) (lf 9932963860) (lf 5436465229) (lf 5436465229)) (lf 69827377979483)) (node (node (lf 81605370723237347941498886) (lf 981902377450422358) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93089501971846011145191444) (lf 6124949611188743929864) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108004270019068102) (lf 108863597101106) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3293455)) (node (node (lf 10330573028833030774792) (lf 7896107275837910876200) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124061) (lf 7748542312855034740744) (lf 4094124061) (lf 4094124061)) (node (lf 8523603999) (lf 7748524314949199642662) (lf 8523603999) (lf 8523603999)) (lf 3244363)) (node (node (lf 3557105701) (lf 9372026971011221946454) (lf 3557105701) (lf 3557105701)) (node (lf 47834058006599) (lf 9224263826554996965388) (lf 47834058006599) (lf 47834058006599)) (lf 17114734799) (lf 734173610343907344))) (node (node (node (lf 900812294652559497) (lf 810743601377476654) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34637770711055) (lf 1125990077601628196) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948553) (lf 747678908983590932) (lf 16174948553) (lf 16174948553)) (lf 1711438235534573660)) (node (node (lf 7600842263877932630150) (lf 8043555114444149587984) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 9076437670186895654920) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384921) (lf 135254024044626) (lf 14564384921) (lf 14564384921)) (lf 3408159)) (node (node (lf 14698373277) (lf 9372026949020989390894) (lf 14698373277) (lf 14698373277)) (node (lf 16980091053) (lf 639588119879991308) (lf 16980091053) (lf 16980091053)) (node (lf 106390194915959185433296928) (lf 9076707904856236048426) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424597)) (node (node (lf 100617059377319) (lf 10805641224) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512009) (lf 93468018163726) (lf 13490512009) (lf 13490512009)) (lf 2023667) (lf 734172511369134104)))) (node (node (node (node (lf 1335431) (lf 774708756574732316) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 1157518572252381198) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 7748398200965493506062) (lf 44535388921869) (lf 44535388921869)) (lf 2023543)) (node (node (lf 24740957921293) (lf 900819991971561526) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703081) (lf 1157562554597195818) (lf 7583703081) (lf 7583703081)) (node (lf 12544200349672429731860) (lf 945837292588253204) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1056889)) (node (node (lf 5570207763) (lf 9371702679952213475356) (lf 5570207763) (lf 5570207763)) (node (lf 12416639157) (lf 135249057988616) (lf 12416639157) (lf 12416639157)) (node (lf 6241869909) (lf 7748434241857140441124) (lf 6241869909) (lf 6241869909)) (lf 3227955)) (node (node (lf 8117414157133615890572) (lf 9371846811632964010042) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325167) (lf 135249326424076) (lf 17114325167) (lf 17114325167)) (node (lf 860197) (lf 9224281872839343685702) (lf 860197) (lf 860197)) (lf 3309943))) (node (node (node (lf 4764852231) (lf 981874339568369694) (lf 4764852231) (lf 4764852231)) (node (lf 1342104577880981547) (lf 11007172644) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027448519) (lf 9224281842053018107918) (lf 14027448519) (lf 14027448519)) (lf 9372063017957162926262)) (node (node (lf 918828891648401546) (lf 963880282359513160) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1378131176279400466) (lf 1157562556744679498) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 65427317907539) (lf 108862791794726) (lf 65427317907539) (lf 65427317907539)) (lf 3449251)) (node (node (lf 117108257235091) (lf 9372080983420424912926) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751533025091626) (lf 9076545756577952743432) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14832738461) (lf 1107975676206317604) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 1319069) (lf 9372026963314640552008) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 7453250294686092181516) (lf 1515681) (lf 1515681)) (lf 66527500509225) (lf 3391869))) (node (node (node (lf 110510650499207) (lf 1116985077504344104) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611234469) (lf 16509747233) (lf 11611234469) (lf 11611234469)) (node (lf 5436448841) (lf 6272631656766815633428) (lf 5436448841) (lf 5436448841)) (lf 1702428837122097210)) (node (node (lf 113809185431687) (lf 1144031964036055126) (lf 113809185431687) (lf 113809185431687)) (node (lf 99517816152213) (lf 7453115184498247565320) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401685) (lf 135251876560946) (lf 5973401685) (lf 5973401685)) (lf 3490065)) (node (node (lf 828750302635262088) (lf 8855401018067335692328) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8389107765) (lf 9076743914961557405704) (lf 8389107765) (lf 8389107765)) (node (lf 14967070879) (lf 9076707902657212792870) (lf 14967070879) (lf 14967070879)) (lf 3457357)) (node (node (lf 3020201989) (lf 9298239996915272777818) (lf 3020201989) (lf 3020201989)) (node (lf 1468220762757849094) (lf 9076743917160580661260) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 15503843503) (lf 810737552788455440))) (node (node (node (lf 5033271307) (lf 954858789453594670) (lf 5033271307) (lf 5033271307)) (node (lf 11879702671) (lf 1157522971909570598) (lf 11879702671) (lf 11879702671)) (node (lf 1728595) (lf 7748398204264028389396) (lf 1728595) (lf 1728595)) (lf 2072827)) (node (node (lf 9346855575561) (lf 7600959357463881646096) (lf 9346855575561) (lf 9346855575561)) (node (lf 855785096552530086) (lf 6124985639985762959368) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16711885001) (lf 137455463252086) (lf 16711885001) (lf 16711885001)) (lf 3178789)) (node (node (lf 14698373267) (lf 8043618185729653817398) (lf 14698373267) (lf 14698373267)) (node (lf 4228341791) (lf 6124985642184786214924) (lf 4228341791) (lf 4228341791)) (node (lf 2105567) (lf 1125993373519118378) (lf 2105567) (lf 2105567)) (lf 3318163)) (node (node (lf 127005875314855) (lf 1157518571849728008) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270217) (lf 115458251046926) (lf 14564270217) (lf 14564270217)) (lf 16846348531) (lf 783715955561054232)))) (node (node (node (node (lf 89070240874630) (lf 918823944650850332) (lf 89070240874630) (lf 89070240874630)) (node (lf 92919941079177) (lf 10805739540) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980237) (lf 7305712371992677990414) (lf 13758980237) (lf 13758980237)) (lf 69826975031351)) (node (node (lf 42334217805837) (lf 963870386754863158) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702673) (lf 97863514603553) (lf 11879702673) (lf 11879702673)) (node (lf 1745107) (lf 9224480003735157653524) (lf 1745107) (lf 1745107)) (lf 2105593)) (node (node (lf 14161191059) (lf 9371909845535072895004) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 6567779555349635563528) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 7453376408669798318116) (lf 8389369941) (lf 8389369941)) (lf 3391797)) (node (node (lf 10551960982613844549646) (lf 9298239979323086733370) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 466993) (lf 6567779557548658819084) (lf 466993) (lf 466993)) (node (lf 16577781959) (lf 1107994367903989830) (lf 16577781959) (lf 16577781959)) (lf 3424633))) (node (node (node (lf 13355786375) (lf 774711505823563816) (lf 13355786375) (lf 13355786375)) (node (lf 102816082665643) (lf 11408850977) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813078204559) (lf 1125977980356329486) (lf 113813078204559) (lf 113813078204559)) (lf 13872528070710259286072)) (node (node (lf 25839664226311) (lf 1144024267454660680) (lf 25839664226311) (lf 25839664226311)) (node (lf 133603213598867) (lf 141303753916520) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415303) (lf 135251071254566) (lf 135804250415303) (lf 135804250415303)) (lf 3383707)) (node (node (lf 117110136316053) (lf 9150404808059149271080) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824107) (lf 7748434226463977652232) (lf 12550824107) (lf 12550824107)) (node (lf 6376087631) (lf 7453250308979743342630) (lf 6376087631) (lf 6376087631)) (lf 3260743)) (node (node (lf 1368227) (lf 9372081008709192351820) (lf 1368227) (lf 1368227)) (node (lf 2105505) (lf 7305712370893166362636) (lf 2105505) (lf 2105505)) (lf 16980222125) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 810742501865848876) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611185293) (lf 17249026170) (lf 11611185293) (lf 11611185293)) (node (lf 7583965201) (lf 7748371182666264117268) (lf 7583965201) (lf 7583965201)) (lf 139105067032763)) (node (node (lf 113810124955787) (lf 1144052854756982908) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622757) (lf 9224002615577585745928) (lf 12416622757) (lf 12416622757)) (node (lf 8120901717) (lf 13288407110) (lf 8120901717) (lf 8120901717)) (lf 3473689)) (node (node (lf 7969822190145161560200) (lf 9371927866530652176424) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107381) (lf 9224479997138087886856) (lf 12685107381) (lf 12685107381)) (node (lf 17114587343) (lf 801734199140040746) (lf 17114587343) (lf 17114587343)) (lf 3539279)) (node (node (lf 94569275629730) (lf 9372081016405773746266) (lf 94569275629730) (lf 94569275629730)) (node (lf 1035945575462789254) (lf 81373390077966) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 131956832059566) (lf 918823943845543952))) (node (node (node (lf 9597722763) (lf 819754099167117364) (lf 9597722763) (lf 9597722763)) (node (lf 11745452175) (lf 141298385092646) (lf 11745452175) (lf 11745452175)) (node (lf 1522266157846519826) (lf 7305712375291212873748) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 115457138711704186634616894)) (node (node (lf 82209907429036952849072136) (lf 9371648634557661675544) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974287311014) (lf 7748299118475156291592) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1794139) (lf 7748380198661611896868) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 981886983952629906) (lf 9371846809433940754486) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 8523341879) (lf 7453151215494289850380) (lf 8523341879) (lf 8523341879)) (node (lf 2105565) (lf 891810589734125618) (lf 2105565) (lf 2105565)) (lf 3473761)) (node (node (lf 127005875298439) (lf 141296371826696) (lf 127005875298439) (lf 127005875298439)) (node (lf 50033081278475) (lf 6272631653468280750094) (lf 50033081278475) (lf 50033081278475)) (lf 16846315699) (lf 900809545872900120))))) (node (node (node (node (node (lf 155653) (lf 981874339165716504) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 765700456734605324) (lf 1384489) (lf 1384489)) (node (lf 1486237360290619402) (lf 7305658328797149446158) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16711852213)) (node (node (lf 11476787339) (lf 954862087988478004) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 909820594022334506) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1089988771796639890) (lf 7453376399873705295892) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 17114816735)) (node (node (lf 114910844559503) (lf 9371765728147973521432) (lf 114910844559503) (lf 114910844559503)) (node (lf 8120639543) (lf 91268592222216) (lf 8120639543) (lf 8120639543)) (node (lf 138003676356819) (lf 7453250307880231714852) (lf 138003676356819) (lf 138003676356819)) (lf 3244331)) (node (node (lf 10478164998020239958036) (lf 9150666024534118629430) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12819325103) (lf 91268860657676) (lf 12819325103) (lf 12819325103)) (node (lf 2105553) (lf 945853785262669874) (lf 2105553) (lf 2105553)) (lf 3441009))) (node (node (node (lf 2483134469) (lf 783715955963707422) (lf 2483134469) (lf 2483134469)) (node (lf 792726454291169416) (lf 1157533965818052628) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832738445) (lf 9224173755661961019406) (lf 14832738445) (lf 14832738445)) (lf 136905775440087)) (node (node (lf 112710479093899) (lf 1144014371850010678) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879653521) (lf 141300532576326) (lf 11879653521) (lf 11879653521)) (node (lf 14564368533) (lf 111061680865316) (lf 14564368533) (lf 14564368533)) (lf 3227907)) (node (node (lf 15944596496403) (lf 7527046288075924013086) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711622809) (lf 9076536749378697986056) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 7748542328248197529636) (lf 14832853205) (lf 14832853205)) (lf 3350935)) (node (node (lf 999903581619609742) (lf 8855365006862502707272) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564833) (lf 9224110704167666089996) (lf 1564833) (lf 1564833)) (node (lf 7584161833) (lf 1107996566927245386) (lf 7584161833) (lf 7584161833)) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 900812295390167080) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 13288874054) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 108861583835156) (lf 14966972559) (lf 14966972559)) (lf 16711884985)) (node (node (lf 43433863667727) (lf 1135020366734786638) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638579237) (lf 5460866824533992112136) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 115460130095146) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293453)) (node (node (lf 954862087519248530) (lf 9150422822457658785832) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548349) (lf 7748524298456525225992) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 801732000116785190) (lf 6376054815) (lf 6376054815)) (lf 3457353)) (node (node (lf 24741763391493) (lf 9372081013107238862932) (lf 24741763391493) (lf 24741763391493)) (node (lf 1736904) (lf 7453376395475658784780) (lf 1736904) (lf 1736904)) (lf 17114734823) (lf 3441023))) (node (node (node (lf 900803498022609030) (lf 963864889196724268) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 34637770743847) (lf 1157540563961659428) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432137) (lf 6567788569145960087572) (lf 14027432137) (lf 14027432137)) (lf 1135045111048782010)) (node (node (lf 113811198828687) (lf 7600770206279531741200) (lf 113811198828687) (lf 113811198828687)) (node (lf 6936804533563976614036) (lf 7453124191697502322696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384981) (lf 135253487173706) (lf 14564384981) (lf 14564384981)) (lf 3440925)) (node (node (lf 14698127507) (lf 9372080988917983051816) (lf 14698127507) (lf 14698127507)) (node (lf 12685058205) (lf 7305550241306580729868) (lf 12685058205) (lf 12685058205)) (node (lf 778321) (lf 891806191687614506) (lf 778321) (lf 778321)) (lf 3342675)) (node (node (lf 1324083581899038726) (lf 91270270689318) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12101532535098593320968) (lf 666610817155891214) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 13577380161131920359472) (lf 1080953530431176720)))) (node (node (node (node (lf 1161938600137375748) (lf 1144003925751349272) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57727112241189) (lf 10805690382) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860459298954) (lf 6567806580245934718990) (lf 119860459298954) (lf 119860459298954)) (lf 136355683926196)) (node (node (lf 13624500363) (lf 1135006073083625524) (lf 13624500363) (lf 13624500363)) (node (lf 3288719377) (lf 93467146256426) (lf 3288719377) (lf 3288719377)) (node (lf 48933972369429) (lf 7748542319452104507412) (lf 48933972369429) (lf 48933972369429)) (lf 2105473)) (node (node (lf 7674638256168252833928) (lf 9372062965723380514840) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825541145) (lf 111059801817096) (lf 3825541145) (lf 3825541145)) (node (lf 16846119123) (lf 9224137738959569895460) (lf 16846119123) (lf 16846119123)) (lf 3391789)) (node (node (lf 12684861589) (lf 8043681238323460374586) (lf 12684861589) (lf 12684861589)) (node (lf 12819292319) (lf 111060070252556) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 7748542346939895201862) (lf 1892515) (lf 1892515)) (lf 3211639))) (node (node (node (lf 2617319431) (lf 927831144039825438) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 141297177133076) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 9076689875064563744782) (lf 43435743043599) (lf 43435743043599)) (lf 9372063017957968363702)) (node (node (lf 112711552966797) (lf 1116994973108994106) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 1157540566511796298) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 137449960325156) (lf 1761367) (lf 1761367)) (lf 3326211)) (node (node (lf 46732801155093) (lf 7600959365160463040542) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115755) (lf 7453232278088559411208) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980353237) (lf 945846088681275428) (lf 16980353237) (lf 16980353237)) (lf 3473729)) (node (node (lf 270361) (lf 8855419050058031251528) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 7748380185467472363532) (lf 1548449) (lf 1548449)) (node (lf 66528037642313) (lf 1126035154961088616) (lf 66528037642313) (lf 66528037642313)) (lf 3309947))) (node (node (node (lf 79791760605864921497911300) (lf 963862690173468712) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068316684945203691532) (lf 17248698450) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436465225) (lf 135249863294996) (lf 5436465225) (lf 5436465225)) (lf 69827377979451)) (node (node (lf 81605370723245044522893318) (lf 1080981569252753494) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11363464596172608667668) (lf 6272523563778688778248) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1108007568621101254) (lf 111062620389426) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3408145)) (node (node (lf 84628054252200188107194376) (lf 9298059825442386935848) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 909801898499457032) (lf 8389107771) (lf 8389107771)) (node (lf 14967070935) (lf 891803992664358950) (lf 14967070935) (lf 14967070935)) (lf 3260747)) (node (node (lf 2751766533) (lf 9372062999808240975958) (lf 2751766533) (lf 2751766533)) (node (lf 47834057990151) (lf 7748542315054057996300) (lf 47834057990151) (lf 47834057990151)) (lf 17114734767) (lf 756694357259911184))) (node (node (node (lf 1138699) (lf 819750800632234030) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 1157562554194542628) (lf 11879702699) (lf 11879702699)) (node (lf 14027399313) (lf 9076545763175022510100) (lf 14027399313) (lf 14027399313)) (lf 14020102025499227422780)) (node (node (lf 7600842271574581174410) (lf 7379481334988652527632) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 135802102669479) (lf 9224011622776840503304) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 137453047332946) (lf 14564368585) (lf 14564368585)) (lf 3440927)) (node (node (lf 12550660243) (lf 9371765743541136310324) (lf 12550660243) (lf 12550660243)) (node (lf 16980091037) (lf 9224011624975863758860) (lf 16980091037) (lf 16980091037)) (node (lf 1827037) (lf 945849387216158762) (lf 1827037) (lf 1827037)) (lf 3359067)) (node (node (lf 96218610196615) (lf 17248092168) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614601) (lf 97866064740366) (lf 114912455614601) (lf 114912455614601)) (lf 2056435) (lf 734173610880778264)))) (node (node (node (node (lf 1204363) (lf 783715955829489692) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 909815644944941070) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458688525) (lf 765690008958222350) (lf 51132458688525) (lf 51132458688525)) (lf 69827109511255)) (node (node (lf 42333143965709) (lf 918834390481076278) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703057) (lf 1157533967831318578) (lf 7583703057) (lf 7583703057)) (node (lf 1531274456747122708) (lf 9076743921558627172372) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 1056881)) (node (node (lf 5570453523) (lf 8043555121041219354652) (lf 5570453523) (lf 5570453523)) (node (lf 12416639145) (lf 137448081276936) (lf 12416639145) (lf 12416639145)) (node (lf 6241869901) (lf 801730900605157412) (lf 6241869901) (lf 6241869901)) (lf 3277107)) (node (node (lf 1302559) (lf 8855419042361449857082) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 137448349712396) (lf 17114325151) (lf 17114325151)) (node (lf 2023655) (lf 945864780378947654) (lf 2023655) (lf 2023655)) (lf 3342711))) (node (node (node (lf 4765048839) (lf 1116982328389730334) (lf 4765048839) (lf 4765048839)) (node (lf 1342097980676988938) (lf 17248321572) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 114912858267791) (lf 945833994053369870) (lf 114912858267791) (lf 114912858267791)) (lf 9372058511608756486326)) (node (node (lf 918828892453707914) (lf 981894680869027912) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1378133375302656018) (lf 141301337882706) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 65426781003847) (lf 111061815083046) (lf 65426781003847) (lf 65426781003847)) (lf 3482023)) (node (node (lf 99516339626131) (lf 6715389554328785485864) (lf 99516339626131) (lf 99516339626131)) (node (lf 16845873339) (lf 765686710423339016) (lf 16845873339) (lf 16845873339)) (node (lf 16980353181) (lf 1125990074984235044) (lf 16980353181) (lf 16980353181)) (lf 3162439)) (node (node (lf 1319065) (lf 9298276015816687157320) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 7748398199865981878284) (lf 2105529) (lf 2105529)) (lf 16980517069) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 1134999476013858856) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611234445) (lf 16510099574) (lf 11611234445) (lf 11611234445)) (node (lf 7583965261) (lf 6567779561946705330196) (lf 7583965261) (lf 7583965261)) (lf 1702429936633724986)) (node (node (lf 96217938927759) (lf 1117024659922944112) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170917) (lf 7748263089678137262088) (lf 12148170917) (lf 12148170917)) (node (lf 5973401673) (lf 137450899849266) (lf 5973401673) (lf 5973401673)) (lf 3375385)) (node (node (lf 972865490711117960) (lf 9150548923247225389096) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094009373) (lf 9224317867551502254088) (lf 4094009373) (lf 4094009373)) (node (lf 14967038159) (lf 7305712387385840779306) (lf 14967038159) (lf 14967038159)) (lf 3490125)) (node (node (lf 3557072901) (lf 9372026973210245202010) (lf 3557072901) (lf 3557072901)) (node (lf 113812943986823) (lf 9224317869750525509644) (lf 113812943986823) (lf 113812943986823)) (lf 17114456239) (lf 819744752043212816))) (node (node (node (lf 2885804043) (lf 963865988708352046) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 891803996489564198) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 765693307493105684) (lf 50033618231379) (lf 50033618231379)) (lf 16980598973)) (node (node (lf 82208726765350394861289480) (lf 9372026932528314974224) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9076653869361651925158) (lf 6272559592575707807752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564270233) (lf 6272640672762163413028) (lf 14564270233) (lf 14564270233)) (lf 3309861)) (node (node (lf 14698373259) (lf 9297996782744185028662) (lf 14698373259) (lf 14698373259)) (node (lf 8523341883) (lf 6272559594774731063308) (lf 8523341883) (lf 8523341883)) (node (lf 1826977) (lf 9224480015829785559082) (lf 1826977) (lf 1826977)) (lf 3375457)) (node (node (lf 127004935774343) (lf 1157536164036034568) (lf 127004935774343) (lf 127004935774343)) (node (lf 972891882211819656) (lf 9530310670) (lf 972891882211819656) (lf 972891882211819656)) (lf 16577880275) (lf 810737553325326360)))) (node (node (node (node (lf 872488965) (lf 954852741669879836) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 9933168660) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980237) (lf 7453286324582622838798) (lf 13758980237) (lf 13758980237)) (lf 1684412239320891446)) (node (node (lf 80999653353768227677749252) (lf 981884785264377910) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686383) (lf 141299190399026) (lf 16174686383) (lf 16174686383)) (node (lf 14295916693) (lf 91270471270436) (lf 14295916693) (lf 14295916693)) (lf 2105585)) (node (node (lf 1466515) (lf 9372026939125384740892) (lf 1466515) (lf 1466515)) (node (lf 12416622745) (lf 7305649318299359805448) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 7748524313849688014884) (lf 6241820701) (lf 6241820701)) (lf 3424565)) (node (node (lf 10551960982613844549646) (lf 9372026955618059157562) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 96718788214909369626001440) (lf 7305649320498383061004) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577781927) (lf 1126008766681907270) (lf 16577781927) (lf 16577781927)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 783718705078321192) (lf 11208351879) (lf 11208351879)) (node (lf 96218878664843) (lf 11409825834) (lf 96218878664843) (lf 96218878664843)) (node (lf 13893197967) (lf 90169885884436) (lf 13893197967) (lf 13893197967)) (lf 113643749955258445145505848)) (node (node (lf 25840603766799) (lf 963882481382768716) (lf 25840603766799) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 137447141605409) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122609976631495) (lf 137450094542886) (lf 122609976631495) (lf 122609976631495)) (lf 3211529)) (node (node (lf 117110136348821) (lf 9371765736944066543656) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001260109995) (lf 801715507442368520) (lf 138001260109995) (lf 138001260109995)) (node (lf 8523604059) (lf 765703203097755686) (lf 8523604059) (lf 8523604059)) (lf 3293511)) (node (node (lf 1400995) (lf 9372026966613175435342) (lf 1400995) (lf 1400995)) (node (lf 9445588753034933305504) (lf 7453286323483111211020) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16913400012) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 819749701120606252) (lf 110511187435657) (lf 110511187435657)) (node (lf 6936768500368374268044) (lf 1157518573728776228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448525) (lf 738671709728833556) (lf 14027448525) (lf 14027448525)) (lf 140204578660539)) (node (node (lf 113811198697611) (lf 7600743184681767469072) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622741) (lf 5460875831733246869512) (lf 12416622741) (lf 12416622741)) (node (lf 5973385241) (lf 135253218738246) (lf 5973385241) (lf 5973385241)) (lf 3490073)) (node (node (lf 10671595667) (lf 9298239969427482083368) (lf 10671595667) (lf 10671595667)) (node (lf 12685107373) (lf 78074720927756) (lf 12685107373) (lf 12685107373)) (node (lf 14966972575) (lf 9076599818465178959914) (lf 14966972575) (lf 14966972575)) (lf 3195219)) (node (node (lf 98967322140834) (lf 9298276037806919712880) (lf 98967322140834) (lf 98967322140834)) (node (lf 1035945575865442438) (lf 6051198666989325418510) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 139654084542638) (lf 927831143100301328))) (node (node (node (lf 1155211) (lf 837768497676632116) (lf 1155211) (lf 1155211)) (node (lf 105015105872015) (lf 1157562554328760358) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 7453286327881157722132) (lf 120410953392339) (lf 120410953392339)) (lf 14093889002893577273406)) (node (node (lf 82209907429036952849055752) (lf 6420178589958019465240) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1107989974220161190) (lf 666607518621007880) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909905995) (lf 747687705076613156) (lf 52232909905995) (lf 52232909905995)) (lf 3260711)) (node (node (lf 981886983952629898) (lf 7896134305132256542774) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 4228243487) (lf 7748299120674179547148) (lf 4228243487) (lf 4228243487)) (node (lf 1810593) (lf 9224263847445717893170) (lf 1810593) (lf 1810593)) (lf 3514795)) (node (node (lf 8486322024707362447522) (lf 725157614727577612) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1486237360290627659) (lf 6567779558648170446862) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16309182643) (lf 918823944382414872))))) (node (node (node (node (node (lf 90119) (lf 1080953530968047640) (lf 90119) (lf 90119)) (node (lf 26940786663461) (lf 1157518572118163468) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 7453232281387094294542) (lf 120410416455883) (lf 120410416455883)) (lf 16980287669)) (node (node (lf 13624270987) (lf 963869287243235380) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 1157536166317735978) (lf 1450033) (lf 1450033)) (node (lf 1089990970819895442) (lf 7748524305053594992660) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 17114816703)) (node (node (lf 7674566190327676371080) (lf 9371900836136794882072) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825639465) (lf 93467615510536) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 7748398213060121411620) (lf 14967070931) (lf 14967070931)) (lf 3260715)) (node (node (lf 10478164998020239958028) (lf 9372026953419035902006) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325087) (lf 93467883945996) (lf 12819325087) (lf 12819325087)) (node (lf 1712289) (lf 1107983372787712050) (lf 1712289) (lf 1712289)) (lf 3457393))) (node (node (node (lf 2483200005) (lf 810737553727979550) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 1157536164841340948) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679501) (lf 7453376396575170412558) (lf 1679501) (lf 1679501)) (lf 136905775440055)) (node (node (lf 95118293082253) (lf 900822190994817082) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686377) (lf 1107994367903711265) (lf 16174686377) (lf 16174686377)) (node (lf 1810645) (lf 115459727441956) (lf 1810645) (lf 1810645)) (lf 3260675)) (node (node (lf 15944596496389) (lf 7600833264370896437278) (lf 15944596496389) (lf 15944596496389)) (node (lf 9150418326558640242840) (lf 9224110701968642834440) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832853197) (lf 909817291662245924) (lf 14832853197) (lf 14832853197)) (lf 3375425)) (node (node (lf 1318945) (lf 8043744296414825070664) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 6272640659568023879692) (lf 2105535) (lf 2105535)) (node (lf 8121032777) (lf 1126010965705162826) (lf 8121032777) (lf 8121032777)) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 918826693899681832) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131685) (lf 17248600134) (lf 26941055131685) (lf 26941055131685)) (node (lf 8191291231262545068174) (lf 111060607123476) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1153058410315055288)) (node (node (lf 81604190059559036492267526) (lf 1144027565989544014) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538661834789) (lf 76974940848136) (lf 33538661834789) (lf 33538661834789)) (node (lf 999917878962176198) (lf 11409358890) (lf 999917878962176198) (lf 999917878962176198)) (lf 3211535)) (node (node (lf 1253401) (lf 9297996775047603634216) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 891787499989942280) (lf 4094124085) (lf 4094124085)) (node (lf 8523604047) (lf 9076599816266155704358) (lf 8523604047) (lf 8523604047)) (lf 3162443)) (node (node (lf 3020234789) (lf 9298140915524447191126) (lf 3020234789) (lf 3020234789)) (node (lf 1736908) (lf 7748524300655548481548) (lf 1736908) (lf 1736908)) (lf 16175128783) (lf 3539327))) (node (node (node (lf 900812294115631238) (lf 1080958479508570156) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 25841409253391) (lf 90166933094433) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948557) (lf 7453232284685629177876) (lf 16174948557) (lf 16174948557)) (lf 1144052310303523002)) (node (node (lf 6420178585566483398790) (lf 9371702673355143708688) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 7748272096877392019464) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 137452510462026) (lf 14564384969) (lf 14564384969)) (lf 3490077)) (node (node (lf 12550643851) (lf 9372026947921477763116) (lf 12550643851) (lf 12550643851)) (node (lf 16980091061) (lf 7453124193896525578252) (lf 16980091061) (lf 16980091061)) (node (lf 1056863) (lf 9076689890457726533674) (lf 1056863) (lf 1056863)) (lf 3375445)) (node (node (lf 1324087979945549830) (lf 725156514947497992) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 14027399367) (lf 90169483231246) (lf 14027399367) (lf 14027399367)) (lf 1974481) (lf 1134996725959720976)))) (node (node (node (node (lf 1138823) (lf 734173611149213724) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 17248141326) (lf 26940786663433) (lf 26940786663433)) (node (lf 119860593516682) (lf 7305676343195658960910) (lf 119860593516682) (lf 119860593516682)) (lf 138554707181748)) (node (node (lf 1155085) (lf 1144013272338382900) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 141298653528106) (lf 3288702993) (lf 3288702993)) (node (lf 51132995624981) (lf 909808495569223700) (lf 51132995624981) (lf 51132995624981)) (lf 1056895)) (node (node (lf 1204243) (lf 9372080980121890029592) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 115457848393736) (lf 8120639529) (lf 8120639529)) (node (lf 16846119115) (lf 7305712384087305895972) (lf 16846119115) (lf 16846119115)) (lf 3506477)) (node (node (lf 12684861581) (lf 8855337977568157040698) (lf 12684861581) (lf 12684861581)) (node (lf 17114325175) (lf 115458116829196) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 909835983359918150) (lf 1990819) (lf 1990819)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 954852741804097566) (lf 4764803079) (lf 4764803079)) (node (lf 32438747504683) (lf 1157562553120800788) (lf 32438747504683) (lf 32438747504683)) (node (lf 52232104534031) (lf 9224263827654508593166) (lf 52232104534031) (lf 52232104534031)) (lf 9372063017957968232630)) (node (node (lf 774704907479523466) (lf 1144016570873266234) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 32439284441139) (lf 141300801011786) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 93469628776486) (lf 48934106587207) (lf 48934106587207)) (lf 3350935)) (node (node (lf 46732801187861) (lf 9372026940224896368670) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924949035) (lf 7748380183268449107976) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832803997) (lf 9076743930354720194596) (lf 14832803997) (lf 14832803997)) (lf 3506497)) (node (node (lf 270353) (lf 9150566955237920948296) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 6567806579146423091212) (lf 2105533) (lf 2105533)) (lf 66528037642281) (lf 3342715))) (node (node (node (lf 79791760605869319544422404) (lf 981877088682983464) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068316686594672459788) (lf 1319016) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965263) (lf 137448886583316) (lf 7583965263) (lf 7583965263)) (lf 68727731871803)) (node (node (lf 113809185431691) (lf 1117010366271782998) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416622771) (lf 6567671468958578475016) (lf 12416622771) (lf 12416622771)) (node (lf 1108007568553951430) (lf 115460666966066) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3440913)) (node (node (lf 101715094446217) (lf 9371846801737359360040) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 9076707886164538376200) (lf 4094074925) (lf 4094074925)) (node (lf 14967070927) (lf 9224263840848648126502) (lf 14967070927) (lf 14967070927)) (lf 3293515)) (node (node (lf 29140078338053) (lf 9372081014206750490710) (lf 29140078338053) (lf 29140078338053)) (node (lf 1468216364308684806) (lf 909804097522712588) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 16174932143) (lf 774708755769425936))) (node (node (node (lf 1006739467) (lf 918829992434565166) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 765703206922960934) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948497) (lf 6567806583544469602324) (lf 16174948497) (lf 16174948497)) (lf 14020102025499227422780)) (node (node (lf 7600842271574581174406) (lf 7600842263873569800208) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 135801968418983) (lf 81372987424776) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885013) (lf 16509747304) (lf 16711885013) (lf 16711885013)) (lf 3490079)) (node (node (lf 14698143883) (lf 9372026952319524274228) (lf 14698143883) (lf 14698143883)) (node (lf 4228341815) (lf 81373255860236) (lf 4228341815) (lf 4228341815)) (node (lf 1827033) (lf 9076743933653255077930) (lf 1827033) (lf 1827033)) (lf 3473755)) (node (node (lf 127005338443943) (lf 747686057956655112) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125705) (lf 108861181181966) (lf 119310502125705) (lf 119310502125705)) (lf 1990867) (lf 756694357796782104)))) (node (node (node (node (lf 1335435) (lf 810737553593761820) (lf 1335435) (lf 1335435)) (node (lf 97318121824421) (lf 141296774479886) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495245659191222284) (lf 9076563774274997141518) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 69827109511223)) (node (node (lf 42334217707533) (lf 927841589735833654) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 1157536166854606898) (lf 11879702701) (lf 11879702701)) (node (lf 14564368595) (lf 1107966880113295380) (lf 14564368595) (lf 14564368595)) (lf 2105599)) (node (node (lf 1220755) (lf 7600842270470639566876) (lf 1220755) (lf 1220755)) (node (lf 12416639129) (lf 6125057697579801018376) (lf 12416639129) (lf 12416639129)) (node (lf 8389369947) (lf 9076599815166644076580) (lf 8389369947) (lf 8389369947)) (lf 3309875)) (node (node (lf 1288063580436160526) (lf 9150566947541339553850) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 499769) (lf 6125057699778824273932) (lf 499769) (lf 499769)) (node (lf 1892551) (lf 9076743949046417866822) (lf 1892551) (lf 1892551)) (lf 3375481))) (node (node (node (lf 9597689991) (lf 1134996726899245086) (lf 9597689991) (lf 9597689991)) (node (lf 1342104577746755594) (lf 11141390374) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14027448463) (lf 9224317870850037137422) (lf 14027448463) (lf 14027448463)) (lf 2039929)) (node (node (lf 918828892453732493) (lf 1080973872671359048) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1378133375436873746) (lf 1157560358258262098) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 119311441748167) (lf 115459861659686) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 99516339658901) (lf 7379517376979811090472) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819325099) (lf 7305712368694143107080) (lf 12819325099) (lf 12819325099)) (node (lf 1826911) (lf 9224480012531250675748) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 1319057) (lf 9372062992111659581512) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 765688909446594572) (lf 1450145) (lf 1450145)) (lf 16980517037) (lf 3441021))) (node (node (node (lf 110511187370119) (lf 1144006675268616232) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686309) (lf 17248993398) (lf 11879686309) (lf 11879686309)) (node (lf 7583965257) (lf 7305649324896429572116) (lf 7583965257) (lf 7583965257)) (lf 140204713140443)) (node (node (lf 113810124972175) (lf 1144046257687216240) (lf 113810124972175) (lf 113810124972175)) (node (lf 12148170901) (lf 630578721601978376) (lf 12148170901) (lf 12148170901)) (node (lf 8120901719) (lf 111063962566726) (lf 8120901719) (lf 8120901719)) (lf 3408153)) (node (node (lf 972878685320454292) (lf 9150566937645734903848) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8389107757) (lf 1107960283043528712) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 7453286339975785627690) (lf 17114587351) (lf 17114587351)) (lf 3457359)) (node (node (lf 10773132750418941878276) (lf 9298276025712291807322) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 127008023060679) (lf 1107962482066784268) (lf 127008023060679) (lf 127008023060679)) (lf 139654084739278) (lf 837759150552727568))) (node (node (node (lf 5033287691) (lf 1116988376039227438) (lf 5033287691) (lf 5033287691)) (node (lf 11745452199) (lf 1157536166049300518) (lf 11745452199) (lf 11745452199)) (node (lf 1522263958689046546) (lf 9076563777573532024852) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 16980598973)) (node (node (lf 82209907356971112272592904) (lf 9372062961325334003728) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107989974287311026) (lf 6567707497755597504520) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711884953) (lf 6567788577942053109796) (lf 16711884953) (lf 16711884953)) (lf 3162407)) (node (node (lf 837756402579685514) (lf 8855337975369133785142) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 4228309039) (lf 6567707499954620760076) (lf 4228309039) (lf 4228309039)) (node (lf 1810649) (lf 7453376416366379712562) (lf 1810649) (lf 1810649)) (lf 3408225)) (node (node (lf 100617059360903) (lf 945830694041690120) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 135249460641806) (lf 1663051) (lf 1663051)) (lf 16577880243) (lf 819744752580083736)))) (node (node (node (node (lf 1409359877) (lf 963859940924637212) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 747686058761961492) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712333) (lf 7748434229762512535566) (lf 1712333) (lf 1712333)) (lf 1684415537855774774)) (node (node (lf 81000833945388945089052676) (lf 1080963977066709046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686313) (lf 1157560356110778418) (lf 11879686313) (lf 11879686313)) (node (lf 14295916693) (lf 93469494558756) (lf 14295916693) (lf 14295916693)) (lf 3162371)) (node (node (lf 1728659) (lf 9372062967922403770396) (lf 1728659) (lf 1728659)) (node (lf 16711622837) (lf 7453223270889304653832) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 891802893152731172) (lf 8389369933) (lf 8389369933)) (lf 3359035)) (node (node (lf 12819095695) (lf 9298276008120105762874) (lf 12819095695) (lf 12819095695)) (node (lf 1564861) (lf 7453223273088327909388) (lf 1564861) (lf 1564861)) (node (lf 15503777959) (lf 945866979402203210) (lf 15503777959) (lf 15503777959)) (lf 3473785))) (node (node (node (lf 13355835527) (lf 810740302842593320) (lf 13355835527) (lf 13355835527)) (node (lf 783720904639398026) (lf 17248370730) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 91269397528596) (lf 14966972615) (lf 14966972615)) (lf 13872528070709319761976)) (node (node (lf 43432789811215) (lf 981896879892283468) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929061900174174208146) (lf 141304022384744) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804653068499) (lf 97867943788586) (lf 135804653068499) (lf 135804653068499)) (lf 3326217)) (node (node (lf 810733705035423890) (lf 7379535391378320605224) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16845856947) (lf 9076599799773481287688) (lf 16845856947) (lf 16845856947)) (node (lf 6376087583) (lf 7305712385186817523750) (lf 6376087583) (lf 6376087583)) (lf 3342663)) (node (node (lf 1466531) (lf 9372062995410194464846) (lf 1466531) (lf 1466531)) (node (lf 14295867593) (lf 7748434228663000907788) (lf 14295867593) (lf 14295867593)) (lf 16913399980) (lf 3359103))) (node (node (node (lf 110512261177481) (lf 837764099630121004) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 891802890870751265) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 9076536755975767752724) (lf 14027448521) (lf 14027448521)) (lf 138005018534075)) (node (node (lf 96217938911367) (lf 7600761199080276983824) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915996881045) (lf 78074452492296) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 137452242026566) (lf 8120901705) (lf 8120901705)) (lf 3522841)) (node (node (lf 12550660253) (lf 9372026945722454507560) (lf 12550660253) (lf 12550660253)) (node (lf 12685107357) (lf 6051171644292049518604) (lf 12685107357) (lf 12685107357)) (node (lf 17114587295) (lf 9224173771055123808298) (lf 17114587295) (lf 17114587295)) (lf 3227987)) (node (node (lf 98967590576290) (lf 9372063014101892137072) (lf 98967590576290) (lf 98967590576290)) (node (lf 1646665) (lf 6567707501054132387854) (lf 1646665) (lf 1646665)) (lf 139653413453998) (lf 954852740864573456))) (node (node (node (lf 11476770955) (lf 900818892459933748) (lf 11476770955) (lf 11476770955)) (node (lf 12819226791) (lf 801734202965245994) (lf 12819226791) (lf 12819226791)) (node (lf 133605361361107) (lf 801722104512135188) (lf 133605361361107) (lf 133605361361107)) (lf 14093889002893308837950)) (node (node (lf 79724190736521) (lf 7600770210677578252312) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 9076464691784659927048) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 9076545771971115532324) (lf 67626072694859) (lf 67626072694859)) (lf 3309863)) (node (node (lf 981886983818330250) (lf 9150512902146787754038) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 8523341871) (lf 666609717644263436) (lf 8523341871) (lf 8523341871)) (node (lf 1777873) (lf 7748542335944778924082) (lf 1777873) (lf 1777873)) (lf 3539297)) (node (node (lf 8486285992611741450374) (lf 666609719321985036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175256455500821782538) (lf 7305649321597894688782) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16309199029) (lf 927831143637172248))))))
set_option maxRecDepth 524288 in
private def p26168 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17bc26289090c3225ea484c69712363aa44844ec589160f1a3c6c7a70f193b0e10d81dc9d83045434d86990d2e17ac315862d0c1612b417382c308ee379c1594ebf8d361a5c2cd862c9d7b06f400d4ebb876a0e9c1794eb9806a079c08a8eb78dfa37841594eb5822e006a759c69b0d323ac62c7860a9d5f1a6c34c85f105ae182a756c4ff1d153aae2d9895e83bb06e40ee494f8b5e253a754c69b0d3204e409b86109d4f01244fd4ea58c32272a751c13d0c113a7634e869b0d2e277c485895f136616cc02589fa9d370d0c0bb4e418c32295a6fcc3b5075e12ac172498b8b5e29424c4c04513f5261e2c283bb077202dc05a807b02150b360d582cc92f70bdc056496d89560f1a49ec5850b020ee41da80591c8124660208228920b01f400d479f8dc61ed436b47458c7e0f943cf87890e8923c6028801a8e170ee41da870a8f0704ec74b439b877e1842056c6970d36262434e86990b7a3a7405681231bf21a5c34d89890d3a261c34c898b0d1a16141dd83b912da24640d5852306b23a84338839b061e0c443d987bb127a241435886b70f061b9c2f2818908ae116c047897b11e20184086496d815a048c34e86990b7a16fc6fc86970d3626244c3868d1d4618fc3cc879b0f421ac435986b70f661e1436e896d120a06b40a680431d3623c44c0c29508b617924b6c6990d2e262c3468139026e26044b6851b06a619c2751c3110616241409b896c815b1a7434c85bd0b7e1a5c2bd83bb075e3a8c48c80ad03253a8e6fc86970d36262434e89870d32262c346858107760ed429183590ce23a843d9839b061e0c44358893d120a1e0c0ad85e500c2115c4bd4ea186b2148c31f86710f323a7e3da87b29d3b136c26f8981077e25ea74dc58507760ee4055810c9d331a6434d85ef0936182236fc6b90dbd37e634b869b13121a746fc4e2b9c561e6274bc58107760ed40ab4e95810a006a749c57b07760ebc08b81929c0b17e47024e91837e17ec19f811d05813a3e03b84009d1b08344af4dd78be2375a745c32f1bd304546f44e8981060602743c34303013a1623d8761801a1d843c086a69d0716542eb4e818b2e0f72702c6990d2e143433047018e0238141e84e7f87720e9c020803f050939f608f801a9cf7047c73cc083003539de27f84789ceb1a7434c85bc9ce71a5c2ad85889ce30a7c3724e499c920622737c6970bb1059e0b38163003539b603e80b28eab15ac3aa84949cd712ac08b81429cd304e41e24db187620e846d848fd818202fc47e4e678bda1642732c73707a105f61338e1e82f705f400a817a9cab117c72a4e6389da0f1a72ac54f1cc2395431984ed0b1139862928527078d397e20384469cbb045c09f48ff91fe02f448147298e520e7272dc5f1057d395622f8e550b1125a627a892d89e20f12494c92d018202fc494492d925a02f44b447bf8f7e0e7272cc1bb0035395e2f5862c9cab0fa42234633880e0f1a1eac3d5003518be317858b0c65394e03e80ae9ca317cc3154e4f865e0ada3bfc6b90efd39360f582f29c971acc3cd4e498ad61b8c3da87769c8b144c29c8e4485970dbc1654e478836111a722c4d308ea15ac24887558eee1c3e3da8768849f0d5c28f824f082e1c3c3be87549c870c0430d839d0cfe1efe393871b8f821efa165c34706020abc1ce871b05953906114804107e91c6e38d87b50e5129fe279864694db0a7c1b181d904b929ae5358a6d07791c760da8e390b020ef2372c1d904550b360c482cd0dca1e7438e4a218b3e16420a9c1b502a5287e50f8a21077929c65408a7f077929be5378a7107790b660dc82d90432077271fc7810e0d38f620884029c770b4c09f4dd38802374c11b4159836a13d40ac4e39836a056271bc74b0ebd1eb63b987ac9c6b165c2c84e33819a1bec718c78f0d9138be2ca85909c5b06fc716471f8f821c7a716c33d048519fe347867e9c571ed43714e298d2a1e1e2f1839d0f0e1e243964e278ebe1ea63c787a89c4b17dc2c84e239ba63762710ce1d0469387e7098e1d9bb61c0a70dc2e303bd25162ca8630928716141dd83b90156042249fc69d0d36251449f85ad128538663b9873c9c2f101470acdd30471384e03a826704711bde01b80e88de71bcc37b4e1187ea0f12385c01b006e08a2357c6af0e15383e3848e0d801a1aa635586a89c17372c1e74e098d5e1c02703c70107a63816357873e8d8f1e9c36346a38d4607a24c2c69d0d3616c42d989849c0711ec700c3d31bff1cdc3d3875c8e971e3c3a54dfd85d60ada6f5c69d0d3237aa6f7c69d0d3237ba6fdc48b0c1137e62d089869bef0bac25a8de89beb0ad46f384789be71dcc3b14df18f021d826f7c2530b7d37b601a81e69bd710642de4de988f60adc6f3c7630ee61c5a6f2c2eb14ad1e960f386a38df21a8c38882b68de71e9437946c18f4a1b026f1c69b0d32127c3044de18f021c526efc00d0e9637763c786a49bb736dc0f24dd980f2100a6e7c07b1b9d375e34d869905aa182a6eacdd10809374e3848dd18ee61d3a6e7c03f0035373620283d31b9737043a440db81b6006a6e4c07b1b8f00dc00d4dc580f6006a6e1c709047137063d387368e0b1e3c3824dbf898e18aa6dec035148d36ee0f48db98e0636de3d386f89b6b1a7434b82770bb136ce1dc83a71b6306ec0de82849b5f0ee41da81eb0445) (q (ReplayFast.packedGroup 6 0x2784052896f06a6014446b868d00fa059c00d899d02ca275428b864f0cd9029634b869d00a2235c07a80a51bae03dc48241358d361a5c2ce82ef0bee18b2052c0f500a21a5c34d869d13be0154485831109c606b404788d70d322784091811905a60d5c00d807b026a053436b86b10dc6062448e80a51ce904d634e86970b0a0eec1dc83b5008608ac085895f008a23d207ac05101ea1a7434b88d7026a1614355858104a20fd42cf82010d361a641da83a705ee17ac30486b3877e39d2128c13500a2015403180ff04a204d434b869d11ae076c4a18e748d57014402a80691d390d5e34c86970d3a2784291851b123a04f44e04135826a0b8c128c69b0d320ed41d38df91d3218242f582f7051a02b209ac6970d3a0ed41d782e503b2259c128813485731a6c34b8e56851b1a5c34d869d13be16042b98a5709923a92128c6990d2e1a744f0835703ea24bc07a869b13be0154485831109c606b434683b5074e07ac4b5837d05120e7439586b30f3618ec30982f6849b0e740a5872b04971e7436c41f580a21a7434b88d700fa07d408e801a83eb0ed41d3813505ee01f402886970d3a235c00d86970d3a184c34d89df00aa242c18884e3035a023c34c89e10d1a057448e852306b2061c715863a826b03d434b869b026a167472b4135815a01f402886970d3a235c09a801a83db2474291812903121e7c0a441358d2e1a6c34e89df0b0215cc52b86191396047c26440f7876a0ebc08e82e481eb07d41dc83a701ea03dc02881ed0d3a1a5c51c857307760694497807f0d36277c02a890b0622138c0d688d70d1a0ed4021814b00361b5c36c86b10d661c34395824b146a093409a839d040e088c4af41358d321a5c34e89e1076a0ebc1ac8353069a24744b7899d057204d4172424d876a0e9c1bc80ad023a0bca07ac05101ee07b434b869b0d3a277c02a890b0622138c0d6808f07720ed405c81f5008603fc0a588f500c61b6435982230d9e094407a828f12cd07d64f68a390d3a1a5c1dc83b514a208a40fa41ed947228fc0f68a0f0d2e1a741dc83b50886165c1ec83eb14a208a44f681f58422257a0f6c69d0d2e0ee41d380b904ce0a144b540f794721a7434b83b9074e03dc50781ed050a07d451f41ed8d2e1a6c34e89df00aa242c18884e3035a07b4021814b0dae1ac43868a3907720ed4528824b04463a3451a424b845a1a5c34e808f0d3227840e0825112ce0d5c12641ed80aa1daa07bca39148e36f402a81ed04be1dac05c80510d2e1a6c34e89df00aa242c18884e3035a023c02180ff029623d403180650db208141ef86b303ca1b3c37f80f70d56114439e83ce83db1a5c34e805512d61dac05c86970d361a744ef805512160c4427181ad011e010c07f814b11ea1b6414686b30d9e03d2028c1ed00aa1dc434b869b0d3a277c2c283bb0772042c02980510ed107d6133896a83db1a5c34e88f50dca07b402c89b308b215cc01b83a707760694497803900860ee41da822303ea0a144b580bd141d07d60e086970d3a015448581ad011e1a644f0822d04a2259c1ab828f049603f438687b50d9907b6372869d07720ed411481ed03ea39ba498c6970bad24661dc83b512311b9634b869d11ea0154485895f0dca3a7402285850b020fd448dc011001e1a7434b88d70ae60eec1d383d5007e26f44f481a5017e24ba372c6970d3a23d44af829100aa242c022869b13be0c4427181ad011e00dc01d86e5121303f436786b30db2052a372c6970d3a161437247b7835a053407e86d90f3a1b3a3b8c03f006e00f43b5c5850b020ee41da822907ea3a7238ec18b02811b962b98451137a391c73a405587720ed41d783a70e3a1a7434b88d70d36277c03e86e50036015402b876989222942372c3bb076a160408b81568da31e8435bc77d0db91ad62d88ea68a931a7434b8599050217620c4c3590311124634e8697092216b475544918d3a1a5c4a789b2889f0ee41da86e4872f16bc4c4419b8d3a1a642df41698d6a1b4206dc6b90ee1034e33887bb0d6e1b9c0c240cf9d8a122c34d86970b0a0eec1dc8427078a0e5c06781ad035e243447b805d0219033e34d8697072e236424583c51d8a106428d81230b0a16042b983b5019e158c26984dd139a243406984cd098e38e42fa805700ba121c00d88f701b605a40ba80831262247c4d0844706e60d640c289bf0dc202fc35d86e903350e663e086e881a716042b9811b098d033e34d8697072e236434e89df1d8a106428d81230d1a16142b983990922034c067856a81a73b1420c839709160f1434d869711b216142c08573022e034c4ec80db126215244df8447010605be00d803707e9036e08b8581076a05bc0b0801b0282015c71c40d38d361a5c46c85850ae614ec29f89bf1262111c07080da819f113c22d80d3137e23dc22380cf1d69124628d81230d361a5c34685810af615cc3bb86b10ed21ecc248866f08e6192428889d908ea131c4e643998d361a5c46c851b0d1a16042b98359069a247c4d0816b02be059c4ec89310a7e034c2b58e450eee27343588769092211cc26340d38d2e1a6c34e89df0b0a15cc227845b137e23dc0698446872f122c1e2851b02461a6c34c868d0b0a16042b983b5074e136c24a87690ed61ac435986d70f321edc338839707320d6431d861307ea010c0a68eaf0c12) (ReplayFast.packedGroup 6 0x6c0b3811f02ba059408e89a31266276c0ab80f706e606a429f890f0c260c44271863b0f2e1f04374819880b319b434c86970d36278c028868d1d2e243c188805d00861acc02e86990d2e1a6c4f1805100b218e202ec6970d3219b474b890f0d36278c02883bb0b0a16041dc815b137224f41fa8965007e0e5c08588f880ab19b434c86970d36278c02883bb0b0a0ee402a8e97121e01740ad830f1372043449e88f9072e259202ec6990d2e1a6c4f1866d1d2e243c188892100a21a34021805d0d671b344dc430f8d2e1a6433680551d2e243c0078921077616142c083b902b626e41fa830f007e042c058444f80fa39f202ac6970d3201544dc815b80a21a6434b869b13c616b452840558d2e1a643598971124219b434d89e300a20eec2c28581076a01740ad83f5121e01541878987089e18e64c58964861f3a64336869b0d321a5c2bd8573077e106c4e28609025617b45148a2f144e144427f89da80bb1a6434b869b13c60174187831112ca0184487405d87d6010c74c866d0d321a5c34d89e300a21a3402e890f09c618e42d7896500be23e414a845b0d9e18ec36c89bb077e27140958a290d76289236cc1ab012a2422367c05108b60a5434c86970d36278c27181ab0f361e843ce877d0d9e1b7407e814d012a04ac4dd83bf138918e634c86970d36278c02e890f09c6010c0d5868d0c7e1e843be86dd029501761f580431d3206ac34c86970d36278c028868d00ba018447c8965052a116c2d78ab5154a1aec55d86390bd61e6c304879d077e1b3c4dd809501f91aee34c86970b0215cc30984b5098a273a359c6990d2e2484336869b13c6014434683bb0b020ed4161830b0c221aec487815b00861b3435989b88d9b115c2d684df0e891aee34d86990cda1a5c4f1805102521684516466d8d361a6475784ab0c1217bc2f580f78d321a5c34d89e30b0215cc1da83a709920bdc4e78e41015902960df83b5075e06e41728eb280ab066c02a83af077203dc12e81b90036047c6eb869b0d320ed41d38a43149a029405682f704a21aea052c3af077209746eb8a43037216042b982e7014a13246f28a390b3e0804536866d1ce91aee2f58dfb1d8103de02a81bd1d6a03da35cc1ad0622138c0a486d10c7d034e291835901a51ad63dd877d0dcd1ac62f5859081ef094c07b46ab87d601a2336c69b0d32184430583bf0b160f6a07bc3af037a1a6c34c85810ae60ed473a866d0b3e16442f785eb0be20b9407b86108cdb06f41da83a70cda17c408e833b0b220b042cd82fa8cdb1a6c34c85810ae60ed41d78ebb05ca0294308860b0b1617bc07bc3bf01ed0f8e0de859086af1ae437842ef87d6019a0c2c0510d361a5c4d085af129102962f58ebe80ab39d41dd808b011216141dc80830212005c34e869b0d3216042b98e9900aa0efc2df80a50c16162c2f580f789920f6a052c5ff07720ebc12e8a6d0b22375c07b859b0b3e3aec05680a50922033e53d8abb05d62a72052c0510d361a5c4db88f70d6a258a02ac57b1d320ebc1dd805503261a6c34c86970b0215cc1da83a70c22066c1e2860914da0fac2f685f102b614441a180a5019e278c4e188f712c62434291835909ba04ac022830d0309033e1dd83b50b02056c02886990d2e1a341ab84e30622033c47c82ef11cd0d5e02886990d2e1a344838901121e136c18782ef8b5e3a82067c0510d321a5c1cb895b12a225944a4864f025628ba052c0510d361a5c48f891311c20e5c47d40558d361a641dc83af095618440cd82e304b9014634e86970b0a15ec1dd83b9075e235c0288055123a064c74980a51d52033c01d801b010604241f58064819f0ebc028857b07761a5c34e8055123a064c34c89e10956033c4e040a580a21a5c34e8055123a0ebc2bd83bb03261a6434d80a50d2e1a7402a891d075e01442bd83bb03263aa474988d707720b8c17783570036022412e819a86af1a5c34e890b0b0a0ee41dd8051021a23d448c895f1d3a011448d42ef8d3a1a5c1d780510af60eec02a891d032604f42c285811c2106160d5814d0f3e0612146c25d0b7d09461da83a705e6167417b40558d321a5c34e89e106b2148c34680550d621ecc33841f5806e3a520f6c12100350626046801a81ef07643c1806a81eb06ac0c240558d2e1a740d580510d36277c2c283bb07721b5c02a890b09c60c440a58149008604ac08689c111ea011c35989b280ab1a5c34e805512de1e6434d89df0d3216041dd83b5074e055c09d89c105ae136c07a8305015a0bdc2f5860881eb0eec1da858102ae0e9c34b869b0d3a277c346863b0c260bdc056828d00b717bc6f140558dae1a5c34e869b13be0154485805b09b627042c083bb076a12ac0ab405b8d2e1a7434d89df0dae0154485858107760ed402d812302ad016e34b869b0d3a277c185868d0f3218ec31f86d700aa242c16180f50d321a6c30883bb076a16040ad80430c261ddc3a086970d3a278429181ab13be1a342b9849b145239d41df89b30922016c47a84590ad60f8c25983c9098a272a07ac6990d360b0c052c4ab0c21015618581ab09c604a40a440518d321a5c34e89e10d36277c0478055121606b42718311014a25bc0f686970d3a07d4497805100aa242c0d688d700fa059c07a801b133a1ec40b283730d762754374853f033103d634c86970d3a))) (q (q (ReplayFast.packedGroup 6 0x1d4e3c487528e871e743a147218f6a1c823b6c7c10ed91b0e3c786c28d7b1e9c35e456b8ef615aa3bac7790ad51cbe3bb856a8e5b1dd42b5439d8e5e0e7234fc72d0739003634f800c8d5b1ab400646a18d4200322f2c69d019e24c20ccc1a90331065e0d4819681f706bc07d419d8352067222bc4570bc91b662a786d8929b1a6c53f46e5836e1b92367c1b70d9d0eee0da83ba92931a544c0410d836e0432083c1b7020d042e0db810a821306dc08441a5836206920aac1b502a9055e0da815683ff06ec0ff42c1837e0b02100c1bb0401080e0dd820283fb06ec0fe46478d36191a0edc1b903b5077e0dc81de857b06fc15e42bf837e0afa120c1bd0481090e0de8242847f06f411f468b8d2e1a2a3d8c07f0f611b760db86dc8573033c15c493f91f22a0a49ec5991b691dfe15b8715046d1cc61ce856b0efe1cc2393c72707391cce1ce87330e611c5671f87149277165c221803f07b924e603d80ff016524de23c893388223b1248fc4b509fe247c0038009125f1014490ce3708f5247e25a84ff123e002c701491f896a13fc6e6491d822a37da0fac1bd03e90c3e01a830e9237045423b4919956212d455649138bea16420aec1bd010a0572487c17101e123ce067869b0d2e16042b988f28f5b00cc6e6474f8caa1eb43a747b1837a1ec247bc1bd11ed1a9e353800c921706f4485490d8be21642485c275007a080a484c5b1127d0e5e34c8697072d241e04280f0920303cc06548fb8bde164247cc0cf0d2e1a742ec827b0b0a175c2b98deb088d23de067859091eb38cc0f446cb8ee61b2a479c5f71b7d239e01d801a8d4b1a9400648e18836102a46dc0390035235e10881e68f2325f430a897e8f031e043c847ab8f021eaa3cdc79b15211ec612a82408f372a2c25a8a828ed73704381473d8d361a5c02889d90b5e256a386c57b0ae6047c28840ad8f36015434c80ad0f3619344c1470b8d3a1a6402889d30c9a2652374c41107851aa634c86971356269c32589a88c5f377c20240cf8c5e033a351c23b0b7d18be52885dd9bde164c51a45a5801a1aa437f4251806a17720b9c25f0d45033e34b858b0d321694331833f019d05be1248236819f033c2cd86970b161a642d286610d3616042b9850d04a218ba067c5990b4a1ba434b858b0d32198c19f85970d2e162c34c866109f6198c194870d0b1a0ed41d382f502e614340b7870b019e1cf43b4c7691471033e54e8aa51576033c3b58ab48dd31a5c2c586990b4a198428786e88c9f124434e869b0c9e193449f89990b66263a327c69d0d361a643d844918d361a5c02884910c9e16c44db47bb8caa389c23d47638ee61d8c23d462f898e18ba2d2cdeb0b491e7e1e98737801a1cdc3d386a08ee31e9c732473d8d3a1a6c39e898512ee16bc4bc476b896a37a23b4ca5705d6290a39ec69d0d3624e449d85ad126d16962d28a3e8df319343258e168c9f1a6c34b849112c5177670381e88b4b1c342c6869d0d3616042bd8573075e0e9c2cc85950b2e1ba42d28ab3155e29dc5588aa31d322ab428884c5096a1da43cf8343023a1c2c0b7864f1296254c2d689548b4b177412f85970dd216542cc870d0b1a1a7434d869900f21be439e876b04721c243b9874f0ee20474385816f14a216f42088dd90b4a192c2d5894d0b5226d23b8c69d0d320ed41d783a706860bd43cd85bd0822376427f87710f7629e41758a988f77162c2c08573023e133424447719d322ada3b5c6990d2e16042b98329065e015474c876b152a2a7c54c84c5096a271c32689c88df301e42cb85950b320ee41da83af074e2afc53e8ac1155200d43dd8aa10ed60ca411c87030f4e1be43b881e48f7701e434e869905d607a437c87a70e0608d412285be8ee308343b845dd8b2a16641d783a70bba2acc557873d0ed21e7c1a187b38b26375c531479f956229dc1da83a70ed62a5c17a82eb0f351da6194832f0ed62a5a327caaf0e1a16341088dc713e9177634e86970bba10ac2cb85950b3201e43b4864f0f3d1ec64ee895d0b6626c20b7c70d0b1a16142c0816e8f3f1a7434c85bd0b7e104412287408f371a6405689730c9625d2327c0790b2e16542cc8329065e1dac5398a95153e00d402a84050e921e9c39b83d31d3212d454c40558ca2193c02a476b8b1a162c1da83a7023a1daa3ccc029003516ae34d86990b4e16ac4b045a58d361a5c02885a50b42258a3b4c69d0d321da420084110b791da63a487a70e6e1da23c1c5a513a11dc66eb8a6a8ed70bec160476995822aa453e803507a612d43a2ce9915711d0603c8dd28e7b15ec2b98e990a211cae71182368e1b022434e86990b7a106404186e88e03109c2de46e98b0a15cc3748597088d1bc649488f28d9303340068ddd0d911ba634e869707720e9c2ee85d70dcf166414245e58d2a0a4c2d885e48dcb0a8408446e39b7208ca36ec46f0552042a36cc45d1cbd1b4e23285270b11178e34a85e28d9f11b408441938366064a068c0d102cd1b3609084888d770d6433746b387321b52346c4e70aaa117c2c440db8332140406d86f08cdb16ec1e3463989b205221ddc4eb02ad0e5e2f98662861f1c040f3415d84ea090a0adc41b010202c207bc3bb0ae60e9c0d2405d8f1601663be86d280ab01641d7866d0af60eec02a819300fa1a6434b869b13c6236c3468581076a) (ReplayFast.packedGroup 6 0x18243058329047613ec24582c3067e2a04354c1151be91a8e03c8aa904be1a7434c86970b7e16f41228411046a1c246e88dd909f617b4330423d80f208f2028c05114b51686028874507363814052caa904be1a7434c86970bda066c2de86630cc2091411d841109f62a2c6ec80791375016e067805b014a16421eac3410f610e6e0288deb156603de34e86990b7e16f421388f6815b08145144051875e0e9c3248051015a08b407b8343045a0a34067890c847b26ec20040f7845a19246f5857b0ae63a640cd851100aa03dc53684271ce903de34d8699073639d202ac0f700a9061655480cf0d3a1a5c1dc83a7050a110c2eb40ad80a22aa42d081bd11f202b40cd823d07aa179202ac18500aa1cf2056c5a115521a7434c86a31bd6192438685a115521ec474980ad02f503de34e869b0d3203dc02a864b1336267c2d7894681ef1a6438580f70b5e2564326894081ef1a6c34c89d70c9a265a056c3b5074e03dc08e827505ea1da405645a1952237ac54380cf0d3a1a5c2eb842b0b0224fc74c891f1515160673a84110d2e033c34e85d70856066c6f58a870c922aa434d86990af615cc1dc83b5075e0e9c2218db31426164474785f10bde1d3453883430a222a2c6f8811509fe11e43c1870b0916164c2d0861114ba07644ab40518b023a642c980510d5219246f5857b0ae614443bb84ff0df11dde34e869b135e16844d646f98c922aa412f80cf0d321a5c1d783a714ca37bc6eb8e7f06862a2c1ec8993132210ac37c46a98c9237ac34c86970af615cc1d783a70f66298c74c8def0a220d0c4c689930c9626422c0c6491bd616042bd85730d5201446f587771552097c03c82390e12374448c40518d361a6434b80510b4226d432689b680a31a7434c80510c9a26c248cc69d0d322a8c2d08051123226c2551c69b0d321a5c4da89b71233192c6e98dd88d533a6428884c50d52246455147778c9216042bd85731d32144426287770d5123de06783b9075e17b43cd88f704b9377601d83da9bab095403f823e8df301e437c4dd3882239d26e6c11d1cf1371e6ea87089b7f033c14685908f071a7434d85a90f051ece3d98aae9b7b01e42004dbb81120d041214db5880e14424b0c06f12c11b0e03786c295830cec1214abf80e21dfa380c39903311afe35f873e851b1a7434c87010d3a1a641dc83af03720a3255bc21b156d2aee0ba801a91c302044704ab7807207fa55ac07104692ac6038832f0efd27ee0178a9c93e32ac44fd820d13e12ac6105821514f52aa6067869d1cdd2a96043801a953f010410149d98bf214344ec4a9d8e6e0f3a54cc0f101d22a5614d810c950700b45a24a7f805a2c2a4aac25f12a929f60ed81dd048a0b0c38a4a7994a2293c1de4a35822a28d253bce0f046d29ce286811f139929ae0dc8590930309144c04a5780461692526c08301d5291e286866694870d8c14b83bc8e4b1c941ce4a3f8b2e0f6251cc5ed0c0e199251ac2eb056528be2788156945b04445be4a2985860772513c2d503b928960cf82fa8f3b00cc3ce49a3896a268a507c11312eb00b44ba47bf8f7e19f24fac2d5057927b62ed82a901d527a624d89da93c7044435649bb93761d424f0c2e7056d277e6f086a693bb10cc4d9479d885a1e7238ac2370e2a0ad24edc411078d276608f848685fb120425683c507be268a17cc2fd07420be23cec79d079d275627d84111bb1274e24d83c481b714fc06d49d185d62c22282c20d15ad140e28185050b11273e24d83c6939b17e424449cb85ba18324e4c33f0f1d0f061ef83c0938f101471b8478938b19e430f49c382f206cc0c885888d971b2c38449c1822a332a4dfc76108ed26f61a3873093771abc11a49b986221cc24d9c3e707b126ae0178b0492b710ac4ad49a984ce00c40f449a79b7608d24d1c03507a11d5e0898b768ad710c43ab856a93430f141e184e50a5616224cec477132b0f7c24583c4931f18742d981e693170ca417382c0931317ec0df8e34930f13ec201498584ce08d24c1c3e107a1260610281da92ff0814100497d8e1208d24bdc3c3078e0f7c24583d11bfe246a4bcc02b1c1925de7068717056525d600f86ac92e7080c0ff819f12e30c5417b43398b3206ec7334335866a0ce24b7c2db043207724b5c2b3025a246a19cc3390779259e27b814284e31664138821703fd25961c681a492c7007c706496181e602824afc2d711f9257625a8ca292b719e42ef495585ce080a4a9c4ad08560f724a8c6c50e11253e14081fe926313941e246c3805603cc00e86a50d86028247fc5970f3523f62fd833f0f83047415f47b5846e0ad43d3c2450586077a3cec4010dd30f7c37447718ee21a823bec0330ef91e6e0dc8e668f1f01f408b818b02fd1e261f5803b00c91df621683d286a30dec72140db8352036a0d5c1ab1c910b361a882cc8ef706fc72d40d38356034a3bcc8fd11fd1dde47c879a8d731a4c35c4639835a18e235dc6910d751dce03e8eb48eb30c54726463f8d2618fa31ec6930c79061e0d581868cf71a3c33d467d8d1e19f231dc6930c7503f60d780fc81f306bc07c414d835a05320a4c1ad0291052e0d6814a8ce31a44338466b8d2219aa337c6910cdd178634a85e08e4b1df43ac46ef8efa1bba356c7250d591c6639287188d7f1c9435f46c58ee61b123abc7890ead)) (q (ReplayFast.packedGroup 6 0x26da49ec11d057e0c4c160416382c602d2068c2551baa1ec40de8427076a034405a46e18706077c49e81dc8c671a8c2a7840c880f17b433986630ba20f8a1cbc03f01d108ee11d86e100da06cc0db8427016108ee542823b09f629bc21586330916101c005800707860f7c1e783970e7518ce3198a6e92ff0b9c4bf81d693cf0f7c4f34a85948a29bc203894f150a28340378a00950b06dc0d9806d01612a062c98a3294e31a047414a6f80da1a8a50ac59904ee176a508ca0100e228f2505c4b514a91bde0db81b10ded08ee11d850b149528160db81b500c527f60db81b1007e10ec0744777823a1dda489c1b7036602ba11dc23b1226250e4a1807900ee28424a1ca8500ea2852489c23b036e250c50a806f1226282a4a1c23b00e601dc4fe81b71227109c4a146e19226292211dc23b00da29240398a01089f06dc0d980b0847706c40d983ad074a01b411d8a6f0dc2281403c844f151128160d881b3075a0e94555844f823e16840bb8343037e113a370ca050dc129be11d8a49122629bc5384a7b85920ad2538c5750afa0f542884a6f80da047c75e4a6d93d6082c519491380e6280211dc411047629241fec079147908ee0368011036606c40bb8329007a15d40db857d001613ec3bb83410a222924039823b01da10ac1fe874d122637845368a40847706dc0d9823b1ca62802536ca371bfa2952489c0130b2a244a502c07900e2282a370ca0500e62a120adc1b70366056a07ac0f503320e643704a698be20af2532c9df056d279e0db81b5040a011403589e694c710ac0744a5d862e080252dc31b06260802077c25b03bd03b6076800f01dd295e0bb8a518a52064a521c06300d211b437244cf806610b43cf44cb899e15bc265437d817a0df40ce4a29862218ea511c55f0349285e12c82570779284e1f483da929f021c21d840a8cdb00f42cc894e8c2319b43084a07887a102a02ac5990072086c0cd8ab704e2077413f805500a127ce236810a93e3107412d80b280ab00e402a831d03b9015603186cf00a9275e2a8865d0d15271e27989c389de0f124ddc38f0d1526de2a68589136b139c49845e58a9a17924d8c4ff138d26be0448240935b003c4d0c241047e076c0ef899f06b60e1414c83bc8a6714cc0c9452f8a5e064a4cfc1df0636076a4cdc21f03b5266610f81dc8e37010438d49938436264a4cbc03d0b320a04101499383b60d8c0ee499180820f724c6c08d0815256627f847a92af167c54f492f89fe24ba4a3c54f0aaa12224a0c08504ea00f42cc894102b9179627385e4927f167c02081ff127e090a4a1c255076925060ff893f847e0e0c49ec3150f65246612187b3047d24261c688f98ab2069247bc387034923ce2ae855f0bbd1ece14f835d07791cc601e87308f0728cc4f58769836e06d401c87688eef06c40d9833b02ed1da610d80628e8b06dc0d887308e7b06cc0da81191c751cc613a80e68e5301d4356471b8b3e0f62386c5a503cd0ebe086810705360eba385c5d701b2176237cc4e90c8d18e609486388da70dbc180872886170c2c31d46cb8372006a351c41908150aa6154810c8d3b13dc0ab469b8be638ba34cc2771ba91a5e21383c28d1b02d405882a1021501460288a428cfb01444d0464f80a2270a281c0510a050cd602883348bcb014436945e380a21a322eec0511ca916260288588877b01441de45ab80660f3a2d3c4fb0856103a119c98104650e062a583810e61168e38d867c8b43047c28681788b0b3b1423c4581817e02f411e457b8b1e15ce33081710cc5152607f806489230d0412043b98bc6017407d43b580fe02ca1d7c085047d0e9e0208200873701f40c580b4872f37c423c42ef8316045c0a242b9806e39ea128c6cb01990616046824281ef0f7c06ec42d0066382c74740cf80820f6a02ac039043601a2028c69d0d322aa46f5805107be033c55780dd01ee2acc2df823b00aa12442d5864f0c9a242206ecdeb019e037455985ed1b7d04ce175825081bb19246f580cf150e2abc028869d0d360ebc1d387b30b4e168c54b8343065e2662067c2b9030a04cc55480dd0bca110c6d980cf1cce160454942b98bba061606e85e50886285c0998a8f127a29ec0188def07720ed41118a6900ee10ac554825f0d3a1a6473a85bf0822250c0c287491b6e07944f8803b05dd04ce2f2842b1552097c34e86991cea04cc2df428d80f238546de40e3841a079206ec0dd01c617920cdc21b03b504ce12284110479038e6f585850ae6152422340dd91f201441ef8aa904be1a7434c83b9076a0ebc1d382850bca39d407185bf0856037406c8411048a08f4547893f14de0a3421383e1006a281c4f983c500e6019c032801b040a04cc08781e514ae288a0c2cdeb08022aba028c05114a101566f783b9076a24f4111405180aa01440de80cf0d61015602a8050826b06fc71240a580f2385a02dc03d0106396202ac69b0d3217ac304848b0c160ae46f58aa904be033c34e857b0ae6016c0cd85bd082204d40c2839b00aa13ec2888397065202947608a9700f238546ec40a59bd6029455640558d361a642f586090916033c34b83af074e19841a1805515723b04550439b83b236ba0c2c69b0d3217ac304848b019e2a2c7608a80826b04d40c288f280a32aa434d86990d2e0e6c2d080510d4617b40cd86630cc2) (ReplayFast.packedGroup 6 0x182c304863106ca0c4c09e82e49e0f13dc19286469a7b06ec0dc8cf50b2634f2782c343070e05e2781c3c70bca121a43fc87f11060f2c4434e3182ee154c0bf48db8376236a480ce3112013c0617181dc830b1bfc38b818503d13ad639f87650b4d0d462a183508f5b01dc3d649078b2e241a6f4c51d1bd11e1e34a8786922b06ec48a49938072264a4dbc9b7078d396601f8eb49c9b16647264549806e15224a0c08b1cb11d164a0803d0e893b3e0c5817692e313ec0c04189837a062213ac2770b3207fa0aec90b1556057413a838312e109b613683bc944317b45104e5f80821d140428ece923319cc33042758b3a00f413a87451cbe2462776c2531c21246655582751dda246277fc1bd0d613bf633985c29df704746584ef985d626a24ccc11716dd059600a816485b70b6c4cc4ef18e761cfc6f08e09146a3bc46fe4dff806a11dc1e8cdff07a13bde2f68ede9deb094c24846e3896a1b8c23b875d0eca36dc38c8ef114693bce38f83329de30b0c15781dd040a37b2722c4ff12391b8e25a8e451bf908ce37182c3056a1c443898db70e0a08cc0f246e383ba077c10282450dc60792777c4e50c613bb6178827d04053b362f58de10f560ad47668652922b17ac48a4eeb8ce616f2774c2d503bd05966d9841d04b60592773c2a502153b9603480651dc70a941114ee18032399a76fc6730c1d3b760378b8696db01c45b648d7805a235a76dc25303b52d9e0388b669d5f166c7574a6580f20cbc5324ed989fe0cbc0524ed780f210124d0c01504a62682760c031065e01d47604ab780f22ada526c075149938861978b2693271da44c94a5b8bd633fa49fc277127d0d5e1ab87c6830b0adc12f832903091a361718a5b1c2106460c8868c956f047465f4a5b83ba09141028e209327264c55b821b033608040ee82970716296c1de4ed594b60142769c38f05e53b4617081de9d9f09d449f46f98c1e182418f86f89d9b19a4161860e9d97047c66c4a4d80622932764c11d19993b1e08e8ca09d8b045c61e4ec19c1e384a0b9cdd502e61ec275fc25f1d7b0b9c4ab4429884210a275dc3a902ad3ad6261844107b93ace13380e28ad7112c2b54eaf898610fc1ee4e598a1e10326f3c071177929367068de6920f110c140866d120e3964526490788860a043368a4d00be0f620b6c011152e09ec221816d120d05ce19481729d570e2c1424e6f8dfe1c5c73781e89c47388c0f4440f8022005421e840e897712ec1ed4ea984220792747c11f1d1d1eb621687ac9d4f0fec23d4ea5823e04746bf4ea1823e329a74ec4ff19593a6619782389d2f047c6744e95822e312a746c117188d382e08f8e8c8803382c2004e9386522a5a747c11d199d3a3608b8c489d07047c08e8bbe9cff018c36780688dbf1b7c3de4e7d9d6e079a064c6c7019139d60178b089cdf388c15b4de78e122612487cde708f5103e487840e9cb30a9472c4e65843619b2700ce0108ed397e1768202861f0bac1874e5b896a0f42487ca9704f6243a72cc1ff04060c541154e579a2a084467b4e55867a09020a9c15300c5393613b820282a7054c0ab84f500cd39262b68577098d10a621485889c8f12b44c8438183520e02722cde708ed390e1c5805082cb059405a4e4187060ef271fc3cb17dd38ee1c881a49c6f06d40d9813e9c670a6c0854e2f84be07f2715c11117b51e8e1ab87a29c4f044415a4e2582420af22d3c3d30b4e11ea3e0c33b0f81388e194825f0485386e14e82849c2f1d8423c479d80ee1e724dcc1ad13710e06347838086a31a3c1a84de989ba37a2126c1ad04991e1e0d78786899f01dc267425180ea0942327c07d0c9d253e040894e80ab1da402a46d3868e1b4a49fc93f12ad37e622e8df89ba70a546e94633883218ca395c0790e55058e00a816292c300744b040d18106034231cc3090c710ebe55183ae81a71a440694aab807a2aaa366c4ab0789089e2fe86cc844b089c1d88224935b094c4d64a2989c628a24f8c08113e125064a089968e8b02143a24731810a1cc270ac03503c92b060448ac08d5700ec35546bb8a461aea3acc38b0eb12a5e0428a9693fb021c4fe49918b3e2642537c39514dd288e1ca8a22819f167c067477781121dda154c46f0551124604484908d3b0c9434e49d78712275a708c1b91c35381612981de9bf702342064a21837628826fcc45f078537de1d183b105e5374e22d80f900ba374a31ec5f10c19137e26f85ad0c7937d614b82849bdf096c0ed4deb8b060ecc2c383b7045226441fa4de98256053424a870f0dad0936271831104991e1e14a845b0f0d379625a897a922b16742c848eb836e06cc47580951229378e0d881b302f51ac62ca86b09bbb17d426084889baf10f420746e7876e0e943734dd3852a17826dfc6b5030d26e627189b89b67020420e840c94f7044453d49219242100a099c4b5026536be12f80e6957318843234ab3811e03f234fc1690d3d253e20d88e1081a253c2ee83c2955f2a4401a873f079d2ab60f38a7f806a29fa4c2c07513092aae13a81fe955301a40854aa385420432550c4a1094e162254fc41908192a5e13d8242952704547424a91806a1ab2547c02f07a52a2e1ed845f07b92a261b182e486d70dac14b825c84a3094411c4a878bda19cc3324a8587d63772537c55f0d1526de29383c508ca)))) (q (q (ReplayFast.packedGroup 6 0x1e0c51b48dd836e06d4015803313d61e24522485b810605da3bcc50b011605e23b5c42b07be2aba39ec1bf1b991c0e35981968de31e0c50246e7805a27aa36cc03514891af61d983ad076e0e945408a788cbf17ec19e82c08bfb295451b82eb148117de5058a4a87fb06dc0d8827b01cd03d603b83fc809b03d402645d3885616aa290c0350b4a3852090c1b10366048223fc5950269026604c8e12889f030449287890db2249a11ec50b0a1e08f21ffc1b1036602240bc43fd885a1df46e583fe872f10641e1430989f605e215dc9df056909a6044823d836206cc1d683a51e9a0d0c0458176844f0924164885a8123165453585f7044d01ae0488f43047a01ac048859d1e8609a42fa8a6a84d301ac048859d1e863d342fb8a6a847b06e434d42278bea17cc7a6409180d602440418f3c834f15d40d881b30afa3d34288811d0243020c0bc409180d604842cf80911e861cf44a181c1048a1e0c5068a49147a286c015801f034e17f453541a78b0615d426488e313221ab4706842b0ea21c2479b412180d602447a1873d1286070409088e30f0628345248a1b148a292c017842d003e282c3cf41218122160c2ba84cd044e04840358f430372289c16a877b1c4a07c455d40bb8b3229aa048c1a701223d0c47f80ba824b292411e8a3c8177069c048894300d63d0c0e08245024a097c37380bb148a1e0c5068a49147a292c216823514161dac54741259e8601ac3b48a45141a27ac0928a4e834f3d0c035876903820ecc1d683b7074a069c3c182f7141a29e44ab81251489069e51e825f1286091411a8a0d0e121b9c1d28a41002a003c4a18f4300d60ecc17b81c104021e0c0ec802b1c6e286c0888962824b160c2ba858707920f8422383f50de103d635e86a080d728dc0358397048a15d42c383a5149228f452281251bea111c5068267085a03d2093c2eb01863d2a092c08300d503d6036800f036e06d411a890311de1c0c6e085ab07be011c03289ea8187261404ccdb91351024674d8f4c80d728dc1cb8a4500d629241fe80910022026451e81b1036605dc19484fb1e8609140db872b046e104438187091b6e3744202842b01da097c70a8205018616f42e48f490cbe17f474d40c3875a0e9432d8a270685026600881b1036605e2048c06b149206dc0d881b301ce03a412f842b012202640bc40bb8bf23d2204cc4fb036206cc0bb8329014a28f2048c06b036e06c407380e90ba63d0c2ba857d023e02446f1879b0a21024603581b70362039c07485d31e92047c7a182bb0f363d32035ca491e860e5c4a183a51bea15d42c38447147a2834035842d148901ae12281b10366026406180f50e8208f46de858106520d2c1b8826704c602ec3a4874b14ea370403580910d4a043c0bb406b836206d43bc85ab13ca06dc0d881a7036a0f7c023845913de03f4035805903b20e74184892a81eb030c0da81b10ef20914208844f012a280c5048035130a099c3818dc11b6e0f3c4f38e14818706c40d98917017a244204cc245036e06c40d981b511de239446e88df04ce09a40618a75024e1044290844f140602641e183df0b561ce439f87050e961ab411b8405024a0d2c29f80f4824f0ecc0d881b3075a0edc1d287411b7a0ca43a58177021e045c3528127143d0e5e1cb8f430b2e17c45354397874a0e5c05c8df51e8615d41d685971e9e29ac2fa85f90d160d0c2ec8de30b7211fc1e34f4f9e8623fc7a6c575075a15f41d283430a22378a1cbcf4b141a06dc0d88443072d3d2e0418a0c8cbf06c40d981790cbe29aa74dc1b103660eb41d2811f0b423a6a7a4ca6b1e853d1e2c1858707e93d160db81b3002a02c26e3cdc704693cde79b84049e873d0c1db83ad04ba01f42274f43876e0eb47a0c42704b93cfe2ba81b1036615f40bc81770682144279cce0d0ea21c2479c4a05806228da0f7c1ef140924a61718e368de306dc0d886f08c4b17bc2c185750c12121431284cc91db099c70a464f9bc6160c2ba81b1075a161c1d2864e84630ac411848e39436044c525464f8686047432746f192521bc447680c511c51bc60db81b10de13cf60db81b11e7700f414080e69e73376479bc23709f60ca46f1465f8aea06c40d9857d0a22197c0bb44a9894612a42c445358a6a064a552c037154927d62f889f49e6b271c323496789de259a31ec4ab0c793cc6798820307220ef2799c4ef09093cc6100829904053cbe27584f1090904ee278813a8a5b13942968588928b25143454f2d863a04dc0ab4f2b8cb21a2a1ddc139077510c61e584309e5306fc0dd82f29e4f1fe400d4f2586d2097254dc2a104b920ae415801a94cf029c3724a2b94ce28ac1648a9a9e4708740ed4f198be20b5478c4f218956050a78fc41f078539562cf89929c8701c401186a09c830c4c7204e2d862639547218e2c931f074415a478d8f1a36dc6e08035096a0bac4c789a28a4b077c0ed82c3040a39f20b6c08502da006a187c4b5061d09e629285510b1104ee09d815684db09e41364f1d8bfa04842434f1b8996132427383d8860f0d1c1834e258bfa3892183c3070e4d3c6637082be9e2f17bc0088f0309093c562f784869e2717b4307860909e60c7c3234f118bde126c24249fb87c227ea787c52509ca15342c443678c120d9c1724f039e060f12786c9670c193c2e1c682f49e13) (q (ReplayFast.packedGroup 6 0x103603589ac87ff01ac2f243e380d626da1e0c06b0dc10ef603587b280a301ac02843b780d619f21d6c06b0a050cd60358334874b01ac2f1430980d6177217dc06b1ce509a60358588847b01ac1de423b88761a8a0dbc4ff124106d674885fb067e0b9c4e286668367021c6eb41b181562a8a0d3c08303422a620bac077085a00cc39b85aa82b713fc2014135822e39e2093c2490d8504960438a06824338346e140b78116102a050c9010d4902460138e8480d7028408e8091082202844e78a4b078e122c05b810f075a0e94090847909f6378c1a1894100d63bf2090c0910822028405b8a3d1e8a28040ba8011021e005409081b703621d7c3b287050d5a2374506812501ce27f412f823511dd02de048841101423d145008175021e048408f8a4b078e122c05b86a71be211e427d8de31bf60d0452483ff14b102de0db81b1036a23745068731146e1b9c3c486d88143024420883c7016e028424d80891e7d02de0508091082206dc0d98a3d00d602dc5008efd024e092451983c703be0b5424d8f4c824f024420880a100d629240db81b3016e280477e8a590aea15f41e3849b1496144427f88ea824b0244208806b1dfa273c0d340a18122104409281bf0786028450689fd120502860ad8127149604d425580a1091628040ba8121036206cc46e86a71be211e40458308824f27a40484125812210444e7812502b628040ba81211496049c50688dd0d4e37c40928091082204d4245847909f6022c206413593b60242093ca4b024a056c500817502420244208808713fa291409a8127081a102c35386ad09f610ac6f8873f03df11e41e7848b078104d609a83e3047904d60ad8a0102ea06c40d9858f0be217bc2f6812504d205e427d87991496048404884110d4e37c42c24127948a06dc0d880290db200bc0738a3703de27aa090c091082206dc0d9806d016208ec0488411140228440398dfb149102460488a49024201b411d8a9e8243024452481210142049416b8126824b043c092823c824f043c0488a491c6e0282090c1211402024452482fb024e09141248a3d0832023411f898d0b9e1702093c0911492022c1db81271dfe16543588135003208f21dbc11f0ef1049e0938a0d11ba04845008175012229240db81b514961ab436189eb0f1229142fb8eb4876709dc11f42fb824e283446e80911492160c2ba8587146606e435882fb048a076c0ef83b30b321da42c885ef0bfe13241e28deb08720fd21d9c1df05aa290451b85fd0a490bee51981b90d6229540938a0d11ba04845008175036e06d417d8a37076627ac3c48a4515221cfc3b283b7149617dc1fec99d1cb50ede0488a490bde126c28582fc876704843618a0085f7048450086c30f0508d61248234844300cc7064127812229240db81b1010e3cec0488a4913fa291404381211402049c0bac1b3036a00940118a3314360b8c72e4127946e06dc0da8127006e1bdc3b58064824f28dc0db81b113d6049c21580ed04be14841088a4e824f27ec52741258ef21ddc525811514810486048815b14910286087877911c50246048812107ee01ac0db81b31ca502461fb81210142049404881bf00d606dc0d886730b7e399c2e485c701d904960ba80a1067228341fb812100d628f40db81b1076e0e9451b828504ce23a42c08922812302440e0817507ee048403583b3076e0e940938013007a00dc51b82f3044229b449a86b10bf90246520817514020fdc090806b147a28cc7088a1b0046044417d8a0d024e00f40488125146d049e0908a3d00f206dc0d881271bc613ec6ec87510d5e08d40418dae824f06dc0d883290e82020c531412580f200b44ba8f38812329041fb812100d628cc7088a1b022228f40db81b1036a27ac3c1803700ca28dc1ef8125085603a4048812714a904960908a3d00f20fdc0db81b1024a2abc12f8a45088603b217dca0107ee04840358a331c22286c0118175147a293436188de82eb28040508121147a01e41fb806b036e06c41248a33037238443398a1b0b7e170c0118e670b92171c0ef80ed05aa2834520891102222392050c3f7024201ac51e83ad074a02846f1864f0686280417d812101420eb41d28de306860ca452c8a3d0e5613fc525849b1e39028609083f7147a01e40358575036e06c40d9857d036a13ec2888dd9023e1d1c3a886c10d5e05d40bb885b00fa283450083fd004a092411a8961014227ac2c0844e87fb28cc378892903be286c16a802313c629020bac06b147a0eb41d28329068605d411b891314020bee1248ee9146504861fb85750afa1af452c83ff05f628341fe8011007e048411d85110806216c2f7874d06520f8c3d586530cd218921fec2fb141a02141fe41218022048217dc6bd14b20ffc03b84030e9a1d446f08df10f5601dc52c83ff07ee15d42be877714820bec0878117023e286c525851108f2378c19488dd056a04c435642fb8eee022405c83ff037a0fdc0d881b302ee3cfc19485ef0caa0f8c48882fa8c4b126c31242fb8b0615d41d98587074a1ac42cb859914aa0bec2fe8447099a191c3c84911885a165c52243ff89f613fc525811f07fd1af677a86bc92072a947a348ef948a1b6401788de8de300ac378423d836206cc045823d02f1239646e84190d5a29243a88dbc8ef306c40d9877890b706c40d9885a91bf) (ReplayFast.packedGroup 6 0x2a432281b9037a0c8c18f832505fe0ea41d8881d0f9e20fc42487cd08a21f6c12e883b069e0a3c1c08847012e06ac3008774835720fc2b680190286212c0c984dd025a146440889ff03550e062b680130b1a119413483f5077e0f7442583ff0ab2155c26e884f1042215c28983808fb70c8c3e78849033a1f3422887db084e211a3edc08f06461f3418f883f063221040d68017037e06f417f83a90742104405987750c0219cc2db884b0686214426e851910861a5414a88588eeb1dd442a47cf902e20740ce8017063e0c6417f83a907620e8402287d50fa61f743e7808f084e1f6c059844b0fbe18043f3877586a6147c3ba47df8fa606b42c781bf037a183c3ef86730b6e137428c83430fca1f5c34a829310b30dbc4de47cf8fa6163c0dd81bf037206f412e87cf0386395c15787d7068621643ed83bf1dbd21662088efc902f20740ce8019063e0c9479084558152190c32281bf06460c7c18c82ff07520e8422a8601102e210441f884b103604b457b48178372152c40b881b10c622640968afd041a2bc240bc54b0ada06ec3e9888310b22214228829115e61374095814b102e1b6c0c98169156511562c7860f093606fc0dc8455108220fc327881b0b262c6a40dc1b910c60bac40d8b2490c706ec0dc8b1705922bca22ac1bb0372152c22a83f510c615c45998b2b162e2bcc59784c5059212d444344558ada163c00c8013002e06fc0de858d07ba26cc2c1845504d1152e0df81b90a9520760ce80a90c86004c0df81b90b1a0c8c18f831907b20f1425589d310de224c42287d9103a193c431820d163521be437804b008e1f32437c58d00260f640df881d10c61b5c435c5931679218e0dc885910c6206c1648841041a2bf2431caf1163a2c945918b2105d612d43c6850a90b306e443d883f0c9e0bac1068b24903b06ec0dc8b170b262cc240dc2c905d62bfa327c1bb037e193a40ac20d15e5152e2a58b1a9027142433247d9808a012c3ec47698aae19822a5c1bb037e152a36bc1bf03722c6c68783e11a291aae59282eb162d152e594820d167914ce0df81b9037a2c647108b1a899720f40e1885886af0bac62642cd9082012c449419d8152067423483b1084e04320cec3c3015219142b6858f0032004c00b81bf037a16341d483a108da09a41fa83dd078e15342ac85570c020d5a054c6430c8a15b400981bb06460c7c18c832505fe010c031806908da09a429b80a90c020b3435583bf093612ac26585330a961b5c468880b10aa1364055814b03c61b5443c83991b62035405c883706f2067236bc01300c60ea41d883530ed21b5c3fe87ff0a3e112c04d87758ce2105c3a987b8813715b40dc81bd011e09740c987f101361faa3b4c56d037206f41d483b1118222f428f844b0ce21ee43a98417011e09740c988650136207a36bc04303760bfc1d484d90156052c36b8e9f0ce2147c28b8523108e22fc40d81e314a221bc07f8db08a971fdc44a88a31136225c0d6851f08961a441a984d90e5e3a7c33845338b1e006400b81bf037a0ea41d0854f0aba156c1ab44558ab2155c1abc6611d0d0b362b6801300d2018c236826905fe20fc44686910fea06b443d8537008606ec1df83eb09362204265851f110e13640a5824b01561dd40f1844b08aa21ac44185cf111502ae6598cbb096a32da054c645064a0c8c321831f06320f1c00c81430ada004c034806308da09a43b48043037206f417f83a9076202a412e853307d60d5c26580ab110a218c400881d0252070c61e40ab837202ac6f48813102e070c0978c3c815706e43fa87f1100604bc0e18c5f12ba316a054c01300c60bfc04780ab015203fc6d880190286010c0dd8357059a21cc44c8885100220740f18129187d0b360dd82cd102a206440b81e3025e30fa166c51d1bd21fd43f8812f03860b321abc84b0fde37a4408432d865a152c1ab46d9837606e436c4357865e06641ab867a91bf15142a588d291bb06fc0dc813705c9216e2a881808f67006400b81808f3306042fec019002e06fc0de83850bf919fe1ab867e8eef163c00c87768f2304441648e7c8f1306f40dc8d0b0f07164c6b8477991360f2c449477789da139c24244338ada004c2c683db147e155421982688ed7109c1e347698b1e0064242854d090d1d7e0dc8cab0e8f164c6774741841600842904737849200947078ab4825f04bc09687ea86cf163c0df81b9063a0d9a398c1b90376089237bc85110a616b442246f186c20d0a373c20d18e91b860dc81bd06ba097236cc32104451af600c8017037e06f478246b5822a0ad22b6c4230ad919f635a86ba8cd3006400b81bf037a0d6c78245798032005c0bb456d878e15e42b685028c9f2cc45ab82eb1679127614a80fa8237046c24e85aa8c4b153c13445fd82f20d7c1a145f780f201c45d545e586760b02285c1130e221d744b541898a1606221fec4b5021e1c4438b8dc11be60ff22f1c555078611741db45dd8bde126c2d545c98062099c12845ab8b56121207bc3c7078a104407b45c788be11ac538406b80d63c622d5c06b1e0516260358ed484db01ac13644a980d612a2296c06b0a59161e0358f168b0b01ac716427980d609e22c1c06b1e1d16060358e408afb01ac798442980d610a22bac06b127d142e03589a08a0701ac550444f80d6253a21dc06b142d))) (q (q (ReplayFast.packedGroup 6 0x164c653810f04622fcc04180370d9508c608881151892056466c810f046210b4670808b11b632dc3c38111022a31242c98ca700160024346423182220454624815919b2002411883cf07be1b32118c111022a31242c98ca700121cfc7048231048a076c0cd81df040a32dc16f81e504ce3314044826c846304542c98ca705b233141188cb70b32264a118c73f1c121ce4382800b1352099c11842d98222045416c8c4884db267c136823e8f6f106409241598222045462481590f0f331416cc5931dda329a0acc1150b2e056467685930f36329a0acc11502b232dc0888c490016002419782d90b26329c0dc813517e61a36133868c85b300fc01d8bf3161e099c1088e1e82b3044408a8c49021e167c2c98ca70d9a12ac4c982d905c605640a146bf87860f1422e84a8809f1afc027477582f223dc0bf46db848a0ca44d746d786822a5a24fc49f13b11aae36089608d230f7454582fa80a3047415f893d00a11a262fd80891d2216143e0467b853627ca2b3c5430acd14ee2a1853a8ce329ac12e444d8d021762218c44d086114de06b8a228a47155c29b41878a460d640c3466f808e0c0c270814a8cab0d5c61f464387261a2a1b5c5bd06d617022fac02d041617ae17587908b130bac4bb458787060ef22bac361047912762a8851080bb252402e849c80d701ac4fa45699b7a01e46ef45678c2a19ea26dc30302950c2e26d830a8acb0c9427b8e3880af015c0ac456388ca09a20d8c4690361158603d893906d202c229dc61b0cf510c62a084308a6f0e24795449d88b6127228cc76d0a0112fe32385eb0c1d12262fa84bf091113761ad838504790e9e020859f03fe0e9c0ee81db09970e2c2c444c3811215d2184c6a3153e0c241cb4497892e09a223ec079134d115624d85868883195411c867904be177a1ffc3ff160910be279845f04d106ae3ec81ab0f91102e2c686890bad0ffe0df89d116250ee626183dc870336c405c83b886a7004c031846d00d10b36234829188da0f0a109c46708d60f0a054c7cd0026018c4248017104203a405f8ade812f0bac025cccb096a333a022c56d0b1e00640df81bd06460c6419283a9074219143218097009619e402288410fde02a410982690a9e15742aa884f09122084426861b1992334c675832d08ea210c42583430c021982109c46308be06763e68169808e2112054c323064a01143f7804b012e02a432186450ada0c640ce82690892118c0b4845f09c221120cec8410aaa213430d8b1282d3011419187cd063e20fc19287ef012e06e40de82ff07520ec4230845d10a20a542e0825d0b7a023c30087b7025a212a022c0970152190c322832306320c941d88df9008a04fc3fb40458ada09a409f80b3008a0b343ea83f50882042a059c1bb037202cc588413f837606e404d864f01672c0c1068b04813706ec0df81b90166026c64e812f842a32e204dc20b0339012e04b80a90c8619141918319064a026c097856d0b1e00640dd826905f6153c2aa880d114a1224469843f07ea02ac45d804b0a960bac589412f9bf2025a04dc56d10ae37e417d40978c8619142b6858f00261634191831f0742025c29b8269013621242a385410a76215c426884f0d16195c307847d1366131204dc6450ada025c29b82690ad2159c2b086430b1e004c2c6831f06320bfc1d0809b10f6220c2a385410a76223c44388890d16275c32b864910fa183c446836f069a11f433784c50f7a0f64399846d05221f4a04dc3a105fe0c9418c831f0646190c0548097013619142b6853704d2084c097854702d104be2a58019112e0abc09788a9027e05ac0af88c30a7e20b20b4c0a906320c8c32180970c8a15b429b826907420bfc192831f0136084c2a585650ac6005c0dc81bd07520ec429d838108da11941a9845508160a4409187b7029a023c36d825d02d203ec05c842f018236c42658b1e8703025c29d854106320c8c32186450ada14dc13483a105fe0c9418f80a90136084c00c80130b1a0f641c08f21025d0e062c7889d114a226c34584c50cae11f43074213837606fc0dc804b008a02cc10985470a760d4c23682cd117622d415789d7114d0d4e3ea87e90fc60abc4eb87d6842722c423687dc833b08441758d328167395c10582151a89026e2b485670ac214dc00c80130376005c0df81b90fee1fd43f787ff0a8e14ec40688050d16275c32b86491e4e202c157836f068e152c3378e570f7a084c3994097837206f419283a90762067404b87c90ffe114404d87fd01663d043f841ab80921fea059c325012e06743ff87c908a2026c3fe83230fde0c7c3fa83190fee02a4321858f002606ec0dc858d038602cc30783bf07b21fec02486ab0dad02ce1918325012e1fbc18f87f5038606743ff87c908a2026c3fe8019075218040a18801084e02ca097c81b0a9503e6628821118b902ce2b681b903261fac097809316e1026e19287c906461fbc18f87f506321fdc054856d0032005c0dc82ff07520ec41d0841101f218040a18801013606ac3f880b30386064c0978b708357006400981bb002e06fc0dc81bd0b6e19cc40383431e4e0abc1b783470a961e1c10a8e5681f31f2414881af037206f417f83a90762202c34883530a3e06ac3f8825d011e19c43dc87bd02d21ccc07c8377017236c43f941ab882209142e14097833a) (ReplayFast.packedGroup 6 0x237c21181bb037e0be42b3853b033a147430d81a909de196c300889d1132134c23a85130a321d9c2498123025a1a743fb45198c921462277c1bf03760be42b3853b0a3a186c0d482c3008a163c32486610c1e228c27784ab02ae05ac3fb88190d761b7c31c41a98c361a3c2b3853b008a237c0d4856d0b1e00640df81b90c9221ec301860506b61984451889905ca146c269866b0e5e112440d466b8a36185674f866a8a3b06fc0dd82f90ace14ec2c78019114a0bac28e888f0c0618143308485077a02aa28ec1b903763274022801905860b2432a89670c8d06761808423037e06ec17c85670a760c0c2c786630c06067445288af055e223a0cec301084606fc0dd82f90ace14ec2c78667077a198c30180450032186c30084851132191c0df81bb05f221ec00c84f712ce1fdc096819c86070c0418186150a3918961f88f1e8c2b12d40df8a73199d147618183010846163c0dd81bf05f214742b3853b077a24622b3c6150c32229229dc8d90c36228228ec1bf1995132e022894c877b004c2c683db09e6159a181c8d30602108c18181bb037e0be444d8617138e233a185c07700ea355a181c4230602234c0dd81bf05f2226c30b88cf008a191a180c4230ebd0b160dd81bf05f1092e16282c70f7d04ee21181bb037e06e4324883110720be4414837b0c3614ec3e2824b0a3a189409d87ed09b20c0c265814b197632ac091820b05922084413831b048f0d6c172413b884620e4185882f0a3a18944188649037e06ec17c882906f614ec3e3861b0d1e04ec41381bf03760be44148301037206f45298cbb19560b1c3998cc904c2091c10388251046208419083bc8c4b20c40df81bb05f220a430d8cd28a3b20c441c8423037e06ec17c88290c360c2c417858f0a3a198a2b3c56d00261634545862507b9147600c8017002620ac0df81bb05f220a466982af0c0e209a185c8391062108c2c78019037606fc24584850a3a0c2c419847505f220c4414861b19d5147641c88310846163c32486630a3a01142b3882906f614ec3e187c51d3e092c2b38829106e134c245858f037e06e4307835b0d760b944078123026e132c3f64567837606fc3f1451d891612562c786088617006441884d31072004c00b86490cb620ac1ba8695106a18542b387c30f8a1c3c725830b104e125451487ec892b122c1b38123026e203c28e84948d2b20e44188423037606fc34a861b05f220a234ac1bf0c06209c00c80170026196c41584230d2a20a41578cd28d2b06fc21181bb05f1113621783c48847163472880450b1e18d4211838b1e51108e2c68e51084616342da844c8b8b06ec0dc82228847163472880450b1e18d4331836387063ca218fc6950d262352178cef705e2108c2f686730c120c7c1b185c488a3116422d845113491f8e1c182f48a0f06ac05944238ce6108c78983c4884717b433986090c8216f4211841f0a0e09a23ecc59316d503e63ec87e301f11a1e31a8f068b8b19cc2f682a3066a08f4343866285e319cc2df85ed0c123bdc18f82f10f722a1c1c4835b10290bc62f682f10ada3b8477e86730b7e119c3048ef7063e205c331835b0b8a206e284816b04d213dc0a048178bda3bf433985bf08ce18242a8814704d11b462c98d9485e319cc2f686d105e2198a40ac5e9047920362c98ce88da33bdc2f686730c1216fc18f85e9066917162f6879b0b2206fc17245078d060cee28487b885e319cc2e285be82931b440a442418a0e09a2028c08906762b04028824085db0bc4176823c901714344ec88fd067e28e2403c4191cc60e5a319c4190d4618cc1e383c308be12a209dc31d0275059604081b91bde059447889f0900b00fc51f480184ce26140188e1c8ffb01042cf81fe8fd70bac0f347e9896a380a3f3c0150bb91f96010897881bf06f404483411b76006c0c080df072223e23f1c20b042a31aa0cecc45033a31322bbc56f0aee36d20cec4b51891060e0c1817a828f13cc1e240a9828e067405442a7854e088a3efc601129a0f123edc35718851f6657e881515e11efe34787be8b6b16d430083c68cfb082c1068b348b471a3c1ba85a3060d061e33e81868faf047403547d38ae215fc26347cf88ce09a23e0c41f04d11ef60118acc8f7317b448c478789363c521dcc59b0771150e22f846d01d113f627e854308f51c6e2ac88f68913141c24440cf819e178c38d40d988c6036223bc4b508ed1ce616b8a68857b0b5c3bd82bd06520b9c04c47218b1608040ee81ff03ee076a169c2d3057e0f0415e46d389f61eb2365c00500061a361978714883b238420e825b13e210f436e85c08c8b38646e8879c819301bc01580f301921a82313c347055e1b4c2c0c7210661132e1818148877b0e141de43cf86b61602192c54f08ba09a218cc555076d0b7e2778eee85b30e7c1d5828484db17b432284a51395095e18c86271299059e2f8860d037e1b3408c81430ef60514192805702cd036606c8e3283f336cc470854f083a0e5c6fc83c709da398413441f783ee07e42654253811208c61298edb048208fc0ef899f053213720acc2eb11ad037608a80dd19c2106408a811112da312206ec111022a312406e841112d903760888115189205642c98ca70462336458783e10372043c06e8bf3026a00f41718e110956095c0ee814304530c841144231822a)) (q (ReplayFast.packedGroup 6 0x18c4511893b01720c6c17f83a9037606e40de82250182152406b80d5153604a440188090ff61fc43fa87ff0fee1fcc3498619079610c41a7837705122a9c3924129837a06e41d480450096157c2c6858f062a18c40608a23037608942a48a9b01aa035c02e856d04d2134449d80b9063629cc17f8649035a04a4055814d1142224c42e886d10f6225c34983cb08620d3c144875b0e6609943c4813b1ac50536025855f00ba15b4134826d06c904a60d6804306360c5402282ff119e226c443886510ea1a4c1a7837705120e7414d86b7115605340af8129103d0d962c6801307ba06ec05581bf0372025c66e8cab19a60d943ed45198026288c28c853700c602ca28cc58d0b1e18c400985db01aa018c17a4517919e16bc46645058b1e154c2af866689df18ac17c44d78a061822237c097015510de2c785030c190fbe1a9875e80bb084c02e43bd9596141456443ad8c020f121ccc58f0b7615ca1bec58f02c2057c333405d80ba16346fc85d686a70d4c29d88ce86cb0b2443f43538ace234c30b889a869b0d3446a85b111710d362d785b3116d0d2e511804a8663006400b86570cb205fa082c58f02090176340805c8607023c6e940c1802606ec0dc80c0809322cc024884c820b05840af866481830c84032822480bb012c1ca805d08de041202ec2130ce60304022804b0b1e182c189831d06360d4c51180b900ba0bd60598853108218643af42a781661f32082c58d08c6041406a85da85370dbc31340c1809603045114105837606f42c684630536176a060c1bb037e012c1ca82f503720304111823d018a173406a8104828f0ba434f4105817215fc323858d00262a2c539805d020a04fc42041058afe004c059814706a6019c0ab84650ebe04fc0c68561112a12d43ea8819012a2e3a02ec8cf109a23343f080b30b5e010c02e40c5886e004c00b858d01d611bc2ed40c1886e004c00b8273020a03aa05fc0bf104a03043e540bf818a02fc3e84147837606e46598ca3041a336a096c045037606e415341018026005c073846301e1012e096804b0d021d7a025ca730095026e2c98cd08097184c0df81bb05f21634009804b1516026c0968017037206f405580971052051c25a813b0606225c19880e901e211a4237810106d50cc60dd81bd17de099c05f886d0faa0e4c14dc29b05090c0e0df81bb05f2004c00b85d508c621b4073826717dd051e0dd80ab037e0be40098017037a331466c814711260f2c44b85d508c621b4073826717e5051e4148013002e150c236845f17e61f5405f88968097012c181892d028d0c16306815106cd051e2b6814702590c0e025812d0ada13d40a3c68504d104fe0dd81bf0156025c3af404b827e04b42b6858f0b1a012c181868304d20b7c0a34303808a3cd20cbc013037606e4772404b813604fc0dd81b9032e012c11288411042214c1bc84d70c320c1418187970c750c0e2a28700809706ec0dc83010b1a163c09f8631009633bc0cb85930661012e0218197027e026c09681bf06960d341b2804b05d620a43fb88a11082151426c83110296017c359830286cb15b4009858d07de1a421a6c019139a1ddc1d6434b827e065c198809b0032004c096858f037606fc0dc858d07b601a403282a504460c6c1a58ccb096a333c27789cc8697004c00b82eb10521fdc450889310f60b2435c85ad113e17342e5886d01e2225c0628e3e8663010c2c6858f0c62026c00c8013025a06ec0df81b91956328417588290fee2284420854509b20c440a586d507320c0c152805f04460f6c18d895d0c16329c32b89cc860720a400981bb002e06f43ea837d10da0e4c2ea829901d20a120cbc58d0b1e04fc318809b002604b400b81bf037206f410280b300d2065c1818cab1942327c65482eb114216bc44f85cb0b9a21b4078826717cd0c0e05980430b1a163c31881bf041a08246778cd105d61fdc45084d902961adc3d0863e832f0064009809b025a15b40dd858d032e1a4413480ab0aa227320cbc1bb07de1ddc055413f825a06ec0df812f8d020be2059c1bb027e02cc105812e827f06ec0dc80b3193a0844654413d92d209a204dc12d0d02026c18188ab003206ec00b81bf03720be444d813f055e221c0bb836505ca04f4178413f860604fc467812d0f66195c45588d1069a0ef40df8831032e332a149c2231099065e27d83730c920cc42878723199a1bbc3d68196827f18dc04d8303025a006400b87b30cae04fc31b8eb0827f05dc053c58f037e06e41b28ea305c9026e418830311560dcc096858f002606e40de858d07620ea402288cf0a32200c28b888706260c6c44d8631109a093404d834b0692207c432825d014e018c09f424d85160a4c43a85cd1199026e349809b0499145e1618045060604b42c785168a330114181812d0b1e0c7428bc7b309df195c30544d39e5a124e09c860e88eb327c211c593198d0c0e418812d0cba232c32c88d10606226c1bc853f0a2e19240cc86150dd50c0e32c858f037606fc17c8df70c460f3c3054301993a06a62c98cb8825b163c00c81bb037e108c1808303025a234c17c889b05d6185c46781a9110e180c3318661065213ec3028485196e045448786b4835306fc0dd82f9113606e41758c9d0b1e0b0c16486550ce612ac307419d9de61c9a09dc4b5198104b618183010276) (ReplayFast.packedGroup 6 0xa3e01e890680ab399402a4289822a0aca143c31b1ce10a162bb8208847704742f24189881a0622043c087047509ce2cb89dc84db0b5c31e422b862a161a113c4431009082629383248357166c72c419d822a1b8a0a5c6310aae18b20a4c0790c5d051e213825b028a03ba02fc46d00be3b9a0a2c3c70c0e170a027c3e10422013c4c1412f8c6a18b472487d30ab204a62748268820b00b475440fd8456089418a8956812b06ec0de83851c3501262aa85570bbd011e02480470a9a155c3dc4047808e0252072c01300ca1cc205fc4871e35011e02489b5008d02f61a686f6812f01e46e340478ce615b405e82690bce02f402384290b79011e02385bb012e02f6024858f0a9a1da204bc097008e15b43e04097809213941784047837a06e477582a30dc23c940238578812702fc41687dd017a21c2023c049008e139c2ac857f076d011e02380490ab215b41668268808f039402485590ada163c2c6812f008e13ac134809301fa025c26686810c5903f60498049008e13ac07285590b1e16340a48a230c5a1322057c3a30445024e0248047025e13ac049857b0c061a7400c837d0c020512049c559072a024c31084cc812715642b68269012e0692023c673008d01763f7805d10a5011e08280490ab2163c00b80470162024c057860f009215b407e40af802e011c05785bb0161024e00b8047015e02c409785bb009215642b68093092a03f6272842104d10176271805c812b01242b6867305e23bf42df84e50f9d011e0238129009213a40228ab88127012427485590c0618142bd89d90c4210cc2624047802604bc03280e50c92052c0ce8731002601940d68853108221143f787cd10221a4c188804708b2024c04a883a812706ec0df8355051e024c07e8acb028e2b3a04ac5b70b722154423851f06b21aec04a8dbe833b004c09780650a0d052e009812f00ca03940dd81b9037a0f0c11381ab069a152c0ce8b31166a2c8c104824904e609b422b814b0f0a20243fb8e4b05d6137a136c0e5112609b4430427381ca227c433826d8c9e1a041cc414b89c2115c3c586b70295089e0dd801300ca06e41128841108a1fbc3e686f710a225243c586b70cdd06760dd81b9077904be02485590ada139c1348465025e0e941d181a5029a11ac2e0412f809215642b684e704d2119423583a50026005c2c6812f099a13241f6814901d60e442eb819d0a4616f20cec0490ab213244ec850d037606e411280e50b1e006400b866502fe1804136823d030e181c1934187827205520a4c0490ab2163c51188f7148d04be02485590ada04ba072c0490ab215b40dd81bf05f20394097c4e70b8e09a2072c0490ab215b4484893104d2025c26380ab8936276204bc0130b1a10d41ec405d86220524514404b832e1cc2024c04b009219cc0824049812e01742b6812f04d201242c78019037e06e405580e509e613b40a08a890c19039602e812f0a0602ac02e856d025e09a44e384f8815701742b6812f04d213d4072409780ba15b4097826900261634509805d0ada04bc13480490b1e06fc0dc809709ea13cc276819d01560b9433a86088157163c3064097837606fc024804b012e089c0cf82f300ba15b409782690b1e163405582df078902ae04b80ab0096089c06b805d0ada04bc13489c3030d089e055812f00ba006400b84470a1e1dd20c3c04b04e615ec024818706a603940ce8097002e06fc0dc80af0f1219dc1728b931956334c1138c4c84e7025c05583310b9616fa0cec09700ba15b40978269027f0064252814081cb01742b6812f02d1025e02e856d025e09a44b4804b06fa0d2c02e856d025e09a413984ed09e6012c1be8395009209b411e828702be05840558a730b1e06ec0df858d0c92035c07282f30c6224ec2e58097063e06b409f8285100504fe1888289027e2194455887506920dbc117819c8513226c42e889110da227c44e87d511320d241b885390a26116c4dc42858b1a163c318813f0fed06b60d781ac84e7012c1be8395009209b411e80ab00260d2c06b8065037606e42e5822504e506b60d687c884e7035c07282aa815701742b6812f04d2271c055426d86da04120a6c013002e0a8414b80ea81570174097858f009605340cf804904ca08f433a84d6812f16342c78631037606fc0de88cf114221dc4568869015608bc04b8cc884cb004c00b858d04e627b20a6c34b029909362c685de830f06ec0df8f0a829b012c097858d034a0e442ef412f8092012c2c781bb037e16342a9855f0a0a19841c382f30c6a1d7c3ef835280930174025856d0b1e16340228049062e18c40a684f5025d0536024805d00960ec41d0856d029a05a64968268829b16340dd81bd03420a14479413b83561f340b487ee80930174025856d009219cc178857b09da157c134412f84d2157c1f7410d84ce20f206ac397088d01260dd81bf027604bc02e804b0276288c06a801300d20ec43248673020a0534024810d011e02cc408818710a9053606a80450ce6012c09d8a230b1a163c05c801300d20ea41d881bd0a6e172c15385bf0ce2023c6e988cd0a322142024c58d0b1e0114318801300d2005c07582a70b9a0bd4228884d049a145c4668049070104ee094804a81ab012c06a81298ce615ea06ac05d009615b42af826901aa13b417840d5809616342c78045062a))))) (q (q (q (ReplayFast.packedGroup 6 0x15b4057858d037606fc17c858f00960e941b184e3085e18ac1c78f2908be09a427680c186261832057c56d00960e942c7858d015e18d4318855b085d02be025845f0ada0e9402380190026005c05782050ebe03042b784f50eee13cc1a9868b0b9629bc1c4817703020d640598285087a018c53385c0818315b4025845f05f60e9406040d5837606e465d8cab041a33ba062c1bb037232ec655820b162502be025856d074a02bc42084cb07de011c2ad84d70d1502be2b6804b074a02bc2ad80c181821d7a057c0af009615b41d28047085e1d7c1a986190d16135c42940af809615b41d280470b1e06ec0dc889b015e234c2ad85d5085e21d44a285cb07420e8c14981bb03c6145c65c40af8ada012c1d2858f0b1a19e431a80af0183132c1a940af8ada012c1d280c1109a02bc2c7858d0cf218d406288cb008e006400b81b902fe19a435e888706ba0d8443288d10386192c69b40c1815e163c2b6804b074a163433c86350182132c1a980c59196163c2c686790c6a011c06288ab0ca233ca062c8cb0a7a226c1bd815f106219fc0cc40c1808e00640dd8017037205fc35e84d90756088a057c58f0ada012c1d2858d0cf218d444d845f003206ec0df854f085e09a41a984f509da200c46480af0282207c0958c8106ae31b2057c58f0b1a19e431a81bf037a05ac0b088ab106233241968cd280970f0c06080c500960c84023856d003206ec00b81bf037206f422e80d504d208242ae817906be02bc1a140d5925a012a062c3c309c6012c2b6845d02d10306025892d018238e40aa84d909c61afa060c04b125a15b400c8013002e019c23182690a9e1574271817909b239a40ab40bd862e3ca2025c1bb037202f40258ee301ca02f2025c5e309b2138c05e80c10b1a012c00983db037606e411280d509c6011c2b68019002e03840b8404b817a012c06280c188c60302062c58f0bc6006424284c90ada125a025c04b017b02f406280d90bc606b406b8045021a3ca41c5810081af178c00c858f017a1214062836309c615b406b41ad8bc600642c780bd090a03141b184e3037606fc06c856d033e0bcc02280d788c2125a05ec0c506c606ec0df82f901b2004c034858d0bc6163c00c80d7035a3a240cf82f3008a18ac2e580bc835b011c14283c281af138c023856d0032005c09d80d702e3060421e8510818b036405c801300d216342f1856d0b1e031423180d701661fbc420882102e20de40d686310c6a13a422682fa835b178c42688450b1a004c1ed81bb037e06b430c8853021a11ba0d6ccef07c23372086c56d0b1e006426484ba818b04ec06c80b9002601a42f1856d0b1e005c2c682a7021a039c0cf81a1035a18c4062864104d106b609d81ad002601a402381bf037a0ffc537884110da224c45287f70a960a2c18684590d1e0dfc07d8059073a0d141a188910a660cac33e84da821b004c03485e30b1e16342ea84e081b3004c03485e30b1e163406c813b021a175426384e18b9e18d41ff84e116210436009806901b20432282c9c304d1043609d801300d206ec0de8507160e2c140868ade89d301142c7858d0ade156c271864702170d8c31a40d98b1a178c023856d037606fc0de846301b2042c36e83a3075637dc1a184e304d21764226868a89c7006400b854f0aba060205ec0bd16211186009806908c2118c05e813b1621138644988410b62227a1ffc1bb07fd136e26d81bd1a7a011c0dd832f1979136e0dd81bf19610d8e26c836286f30de438184da89bf092455844d9808e06fc0de83a107520d0a226c56d0b1e163416f844d0c61135e1d183a10b89134601a8e071bd913360e980c28993163c00c8946898f06ec0df81bd1bee3aaa262c779112d12ee7998268893b22a4463864d1189121e2b683c5078e139c2b144838b26356a240c5931b1110ce2ad843288fb16640dd88fa88db0924400446b80f208e221fc43f1d01116e1e183c7132613b41fa408181020c2222bc2eb1561090608f845708ca0efc1f482410905115e293852b090507b60df81ec88a3126c2f7848081c3035c070806484a3065412843e78bde1be429889ce86e70f9c1e2434987e209a206dc3df0d2d0266018807704ce11f44d4809911ea0d2437f83731ba2383476b8dbd0a7e14540cc80db0dd604542c0412f944604ba223c3eb0d9910e60118025003a2bc2219c629137502de20c8439016d0416133810488630e2c1c182428853085c10c823c85af0b5c3bd418585d60612210c4b50ef9107e2ad868a881b01d411043ed80ee38320b3c2d702cd0ef6709898b13510ec6216891e87330bac1978098870f145406d4381896a3ad21becf110f0e12b436943778a1a377211fc0470d35061e278818683630e142ba417189c213644a54125810603c2076c08d0366049421e8a9704f605c411f81b101d90dc603e8ece86cb01d41338ddb0d410d665378177030214a424e4355805e00d458b434d87d212dc1ed434b803e2c5a198c41b02490c9e1f484ba864b0c8452e431b80de008c35343199d7a393a188c0791d310bd602385971ccd09e62768278855709a420f82a38bce16f2150ca8507d6277418c83d8853701c439b4297894a3c32027c02f009d037e28680de8193007406441a78ae2069a0b6c03f02d90576042815c828b05140ef423580e608d20b3c4ab02cd) (q (ReplayFast.packedGroup 6 0x89400c8017018a060402580a7008a011c2b680130b1a035413481a30342157c2ac80bf1e520f7406c894d0dba04ec1ff88a5113a2244262865116910366025858d0bad03564e380a6818b029c2b680e10ada029c07280450096163c00c8013002e16340bb80c51e5203642a886350bbe175c096829d129a01a411e80d5031e069a062c0130ada029c072804b0b1a01142c780c5024a0e2c1c9863501b215bc32340d98ada036405340c58ada029c062855101b103161d1856d014e0394025858d018a0e2c06a85d681cb153409440d5814e04b4022858f0026163431a894d155201a409d8100818b012c12640bf818a012c00983b90b1e163405f40c58032122205fc1a303423ca409740a780ba163c0dd81bf014e02fc1c682f30626182a05fc0a7017e154c02e8503092902fe053805d0b1e02fc30485030b1e16340d1855f029602bc09f40bf80ba3ac2053c05d0b1e006400b80bf02f2060426c80a6817f02fc2c183e2817f02fc02e804b0b1e004c0dd81bf037206f42c683dd092a031406a8631020e0d4c0728cdd189a2e4c6648cbb19a632ac194802500e200d409ec11105920aea083c58d0b1e18c40238019002e275c2a88177128a0e7c29740d58b1e00640dd8017037e16341b182f902ee18ac06a852e818b01742c6858f003206ec00b81bf037203141b182f91e1205da062c05d017e1254009804b0b1a0f742b6858f0032005c0df81b90c62041c0bb84d913ae03141a9826919ba31346698cab09da0b24123887e820f163c02e80bf092a011c0df81b902d6063c0728551128a0e84172860a81cb16342c786310026012c1ee805d008e15b40df81bd018a0d4c1348cdd199233cc66984ed065e127445383cb115503561c783a905e502fe02e858f0c12035405f856d09da160c13c80c504d1035606a80bf02c2062c02e804b0b1e004c00b80e500d2041c074813b0256024c6d880a7814e182a095c1b915c204262c98ae8820f012c0098107152a0492072c0d5017e0584095818b031a0174025858f002606e40de80e5054a2a6c0848125027a160c304413d808e163c0df858d0eb218c40a083530aa2190a05fc0190256005c0c080bf072a157c0d28047017e006409580170302157c2b6826914de163c2c6813d0c62139c1db413d81aa063402580bf003204ac00b81810abe0e54132823d062612a40a140bf803204ac00b81810ada163c2c680bf0c5615644da8268817f00640958017030204f406a818b031a012c2b681bb037e0be409f8269034a02fc1a9815f029a05020afc1b9037a09740a040bf8096163c00c80130b1a139405f4141808e06fc0dc81bd19e633246698cab17260cbc124885e827f06ec0df82f90032005c0c0855907dd04f606a805d0ada00641d081a3014e09a42518142825703540c6804b008e06fc0de858d02be05ac1a185fd0712177a06ac0470ada397409f8269018202bc33483890325030600c80171c61017602380c100ba04f4345856d04d20504095804b0032005c06a81ad02fe0db40d88607038608f413281a48387011c2c78313090e25120d8c05d0256030409e8436835b06c402e80c1027a011c2b681ad0a2106c6095805d018204f42b68269008e06c434541ad80ba030409e856d100e09a206ac1410096011c2b6858f0032005c06a817706da06c428888e1035a14d4132829705ba08f20d8c58f00321ddc25c8f2f093213e20d6c017061104f62af855101a903060d681b10182156424340c1818204ac09e41b1818204ac0d681b1027903060d6805d0256163c0dd81bf0b1a3ca406084ef0363156429640c18b1e03020d6c05d028204ac2b681ad04d206c42968141090e06c602580470b1e006400981bb002e06fc0de858d0c560b141a9896919e633246698cbb065e22b43fc88ab112220ac4548a290a820ba43d18198835b017406a812b032715340624169858a0fba0a0c047037e06f437840d5808e006400b81bf037a05e40c0836d06850176095804b0ada006400b858d07420e8c0a0805d04d204e406a80c58b1e06ec0df858d0c560be406241398032005c2a88389030103562a681810362177a062c58d0b1e052c1f7405d828215b402383a30742012c00c80170ade017424c80c511c214440c081b107120932062c14100260174272856d073e12941d183a10256012c2c78019002e16340c9817703620e0c1c480f105be0d4c084809317ed01762b7814102720e7c1d0812b0b1e00640df81b90c1a0b94091871d00ba0edc27c405d8096163c009858d0eee139c26b80c5024a0e2c1c9863506a6035402e40c58026012c2c683dd0746011c2c780190376005c0df81bd021239fc0628393071e0e24049863103022fe45f78be917ee2fac5f98bed09f60cbc48e40c58b1e06ec0df858d0c560be41a980c500b905061ca81a3071a04ac09e852d090d04f62c7858d02e104e62b68139034604f209cc56d074204ac0a0816904d2070c51781c30b1e006400b858d027205dc0bc83830359070e1d1858f0032005c2c6860d06ce04dc0bb8179079e06b61c4854d02e318c41f741698b1e13c418241418ada04f41d0856f1c7104ae02283ad129a15b41d684f304d216d4086c04b081504062c6801300960f641ff84c5161503862a980d9938e09a206bc3a307560d0a057c047037e06f41ad83428097) (ReplayFast.packedGroup 6 0x84c1664315822618ba186c42d01310bf6208898705f90c1611f8b528607165c06b42ff8b2e3b8217dc03507fa28d217cc59317e90bde7048719053103163508db705d603143f541a18b26323c0d08da4851736441458d8e85e700c46378eb318fd0b962c98c8884db0954213869700a60ed212bc26d0e721b3412b80a885bf191437f42d98c8a06c204bc42d04ce025a166c59319c50b2e2c98d68858b074c0e68800838b164c6474097812e3b5c0e287491b6e23b215cc143036107260e48a34854f164c5a642a58b262f3a150c5931b490a762c98d8085330bac7118dfc817f17ec05f42978b2636a214ac59317c90a4e2c98c30852317cc2cd80d4851708343f542858b26363a13cc5931b3d099625a8dfe84bb0f943a186ec849b04546504247822a044c62142258b26336a111c5931841084e20c89408413164c6b241ef8a060f120f6c0750062099c36441bf83da2e0a0c2c1bf030907b600e8b02838f02dc68141c388722b2400f8b70837f37cc70c84b50b4d06f65cc801d163106ee00e8ba280cf0f1c1ef806683732e740118c5683631bfc38483bc835f10ac27d87e8835b009c5c041a588322a7c35184fb085607ba0d1c59316fd06861648588833b164c64941978b2631d20c9c59317a1063e70c8df300d301a423b418d841611b20c3c521038e29320bfc5931ad905de2c98b3482e300b4571416d829e2d1a0b5c249149905a62c98bc882c300c452681c706c9057e2c98d7a82ab00c41b241518b2636120a7c037003505362c98c2a8297164c61a41439ba23b5a0a0c4ab05e102460898090827f2aac4858085062a10c417b413b89561b341e383df0822100209cc03d01c104de27f862e814f029c4ac4135865e01e45328955024104be3a78ed6817f02fc32f4019804e0062096c0790ec239da009c0131c6904ae00982b88253004c09a410d802605b2085c0131549041e0098dce8207004c473410180261ac207fc0131b9103ee0098e7a81d3004c48240e580261dca070c0131b89006e009801a81b3045425a878d0eba256206bc03b0541012e2d287ea808f011c02540d580261642062c1cb12ed0306009890c817f0cf42c282be817b3a9c1e940b580620fb2059c2e31c2212ac30840af884e25ea054c0131ccd029e2158e4680c30b8c36680611cd5025600e86ac81273bc40ce8069932a268a033c48b1bfd01964df89950ee1017617589771c1a0b0c37f81dd040a1faa02cc4550fce07b2025c45508a2273c1a6820907b9011e26084bd096e126c1f3837304d101161f98348802f254c74240138026016400b804508ca11a40338467009616340348017008a004c02c846508d2019436c8066808b011c00b8059008a012c02e40698532176a02cc01704261cc400b82cd002e15fc02c8e3902aa159417f84d9063a0c5c09180b3063e005c22488510f9a2104421883f035e0a541b783470596164c7144059809616342eb85db0726005c2b881bb037a016471d8df501661fbc05484650b81016605980170172012c2c685db089221443e6829500d203ec02c878b0bc101a63e68851002e06e40de813b08ca0c0c1b54063865e1e9202ec3f108e1011e1488016808b084c00b401985920cbc15d401780c601142b6801700ba288c023801904d1011e2b78ebb008d0176034858d0b1e029c02280170d3a05c200cc9690089005e0498063008a012c2b681bb037a16340a7815104d2005c16c80190abe0e442eb829d047900660dd8063037a005c16c856d012601140a8826900ba012c2c7858d008e175c04a80af0181005e2b68093008a0544134804b0b1a006400b80b5017a05e42a885de817b15b4049804502a209a4025855f049902d6022805d0b1e02ba023c0470032005c0df81bd0272154474340a780d2011402e858f003206ec00b81bf0b1a0c5c05382f906c63ca4315838d0d3a05dc057c1370925029e022838f0179024e022856d012613c413484f1030e38e426c80c08127163c02e80450aca1822034c0190ada011427582690ab2005c2a6818109b205e41af88dd00ba163c1dd860e80c7011402580470ada0064009801700c613ac13485590a9a1e640924063808a01742b6858f00c601a427b82690182134c34e4069808a163c0dd81bf0b1a01a4318862b062e3b4a034c04b0026005c0348093033e03c2049c06907160e4c1f7406980c605a40238019002e29bc42d868a80c716342c7806306c618c41f7804b008e004c53789d70bfa0492031c045009615b400984f704d202d40d081250b9a0d8c022858d0b1e1a1a022c1bb0372029c02280c500c6088c02381bf037a035a031c0a70ada018c28280a7008a15bc32380c5014e011402580470ada163c009858d017e01a409280b50bfa1734072810a80d3029c02280bf0026018c03480c50096043404a86dd0276024c0954063814e018c05740b58096011c00980170b1a068407481250bfa154438540af8ada13cc13480450096004c32383b907e9018e062805d0096004c2c6806301aa02bc1c483850bbd02be023858f002e06fc0de8343015e0eac1af835d0c1e1b3c1df80b481ab029c022856d09e609a432380bf018a0174025858f0026049407f810309ba1b8430783bf0b85031605380450ada006400b80c50302035406c8269017e191a06cc04509e6065a06ac1bb0372))) (q (q (ReplayFast.packedGroup 6 0x60600f8b1a82db05b41098013194905b60b680eb0606040c0098181031601e40398c9f07aa2e0a0c5c035021e1a843c681078026041a0c0c013194505b60098b0301d60844009810305fe328c1f0830f020f08fc655410380263a82075c0131d8d015e16e805681d300fc39e40138156004c406407b8ce60a8a009c07b0dae004a03dc59301d20c5c03d8103006a331c03c80ea820703a418b807b0026336c663807901d600b458883eb044d03ae74a82c9004e043c2c4810281d303a403d40bf81ca323a03dc593002601ec042814f017e008458840bf817e041c10580eb0592050462540eb81d601ec6dd849104be091411a4107802601ec042810681d7164c009807b010a053c0a080eb02da009c0108afc81d7004c03d8085029e00a401680e101d62d1a0b6c01300f602140a780bf0302082c0b682c91b76124412f824503ae07920b6c2f5191101ee2c9807b0042004c0418107829e2c4203dc593062e01ec01a80bf022a004c6638079018a0684041814f047e2d5a03dc593002601ec009816d020e336a0b6c25702da00b40c0c2f5168d05b605f821302da095c08a814103160b2414580790302031411f8bd685172edc6b28073052203143c1418b96fe31d40c58afc84d701e40398bb684af0974009416d85ea363a03dc02104ae01ec083816c84af0084013802517922b5c2238b7e817f164c0098257017e334212bc59304d60c5c6688593006a0f240098cc700f2020c748814f05ce2c441058021155a1bfc70682570226312a075c03f010a09ec221827301d50a165c580ff161509ae04d898904490976041814e84a3009c0108af8846b38540ebc6f303ad07b60888c40834300841058115034107a608a806483cf08fc58941e3847e33720d0c7411c1a1bd437f87090e2e37b40d081d1055e08da0d1c073170d062e01680791c1a1c2437f820b049206040c582368343075c11786b4833300fc00d418b855e079a0c3c4fb0f7106061248e0d12ee1bd414d81e303ad05de0898c7c81d70ebc075416b805a2c3205fc085017d004e00982f881c7009c14a4013802605ac07182c5004e045c1ea819681c700c4009810f01d205dc03a82671c1a1bfc77c80e3020505de109816b02ee01dc1ea82ca82d7004c08b816b004a009c0d1416b842605ac03b806f054905ae0098031021e383437f817704ce05ac0718b9082ef004c08780311c1a1c5c37f80e904a2164c081c23f19dd03a608e809a816300940138b7c80a700940138b768027004c01080530212004c02980e9004e02c45ed40e980a6004c06fc0250fb103360138c4880a7014c162801280a7004c06683d5002603340748021004e05dc03e80531881033601280cb8b262e4204ccded09a21bfc1fd876280270be400982130c920604065809902060334088828a819b01d413381868197060400982130196033406f82a0819b068414684cf095a29cc11f8cea819706040188013022a062c18b8077085a05d41f684cf09aa1bfc25880cb047e1e0a065c0310d421b1c6dd859304be00c43a081e9019a032c174819908b209720c5c115096a063c17581150062192437f87170f261fac0f48a351bfa187c103825f04d60b1c3478dbb066628ec0f641818026084c0c58181050a0ac411a811105be17e41bb811b18990b7e142880c846b0a14158826700ea00c470686ff04690ac603a80311df21bfc70681110b2633a42fc811b18950a2e13c85f90236311a142c26700ea00c408a8e0d0dfe3be411ac0e3052233ba0c0c181046a045408882850be60a2c08d8c4485170454368423584ce01d40188e0d0dfe038c11f8d9a8303099c03a80311df21bfc37d8e0d0e0a0454088828b046a164c5e48d9503023222145cd8d093e3212142cd97093e322a0c5c01303160a2c14280df81be2032142c285051a0a860888c41093e05fa146c077016a1bfc38b82508517062c009828b0682101c6dd428b80ee045405a86ff0e2e0944142c20905221e0a128c0310c920bac2c487eb1bfa07a41638207041a097c1358dbb066628ec54681ed8e3e0c1a0c5c0130426062c03782cb0b260f545e7418b8316068613c80df1985062e0188285022a062c14882a08317383437f86130fd60a2c0d0820d0416111c5a640a5805a2b9a04cc267085a040c04c82e903160ac414680a5070e17220c5c031029207b41c38568830f14841068ce28303062c03e850d14e6168438d878e82f306544b8410384ce01d408a818681bf037c53940978ba2199a01dca570301004e18e82230426004c18e8021004e0094128810305be0c7c074809705e600ec4354097831601f41338001085a025c27d81790f1d0bce6bd820d10020914213839a85bf2ef459c80b180fa03a4029c18b0d2e109c02980b0820708b463e8b7715ee01f40818c7b05be0bca128c02718860c7c1288cbe863f00945c44251868236ec3c7831f06e105e60bc832904a10c7600983210b260cfc7488027004a2dac18e8be48643164c74882e70026009c01284cd067e3a443448c75063a2eda18fc5091c750c764e483710a122592186c11318fd0b5e54389d51df9004e04d831705f23a44173880b0d1219242c980131ada0c344c48d9480273a4417385930d121924009830d198d004e2c9833f0d1217ec00981b1016a044c4c482d71911004e0098d64862f) (ReplayFast.packedGroup 6 0x1bc3f286f50e2e04d41a48c8e826b01042cf8a7b0db604d21f1c14d17fd0136079804c863b1c5c384831d08d50f7600b82a6872b0e5458f43db8222045464343d3822a33621dec02507a50eee2c98bd886ff01e41bf43b981aa176421985da867f00940108ad2835b00940d641b589f606d2092c05b024a1664770428f8bda0bc433988130a05073e1b4805a828727dc4fc872c826b0b244bf8288824b016c19f828f00b604743a283bb024a08243db81250776016c66b815f00f2265c173810f077a0cbc27f877f03a204fa092c3bb0f6e04d40a182cb0b320a040808cc9024a10ac48f413587761edc02d809b132e0b9c2cc810f007a0ee419782cd00f213fc09a877f039e04fe35a86a90e2e122c6e8813e87771edc02d810f0b32265c1738cad07b6343c6818d1b09fe0eea1edc05b0f6e32b44cb82e70b32327c087803d1942393c38b8df307b6109c1e3848b1cee32921edc10f194a2e0c762802302690f66012802716f10f5e25a8b9282bb0cbc0ae416f865e05ba1e9c0711c1e05ba0aec2c900e205721e6c59319310f2e00b82ca878b164c63f43bf8412340a1dec5931b390eee03c832f1c9e1c5c3898dd10e0a1ea412084048287164c6b9413589fe393c09a8ead0e2e0f340a1416f80e205ba1dcc59319e10a261648288824b00f44b9812486e701e41b943b78b1601420d3c1a71e350ed62f88050875f00b458143ad808e328a1d5c0d10725028601580a08753314c00f8b18874b13fc1ad43a19a363164181801f163d084610886a685fb126c17e89ce873b0e4c0e142ff85fe2c0a1a5c34b18a10a4603b8290873701bc0f44395803a2e7a1c9c4270d2e09546ea867b0769028603780a0830b00d40c2439193620e3e24580f683d312d40f44185822a02340c2438b849a329a1c4c36d1a26044c62a437b885a0dea1c3c73f0ea21e721c2c113187906ee0dd8b2481430074050437f80e62e621bdc0790ad21ba454e437993f634b21bbc9fb1a690dce0388b9e834b022c0d24371803a045a1b7c4b500c90db6088811518b5046e2f7811a86d70fdc1ab4369802a06421b3c113035d0d96019806f06bd0d8e0458632835f2a7c0d786a286bf044c011806486af0a6c652435381160c2218cc419139d0a6e04581918f6e0c2208bc02f07c21dc200bc01700f201dc2c98bf51cbe331a00bc1270606010411d834306be045c1478eaf04e609a4261819106ce01041398eaf0042166c08a801709fe164c1ab831906a60b2414d43198a060d8a08bc04102520d7c09383030b36010411d831906860d24072811706ca0d9e01582f886cb0084020859b022a005c27f859306ae0d4c14d82c31e41064603e842503210d8e1788c9886c339dc1a3c4ff0667122c09f41278e8e049c1a18333068e00fc17c43478686049c19982eb022a0d7c105802d0f220d342c9806d00e601e41b0834718ea03445bf436196d603945f24333822a01dc018834c824f049c02081a8824f049c0d4415d84921c5209fce3d078d049e2cf836106be0d0c08a81270592164c0ae813f00f233c427f832f0d6a1c5c6e88df30666101209fc2ad17ea04fc663415d8b3e00841a1811506b613fc6784127824e0d841a1859302ba0d8c1478be486c70d8c0948249187613fc19784ab13b61caa0aec59f055a0d945f2815d18e90d961a481291829049e2cf836106be00841a1811500560d9409a8593193212ac07283c717b210440934365868604541af83610042167c1ad859309fe0d4c1a48c9886c703940948b6a86c328840d4429b822a0a6c75f897686bf164c1818b1086bb12ac3b5435b80ee00ac00bc0170c5d0d663b2895886af02a45ec4353944235ca1a6c1cd01890d260448347822e006a1a2c95112c10d0e0238ca70b26011c674417980e600ac06481790c5d0c6e018831a82f70da40bd433f9d2e164c750433d85d63ab214cce0d0dfe1c5c14c433392a62562061c0311df2030c2d2432d8e121c5c183c3070621037606e8ce8865703ac69543279b0a164c689432580f201cc5d343238bee34ea09fc59f027d0c860388b8c831700fc0c5431d84be27844ab4233806208ca18cc3251c710c5e0908717060f097c18c42c78b26369a15ec2c705790bfe00f8c3c85e70bcc00f8023159d0bce57b801d16ed06060c08af7004231520c0c02703010ba600f8b0285bf2dcc00e8af28387070c21c8021004e2b12119c2670465030e17580050002030c122852485bb0b74570802715b90b76010801f17b90b4e1698021004a2b0a169cae1003a2d7a163c01f00462b1a15ecaef003a2dba158c5ef0936047c2d542af855e2b640118afe855f007400f8b80839b001400082eb039a075475b87ea85472e9400e8b26815b162405687ea82ab29344c081548543088c5fe429180e62d7a146c07300ee01e45b0424188561102023c0470936273c1e283d70481099638b870904c90a2e2c98c9c84cb0cbc3da42278be2089a049c1150125046608c82d284af045c38e406180c23c0211dc59b064d05960b2841c846b0c8c25f422782320af20ebc1d71961014611d805107162b02108c25f1bc20c620ebc111187d0666041819882db03ac12e41078026329a081c4270d2e0f1c1ef848b04c903ae17f80131d8a05b407581030026041c0878ca30f1a0bec3ae81a1826211da0c5c4351365)) (q (ReplayFast.packedGroup 6 0xe4204ecd311a56028403ec1011955015e04e80bf00fa015c0068b21003e0d7462d4057801a0ce406f80bf00fa015c0028003002e2c0c00f80e5085a32b45188c9f125e13fc1978ed91dae04bc131874d0ea2378435782b7056a08dc1a78350814310b401980a081cb00341ae8c5880af005c0068b03003e015c48a8caa80af015c1d88cac80af015c62c40df810202fe00681bf00f9028625a838f1c0101f6006807d06720284590838b002e10b403b800d06f1028600b842d00ee00cc0068115026e0ddc593407d801a0d4c652400d801a028403e8027017e00e40728294817f028406f807c814302fc050800d00720392050c07d004e02841e240bf81420c7c03e40a1802e02fc06480a0817f02841a9807d004e046c0e240a1801a0ce403e8025007202fc0c980a1029102fe19c807d002e02fc0a5842d000a000c1c880270b260d7464c414b885a00140018391004a0eea05fc00d06a601f40138025054a164c01c80be8293164c0ea81d31ada1b2c6d540af896a339203ec07d015e088a0a1c757177d03f61238cce815f0ac403e800d06a6005c04e830b015e0544089829d01ee164c2558c7e815f00cc3568593070e360204ec039015d01f615882f9002e01f404e842d00ee00cc18e81110b260cb204ec0770066045410a407d80fa0d4c149407d80fa0204166407d802e003401c835300fa09e408a8039015e00cc356810901160a442c9832f0672369a045c1011ad501f6036807500de0272010c0330d5a1d9439f839708320f7c1e3848b08f213ec2e98408801b003401082d306ba0b72010c00d0042009c00b808b085a01f41ae8aee80fb000c000813b0385015e03e80570455022e0068353067e0d74128400d801a088c00b800d011603240a88101067210b403b8033027610b403b803301fa10b403b8033076213fc18a8c8081fb362c64184b502261e7a057c0890455022e006808b06320a72045c915002e003419c80330b32022c1a98d7f1b0603f406986cd12da0d741ef8411015e2ef472d8d5704921aac39a40fd9b0612d407e8d5700ea045c6c040fd872603f46c0408b96720d8c59c808b16762ce457b8367167d042639f8765018d034e0bb8d7e815f02241d982770b72090c2ec8a15066e107a006c2b10b26034c0068017021200bc19c80af00f2052c08a8333065e30ea057c109005e164c0808c390286304c60c84b509fe2a4c057828c82870e4c61a8b6b00e607a2069c00d01a6164c18c8c3081a7003400b80d30b2630c42c9808b0672050c61b8ae7065e00bc040863316d22f8c08883bc8287022c08a8143005e06bc48a8c388287022c19c80810c662bb4561815d15b903ce1028e2e81a70034069811517e5034e2c98c150b2630c42c9801715d200bc61a89150112164c0d78c388193047c1be400d8562003204ec22b1765003600b825701a606940068111085a01d4019813b189100362168075006600342b48149066605d426786c109f61454194832f09aa114c29c85010ede1db43a98143082e092407980c9013a06540c141a5806604541bd40d384ae069419c81150222034c5a58da3191a25b41ae8411068a2f32069c115022201d4045821119da0cbc0408a9f0c6613ec5be824902de03cc38487070d8a1eac04e80d30ca5069600b825700ea00cc0d2859306660ca41978dab150e143c6cf41a580661ca43b2873f00ea164c199832f067206946d34257802e164c12b800b022204546628033060e10b4196c13b19250c1e0448ce10c66324a12bc017063a095c2c983531ad1095e00b803304ae0c1c04485930612367a183c017060e0c760198256860f005c04485930066040418486991b4a0e6c5e742ef80de2eca148c0750442074212bc077042b1a843528dc10e961e72108c115161d03f61f080fd02ea2ef207ec3e101f904860408ac281fb085402640c79cb6265423b40a7805e2b7a050c07f0455005e00b8ca3002e02840208047016e344468983391a3213fc1818b1b0b3e2ff4053824d06b5029e58d8181003a03945cd40a18606028400b804101fa04841a1811501ca01f411580a717f63004197807904ad029e1a181150082167c063807709fe029c3848717060e2c641d4835a818f0d0c08a8b1f074234140158075018d048622780a081fb0ce400b8cac81430c0c00b80a1016e0d0c08a84c30422048407e8003072a0074053832d173103f601581150082167c1d28b9f01fa3412090cbfb0242300212bc0a70639084658f8b1902430a44053832c81fb01bc063c32f04220482050c047002e0ce4020859f180634c45d28b27022a01bc00e802b1c1a02dc0508d2a814f13fc6e88df3014e1012050c4c31a1a0c741ad8329013e097c3fe8957077217a407e409f89f600ac00686c10d421b1c07980a1018e0fe40ca8183013d015e25586cd05de015c12b41d18e121c5c15a81d1046d0d160b782490689017e02f8e6c8667383453b8717131d09d61998e76845709dc13a8e4d076608ac12143dd80520d2200bc01704490f2e0468308802f026c00b83ca862f01e45b341358b2630ea00bc0b7008e005c13c8135067202dc1f2832f00ea04541ee802100561f9418b43dd816e0c0c1ee43e5802e0b1a09ac135079702dc00b8292809b00ac037804c826b0d0c05b83cb022a0c0c02083dd0042164c00b8393179e) (ReplayFast.packedGroup 6 0x5545b1818708e6084674185dc830f2efc3db8bbd00f20dbc0808bc280d30ac4012807b05e600b40348d551ab202541b781011ab9025603680730322355a034c07b005a009417980710d5a1d9439f81011996334c0348cce80f70094108807b022a04440558c4880f701ec04a8227170d02560558025012a2ec45ba8bb512ea024c11b4095805a007404a805d0eca0bc425084a70156122c33981010556061c6b7407b80f601b403c8071049501ee055802d004a01ec126801f16f22df40498101055d0936356805d046f1d9417884a1094e02ac245867302020aac5e981878d0a061c08d407b85e21284016801d012a01743b28751046e10641cb807b07e908de17884a1094e02ac245867302020aac2b8868507ea1ee41e184fb0822046c6ec8da08423009411b824d021e1774108424d970e091c0368079049706445c64247805a009415e82439c1a09945ca4237846e090c113c07300da089a121c01d005a009411b81ed0477017411cc101199108de1148235821e177406e422b865e07960f282ba8453007401680711c1a1bfc13280ad020233ca113c1911985084608a8a2c840f04447068717065e389c0f2c7a714ed06fe08a811315ed06f60de8c6f022635620dec115022231ca0b8c03502e106ee01a802d168506e627f8079022a0cbc15a87150e2e1c4c6e887050f52069476b83110ca6112c130824e811300c40448303184d029601880a4832b330c03a8bf08317062c03a807116b9062e76e8bea82e300c46144095805a02520a0c1330371046e08a8478804b050401240c5806200b4575408d806a052a02bcc130126305a012c11b03c2049402b8025011a18ca012c195004a0b32044c031005a2b92012c19500ae00944068593018a3bfc0b38089006a33440648cee818b1b341ef8eff02ce164c6c48abd1b5a045425a830f05d6063c4d182070e2e1e4c39d8a351bfa187c6f8837509fa092a012c057032a3bfc0b886d102ce0d742c98d7b1792366c08a802500e60f74062417180ae065477f812702ce026a094c03102e1015e059829b00ae062c094817f06ba25b42088101090604540dd85931ae635a46b28d71176e01cc25a81b68377049c165418b853604a4406805702520d744b681010822062c163829d022a164c5e78da50492115a0c5c079031606946e88593037633420c5c0790902049c2c98bd91b3a36b4012818a83770cbc08a81d0835700940dd418b806a07a2091c1ab007e166c11d818b04d1015e094812300ad06ee08a832f00e20cca06ac4ff04ca37446f98274816712ac70886cd1e0225b417180b30b7603520dcc28d05de30420d2c4ff1bb1065600b87b7194e04a465681a5194a059c6518035020206520d2c017025200fc1a44129802e1edc6568129193e329c1ae837302ce0e2c4b684110956069427f8ca4834b3294490840312ba1d346508cab065e3b32092c061024905c601a817081db03b420781f4832b005c0428cab019232820c9c95b0f7504a600b803f025104967088f01024a0a7c114417784ce00c41c38e090d5e07944c08984809b0074026415d864a0c8a0a4c3d9037104ce03a8316824f070409340dd822a0372092c2e31cd503d667d80df824a003204cc00b013103562798234802f005c5f340c9822a12d417b83588097045402540178192005c06a83431a39005e00b800d193902d64998e76802f035465182f5002e02dc6524017802e032405a8303073a02d4181835d037d02d6060830300ee00c408080df071202d437f812f01ea34d2097c6ad020b1d443b2836081bf25b420880770062093435687511d3a100a00bc5970152035400b80b71a0a34ac0608d1106060454760839506ba0e8200bc017019203041c4830305fe02dc18181490062037a060c5970181037e05a86ad0dfe1d943a880df09fe343459381051a69037e49b8402802f037c002816706060d7400b81bd05460cbc1cc8e13095613fc0dd8ecd0e0d037e05b816706060524018896d0822040412680b50d5a1bfc3a8840309fe037c07acd371a3205645934017802e2c6a06ac0c9194e003407a80d506ae04bc67b810112be33fc6288113014104be1ab80f5001a0454080815c81ab03d400683571a020ec467f859514b6035207ac0c906ae04bc099817701ea044c0c984b508421cec3c08077085a00cc09d87ad036a0e220c9cd1712be317a07ac17701ea17b40508d171a1634cc07582d881eb17b421680330152025c0c984b50fd203d4208868912da0e220c9c6891a2d05de0bb811500ee02843228d0b1a661bfc3848267020a08e4592818386521894147409789f60d0404b8dba82ef045403b842d0066028409d8c5f07aa2e8c011821482670d5c11f812f8266040409785f1032605dc0878113032a060c6864195885a0ec427f82b91a1505de050817683270ed40974183844e31820bac4ff057104ce2168115020205dc1d8813302ea099c686417780ee10b41c88d3682eb0454019842105d638640448e6e817f01dc05f415d814233fa0a5c2f70211052603a80771a0904be68c83b11a2d03261d6831901923292072c3ad194d003604e800c81bf34d427f8d26813b166406040578b26059c6254017803a2e6a006c017001a328200bc017001a2f9a00bc47d06a60ce400b800d00ae0e2c64f8075013a329c65280bf885a)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc21380670d2d056e0958cf2826f00945778b130226040a032c7b704ba2034012806505ca03ec00281c3022605a453f85930be206941058b4680cb0094032807b8b26312a032c07b0be200d4012880d0226078403283bd06520b0415f82cf05a2020c512803a80cb00d4012800503860f5c03240b9820200941588005017206241c280950206328a05cc1010562022c12e8189000a02e46518005004a070c1b98035000a0e143568795012a12d40da8e848173009400281c306e602e40f68d2118ae298452f8d1b163a348c0898a0f09fe00b409b87511c2e3a140ad848f091a12cc2b541ed800a00940e18373006a0094002838506de32aa0f1c079059906961de898b0e19024e0128005194a30f46568093160506260028ca682cb33640898c4481f701e407d4095800a32aa045c36b000b00140b2808a80d3045464a40058116062403487d7000a1f5c0128095044d02ae16d80aa812b06940f180250fae069407e81011aaa2ebc6ae8d59006a008c04a836e834b0c64045c1470fae022c18181a48117094c0f68253004a022c3eb822798de0ac40f1408b84a6051c04580698fae0c0c03441a584a601a2045c1470115061e03c868c816b02d40d240ab88763b44055408b84a6022c3eb8187000a35da0c3c7d7006a00146ab8bbd0496008c0c3811306de08460808d82830f35fc75285dc8117094c3eb8005030e022c3eb8d5508e6078a045c187022611cc01a808b004601cc1b787d7000a04040f18d5c81171f5c002847301162eba0c3c2530fae00140c341ed8fae00120c3c7d7030e0ac46bc41878fae00940c381ed004601cc01a86ad0fae08440458d5884231d4439f85ef05f907b63eb8211177d017e6f7825b084e017c34b41e78222045464641e38fae022a0e0c22715ea007c3de41a3806a0dba0aac24102aa2bea0abc57f02ad060e03a8b6c82ab09040118ad4827f00d4541412b805a024a08dc02d1629024e0898079003e283c04940ad804602b207dc0711789030e00f8ad6815b007c56940ab847a10ec791408b800a022c5c480250046310a045c005004a022c07e80ab02aa1edc5b140ab804a001404580fd00e202ac01a815502021edc12640ab804a03f40aa87b71835024e09687510916276c0d2408b800a092c128808b006a0404667836f19a5022e0028cca80bb0c346c2400580d20c0c002405780ae008c5c34057804a3102002c005170e009400280570046310202bc29b000a00940f680930282001405582b10282001454887510e7e00d402e810101161e7402b40ab981e00c402e81011acd024e0348005004a04ac0de8cc1034600d411d400580d20c0c055821300d202ac08d80ad000a000c049812b01f6030c09f818281f704ac01281c1004603ea0e0c23f1725024e0028003004a070404980c3171e008c705825d17c50706012823f1726008c62641b986520a3a0bbc335051d046e08d82130155046e034807b0156009408d8177006a08a4087825d01f703ec0c1c02517b505de0128c44823701a4088807b0156046c01a818303c9046e0c18b8b0222335c0f182eb1bfa2afc38b82451ba2266c0ed821d066a0b5a055c29b015601a4056811b004a313c0118b9482370014012832f0466046c5ed813f80462d7208dc003000a09946f98dd1004a0704095825d027e382c74689991432287427f81a508f6046c2098415095e12c43aa413f80462e345c781b909fe04c408d40ad804a31140118b8a815702b405540fb82ee311a056c0250222045408785dd189102ae14d807b00d20554055810101f602b415882eb02aa079c01a808902e204fc61741e784561ab461b8109185d02b661680ad19e503ee09580fb05d6079c01a8cd719b2337c09fc4ff065e2ac43d3813e83cf08ac3568cdf021233b207dccf319ba02b601a822a8157090c01a8b8a80d301a45848069160e03ec05580fb00d200941278ac7015a00940118aee815b23fc0568b0b0126079a056c071004a2bec5a280351c8636dc056830481f701a45838069004a091c07d811115dd03ee5638025057a2c54038804704ca383401480fb0251091e0348025048e093e0df811115f5091e1238257000609840118adb15aa0cbc13282331be6093c56142618006009457d8b01065e09941198df3049e2b7212bcac702aa2c5403882651be62c3c56f824f816e24ec25689591619091e12380250579091e1238ad115aa024c0808ad8848f01c458580351c1a099458a4241803e00745be4229804a383437f80ad047e31320d3cbb900de3062091ce0d0e121ab43d7832f09fe090409b406980d223fc0348047004a048c07e8025008e04540888c48824701a41148123175e069c039806f1aae021c60641a7808e356401282f3005a1ab43b28751016e357c1b08d56824701a4114824f00d202dc01680690452009417981550246069c0238246834f011c01f85970886069c49d4123808e048c123cc25183e04bc60e41238ada048a114c229048d06460368190848f02dc0d18025044e00b402e81011aea011c080808b025e35ba114c0b70452091c03c8b8c84a3009407e424f80e22e22126cc1b183e0dbc611424b80f2379a113c01f003a2dd20d1c1a3198501ee03c832080d301ec1138068846f1a141554227804a061e08785dd01f901a6012807b05e600b40348baf1776) (ReplayFast.packedGroup 6 0x13fc048810304d501462c9808b006e004c047805d01aa00d42ca858b00a236046c48d8709fe0ec425a8c21012201cc0688bc08117164c01b81f90182162c0458bb700a22f02045c08f0b2a00dc06a805d0226009c060808b1ae203b40508c388117023c01b80d500ba044c013803506de01b40d7405d806e165c06d8059006e01742c580db011600942c98c7500a231fa06dc05d03f200dc10980d5004a023c2ca80db01e203e40c286e7020d03e62ca8037004a03e406d40f181e203e62c98c9681e30454083820d193203c45bf40db806e001402e821301aa00940478595002e317c63080ed036612d41758c53011b13ec745405d81aa00dc0128005011e165c2ca859900ba023406d801718ba316462f810701b203e40b68c6081b7004c06d81c50026045401a807902320d3464d41198b2613fc197891d192d036e63c8c7718ea0364638408d804a023402c8196811b001402c8c5280bb00dc06a8025011e16542c5808d01b604641db859300b90466002814c81b7023c06a81190b2a00dc0468025000a162c06d814d80a2315206dc595011a00942c5814d02ba071425a802512b201cc3ae8dc10b26268c06d8b7e82bb004c1e6414d802600940a6805119050536012814d09fe014463e414d896a009423d875d1b82268c1ef83c3082206dc62341198b2a00dc0128005023102360128005011a046664b859318bd023608a8035000a041c046810900da021438c86ad0392005a083c2eb096a045401a858b0fd63ae437f86fd058637cc3c084770c3a122c31b860c81e3092422b80c081ab165c1128597006e02ae0028ca2814301bc010406b85e2129c33984a1055608dc19d40459a9a164c67c40378b3232e401b8599051500de04785950b32162c022806b0536354c6a880a1096a051c5d58037165a0dc4036823102b900de022829b0b32023c03585951aa6051c5d584b5024a319c01b8365180d0286089811518ce04646a0406b8b2e1664022829b1a91011604785970b3201ac08a81070c4a01141298d390106353c050821d043e05da050c07903ba076c161824503721c52041c079022a0352022c5990b2a32ec047806b020e166408a80a104a6051c0a68caf010600de01b8044810712d4312811505b602ac1d18083091611dc6f9826502ee302a041c3c705e210440db8c0a808b1894041856d01560a0c0cf80f1088a01140f741078b32051c083814d80da08c419241078b32041c047806b0b2a2c140a3814d003e049416f414d805e04541b78cba820f16642cb8cb2819b00ac60240b98fae34fa035c59919623bec03540b1828e2eb2047c599196e009404781f9019a02c405c40cd800a0dac04740b98b2602e42c58d85018201446b640b98b2a023c0fc814d052e084c01282eb0b2636ac6498bd1059204442c484df00de35b40768c34811f00142ca808f1b52164c697408f804a00142cb808f0172033465340b985d6009405c80130b2636ac6ca8c931b3e00d416481110b1201cc03b8bd114ca30d40688d6c81730bac1568025000a347400b81071a4a0e2401a8d3114ca341c042829900e603445d0408f800a162c0ad808f01720144683408f8b2e056c0af808f02fd057e1db815b800a0c9a083c005020d054619e8058829b00d42cb86d08287001468f80131b39011e65c828b1966011c65b8115028632d40a38b8500e6094c657814d01aa32f205acdd11be602d20a6c8ff1965050e05b8cb2826f01d403b8d3a825b30240158b3281c7001464f40c181820164012812d026e038c002844f060606040a68079053904b602c830302a204b401280e300b2011c0ad8113028606fc0c68bde82b70544071802500a60584111415180b20c0c0128059008e03f402c808701c60094029824b029b0534016886a829b04b407180130b2636040978d88826f011c07e412d81c6016402381508183030402c40e9806205f2071c00500b2011c05c8d13002e009462a8389016e165c49d8d11060612b403c8b1b141e1d944ac80a91a3102e602c800501d2005a032c1bf167501660028065002e02e409a810f0b26009402c85dd00b902e60328059000a0a8202cc08f00ca02e402c8005002e04d42c980251896044c67440b9800a005c0a68319006a009400280170172164c23f8c3517ca07e461c811316d601c41b740b981c6005a047c11d00ca023c2ee80b9004a001400b82e5004a001400b802702ca058205cc00507c5023e03285dd011e01d400280170b2601e4618408f800a005c05c808f026a164c0128013025a044c64885f105b104b60098daa8173001400b80b90be204b209ac2c502c104b61628593004a06c4110812d026a323c2168174826b009416c8c8c825b044c16c8d9e817300940028017052a00d40028017004e164c61a811315221d4461883470259023e0028017002604d2032c06506d201ee03d808f02be04dc03d808f0562009405c8027188504de03d812b8562333a047c065000a3b1a03dc11d00cb0ac4032807b02be1edc0a88005004a023c05cc593004a03f405c80790496040c10840b9804a03f40098a910eca04046c080b90346362a05cc959096a334a047c18101fe014a03dc06500cf001465040658562040405c8065101a07e407f808f002600940338285188a335c0958cde80cf009409b807b0026044c081811302b6)) (q (ReplayFast.packedGroup 6 0x1ca204ec027013a1edc1588005002e03a45a280ed15c503a61588005002e04a410980c1041603a46148c2f022a0cbc1de808116c903a615880c1026a03a423683db065e04c204ec0ab000a0efa013c0ab004e001404e83bf0562001406080ef1b2a347c0a18115019a03fc61540ef800a164c07f8016813b009c00280ee804f0ac405581611b1a358465a80df0072006c036809d1aee0454013832f0672364a04ec161013a32d20b0c0ff06a502ae11280ab0235057e0358cbc82bb020c65e415786622ea2034c2b1022201a20a7c3391691053615883d3138235e2085c083179502ee0178b0c801b02ec00640cd858a033202fc10b00bd030e0a680c316fd0536011801d15f904f6137827d047904e60d9801682630d745e5412d818233da095cccd032a311c1038ce6823f0f3c1e0411d8d861ba4026411b84a6046a063c0c719b20e1c67040c797de2fcc0638bf68237037c1298300822f008c02dc12518d10046008805a821f00440bc410b802204e2081c011029d03fe008810a81f3004446d40e7802203fa072c01103e9038600880e08037004400d40c5818a04b2068c2ad049d033676080c0819700b4066409f800a0eba049c005196901f600e809e80f72fa4039c01104b901260088198804f086c53e401983b208040fb81fe802b051c06f401180d600641b4811d0022037c00b82b102020054012804900e6009c7648cd7188e339418185930bea2d32013c031004a0474087807700f63354621812b004e04ba03dc127069a3372039cbf117da049c5f74049823a0da400c801101be0ac40808015002e01cc0248bed17ee04f45f94073823a0ac41b480190022037c08080151d92339409e8ce08093009408e810f00ee0e1c548802703aa310c62482fb189900560238cb5197a2fa465b83b11975004600c83690022043c00a823100be024403d85990176264c01d8721040a012402080f9023601cc15e8e0d0d421a946e0874b0f3a339c1328cc280930054118807b023a043c6688b09171201341ef83e1019e01ca00cc011002a0064118806b028e01ec2cc89930cda265c140821907720aa40738117009101ee0028369023a32d46588caf197a020c098407386d2335c00a8231198204746658cdf01063b2a00cc11d0032037c023806b00f601cc66580c1021a32fa03dc36919460394181810d075e024c64f407380320da411282cd0202049a023c047196100660a68073003201f408781031d41006608e8369079201cc01280d100f600d4087801301960d3411c810119e60064626407b80f632fa065c073004a03441b4811d023e032c55b8ccc823f0da4623807901a23102065c0cb05920da408f8ce105f6040467240cb80e601e4068842280e701cc0658b8280e701cc0a6c0df060101ce0808035004a0da408e810f029a33346698ca100a601cc1b78e8e829b00d40128369021e05346728cab189a01cc0d680131c1a33cc38480db02de0ca454b8cc8829b00d41b4810f027a3a841a6807302830ac4670413d85d6043c25a818f05f61bfc3c98ded0c3a072c2d48ca8814f046c0534131823e32da076c0ed0181046e019802b161503f60a3804480870b7c02180fc823304241574117873e0e342be4107822a08aa07ec023159503be6c785931a35014658b8cfd022e33e2027c04f00a22d6c2f58b4080ff01fc3d8826d04aa109c0b1801a81db045409a409180be01b411881408077003401d80f901e20ce42cc899308fa03bc14382d5014e24545f78bf517ee2fcc56f84b501da0f845fc8145012210645f840ef88fa003407c80f1067216644c980ef0fae381405080a703160af45f68bf904562faa01dc03b0092003201dc00d1bde03e42cc839f04fe07f40ff838d0706003c008803a81f302cc00640f180820032076ce2b17d9029e0538bee81d700bc1b740e388b60032066c02f01990376017802b184d034e0f380d28087010c00f82de81b7009c09e4089806a022206cc7b70795019e08a806681ab054c52181570dc903264c980de8143037407e404992de10ec0ed81df05c210a2020c56d12de1664067804104e60fa41388269087e012413f843b1da208f204bc0df19e902461e88958811f004c00286d7002d02360028cac81170ab4060405d8606046a02cc183034d0146106820b16b1013e0128b00806f1654047803701aa0174028804f0b2633bc1648113146a063c38b404f80a2035401b8005011e005c02c808b096a0bac0278d27042603b40d98d35011a3422027c03700a2022c175808f01aa12d402c8005002e0174089878d00ce0244285875d0652000c027847b152e13ec0d98b1f1a0a0974197832a8117016401b8005002e16543db8d2880b300dc002808f00a2017406a859500b201e40458cab0123044c01a878d0e221d7435081a11469022e02c80d5006e001404785970b2a34cc25a815100d634d202cc037000a005c02880d5006a023c2ca858b00b234cc6848a97010a0ca4064891d012e34d202cc037000a005c047805100ba044c06a859500b22a5c1948cab00cf1e343888dfc80b3001400b8d0b096a0bac06c878d1a1a1c443ae850b01d628d448d8131009e097458c4051806e165c028806700b2038a033c03700a20edc0334051811e0174089803701aa00d42cb85950026022c2c9805100b235a46b88d73096a) (ReplayFast.packedGroup 6 0x7e40418cb480230014000801f002a004400c8005000207e465a808302bd005615880050002016a008c1250085003600280011652007c0928c648007000c0028001135600140008b05000a000465d8019000a00040758de500f201c4049841b1709000e1588005196e000600880df002a003c00181df05c200044b780210072006c01d80f70bfe003201cc2b1006d00861588037056200640158015001e000402980df0006066c4b7805f0fae034c0a08915015e02ec0ef82e1003602a4048812b015a030c57c837116f5006e01e813d0405005602080de8007000c007800112ae037c00a896f04b204f200ac00301e2003a001c2b1006e000a008c1cf06a5000e00a805301920af400c801b0022000c0198075002a091402980df0fae000401f80450456097c0fe8205023a1e6c5ca401b8022000c0648015048a014c06f87d700020bcc01f8b89008a03cc08e40118192037c3eb8b090192014c0018015057a006406f87d70192014c024803300ea08ac3cd8b148007004401d4001802203c400080df1d860c4c03080df0336086c01c800301a9000606f87d700360004158800f1cea014c01f8bed199e006403a82150042333200dc00101be1f5c029805f05e5000600a80008007037c07c80390436028a000c05301be25bc11a800f05ce006c0ee82c305661c5c000804d0075000606f81dd05860b9c0ed80010006015c2ce81fb01aa015202bc0c9057901362068018803707cc02b80e30ae2037c10d8053046a003c15e806b00320ac406f83c307be07c400d806d042e086c1028067045601945ea8c37009a2d52033c0330075019600c80df078e122c08f82e7045625dc6f28e17058613ec0ef8cf305da25940bd405781be07cc0f5805703be01ac2dc83b880ab0ac402a40578562037c0f8801b00da085c10d8053046a003c17382c305c20bb40538055856625dc38c811902a9014e05980de80930ac40688064808b006403a822112f900fe15880a0805708b400c402780ce349a00cc0271dfe0062013c0190236009401580270e8d00ae0138019012a046a013c02b007e0ac4013801902b6046a01fc02b007e0114158819c808b006408d803f05d600ac08882c90bea164c15987110e2e378438c8dc11be6011402482b10032046c06c830302e2031a024c2b10222046c0528ae702e60c6c56a4045856202140818b50807f0ac400c811b031200ae00c811b000a00ac01f81cd002e011407282e8807f009c00c811b000a060401f807f00a500ae015803f004e026a01fc2b1004e006408d8005002e0e2406c8d11006e1b5c0868a9704f63464007832909fe247c25a81928057006408d80050056005c0428103013e036408d8005002e021408a82eb021a2a5c14c800f065212d415b8067007e349a022c11b000a005c06c8c59011e043454b8c61001e0ca4722402b8032045408d802b069a01b402283030296003a022c019023604541a680d905d6011410585f50fd61bf46f08dfd06522a5c0248127001e12d404c404997c201bc1d58b7a808b006406c82a7023604541a682eb024e01dc00784b5007e0a246fe8e9315b900fe38887171b8237cc05e402b8032046c01a800f01b2049c181816a804f0ed400c40238092005a00cc2b1198a0ac400c800f08ea0014013802b17d200cc14d8cb5026e10b409d87d718c606f40a3821500462e9a015c019001e11d401f802b122a0d4c6088c711ad600cc25a805f01220d7c5d9403f805611d400c800f00760ac43eb81bd006601dc10a805f00aa0702015c0b308e9009e23a8005002232ba00cc2b108460f2400c8097002e071c012803f01c234146298057006e0dfc08980d7163200b4097806b011900660028caf00321f5c65f40199caa2c1c02f8115074e081406783df00222e1c0268bea8027074c0ea8714801f004c00780df0089004e0078013003201ac69140198026003c00c802d163a01cc00b40198562004c007807d003202ac681802b1a3a030408a8071004a052401b812280270ac403e8019002602e406080b5004e02746c981bb0356363205ac2b100fa006405c82490182004c01283db016a366464382c9030d02d615880b9018200941ed8593028602d406040b98156082203ec0ab00fa082406e407d856201f406e80250172030403c83db01d20cbc06680b51852321c073813f01b502d61978079016a0742074c07d01ba004c66f40dd801e328a05cc02b00fb003c06f80fc8057027466b4019801e05a45ce400f8562051c0078bc70fae2eec14d8bc501d201ac085400f800a003c00c80b8801f051c3eb800e803300641568147001f015400740198536001465a806b01dd003e07f800f05620a6c6bb8d79003a03a40a380fb00d600446be8c1b005605343948104801f03fc00e80e90536051c07d8019001e01ac0088d9301ba041a00cc2b101d20a6c0a380fb00d600446cc803b065e00ac0f280b307b5003e15880ff003a03a414d814701f6045403e8411078e122c0a28011048a00ec08e802b040a079470b81dd006e0ca41fc8019001e043a03ec0ff00d603a408a801d0536051c07d8011007603b4015872903ca1d44194822f00fa100a07fc2b101d20a6c5a18b37168a020c0a740ef856203a4002815d1a9503b6074811501061b0c61740a382a6028c0cd40e981563302065cbe90196))) (q (q (ReplayFast.packedGroup 4 0x17d4027401781ce2fd200ac00d0032018c0024011800a022c00c400d800a030400c4005800206a4001c1010006003c0118003000a00043eb80468007000400680050022000c00a807317d2005c14d8092802f00440028001017e057a00ac005000201ec00c82b1000200143eb8d43002201d40198037002a024c0548cbd0456045c0fc8bac802b0064158803300ea00140008215022e02c2008c005000202cc3eb81d6801b00040068c9d00320ac4060802506d9003600b8073000700640008003011600343eb81670695003600187d700320ac4001808b0792000407a8cff096a0dac65a807900a1000e1588019079200340088003002a006c5908b2505d612d40358b2702a23a2c58f84fb0271006e1588003194e00040018355001a004400a801b003a0094655801900f238343c987170dfe0bac025858902b237f425a8a650c3e083c515879f0a8e168a00ec2b100323494694806b1a560cbc013401b80060daa00ac00100060d54006801119fe00541b58cb4802b0ac400c80f500f207a2001c00d00060046158801907920004060812d1a862ca46a3802f06de042403c80710196055c049400d80320004008800d025900460088015004a0bfa00ac00106962c5c00e835d172d00461588019006e00040028011165e04943cd8043197a) (ReplayFast.packedGroup 3 0x640068005002a0024005816f006a003c0938031005a04840444015800a00d4181800e80170014035803500ba003a004c019001a00140358035001e00243838de11c9e0172003c00d0006001415880170016006c2c98007003a0bac00a820b16a2003400c800500360cbc00e800b000e007c05b800f1bfa1c640368380803f000c0f18018803b006408080790322339200bc06d020600640368017061204ca00bc0030032164c03a80168037000c002806b0036164c0128c988037000c03581010b26007c00e801b1b59007e00c802b00d601d403c8c330102016200ec06d0205006e0068003000a00440358101000e)) (q (ReplayFast.packedGroup 2 0xd340024009820200140068025001201a2005c00d000e0064001800100260cca004c0030002001c006801105620014050834c8003001401a800f0606000c00680050002040400482eb006a003c093802d018a021c5a74009800a003400c80030b2600b40148009001605bc00a801701c22b5a00bc1010006) (ReplayFast.packedGroup 1 0x1800100d604040028dac8007164c0014005800a0064197800c800b002400540018012001c000800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26168 : (runProg 6 (evenMask 217) (s26168,get4 s26168 0) p26168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 10] [15] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h11 h50 h66 h75 h77 h98 h116 h118 h119 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4094,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,(R (R Z6038 u11 11) u75 75),Z986,Z986⟩,⟨(R (R Z1894 u33 33) u53 53),Z7087,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u122 Z2984 122)⟩,⟨⟨(R u65 Z227 65),Z4434,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u119 Z1193 119),Z6452,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2130 u97 97),Z7246,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u119 Z3248 119)⟩,⟨⟨Z383,Z4951,Z383,Z383⟩,⟨(R u32 Z1414 32),Z6763,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2318 u13 13),Z7500,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3506⟩,⟨⟨(R u77 Z670 77),Z5692,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u32 Z1582 32),Z6915,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2482 112),(R Z7706 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4190,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1036,Z6184,Z1036,Z1036⟩,⟨(R u118 Z1966 118),(R Z7122 u116 116),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3031⟩,⟨⟨Z270,Z4502,Z270,Z270⟩,⟨(R u96 Z1241 96),Z6532,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u122 (R u98 Z2176 98) 122),(R (R Z7309 u11 11) u75 75),(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,Z3319⟩,⟨⟨(R u65 Z452 65),Z5192,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1456 96),Z6799,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2363 48),Z7537,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3591⟩,⟨⟨(R u77 Z765 77),Z5751,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1644 96),Z6952,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u50 Z2639 50),Z7801,(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4266,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1093 u117 117),(R (R Z6250 u11 11) u75 75),(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨Z2021,(R (R Z7176 u11 11) u75 75),Z2021,Z2021⟩,(R u122 Z3081 122)⟩,⟨⟨Z310,Z4626,Z310,Z310⟩,⟨Z1306,Z6712,Z1306,Z1306⟩,⟨Z2229,(R (R Z7334 u11 11) u75 75),Z2229,Z2229⟩,Z3372⟩,⟨⟨(R Z507 u66 66),Z5368,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u77 Z1512 77),Z6838,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2406 48),Z7580,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3653⟩,⟨⟨Z883,Z5849,Z883,Z883⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6986 u116 116),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3881⟩⟩,⟨⟨⟨Z187,Z4330,Z187,Z187⟩,⟨Z1149,Z6367,Z1149,Z1149⟩,⟨(R u112 Z2064 112),Z7214,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3152 u117 117)⟩,⟨⟨Z344,Z4767,Z344,Z344⟩,⟨(R u122 Z1351 122),Z6734,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2260 48),(R (R Z7370 u11 11) u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3451⟩,⟨⟨(R u77 Z648 77),Z5415,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1549 96),Z6889,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2456 48),Z7652,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3703⟩,⟨⟨Z936,Z5871,Z936,Z936⟩,⟨Z1828,Z7045,Z1828,Z1828⟩,(R (R Z2864 u54 54) u55 55),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4110,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z991,Z6066,Z991,Z991⟩,⟨(R (R Z1918 u97 97) u117 117),Z7105,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u122 (R Z2993 u114 114) 122)⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z4450,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u32 Z1203 32),Z6466,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2135 u97 97),(R Z7259 u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u119 Z3254 119)⟩,⟨⟨Z403,Z5046,Z403,Z403⟩,⟨(R u32 Z1425 32),(R (R Z6768 u11 11) u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u77 Z2337 77),(R Z7506 u116 116),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3524⟩,⟨⟨Z697,Z5706,Z697,Z697⟩,⟨(R u96 Z1602 96),(R (R Z6921 u11 11) u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2487 112),(R Z7722 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3830⟩⟩,⟨⟨⟨Z88,Z4206,Z88,Z88⟩,⟨(R Z1040 u116 116),Z6208,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u118 Z1970 118),Z7138,(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3038⟩,⟨⟨Z288,Z4522,Z288,Z288⟩,⟨(R u96 Z1247 96),Z6600,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2180 98),(R (R (R Z7314 u11 11) u75 75) u116 116),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3325⟩,⟨⟨Z471,Z5225,Z471,Z471⟩,⟨Z1466,Z6807,Z1466,Z1466⟩,⟨(R u112 Z2378 112),Z7544,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5777,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z6960,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u50 Z2643 50),(R Z7821 u116 116),(R u50 Z2643 50),(R u50 Z2643 50)⟩,Z3869⟩⟩,⟨⟨⟨Z160,Z4282,Z160,Z160⟩,⟨Z1101,(R (R Z6262 u11 11) u75 75),Z1101,Z1101⟩,⟨Z2030,(R (R Z7181 u11 11) u75 75),Z2030,Z2030⟩,Z3105⟩,⟨⟨Z322,Z4650,Z322,Z322⟩,⟨Z1315,Z6717,Z1315,Z1315⟩,⟨(R Z2238 u75 75),(R (R Z7341 u11 11) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3385⟩,⟨⟨(R Z588 u11 11),Z5372,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1521 32),Z6855,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2410 48),Z7597,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3663⟩,⟨⟨Z897,Z5856,Z897,Z897⟩,⟨Z1765,(R Z7003 u116 116),Z1765,Z1765⟩,(R u119 Z2820 119),Z3974⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4358,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1162,(R Z6380 u116 116),Z1162,Z1162⟩,⟨(R u112 Z2071 112),Z7220,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3158⟩,⟨⟨Z348,Z4799,Z348,Z348⟩,⟨Z1371,(R Z6742 u116 116),Z1371,Z1371⟩,⟨(R u112 Z2274 112),(R (R (R Z7377 u11 11) u75 75) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3460⟩,⟨⟨(R u77 Z653 77),Z5543,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1559 96),Z6894,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2460 48),(R Z7661 u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3708⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5960,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u98 Z1846 98),(R (R Z7055 u11 11) u75 75),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u119 (R u118 Z2870 118) 119),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z6122,Z999,Z999⟩,⟨Z1924,Z7110,Z1924,Z1924⟩,(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z258,Z4470,Z258,Z258⟩,⟨(R u32 Z1218 32),Z6488,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2158 u34 34),Z7271,(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u1 Z414 1),Z5065,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1432 32),(R (R (R Z6773 u11 11) u75 75) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2342,Z7514,Z2342,Z2342⟩,Z3555⟩,⟨⟨(R u77 Z706 77),Z5715,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1606 96),(R (R (R Z6926 u11 11) u75 75) u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117),Z7774,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4230,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1063 u17 17),(R (R Z6237 u11 11) u75 75),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R Z2002 u55 55),(R Z7146 u116 116),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3049⟩,⟨⟨(R Z295 u66 66),Z4558,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1266,Z6624,Z1266,Z1266⟩,⟨Z2200,(R (R Z7321 u11 11) u75 75),Z2200,Z2200⟩,Z3331⟩,⟨⟨Z479,Z5311,Z479,Z479⟩,⟨(R Z1489 u13 13),(R Z6812 u116 116),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2388 112),Z7551,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5784,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z6973,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2647,Z3873⟩⟩,⟨⟨⟨Z173,Z4298,Z173,Z173⟩,⟨Z1127,(R (R (R Z6272 u11 11) u75 75) u116 116),Z1127,Z1127⟩,⟨(R u48 Z2039 48),Z7202,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3121⟩,⟨⟨Z332,Z4686,Z332,Z332⟩,⟨(R u122 Z1340 122),Z6722,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨Z2242,(R (R (R Z7347 u11 11) u75 75) u116 116),Z2242,Z2242⟩,Z3395⟩,⟨⟨Z606,Z5402,Z606,Z606⟩,⟨(R u32 Z1531 32),(R Z6863 u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2430 112),(R Z7606 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3670⟩,⟨⟨(R u50 Z901 50),Z5863,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7016 u116 116),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u119 Z2831 119),Z3994⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4390,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u119 Z1181 119),Z6404,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2079,Z7230,Z2079,Z2079⟩,(R (R Z3184 u54 54) u58 58)⟩,⟨⟨Z352,Z4848,Z352,Z352⟩,⟨Z1404,Z6750,Z1404,Z1404⟩,⟨(R u112 Z2281 112),(R (R (R Z7387 u11 11) u75 75) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3467⟩,⟨⟨(R u77 Z660 77),Z5652,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1574 32),Z6903,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2474 112),(R Z7676 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3741⟩,⟨⟨Z970,Z5980,Z970,Z970⟩,⟨(R u98 Z1857 98),(R (R Z7060 u11 11) u75 75),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u122 (R u113 Z2928 113) 122),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,(R (R Z6169 u11 11) u75 75),Z1017,Z1017⟩,⟨(R u118 (R u98 Z1956 98) 118),Z7117,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,Z3009⟩,⟨⟨Z265,Z4486,Z265,Z265⟩,⟨(R u96 Z1232 96),Z6508,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u122 Z2165 122),(R Z7282 u116 116),(R u122 Z2165 122),(R u122 Z2165 122)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u65 Z440 65),Z5137,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1446 96),Z6794,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2359 48),Z7521,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3561⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5747,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u32 Z1634 32),Z6947,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7781,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4250,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1068 u17 17) u53 53),(R (R Z6244 u11 11) u75 75),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u119 Z2015 119),(R Z7161 u116 116),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z3074 u58 58)⟩,⟨⟨Z300,Z4578,Z300,Z300⟩,⟨Z1286,Z6652,Z1286,Z1286⟩,⟨Z2218,(R (R (R Z7326 u11 11) u75 75) u116 116),Z2218,Z2218⟩,Z3339⟩,⟨⟨Z498,Z5359,Z498,Z498⟩,⟨(R u77 Z1508 77),Z6831,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2402 48),Z7569,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3645⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5788,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1656 96),Z6981,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u118 Z2776 118),Z3877⟩⟩,⟨⟨⟨Z177,Z4314,Z177,Z177⟩,⟨(R u118 Z1139 118),(R (R Z6290 u11 11) u75 75),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2048 48),Z7207,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3135⟩,⟨⟨Z336,Z4726,Z336,Z336⟩,⟨Z1347,Z6729,Z1347,Z1347⟩,⟨(R u48 Z2249 48),(R (R Z7363 u11 11) u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3434⟩,⟨⟨(R Z616 u75 75),Z5410,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1535 32),(R Z6873 u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2434 112),Z7636,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3686⟩,⟨⟨Z920,Z5867,Z920,Z920⟩,⟨(R Z1814 u97 97),(R Z7026 u116 116),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u119 (R Z2835 u117 117) 119),Z4010⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4414,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u119 Z1189 119),Z6424,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R (R Z2108 u33 33) u57 57),Z7237,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3211⟩,⟨⟨Z377,Z4903,Z377,Z377⟩,⟨(R Z1410 u75 75),Z6756,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2292,Z7492,Z2292,Z2292⟩,Z3500⟩,⟨⟨(R u77 Z666 77),Z5669,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u32 Z1578 32),Z6908,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2478 112),Z7698,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3760⟩,⟨⟨Z980,Z6003,Z980,Z980⟩,⟨Z1873,(R (R Z7067 u11 11) u75 75),Z1873,Z1873⟩,(R u113 Z2936 113),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4098,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,Z6050,Z988,Z988⟩,⟨(R (R Z1896 u33 33) u53 53),Z7094,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R u122 Z2985 122)⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z4438,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u119 Z1194 119),Z6460,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z2131 u97 97),Z7247,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3249⟩,⟨⟨Z385,Z4971,Z385,Z385⟩,⟨(R u32 Z1419 32),(R (R Z6765 u11 11) u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2327,Z7503,Z2327,Z2327⟩,Z3519⟩,⟨⟨Z671,Z5700,Z671,Z671⟩,⟨(R u96 Z1599 96),(R (R Z6918 u11 11) u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2483 112),Z7710,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4194,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1037 u116 116),Z6188,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z7126,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,Z3032⟩,⟨⟨Z276,Z4506,Z276,Z276⟩,⟨(R u96 Z1242 96),Z6572,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u98 Z2177 98),(R (R Z7311 u11 11) u75 75),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3320⟩,⟨⟨Z459,Z5208,Z459,Z459⟩,⟨(R u96 Z1457 96),(R Z6800 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2364 48),Z7538,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3595⟩,⟨⟨(R u77 Z766 77),Z5752,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1645 96),Z6957,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u50 Z2640 50),Z7802,(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4270,Z141,Z141⟩,⟨(R Z1094 u117 117),(R (R Z6252 u11 11) u75 75),(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨(R u119 Z2022 119),(R (R Z7177 u11 11) u75 75),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u122 Z3082 122)⟩,⟨⟨Z317,Z4630,Z317,Z317⟩,⟨Z1307,Z6713,Z1307,Z1307⟩,⟨Z2232,(R (R Z7335 u11 11) u75 75),Z2232,Z2232⟩,Z3375⟩,⟨⟨(R Z509 u66 66),Z5369,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1514,Z6848,Z1514,Z1514⟩,⟨(R u48 Z2407 48),Z7581,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3654⟩,⟨⟨Z894,Z5851,Z894,Z894⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6990,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3882⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4342,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1151,Z6372,Z1151,Z1151⟩,⟨(R u112 Z2065 112),Z7215,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3153 u117 117)⟩,⟨⟨Z345,Z4774,Z345,Z345⟩,⟨(R u122 Z1353 122),Z6739,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2261 48),(R (R (R Z7371 u11 11) u75 75) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3452⟩,⟨⟨(R u77 Z650 77),Z5416,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1556 96),Z6890,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2457 48),Z7653,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3704⟩,⟨⟨Z941,Z5872,Z941,Z941⟩,⟨(R Z1840 u34 34),Z7046,(R Z1840 u34 34),(R Z1840 u34 34)⟩,(R Z2865 u55 55),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4114,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z992,Z6070,Z992,Z992⟩,⟨(R (R Z1920 u97 97) u117 117),Z7106,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u122 (R Z2994 u114 114) 122)⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z4454,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u32 Z1206 32),Z6468,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2136,Z7263,Z2136,Z2136⟩,Z3260⟩,⟨⟨Z404,Z5053,Z404,Z404⟩,⟨(R u32 Z1426 32),(R (R Z6770 u11 11) u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u77 Z2339 77),Z7510,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3525⟩,⟨⟨(R u77 Z702 77),Z5707,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1603 96),(R (R Z6923 u11 11) u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2512 113),Z7732,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4210,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1041 u116 116),(R Z6209 u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1977,(R Z7139 u116 116),Z1977,Z1977⟩,Z3046⟩,⟨⟨Z289,Z4530,Z289,Z289⟩,⟨Z1250,Z6602,Z1250,Z1250⟩,⟨(R u122 (R u98 Z2182 98) 122),(R (R Z7318 u11 11) u75 75),(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,Z3326⟩,⟨⟨Z472,Z5239,Z472,Z472⟩,⟨Z1471,Z6809,Z1471,Z1471⟩,⟨(R u112 Z2385 112),Z7545,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5778,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z6963,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u50 Z2644 50),(R Z7822 u116 116),(R u50 Z2644 50),(R u50 Z2644 50)⟩,Z3870⟩⟩,⟨⟨⟨Z161,Z4286,Z161,Z161⟩,⟨Z1116,(R (R Z6266 u11 11) u75 75),Z1116,Z1116⟩,⟨(R u48 Z2032 48),(R (R (R Z7182 u11 11) u75 75) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3108⟩,⟨⟨Z323,Z4674,Z323,Z323⟩,⟨Z1328,Z6718,Z1328,Z1328⟩,⟨(R Z2239 u75 75),(R (R Z7344 u11 11) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3388⟩,⟨⟨(R Z590 u11 11),Z5376,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1522 32),Z6856,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2411 48),Z7598,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3665⟩,⟨⟨(R u50 Z898 50),Z5859,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1770,Z7008,Z1770,Z1770⟩,(R u119 Z2821 119),Z3982⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4370,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1165,Z6398,Z1165,Z1165⟩,⟨(R u112 Z2073 112),(R Z7221 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3179 u54 54) u58 58)⟩,⟨⟨Z349,Z4808,Z349,Z349⟩,⟨Z1375,Z6746,Z1375,Z1375⟩,⟨(R u112 Z2275 112),(R (R Z7381 u11 11) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3462⟩,⟨⟨(R u77 Z654 77),Z5583,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1560 96),(R Z6895 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2471 48),Z7665,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3710⟩,⟨⟨Z967,(R (R Z5966 u11 11) u75 75),Z967,Z967⟩,⟨(R u98 Z1848 98),(R (R Z7056 u11 11) u75 75),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u122 (R u113 Z2921 113) 122),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,Z6124,Z1001,Z1001⟩,⟨Z1928,Z7111,Z1928,Z1928⟩,Z2999⟩,⟨⟨Z261,Z4474,Z261,Z261⟩,⟨(R u32 Z1219 32),Z6492,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2159 u58 58),(R Z7272 u116 116),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u1 Z415 1),Z5087,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1440 96),(R (R Z6777 u11 11) u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2349 48),Z7515,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3557⟩,⟨⟨Z723,Z5716,Z723,Z723⟩,⟨(R u96 Z1607 96),(R (R Z6930 u11 11) u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z7775,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4234,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1064 u17 17) u53 53),(R (R Z6238 u11 11) u75 75),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u119 Z2009 119),Z7151,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3050⟩,⟨⟨(R Z296 u66 66),Z4566,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1278 u17 17) u57 57),Z6628,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2201,(R (R Z7323 u11 11) u75 75),Z2201,Z2201⟩,Z3333⟩,⟨⟨Z489,Z5312,Z489,Z489⟩,⟨(R Z1490 u13 13),Z6816,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2389 112),(R Z7555 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5785,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z6974,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2648,Z3874⟩⟩,⟨⟨⟨Z174,Z4302,Z174,Z174⟩,⟨(R u118 Z1128 118),(R (R Z6285 u11 11) u75 75),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u48 Z2041 48),Z7203,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z333,Z4690,Z333,Z333⟩,⟨Z1341,Z6723,Z1341,Z1341⟩,⟨(R u48 Z2243 48),(R (R Z7351 u11 11) u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3397⟩,⟨⟨(R Z612 u75 75),Z5404,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1532 32),Z6867,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2431 112),Z7610,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3675⟩,⟨⟨(R u50 Z902 50),Z5864,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R Z1791 u33 33) u51 51),Z7020,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u119 Z2832 119),Z3998⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4394,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u119 Z1184 119),Z6408,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2083,Z7231,Z2083,Z2083⟩,(R u122 (R u118 Z3189 118) 122)⟩,⟨⟨Z354,Z4860,Z354,Z354⟩,⟨(R Z1407 u75 75),Z6751,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2285 112),(R (R Z7397 u11 11) u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3488⟩,⟨⟨(R u77 Z663 77),Z5658,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u32 Z1575 32),Z6904,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2475 112),(R Z7677 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3756⟩,⟨⟨Z971,Z5984,Z971,Z971⟩,⟨(R u98 Z1859 98),(R (R Z7061 u11 11) u75 75),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u113 Z2930 113),Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4154,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1018,(R (R Z6170 u11 11) u75 75),Z1018,Z1018⟩,⟨(R u98 Z1957 98),Z7119,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3018⟩,⟨⟨Z267,Z4490,Z267,Z267⟩,⟨(R u96 Z1235 96),(R Z6509 u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u122 (R u98 Z2170 98) 122),Z7292,(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u65 Z441 65),Z5182,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1450 96),Z6795,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2360 48),Z7531,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3564⟩,⟨⟨(R Z748 u13 13),Z5748,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1636 32),Z6948,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2615 113),(R Z7785 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4254,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1070,(R (R Z6245 u11 11) u75 75),Z1070,Z1070⟩,⟨Z2016,(R Z7162 u116 116),Z2016,Z2016⟩,(R Z3075 u58 58)⟩,⟨⟨Z306,Z4586,Z306,Z306⟩,⟨Z1299,(R Z6668 u116 116),Z1299,Z1299⟩,⟨Z2223,(R (R Z7330 u11 11) u75 75),Z2223,Z2223⟩,Z3341⟩,⟨⟨Z501,Z5360,Z501,Z501⟩,⟨(R u77 Z1509 77),Z6832,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u48 Z2403 48),Z7570,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5816,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1657 96),Z6983,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u118 Z2780 118),Z3878⟩⟩,⟨⟨⟨Z184,Z4318,Z184,Z184⟩,⟨(R u118 Z1140 118),(R (R Z6292 u11 11) u75 75),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2050 48),Z7208,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3141⟩,⟨⟨Z341,Z4730,Z341,Z341⟩,⟨(R u122 Z1348 122),Z6730,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2254 48),(R (R (R Z7364 u11 11) u75 75) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3436⟩,⟨⟨Z617,Z5411,Z617,Z617⟩,⟨(R u96 Z1546 96),Z6883,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2435 112),(R Z7637 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3688⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5868,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1815 u97 97),(R (R Z7037 u11 11) u75 75),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u119 (R Z2836 u117 117) 119),Z4014⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4422,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u119 Z1190 119),(R Z6428 u116 116),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R Z2109 u33 33) u57 57),Z7239,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3234⟩,⟨⟨Z378,Z4920,Z378,Z378⟩,⟨(R Z1411 u75 75),Z6757,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2295,Z7494,Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u77 Z667 77),Z5671,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u32 Z1579 32),Z6909,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2479 112),(R Z7699 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3761⟩,⟨⟨Z982,(R Z6008 u116 116),Z982,Z982⟩,⟨Z1886,Z7083,Z1886,Z1886⟩,(R u113 Z2937 113),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4102,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z6054,Z989,Z989⟩,⟨(R (R Z1897 u33 33) u53 53),Z7098,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u122 Z2988 122)⟩,⟨⟨(R u65 Z232 65),Z4442,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1195,Z6462,Z1195,Z1195⟩,⟨(R Z2133 u97 97),Z7257,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u119 Z3251 119)⟩,⟨⟨Z389,Z5001,Z389,Z389⟩,⟨(R u32 Z1420 32),(R (R Z6766 u11 11) u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2333,Z7504,Z2333,Z2333⟩,Z3521⟩,⟨⟨(R Z694 u13 13),Z5702,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1600 96),(R (R Z6919 u11 11) u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2484 112),(R Z7712 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4198,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u116 116),Z6200,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z1968 98),Z7127,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3033⟩,⟨⟨Z282,Z4510,Z282,Z282⟩,⟨(R u96 Z1244 96),(R Z6580 u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u122 Z2178 122),(R (R Z7312 u11 11) u75 75),(R u122 Z2178 122),(R u122 Z2178 122)⟩,Z3321⟩,⟨⟨Z460,Z5213,Z460,Z460⟩,⟨(R u96 Z1458 96),Z6804,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2375 112),Z7539,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3613⟩,⟨⟨(R Z775 u75 75),Z5764,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1646 96),Z6958,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 Z2641 50),(R Z7806 u116 116),(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3866⟩⟩,⟨⟨⟨Z158,Z4274,Z158,Z158⟩,⟨Z1095,(R (R Z6258 u11 11) u75 75),Z1095,Z1095⟩,⟨(R u119 Z2023 119),(R (R Z7179 u11 11) u75 75),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u122 Z3094 122)⟩,⟨⟨Z320,Z4642,Z320,Z320⟩,⟨Z1309,Z6714,Z1309,Z1309⟩,⟨Z2236,(R (R Z7336 u11 11) u75 75),Z2236,Z2236⟩,Z3378⟩,⟨⟨(R Z510 u66 66),Z5370,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1519,Z6849,Z1519,Z1519⟩,⟨(R u48 Z2408 48),(R Z7582 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3656⟩,⟨⟨Z895,Z5852,Z895,Z895⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z7001,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u119 Z2818 119),Z3883⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4346,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1159,Z6376,Z1159,Z1159⟩,⟨(R u112 Z2067 112),Z7216,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3156 u117 117)⟩,⟨⟨Z346,Z4776,Z346,Z346⟩,⟨Z1354,Z6740,Z1354,Z1354⟩,⟨(R u112 Z2269 112),(R (R Z7375 u11 11) u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3454⟩,⟨⟨(R u77 Z651 77),Z5417,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1557 96),Z6892,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2458 48),(R Z7654 u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3706⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5903,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1844 u34 34),(R Z7047 u116 116),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R Z2866 u54 54),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4118,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z993,(R (R Z6106 u11 11) u75 75),Z993,Z993⟩,⟨(R (R Z1922 u97 97) u117 117),Z7107,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u122 (R Z2996 u114 114) 122)⟩,⟨⟨(R u65 Z239 65),Z4462,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1209 32),(R Z6471 u116 116),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2140,Z7265,Z2140,Z2140⟩,Z3264⟩,⟨⟨Z405,Z5055,Z405,Z405⟩,⟨(R u32 Z1430 32),(R (R Z6771 u11 11) u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u77 Z2340 77),Z7511,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3528⟩,⟨⟨(R u77 Z703 77),Z5712,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1604 96),(R (R Z6924 u11 11) u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2514 113),Z7769,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4222,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R Z6212 u116 116),Z1042,Z1042⟩,⟨Z1990,Z7143,Z1990,Z1990⟩,Z3047⟩,⟨⟨Z293,Z4542,Z293,Z293⟩,⟨Z1254,Z6604,Z1254,Z1254⟩,⟨Z2189,(R (R Z7319 u11 11) u75 75),Z2189,Z2189⟩,Z3327⟩,⟨⟨Z475,Z5269,Z475,Z475⟩,⟨Z1477,Z6810,Z1477,Z1477⟩,⟨(R u112 Z2386 112),(R Z7546 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3617⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5779,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z6964,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2645,(R Z7842 u116 116),Z2645,Z2645⟩,Z3871⟩⟩,⟨⟨⟨Z164,Z4290,Z164,Z164⟩,⟨(R Z1120 u54 54),(R (R Z6268 u11 11) u75 75),(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R u48 Z2035 48),(R (R Z7186 u11 11) u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3109⟩,⟨⟨Z326,Z4678,Z326,Z326⟩,⟨(R Z1333 u58 58),Z6719,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2240 u75 75),(R (R Z7345 u11 11) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3393⟩,⟨⟨Z591,Z5380,Z591,Z591⟩,⟨(R u32 Z1523 32),(R Z6857 u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2428 112),(R Z7599 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3666⟩,⟨⟨(R u50 Z899 50),Z5861,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1783,Z7009,Z1783,Z1783⟩,(R u119 Z2822 119),Z3986⟩⟩,⟨⟨⟨Z194,Z4374,Z194,Z194⟩,⟨(R u119 Z1178 119),Z6400,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u112 Z2074 112),Z7225,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3181 u58 58)⟩,⟨⟨Z350,Z4816,Z350,Z350⟩,⟨Z1395,Z6747,Z1395,Z1395⟩,⟨(R u112 Z2279 112),(R (R Z7382 u11 11) u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3463⟩,⟨⟨(R u77 Z656 77),Z5597,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1561 96),Z6900,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2472 112),(R Z7667 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3733⟩,⟨⟨Z968,(R (R Z5968 u11 11) u75 75),Z968,Z968⟩,⟨Z1851,(R (R Z7057 u11 11) u75 75),Z1851,Z1851⟩,(R u122 (R u113 Z2924 113) 122),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4134,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,Z6138,Z1005,Z1005⟩,⟨Z1933,(R Z7112 u116 116),Z1933,Z1933⟩,Z3005⟩,⟨⟨Z262,Z4478,Z262,Z262⟩,⟨(R u32 Z1221 32),Z6500,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2162 u34 34) u58 58),Z7276,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u1 Z426 1),Z5097,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1444 96),(R (R Z6778 u11 11) u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2350 48),(R Z7516 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3559⟩,⟨⟨Z724,Z5743,Z724,Z724⟩,⟨(R u96 Z1608 96),(R (R Z6931 u11 11) u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7776 u116 116),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4242,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1065 u17 17) u53 53),(R (R Z6240 u11 11) u75 75),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z2010,(R Z7152 u116 116),Z2010,Z2010⟩,Z3051⟩,⟨⟨(R Z298 u66 66),Z4570,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z6632 u116 116),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2203,(R (R Z7324 u11 11) u75 75),Z2203,Z2203⟩,Z3335⟩,⟨⟨Z491,Z5315,Z491,Z491⟩,⟨(R u77 Z1502 77),(R Z6823 u116 116),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2390 112),(R Z7556 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3642⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5786,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z6975,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u118 Z2774 118),Z3875⟩⟩,⟨⟨⟨Z175,Z4306,Z175,Z175⟩,⟨(R u118 Z1131 118),(R (R Z6286 u11 11) u75 75),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u48 Z2044 48),Z7204,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z334,Z4710,Z334,Z334⟩,⟨(R u122 Z1342 122),Z6724,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u48 Z2247 48),(R (R Z7352 u11 11) u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3432⟩,⟨⟨(R Z613 u75 75),Z5405,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u32 Z1533 32),Z6868,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2432 112),Z7634,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3677⟩,⟨⟨(R u50 Z903 50),Z5865,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1798,Z7021,Z1798,Z1798⟩,(R u119 Z2833 119),Z4002⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4398,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1186,Z6414,Z1186,Z1186⟩,⟨Z2084,(R Z7232 u116 116),Z2084,Z2084⟩,(R u122 Z3191 122)⟩,⟨⟨Z374,Z4900,Z374,Z374⟩,⟨Z1408,Z6752,Z1408,Z1408⟩,⟨(R u112 Z2286 112),Z7489,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3495⟩,⟨⟨(R u77 Z664 77),Z5661,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1576 32),Z6905,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2476 112),Z7687,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3758⟩,⟨⟨Z972,Z6000,Z972,Z972⟩,⟨(R Z1869 u116 116),(R (R (R Z7062 u11 11) u75 75) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u113 Z2933 113),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4162,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R (R Z6171 u11 11) u75 75),Z1027,Z1027⟩,⟨(R u118 Z1960 118),Z7120,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z268,Z4494,Z268,Z268⟩,⟨(R u96 Z1236 96),(R Z6512 u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2171 98),(R (R Z7307 u11 11) u75 75),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z5189,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u96 Z1451 96),Z6797,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2361 48),Z7532,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3566⟩,⟨⟨(R Z749 u11 11),Z5749,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1642 32),Z6950,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2616 113),(R Z7786 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4258,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1071,(R (R Z6246 u11 11) u75 75),Z1071,Z1071⟩,⟨(R u119 Z2019 119),(R (R Z7174 u11 11) u75 75),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3077⟩,⟨⟨Z308,Z4598,Z308,Z308⟩,⟨Z1304,(R Z6669 u116 116),Z1304,Z1304⟩,⟨Z2226,(R (R Z7331 u11 11) u75 75),Z2226,Z2226⟩,Z3352⟩,⟨⟨Z504,Z5362,Z504,Z504⟩,⟨Z1510,(R Z6833 u116 116),Z1510,Z1510⟩,⟨(R u48 Z2404 48),(R Z7572 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5834,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1658 96),Z6984,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3879⟩⟩,⟨⟨⟨Z185,Z4322,Z185,Z185⟩,⟨Z1142,Z6356,Z1142,Z1142⟩,⟨(R u112 Z2058 112),(R Z7209 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3147⟩,⟨⟨Z342,Z4743,Z342,Z342⟩,⟨(R u122 Z1349 122),Z6731,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u48 Z2255 48),(R (R Z7368 u11 11) u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3437⟩,⟨⟨(R u77 Z645 77),Z5413,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1547 96),(R (R Z6885 u11 11) u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2436 112),Z7641,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3699⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5869,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R Z1817 u97 97),Z7039,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u119 (R Z2837 u117 117) 119),Z4018⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4426,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1191,Z6448,Z1191,Z1191⟩,⟨Z2110,Z7240,Z2110,Z2110⟩,(R Z3235 u55 55)⟩,⟨⟨Z379,Z4923,Z379,Z379⟩,⟨(R Z1412 u75 75),(R Z6758 u116 116),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2306,(R Z7495 u116 116),Z2306,Z2306⟩,Z3503⟩,⟨⟨(R u77 Z668 77),Z5681,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u32 Z1580 32),Z6910,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2480 112),Z7704,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3763⟩,⟨⟨Z984,Z6030,Z984,Z984⟩,⟨(R (R Z1892 u33 33) u53 53),Z7084,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u113 Z2939 113),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4106,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,Z6056,Z990,Z990⟩,⟨Z1899,Z7099,Z1899,Z1899⟩,(R u122 Z2991 122)⟩,⟨⟨(R u65 Z233 65),Z4446,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,Z6464,Z1201,Z1201⟩,⟨(R Z2134 u97 97),Z7258,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u119 Z3252 119)⟩,⟨⟨Z401,Z5041,Z401,Z401⟩,⟨(R u32 Z1424 32),(R (R Z6767 u11 11) u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u77 Z2334 77),Z7505,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3522⟩,⟨⟨(R Z695 u13 13),Z5704,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1601 96),(R (R Z6920 u11 11) u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2485 112),(R Z7721 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4202,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1039 u116 116),Z6204,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z7137,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,Z3034⟩,⟨⟨Z287,Z4514,Z287,Z287⟩,⟨(R u96 Z1245 96),Z6593,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u122 (R u98 Z2179 98) 122),(R (R Z7313 u11 11) u75 75),(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,Z3323⟩,⟨⟨Z470,Z5214,Z470,Z470⟩,⟨Z1463,Z6805,Z1463,Z1463⟩,⟨(R u112 Z2376 112),(R Z7540 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3614⟩,⟨⟨Z777,Z5774,Z777,Z777⟩,⟨(R u96 Z1647 96),Z6959,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u50 Z2642 50),(R Z7807 u116 116),(R u50 Z2642 50),(R u50 Z2642 50)⟩,Z3868⟩⟩,⟨⟨⟨Z159,Z4278,Z159,Z159⟩,⟨Z1096,(R (R Z6260 u11 11) u75 75),Z1096,Z1096⟩,⟨Z2025,(R (R Z7180 u11 11) u75 75),Z2025,Z2025⟩,(R Z3103 u116 116)⟩,⟨⟨Z321,Z4646,Z321,Z321⟩,⟨Z1312,(R (R Z6715 u11 11) u75 75),Z1312,Z1312⟩,⟨(R Z2237 u75 75),(R (R (R Z7337 u11 11) u75 75) u116 116),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3384⟩,⟨⟨Z565,Z5371,Z565,Z565⟩,⟨(R u32 Z1520 32),(R Z6850 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2409 48),Z7586,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3661⟩,⟨⟨(R u50 Z896 50),Z5855,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7002,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u119 Z2819 119),Z3886⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4354,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1160,(R Z6377 u116 116),Z1160,Z1160⟩,⟨(R u112 Z2070 112),Z7219,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3157 u117 117)⟩,⟨⟨Z347,Z4798,Z347,Z347⟩,⟨Z1360,Z6741,Z1360,Z1360⟩,⟨(R u112 Z2273 112),(R (R Z7376 u11 11) u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3456⟩,⟨⟨(R u77 Z652 77),Z5505,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1558 96),Z6893,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2459 48),Z7658,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3707⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5954,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u98 Z1845 98),(R (R Z7054 u11 11) u75 75),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u119 (R u118 Z2869 118) 119),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z995,(R (R Z6108 u11 11) u75 75),Z995,Z995⟩,⟨(R (R Z1923 u97 97) u117 117),Z7109,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u122 (R Z2997 u114 114) 122)⟩,⟨⟨Z247,Z4466,Z247,Z247⟩,⟨(R u32 Z1215 32),(R Z6472 u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2143,(R Z7266 u116 116),Z2143,Z2143⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z406,Z5056,Z406,Z406⟩,⟨(R u32 Z1431 32),(R (R Z6772 u11 11) u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u77 Z2341 77),Z7513,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3533⟩,⟨⟨(R u77 Z705 77),Z5713,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1605 96),(R (R Z6925 u11 11) u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2519 113),(R Z7770 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4226,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1044,Z6232,Z1044,Z1044⟩,⟨Z1992,Z7144,Z1992,Z1992⟩,Z3048⟩,⟨⟨(R Z294 u66 66),Z4550,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1255,(R Z6608 u116 116),Z1255,Z1255⟩,⟨Z2191,(R (R Z7320 u11 11) u75 75),Z2191,Z2191⟩,Z3328⟩,⟨⟨Z478,Z5309,Z478,Z478⟩,⟨Z1484,Z6811,Z1484,Z1484⟩,⟨(R u112 Z2387 112),Z7550,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5780,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z6971,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2646,Z3872⟩⟩,⟨⟨⟨Z165,Z4294,Z165,Z165⟩,⟨(R Z1121 u54 54),(R (R (R Z6270 u11 11) u75 75) u116 116),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2038 48),(R (R Z7187 u11 11) u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3115⟩,⟨⟨Z330,Z4682,Z330,Z330⟩,⟨(R u122 Z1337 122),Z6720,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨(R Z2241 u75 75),(R (R Z7346 u11 11) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3394⟩,⟨⟨Z605,Z5381,Z605,Z605⟩,⟨(R u32 Z1530 32),Z6861,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2429 112),Z7604,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3668⟩,⟨⟨Z900,Z5862,Z900,Z900⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z7010 u116 116),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u119 Z2823 119),Z3990⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4386,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1180,Z6402,Z1180,Z1180⟩,⟨(R u112 Z2076 112),Z7227,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3182 u54 54)⟩,⟨⟨Z351,Z4818,Z351,Z351⟩,⟨Z1401,(R (R Z6748 u11 11) u75 75),Z1401,Z1401⟩,⟨(R u112 Z2280 112),(R (R (R Z7386 u11 11) u75 75) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3465⟩,⟨⟨(R u77 Z659 77),Z5649,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u32 Z1573 32),(R (R Z6901 u11 11) u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2473 112),Z7671,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3738⟩,⟨⟨Z969,Z5978,Z969,Z969⟩,⟨Z1853,(R (R Z7059 u11 11) u75 75),Z1853,Z1853⟩,(R u122 (R u113 Z2927 113) 122),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4138,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1016,(R Z6148 u116 116),Z1016,Z1016⟩,⟨(R (R Z1950 u34 34) u54 54),Z7116,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,Z3006⟩,⟨⟨Z263,Z4482,Z263,Z263⟩,⟨(R u96 Z1229 96),Z6504,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u98 Z2164 98),(R Z7281 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z5107,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u96 Z1445 96),Z6793,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2351 48),Z7520,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3560⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z5744,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R u32 Z1632 32),Z6946,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7780,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4246,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1067 u17 17) u53 53),(R (R Z6242 u11 11) u75 75),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u119 Z2013 119),Z7157,(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3052⟩,⟨⟨(R Z299 u66 66),Z4574,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1280 u17 17) u57 57),Z6648,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2217,(R (R Z7325 u11 11) u75 75),Z2217,Z2217⟩,Z3337⟩,⟨⟨Z497,Z5353,Z497,Z497⟩,⟨(R u77 Z1506 77),Z6830,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2401,Z7566,Z2401,Z2401⟩,Z3644⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5787,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),(R Z6976 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u118 Z2775 118),Z3876⟩⟩,⟨⟨⟨Z176,Z4310,Z176,Z176⟩,⟨(R u118 Z1134 118),(R (R Z6288 u11 11) u75 75),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2047 48),Z7206,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3134⟩,⟨⟨Z335,Z4718,Z335,Z335⟩,⟨(R u122 Z1343 122),(R Z6725 u116 116),(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u48 Z2248 48),(R (R Z7362 u11 11) u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3433⟩,⟨⟨(R Z614 u75 75),Z5409,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1534 32),(R Z6872 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2433 112),Z7635,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3684⟩,⟨⟨(R Z904 u17 17),Z5866,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1799,(R Z7025 u116 116),Z1799,Z1799⟩,(R u119 (R Z2834 u117 117) 119),Z4006⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4410,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u119 Z1187 119),Z6420,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R (R Z2107 u33 33) u57 57),Z7236,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R u118 Z3193 118)⟩,⟨⟨Z375,Z4902,Z375,Z375⟩,⟨(R Z1409 u75 75),Z6753,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2287 112),Z7490,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3498⟩,⟨⟨(R u77 Z665 77),Z5668,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u32 Z1577 32),Z6906,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2477 112),Z7697,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3759⟩,⟨⟨Z979,Z6001,Z979,Z979⟩,⟨Z1871,(R (R Z7066 u11 11) u75 75),Z1871,Z1871⟩,(R u113 Z2934 113),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4166,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,Z6182,Z1029,Z1029⟩,⟨(R u118 (R u98 Z1962 98) 118),Z7121,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z269,Z4498,Z269,Z269⟩,⟨(R u96 Z1238 96),Z6528,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u122 Z2172 122),(R (R Z7308 u11 11) u75 75),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3317⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5191,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u96 Z1452 96),Z6798,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2362 48),(R Z7533 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3589⟩,⟨⟨(R u77 Z764 77),Z5750,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1643 96),Z6951,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2617 113),(R Z7797 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4262,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1091 u117 117),(R (R Z6248 u11 11) u75 75),(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨(R u119 Z2020 119),(R (R Z7175 u11 11) u75 75),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z3078 u58 58)⟩,⟨⟨Z309,Z4602,Z309,Z309⟩,⟨Z1305,(R Z6672 u116 116),Z1305,Z1305⟩,⟨Z2227,(R (R Z7332 u11 11) u75 75),Z2227,Z2227⟩,Z3359⟩,⟨⟨(R Z506 u66 66),Z5363,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u77 Z1511 77),Z6837,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2405 48),Z7579,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5836,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1749 98),Z6985,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3880⟩⟩,⟨⟨⟨Z186,Z4326,Z186,Z186⟩,⟨Z1148,Z6365,Z1148,Z1148⟩,⟨(R u112 Z2061 112),Z7213,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3150⟩,⟨⟨Z343,Z4760,Z343,Z343⟩,⟨Z1350,(R (R Z6732 u11 11) u75 75),Z1350,Z1350⟩,⟨(R u48 Z2259 48),(R (R Z7369 u11 11) u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3439⟩,⟨⟨(R u77 Z647 77),Z5414,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1548 96),Z6887,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2437 112),Z7642,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3701⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5870,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1818,Z7042,Z1818,Z1818⟩,(R u119 (R Z2839 u117 117) 119),Z4022⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4430,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u119 Z1192 119),Z6450,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2115,(R Z7242 u116 116),Z2115,Z2115⟩,(R Z3236 u55 55)⟩,⟨⟨Z380,Z4929,Z380,Z380⟩,⟨Z1413,Z6762,Z1413,Z1413⟩,⟨Z2312,Z7499,Z2312,Z2312⟩,Z3505⟩,⟨⟨(R u77 Z669 77),Z5684,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u32 Z1581 32),(R Z6911 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2481 112),Z7705,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3764⟩,⟨⟨Z985,Z6035,Z985,Z985⟩,⟨(R Z1893 u33 33),Z7086,(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u122 Z2982 122),Z4090⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26168 ok26168)
