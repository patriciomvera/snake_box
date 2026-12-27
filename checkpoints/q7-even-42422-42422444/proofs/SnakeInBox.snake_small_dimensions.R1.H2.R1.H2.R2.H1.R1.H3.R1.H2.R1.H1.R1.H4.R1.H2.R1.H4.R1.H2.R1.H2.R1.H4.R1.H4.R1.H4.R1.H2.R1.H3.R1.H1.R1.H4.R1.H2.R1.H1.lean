import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s35665 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3539291) (lf 9224317875248083648534) (lf 1138823)) (node (lf 97318121808009) (lf 79173293932560) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399367) (lf 8855392018564662329398) (lf 14027399367) (lf 14027399367)) (node (lf 2105553) (lf 1157562559160598638) (lf 2105553) (lf 2105553))) (node (node (lf 1171471) (lf 900809545872900120) (lf 1108016358136594458) (lf 1171471)) (node (lf 131403384938639) (lf 819740902410338332) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491791) (lf 8043744299713359953998) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 7305550241306580729868) (lf 1974385) (lf 1974385))) (node (node (lf 116560313385109) (lf 1116987276527599660) (lf 8781596026274342125606) (lf 116560313385109)) (node (lf 105015642742935) (lf 8855220874082240544808) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907539) (lf 1157559254048997388) (lf 65427317907539) (lf 65427317907539)) (node (lf 2056315) (lf 765690005334343694) (lf 2056315) (lf 2056315))) (node (node (lf 86440483642843358226989070) (lf 1117009266760155220) (lf 1098989367538286666) (lf 86440483642843358226989070)) (node (lf 4228341791) (lf 7896026214343152943150) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439179) (lf 1157555957124677668) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440927) (lf 81370840186900) (lf 3440927) (lf 3440927)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 1071946878649925658) (lf 22541666230281)) (node (lf 102815948431499) (lf 756688308603781144) (lf 102815948431499) (lf 102815948431499)) (node (lf 1053962173398221003) (lf 8855337977568157040698) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577781927) (lf 9076464691784659927048) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198697607) (lf 900809546141335580) (lf 9002776810074652622884) (lf 113811198697607)) (node (lf 3288670225) (lf 981870489130188828) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 963886876946251860) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 76972793675788) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 900818892459933748) (lf 9224263843047671382058) (lf 118207768879239)) (node (lf 3825541145) (lf 837761897989619752) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068499) (lf 1157562552718147598) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243729007) (lf 9224281842053018107918) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270361) (lf 7600743184681767469072) (lf 270361) (lf 270361)) (node (lf 516145) (lf 7896134300734210031662) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 1157560355305472038) (lf 8389369947) (lf 8389369947)) (node (lf 3457325) (lf 909809593067192342) (lf 3457325) (lf 3457325)))) (node (node (node (lf 900803498022609030) (lf 3473789) (lf 1071950177184858138) (lf 900803498022609030)) (node (lf 103915460059301) (lf 918817895323631640) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712333) (lf 9150566947541339553850) (lf 1712333) (lf 1712333)) (node (lf 1925291) (lf 6272631650169745866760) (lf 1925291) (lf 1925291))) (node (node (lf 82208726765350394861289480) (lf 927831144039825438) (lf 909817291662245924) (lf 82208726765350394861289480)) (node (lf 33538661834789) (lf 8855220868584682405918) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605092925651) (lf 1117024657305698416) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827109511255) (lf 7748308128972945932302) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84122774184073) (lf 981884785264377910) (lf 1098987168514752562) (lf 84122774184073)) (node (lf 34638576050203) (lf 963862687690440744) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401685) (lf 141297310908438) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 7453160227091591118868) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 6420223621556246741008) (lf 1368103) (lf 1368103)) (node (lf 9445588753034933305504) (lf 981880384734838830) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 17247830066) (lf 8523604059) (lf 8523604059)) (node (lf 3522881) (lf 747680004871340054) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1207006484530069517) (lf 810737552788455440) (lf 1126008766681628698) (lf 1207006484530069517)) (node (lf 61027123585067) (lf 7600770212876601507868) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929432590) (lf 963880279876485192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574767) (lf 9224119709167897591816) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 417815) (lf 963862690173468712) (lf 891803990382493734) (lf 417815)) (node (lf 1098981675520925860) (lf 927828393113272350) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804051) (lf 1157536164036034568) (lf 14832804051) (lf 14832804051)) (node (lf 66528440393833) (lf 1125977980355690510) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51131384569877) (lf 963880282359513160) (lf 1099009158747635762) (lf 51131384569877)) (node (lf 4094124061) (lf 7896134299634698403884) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 17247387674) (lf 14564368537) (lf 14564368537)) (node (lf 3490065) (lf 7453223277486374420500) (lf 3490065) (lf 3490065))) (node (node (lf 8486322024707295297670) (lf 7600959357463881646096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520135) (lf 8043618185729653817398) (lf 127007083520135) (lf 127007083520135)) (node (lf 778329) (lf 1157559258209747018) (lf 778329) (lf 778329)) (node (lf 3342667) (lf 891795194289471510) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 9597689991) (lf 3440993) (lf 9003083047152732979222) (lf 9597689991)) (node (lf 792726454291169416) (lf 7600761203478323494936) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14564270217) (lf 9150548930943806783542) (lf 14564270217) (lf 14564270217)) (node (lf 1892515) (lf 6124949611188743929864) (lf 1892515) (lf 1892515))) (node (node (lf 43433863667727) (lf 963859940656201752) (lf 6272640672762163413028) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 9150485866255372320796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297806) (lf 963883578411368526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161131920359472) (lf 6051198665889813790732) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 2080579607) (lf 837765199141748782) (lf 1098969576328986662) (lf 2080579607)) (node (lf 1107989974287310998) (lf 7379517376979811090472) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003799) (lf 78073982828558) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243499579) (lf 9224137726864941989902) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550765582) (lf 117658683932758) (lf 9076870056433054236754) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 7600896323561772761134) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 1157562554194542628) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211559) (lf 1125981278890770452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989886728896521) (lf 3252619) (lf 909818389160312858) (lf 1188989886728896521)) (node (lf 8633913991695816810658) (lf 7600842268271616311320) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1053962173398212746) (lf 918836587021303866) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584161865) (lf 6272568599774962565128) (lf 7584161865) (lf 7584161865))) (node (node (lf 7600842263877932630150) (lf 963859940924637212) (lf 909817289648783396) (lf 7600842263877932630150)) (node (lf 11879702697) (lf 6715371534432717832222) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 981902374967394390) (lf 14027448465) (lf 14027448465)) (node (lf 8121131061) (lf 6051198666989325418510) (lf 8121131061) (lf 8121131061))) (node (node (lf 819742003801809030) (lf 963869287243235380) (lf 9224281857446180896810) (lf 819742003801809030)) (node (lf 12416639145) (lf 900812292907139112) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164759) (lf 141297176690708) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711701987074490430) (lf 1071934784022577166) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319065) (lf 6420169578360718196752) (lf 1319065) (lf 1319065)) (node (lf 96718788214909369626001440) (lf 927837189072076846) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 1157533967294447658) (lf 8389369933) (lf 8389369933)) (node (lf 3277107) (lf 1098960780235325462) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597722763) (lf 3383707) (lf 111055640870938) (lf 9597722763)) (node (lf 11879686309) (lf 927825094578389016) (lf 11879686309) (lf 11879686309)) (node (lf 14832738445) (lf 1080966173606936634) (lf 14832738445) (lf 14832738445)) (node (lf 16846250187) (lf 8781388844198808289288) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849055752) (lf 1116982328389730334) (lf 8781596025174830497828) (lf 82209907429036952849055752)) (node (lf 64324987412501) (lf 7896026205547059920926) (lf 64324987412501) (lf 64324987412501)) (node (lf 119861130461395) (lf 17247830049) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905775440087) (lf 9076473702282449567758) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 101715094446217) (lf 100066497904694) (lf 111057654333490) (lf 101715094446217)) (node (lf 67623924949019) (lf 9150666016837537234984) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385289) (lf 141297311350806) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 9224047658170929299476) (lf 3547567) (lf 3547567))) (node (node (lf 161631833538599) (lf 7822203192758487072784) (lf 161631833538599) (lf 161631833538599)) (node (lf 1736904) (lf 1116988373421981742) (lf 1736904) (lf 1736904)) (node (lf 6376054815) (lf 137447141163041) (lf 6376054815) (lf 6376054815)) (node (lf 3293511) (lf 747680008495218710) (lf 3293511) (lf 3293511)))) (node (node (node (lf 95118293049483) (lf 918823943845543952) (lf 1107996566926999578) (lf 95118293049483)) (node (lf 97318524510375) (lf 711654511487467548) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967751) (lf 981894678385999944) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648386740299874350) (lf 909801896485994504) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 679987) (lf 92369916493864) (lf 1071947978161668134) (lf 679987)) (node (lf 9002857885867424645268) (lf 963857189998084126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916693) (lf 1157559253780561928) (lf 14295916693) (lf 14295916693)) (node (lf 113643749955258445950812216) (lf 7748371179367729233934) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736230924) (lf 109962102554696) (lf 1126035154961088562) (lf 85837127663781805736230924)) (node (lf 8389107765) (lf 927836089694666796) (lf 8389107765) (lf 8389107765)) (node (lf 9150562459341049888920) (lf 17247830042) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3424537) (lf 9224110708565712601108) (lf 3424537) (lf 3424537))) (node (node (lf 22542605918217) (lf 900799098633388048) (lf 22542605918217) (lf 22542605918217)) (node (lf 963883583378350214) (lf 837769594705231926) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1056861) (lf 141301337882706) (lf 1056861) (lf 1056861)) (node (lf 3359055) (lf 1071939182068645910) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 10134610055) (lf 3539297) (lf 9224480004834669281302) (lf 10134610055)) (node (lf 1400875) (lf 6420178589958019465240) (lf 1400875) (lf 1400875)) (node (lf 1486237360290627659) (lf 981884782647132214) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 133056612319394) (lf 6124958618387998687240) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 96216999387275) (lf 89620399243288) (lf 747687705076613156) (lf 96216999387275)) (node (lf 1450033) (lf 7896134290838605381660) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 981897976920883278) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731607728) (lf 76969169600524) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 3691241495) (lf 954858789453594670) (lf 891806189405749290) (lf 3691241495)) (node (lf 1515577) (lf 9150404808059149271080) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 1157518572252381198) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138004414546106) (lf 78072305303566) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 122608365592719) (lf 119857707204698) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 837765196524503086) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867210) (lf 91268122558502) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 9002956945263654748180) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92919001325703) (lf 3473785) (lf 1098969576328445978) (lf 92919001325703)) (node (lf 1417261) (lf 7600878297068635340824) (lf 1417261) (lf 1417261)) (node (lf 1495245659191222284) (lf 9150512904345811009594) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 7047028777) (lf 9002686722688942260232) (lf 7047028777) (lf 7047028777))) (node (node (lf 1187857) (lf 89620667678748) (lf 1098968476816916516) (lf 1187857)) (node (lf 11879686289) (lf 756691607138664478) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 1117010363788755030) (lf 16174948553) (lf 16174948553)) (node (lf 134706483601589) (lf 9002677718788222386190) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7896026205551489900678) (lf 98966986260532) (lf 1098971775352242218) (lf 7896026205551489900678)) (node (lf 12416622745) (lf 8855364989270316662824) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 1157540562887917588) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056889) (lf 9224443971639603740686) (lf 1056889) (lf 1056889))) (node (node (lf 1400995) (lf 6198817656675055681552) (lf 1400995) (lf 1400995)) (node (lf 2105535) (lf 954858786970566702) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 1157555957527330858) (lf 14832853197) (lf 14832853197)) (node (lf 3424567) (lf 6272631657866327261206) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13624270987) (lf 3506559) (lf 134148203626522) (lf 13624270987)) (node (lf 12684992653) (lf 963853891463200792) (lf 12684992653) (lf 12684992653)) (node (lf 44535523106831) (lf 918844283602698312) (lf 44535523106831) (lf 44535523106831)) (node (lf 16174915757) (lf 747672308289945608) (lf 16174915757) (lf 16174915757))) (node (node (lf 7674638256168252850316) (lf 783718705078321192) (lf 1071946878650482724) (lf 7674638256168252850316)) (node (lf 93091568025198314593337380) (lf 8043618172535514284062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1157503178686709768) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 765690004797341710) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7969822190145161560200) (lf 954865386523361338) (lf 115455700910130) (lf 7969822190145161560200)) (node (lf 1126004373065261226) (lf 1116985075021316136) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 5973286937) (lf 1107967980363235350) (lf 5973286937) (lf 5973286937)) (node (lf 3293453) (lf 891794094777647124) (lf 3293453) (lf 3293453))) (node (node (lf 127005875314855) (lf 7600878292670588829712) (lf 127005875314855) (lf 127005875314855)) (node (lf 179225630408775) (lf 900818889976905780) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070935) (lf 141300532576326) (lf 14967070935) (lf 14967070935)) (node (lf 3424585) (lf 765694403380854806) (lf 3424585) (lf 3424585)))) (node (node (node (lf 112710479126669) (lf 734172511369134104) (lf 1098993765584617498) (lf 112710479126669)) (node (lf 131403519221903) (lf 7600842270470639566876) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532717255) (lf 1117002667207360584) (lf 131405532717255) (lf 131405532717255)) (node (lf 131407411798191) (lf 891787499989942280) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 46732801155093) (lf 819749701120606252) (lf 891803992664358950) (lf 46732801155093)) (node (lf 34638307680279) (lf 1080950780444147742) (lf 34638307680279) (lf 34638307680279)) (node (lf 134704738771093) (lf 1157506477490077708) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775554745) (lf 9076536752677232869390) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990895282853224596) (lf 1117004868713644108) (lf 8781596043866528170054) (lf 990895282853224596)) (node (lf 12685107381) (lf 94566456721452) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 137447141023770) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375389) (lf 9002758786880050085908) (lf 3375389) (lf 3375389))) (node (node (lf 57727112224777) (lf 8043708236831480463376) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 900819989488533558) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 1157560358258262098) (lf 1827033) (lf 1827033)) (node (lf 3375445) (lf 7748524306153106620438) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 13355901063) (lf 3309935) (lf 891802890870751258) (lf 13355901063)) (node (lf 163831125213227) (lf 8855148807692109463576) (lf 163831125213227) (lf 163831125213227)) (node (lf 120410416455883) (lf 1080963974583681078) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577847527) (lf 6124985639985762959368) (lf 16577847527) (lf 16577847527))) (node (node (lf 113811198713999) (lf 783715955829489692) (lf 765702099962249252) (lf 113811198713999)) (node (lf 7583703087) (lf 7896161312436369653788) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 1117005965742243918) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 765688905822715916) (lf 16846348531) (lf 16846348531))) (node (node (lf 87421443301511) (lf 95668451377198) (lf 1071950177184923690) (lf 87421443301511)) (node (lf 8120639543) (lf 7600896320263237877800) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 141296774479886) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025499227619388) (lf 7748524301755060109326) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 999903581619609742) (lf 136350381621368) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819226783) (lf 9150485876150976970798) (lf 12819226783) (lf 12819226783)) (node (lf 1126021967331868874) (lf 1157540564095877158) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244331) (lf 747680004065935382) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 891806189405683738) (lf 110511187435657)) (node (lf 90671650296583557193433100) (lf 819738703387082776) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 9150548933142830039098) (lf 1679563) (lf 1679563)) (node (lf 66527500509225) (lf 747672307484540936) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175854089) (lf 810737553727979550) (lf 7748524313849688014884) (lf 26939175854089)) (node (lf 16174686353) (lf 6715398556030482104350) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 1080983765792981082) (lf 1728595) (lf 1728595)) (node (lf 1117027414004367540) (lf 6272568603073497448462) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 84626873552489231146975240) (lf 918834390481076278) (lf 909835981346619442) (lf 84626873552489231146975240)) (node (lf 16711622809) (lf 7896161319033439420456) (lf 16711622809) (lf 16711622809)) (node (lf 9076770979996205891734) (lf 1157560354097512468) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 6051207677487115059220) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 7895918111459421437968) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515697) (lf 963865986225324078) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 141300532297778) (lf 14832738461) (lf 14832738461)) (node (lf 3408193) (lf 738672809240461334) (lf 3408193) (lf 3408193)))) (node (node (node (lf 24740957921293) (lf 734173610343907344) (lf 945864778902454298) (lf 24740957921293)) (node (lf 61026184060971) (lf 83571340443672) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028197556239) (lf 7896161336625625464904) (lf 61028197556239) (lf 61028197556239)) (node (lf 15705145516) (lf 747672311913824264) (lf 15705145516) (lf 15705145516))) (node (node (lf 221205) (lf 900812295390167080) (lf 9076870031144286797860) (lf 221205)) (node (lf 103915996881045) (lf 900806795214782494) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262711230484) (lf 1157516372826439688) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9150697582724241866934) (lf 945833992576516110) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959676955) (lf 1116994973108994106) (lf 130849266532402) (lf 3959676955)) (node (lf 137451705688234) (lf 819749698503360556) (lf 137451705688234) (lf 137451705688234)) (node (lf 16711885015) (lf 141298384551962) (lf 16711885015) (lf 16711885015)) (node (lf 3375377) (lf 6125057704176870785044) (lf 3375377) (lf 3375377))) (node (node (lf 127005338427527) (lf 819734305340571664) (lf 127005338427527) (lf 127005338427527)) (node (lf 127007486189767) (lf 1080962875072053300) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967038111) (lf 1157562556476244038) (lf 14967038111) (lf 14967038111)) (node (lf 3162443) (lf 8781415873493153955862) (lf 3162443) (lf 3162443)))) (node (node (node (lf 918820095555379338) (lf 783715955561054232) (lf 134148204068890) (lf 918820095555379338)) (node (lf 131404458746027) (lf 783712105391308828) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532717199) (lf 1080976069211586636) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 9003083039456151584776) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136316053) (lf 927836092177694764) (lf 909818391173873702) (lf 117110136316053)) (node (lf 65424633159703) (lf 7600842277067709333544) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 1157515273583230988) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410315284664) (lf 747675610448707598) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 17044242358287) (lf 113260637421646) (lf 9224480031222948347974) (lf 17044242358287)) (node (lf 12685058205) (lf 6863008546213539004462) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 1157533966891794468) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490077) (lf 9224137730163476873236) (lf 3490077) (lf 3490077))) (node (node (lf 89464347826477860678565896) (lf 963849493550907408) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12101532535098593321030) (lf 9150512902146787754038) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1810641) (lf 141303753916520) (lf 1810641) (lf 1810641)) (node (lf 3539285) (lf 9002920917566147346454) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 1335431) (lf 3318163) (lf 1071939182069088278) (lf 1335431)) (node (lf 101716168319113) (lf 5829873772398985314328) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270279) (lf 954863184882860086) (lf 14564270279) (lf 14564270279)) (node (lf 9445732885817342951584) (lf 1157560360539963508) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 25840603766799) (lf 918823944382414872) (lf 1126030756914511898) (lf 25840603766799)) (node (lf 131404458745999) (lf 819740902544556060) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297862) (lf 8855401038958056620110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323209264) (lf 7453124193896525578252) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 116560313417877) (lf 94568939765804) (lf 9076743931454231822374) (lf 116560313417877)) (node (lf 135801968320663) (lf 9150368779262130241576) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470487) (lf 1157562552583929868) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827377979483) (lf 7453250295785603809294) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664234464075638292494) (lf 116559172321364) (lf 9076870052035007725642) (lf 86441664234464075638292494)) (node (lf 4228309039) (lf 8855256906177794457646) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 1157559255659610148) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490079) (lf 1071938082557018132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 1098968476816801818) (lf 40133852274697)) (node (lf 129205167038635) (lf 756688308737998872) (lf 129205167038635) (lf 129205167038635)) (node (lf 981897982156300426) (lf 9150485882748046737466) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15503777959) (lf 675614712641273864) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198828687) (lf 918823944650850332) (lf 9076563786369625047076) (lf 113811198828687)) (node (lf 7583703081) (lf 1080949680932519964) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 1080980467258097748) (lf 14027448525) (lf 14027448525)) (node (lf 8389599349) (lf 1071933684510507020) (lf 8389599349) (lf 8389599349))) (node (node (lf 118209782161559) (lf 918833290969448500) (lf 7748542331546732412970) (lf 118209782161559)) (node (lf 8120639529) (lf 837761898123837480) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631447) (lf 88520618360852) (lf 122609976631447) (lf 122609976631447)) (node (lf 115457138711704186634747966) (lf 8781596013080202592270) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 270353) (lf 7822104113566684741648) (lf 270353) (lf 270353)) (node (lf 499761) (lf 8043708253324154880046) (lf 499761) (lf 499761)) (node (lf 6241869853) (lf 1157562554328760358) (lf 6241869853) (lf 6241869853)) (node (lf 3506477) (lf 945838390623027222) (lf 3506477) (lf 3506477)))) (node (node (node (lf 900812294115631238) (lf 3506557) (lf 1098971775351734298) (lf 900812294115631238)) (node (lf 95119232770189) (lf 7896134288639582126104) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432077) (lf 981886981804605498) (lf 14027432077) (lf 14027432077)) (node (lf 16846282987) (lf 738665109035188232) (lf 16846282987) (lf 16846282987))) (node (node (lf 82209907356971112272592904) (lf 954852741804097566) (lf 9002920925262728740900) (lf 82209907356971112272592904)) (node (lf 64325524299827) (lf 783713205037154334) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361361107) (lf 1117024657439916144) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827109511223) (lf 675618016410648590) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 101715094462613) (lf 1080963977066709046) (lf 1107994367903711282) (lf 101715094462613)) (node (lf 67624193450027) (lf 8855419032465845207080) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973401673) (lf 1157533965952270358) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 8781325800401094754324) (lf 3449251) (lf 3449251))) (node (node (lf 30239724216359) (lf 756683910691487760) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295867593) (lf 9150666020136072118318) (lf 14295867593) (lf 14295867593)) (node (lf 6376087583) (lf 141303216980018) (lf 6376087583) (lf 6376087583)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1207006484530167821) (lf 819744752043212816) (lf 945866977925742618) (lf 1207006484530167821)) (node (lf 61026049810447) (lf 7822131141761518780444) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300615) (lf 8855419050058031251528) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856700463) (lf 765686706799460360) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 679959) (lf 981877088682983464) (lf 909818389160411174) (lf 679959)) (node (lf 1098981675520925844) (lf 7896161313535881281566) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134705007206611) (lf 1157540562082611208) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077785) (lf 6125057700878335901710) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85835946946058649289785356) (lf 1080973872671359048) (lf 1108016358136594482) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 8043708252224643252268) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 141300532297754) (lf 16711885001) (lf 16711885001)) (node (lf 3522833) (lf 7748371182666264117268) (lf 3522833) (lf 3522833))) (node (node (lf 1384489) (lf 7896107262643771342864) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 8855274924974350483510) (lf 127008023109831) (lf 127008023109831)) (node (lf 778321) (lf 1157560357721391178) (lf 778321) (lf 778321)) (node (lf 3391821) (lf 909809593067388950) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 10134560903) (lf 3473761) (lf 9076870023447705403414) (lf 10134560903)) (node (lf 828755251310133384) (lf 7895909108658213191704) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 972891882211819656) (lf 963870384137617462) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1990891) (lf 630578717978099720) (lf 1990891) (lf 1990891))) (node (node (lf 1216014783430656015) (lf 981874339165716504) (lf 747687701452734500) (lf 1216014783430656015)) (node (lf 8781505959783715651726) (lf 900805695837372444) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 8855419053356566134862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194321) (lf 666609714020384780) (lf 16175194321) (lf 16175194321))) (node (node (lf 30238650343447) (lf 900815593925050414) (lf 9003083055948826001446) (lf 30238650343447)) (node (lf 1107986675685179542) (lf 7822239234749645635624) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65427317907479) (lf 141296773840910) (lf 65427317907479) (lf 65427317907479)) (node (lf 138004481663163) (lf 891790796242960398) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 105014031999119) (lf 117658683949142) (lf 9224480037820018114642) (lf 105014031999119)) (node (lf 8523341871) (lf 8043618181331607306286) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 765703206922960934) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227943) (lf 9002902902068126203924) (lf 3227943) (lf 3227943)))) (node (node (node (lf 84122371432583) (lf 3408249) (lf 945847186716147738) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 7822203197156533583896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 7896134307331279798330) (lf 1679437) (lf 1679437)) (node (lf 7584161833) (lf 675614714251886600) (lf 7584161833) (lf 7584161833))) (node (node (lf 7600842271574581174410) (lf 981874339434151964) (lf 945846087204618276) (lf 7600842271574581174410)) (node (lf 11879702673) (lf 6862945487022662680606) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 9150666042126304673878) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 6272559595874242691086) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963857191877664902) (lf 981883685752750132) (lf 945849387216158762) (lf 963857191877664902)) (node (lf 12416639129) (lf 918826691416653864) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 1157533965818052628) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105473) (lf 1098956382189453326) (lf 2105473) (lf 2105473))) (node (node (lf 1319057) (lf 7600761199080276983824) (lf 1319057) (lf 1319057)) (node (lf 1564861) (lf 927837189206294574) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1157536166317735978) (lf 6241755165) (lf 6241755165)) (node (lf 3391797) (lf 1107967979624284182) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11476770955) (lf 3408255) (lf 115454224252954) (lf 11476770955)) (node (lf 11879686285) (lf 7896161310237346398232) (lf 11879686285) (lf 11879686285)) (node (lf 1679501) (lf 1116994970491748410) (lf 1679501) (lf 1679501)) (node (lf 16846250155) (lf 9002749773083725561864) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 89620801880094) (lf 9002956954059747770404) (lf 79724190736521)) (node (lf 31339638464533) (lf 9150404802561591132190) (lf 31339638464533) (lf 31339638464533)) (node (lf 133055269994707) (lf 141303619682337) (lf 133055269994707) (lf 133055269994707)) (node (lf 136905775440055) (lf 9224047654872394416142) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7969714099905612644488) (lf 900822190994817082) (lf 1071967769371164722) (lf 7969714099905612644488)) (node (lf 67623924883483) (lf 1080956277868068904) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901717) (lf 1157555956185153558) (lf 8120901717) (lf 8120901717)) (node (lf 3383707) (lf 738671705165348884) (lf 3383707) (lf 3383707))) (node (node (lf 100617059377319) (lf 8043564121643404345360) (lf 100617059377319) (lf 100617059377319)) (node (lf 1736908) (lf 1116988373556199470) (lf 1736908) (lf 1736908)) (node (lf 8523604047) (lf 141304022384690) (lf 8523604047) (lf 8523604047)) (node (lf 3342663) (lf 8781397859094644441110) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112710479093899) (lf 927831143100301328) (lf 1126010965704917018) (lf 112710479093899)) (node (lf 131403519221931) (lf 7895963154052764991516) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912858267791) (lf 1080973870054113352) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 74773770420232) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220629) (lf 92369916510248) (lf 1098969576328544294) (lf 1220629)) (node (lf 1499191) (lf 963857190132301854) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 1157560353292206088) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445145505848) (lf 738668411193950222) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572181645) (lf 927853684363739212) (lf 7748542346939895201862) (lf 121506572181645)) (node (lf 4094009373) (lf 7896161321232462676012) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 141303216979994) (lf 1794139) (lf 1794139)) (node (lf 3473689) (lf 747678905359712276) (lf 3473689) (lf 3473689))) (node (node (lf 57727112241189) (lf 900799098767605776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035941177416278150) (lf 8855337975369133785142) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 729169) (lf 1157555960211685458) (lf 729169) (lf 729169)) (node (lf 3408207) (lf 1098960780235522070) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 11208351879) (lf 3211631) (lf 747687700647411738) (lf 11208351879)) (node (lf 32438747504683) (lf 7600770210677578252312) (lf 32438747504683) (lf 32438747504683)) (node (lf 181424653697099) (lf 981884782781349942) (lf 181424653697099) (lf 181424653697099)) (node (lf 958569) (lf 639585917232857096) (lf 958569) (lf 958569))) (node (node (lf 96216999387271) (lf 734173611149213724) (lf 8781397866791225835556) (lf 96216999387271)) (node (lf 3288719405) (lf 8043708243428550230044) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 9150666037728258162766) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 9002749775282748817420) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838725143) (lf 963865988708352046) (lf 909820588183666730) (lf 5838725143)) (node (lf 3825655861) (lf 819747499480105000) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 141296774037518) (lf 119311441748167) (lf 119311441748167)) (node (lf 1130536563082215610) (lf 1071934784022134798) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 855771900802154638) (lf 1117024659922944112) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819325087) (lf 837765196658720814) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051474) (lf 141298384650278) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3457321) (lf 1098959680724336660) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110511187370119) (lf 3506553) (lf 1107976775717404698) (lf 110511187370119)) (node (lf 26941055131685) (lf 7822239225953552613400) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432139) (lf 927843786141843514) (lf 14027432139) (lf 14027432139)) (node (lf 66528037642313) (lf 9076473698983914684424) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9346855575561) (lf 756694358199435294) (lf 1107975676205875236) (lf 9346855575561)) (node (lf 16174686381) (lf 756691607272882206) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 117656200904790) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 675618011176157198) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963870386419851398) (lf 98966986276916) (lf 1107978974741200938) (lf 963870386419851398)) (node (lf 16711622837) (lf 9150512894450206359592) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 141297177133076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056881) (lf 9076897040647423164430) (lf 1056881) (lf 1056881))) (node (node (lf 1351717) (lf 6715326490739862650896) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 8855401021365870575662) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 1157559256062263338) (lf 14832853149) (lf 14832853149)) (node (lf 3522871) (lf 738672805616582678) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13624500363) (lf 3539327) (lf 135247849472026) (lf 13624500363)) (node (lf 6936768500368374268044) (lf 963853891597418520) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104534087) (lf 8855365006862502707272) (lf 52232104534087) (lf 52232104534087)) (node (lf 16108044492) (lf 7305658325498614562824) (lf 16108044492) (lf 16108044492))) (node (node (lf 7674638256168252850312) (lf 810740302842593320) (lf 1107975676206317604) (lf 7674638256168252850312)) (node (lf 93091568025198314593337364) (lf 9150422816960100646942) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 1157506477221642248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1117028513516142806) (lf 78068681228302) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 32437673631771) (lf 963872585778118714) (lf 1098993765584617522) (lf 32437673631771)) (node (lf 137451705696443) (lf 92367433465896) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901657) (lf 1157560354231730198) (lf 8120901657) (lf 8120901657)) (node (lf 3211535) (lf 945837291111399444) (lf 3211535) (lf 3211535))) (node (node (lf 127004935774343) (lf 7822239221555506102288) (lf 127004935774343) (lf 127004935774343)) (node (lf 179226167279687) (lf 918833288486420532) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070927) (lf 1157555959406379078) (lf 14967070927) (lf 14967070927)) (node (lf 3457353) (lf 7305676347593705472022) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112711552868493) (lf 734173610880778264) (lf 1108000964973576218) (lf 112711552868493)) (node (lf 105015105904807) (lf 7822203199355556839452) (lf 105015105904807) (lf 105015105904807)) (node (lf 113813078204559) (lf 109959619510344) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407143362735) (lf 1071931485487693832) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 46732801187861) (lf 837764099630121004) (lf 9002902911963730853926) (lf 46732801187861)) (node (lf 30239992635415) (lf 1116979577463177246) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443482325) (lf 1157507577001721868) (lf 16443482325) (lf 16443482325)) (node (lf 136905775325369) (lf 747675606824828942) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 990895282853224588) (lf 963883580894396494) (lf 9224317901636362715206) (lf 990895282853224588)) (node (lf 12685107373) (lf 9150395804158429397038) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 137447611514906) (lf 67626341195803) (lf 67626341195803)) (node (lf 3391773) (lf 9076545763175022510100) (lf 3391773) (lf 3391773))) (node (node (lf 57727649128457) (lf 927820696531877904) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745223) (lf 918834387998048310) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827025) (lf 1157562557281550418) (lf 1827025) (lf 1827025)) (node (lf 3391829) (lf 9076689879462610255894) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 13356032135) (lf 3342703) (lf 909817289648668698) (lf 13356032135)) (node (lf 163831125229611) (lf 711652312329994264) (lf 163831125229611) (lf 163831125229611)) (node (lf 113813212455051) (lf 1116992771602710582) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911047) (lf 666607514997129224) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911371) (lf 810737553593761820) (lf 7748398213060121411620) (lf 96217938911371)) (node (lf 3288703017) (lf 954848891365916700) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 113258154393678) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 891789696731332620) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985504407) (lf 95668451393582) (lf 1098971775351799850) (lf 100615985504407)) (node (lf 3825639465) (lf 8043618178033072422952) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 1157555955648282638) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658288700) (lf 9076689875064563744782) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843072142) (lf 10939777148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 860289795624386718) (lf 900815591307804718) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810525) (lf 141298385092646) (lf 1810525) (lf 1810525)) (node (lf 3309867) (lf 765694402843852822) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261177481) (lf 3391869) (lf 909820588183601178) (lf 110512261177481)) (node (lf 11068316686594672459788) (lf 819738703521300504) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13758980237) (lf 963872583160873018) (lf 13758980237) (lf 13758980237)) (node (lf 1958123) (lf 74770146344968) (lf 1958123) (lf 1958123))) (node (node (lf 44531361898505) (lf 819744752982736926) (lf 891802893152731172) (lf 44531361898505)) (node (lf 32439284441139) (lf 7600842271570151194654) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 1117012562677792858) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706416484532) (lf 675618012786769934) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 84628054252200188107210772) (lf 927841589735833654) (lf 945864778902454322) (lf 84628054252200188107210772)) (node (lf 9150418326558640242840) (lf 954855488435683368) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076798002144061472918) (lf 1157562553120800788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3252619) (lf 6124994653782087483412) (lf 3252619) (lf 3252619))) (node (node (lf 94569275629730) (lf 8043492064049366286352) (lf 94569275629730) (lf 94569275629730)) (node (lf 2105529) (lf 8855419035764380090414) (lf 2105529) (lf 2105529)) (node (lf 995415378645057692) (lf 141300800766002) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3440961) (lf 8781388851895389683734) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42333143965709) (lf 756694357259911184) (lf 108858631045146) (lf 42333143965709)) (node (lf 34637770743847) (lf 6420178592157042720796) (lf 34637770743847) (lf 34637770743847)) (node (lf 61029271330887) (lf 8043744296414825070664) (lf 61029271330887) (lf 61029271330887)) (node (lf 16107798700) (lf 8781397851398063046664) (lf 16107798700) (lf 16107798700))) (node (node (lf 417813) (lf 918826693899681832) (lf 9076897052742051069988) (lf 417813)) (node (lf 134702859460757) (lf 7822347315643144585246) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368595) (lf 1157518571849728008) (lf 14564368595) (lf 14564368595)) (node (lf 1117028512710705334) (lf 1071934784021938190) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 50031738740763) (lf 102265521143866) (lf 134148204068914) (lf 50031738740763)) (node (lf 1548349) (lf 819749698637578284) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 141298653020186) (lf 14564384921) (lf 14564384921)) (node (lf 3408145) (lf 6272631656766815633428) (lf 3408145) (lf 3408145))) (node (node (lf 6715398561535624495238) (lf 819734305474789392) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 113812943986823) (lf 1116991672091082804) (lf 113812943986823) (lf 113812943986823)) (node (lf 14966972575) (lf 1157540566511796298) (lf 14966972575) (lf 14966972575)) (node (lf 3195211) (lf 9002776802378071228438) (lf 3195211) (lf 3195211)))) (node (node (node (lf 918828891648401546) (lf 810737553325326360) (lf 135247849914394) (lf 918828891648401546)) (node (lf 131403384971407) (lf 783712105525526556) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491847) (lf 1117004866230616140) (lf 131406606491847) (lf 131406606491847)) (node (lf 1080995317913600174) (lf 6051171644292049518604) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117110136348821) (lf 954857689941966892) (lf 8781559997477323096102) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 7822203205952626606120) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1157540562351046668) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 8781397854696597929998) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 34636696838159) (lf 113260637438030) (lf 945866979402203210) (lf 34636696838159)) (node (lf 12684992669) (lf 7379517380278345973806) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1157536165915082788) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522845) (lf 891794094777843732) (lf 3522845) (lf 3522845))) (node (node (lf 97318121824421) (lf 981863892060422160) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039095304) (lf 927841587118587958) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105565) (lf 141304022384744) (lf 2105565) (lf 2105565)) (node (lf 3359063) (lf 9076707893861119770646) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1335435) (lf 3375457) (lf 1098960780235964438) (lf 1335435)) (node (lf 6789194545579406164104) (lf 6420169582758764707864) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512009) (lf 954863185017077814) (lf 13490512009) (lf 13490512009)) (node (lf 1925351) (lf 1157562559563251828) (lf 1925351) (lf 1925351))) (node (node (lf 43432789811215) (lf 927831143637172248) (lf 1126034055449444378) (lf 43432789811215)) (node (lf 7010555477762724118670) (lf 837755301054070812) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191291231262545068174) (lf 9150548944137946316878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323012656) (lf 8781289767206029213708) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 954862087519273109) (lf 810743601377476654) (lf 9224317884044176670758) (lf 954862087519273109)) (node (lf 855785096552431766) (lf 783718702461075496) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426781003847) (lf 1157506477624295438) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979451) (lf 8781415869095107444750) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86441664369572614550798358) (lf 981902377450422358) (lf 9224480033421971603530) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 9150404811357684154414) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 1157560355171254308) (lf 138003542139083) (lf 138003542139083)) (node (lf 3522847) (lf 1098959680723894292) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 1125990074983677978) (lf 40134926016521)) (node (lf 129204227498123) (lf 7895981166252251250712) (lf 129204227498123) (lf 129204227498123)) (node (lf 1053955576194228362) (lf 900822188377571386) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1108016365720617126) (lf 6051207670890045292552) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 6420178585566483398790) (lf 927831143905607708) (lf 9224137738959569895460) (lf 6420178585566483398790)) (node (lf 7583703057) (lf 1116978477951549468) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 116556689277012) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 1098955282677383180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 927840490224205876) (lf 8781559999676346351658) (lf 118209782210711)) (node (lf 8120639513) (lf 7600959370658021179432) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 1157515274120101908) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186634616894) (lf 9076743918260092289038) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319071) (lf 7895891089861657165840) (lf 1319071) (lf 1319071)) (node (lf 466993) (lf 8855364992568851546158) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 93469293297706) (lf 8389369941) (lf 8389369941)) (node (lf 3522863) (lf 82470351618070) (lf 3522863) (lf 3522863)))) (node (node (node (lf 900812294652502150) (lf 3539325) (lf 1125993373518610458) (lf 900812294652502150)) (node (lf 11611234469) (lf 8855364980474223640600) (lf 11611234469) (lf 11611234469)) (node (lf 14027432077) (lf 9150666026733141884986) (lf 14027432077) (lf 14027432077)) (node (lf 16040943819) (lf 7748371176069194350600) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849072140) (lf 963859941058854942) (lf 9224281854147646013476) (lf 82209907429036952849072140)) (node (lf 29140480991253) (lf 7600878300367170224158) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605361377491) (lf 131949852065904) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440148023) (lf 8781325797102559870990) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 119307280507029) (lf 1116992774085738550) (lf 1126008766681628722) (lf 119307280507029)) (node (lf 32439015923739) (lf 981877086065737768) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901719) (lf 1157536164975558678) (lf 8120901719) (lf 8120901719)) (node (lf 3482023) (lf 9002686729286012026900) (lf 3482023) (lf 3482023))) (node (node (lf 161631296618535) (lf 6715398548333900709904) (lf 161631296618535) (lf 161631296618535)) (node (lf 14228750536) (lf 1080959576402952238) (lf 14228750536) (lf 14228750536)) (node (lf 6376054863) (lf 141303619682354) (lf 6376054863) (lf 6376054863)) (node (lf 3211591) (lf 7453232285785140805654) (lf 3211591) (lf 3211591)))) (node (node (node (lf 95117487743115) (lf 837759150552727568) (lf 111057654333466) (lf 95117487743115)) (node (lf 61026049777679) (lf 7895918118056491204636) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967755) (lf 9150566955237920948296) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 765686710423339016) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 417819) (lf 1080956280485314600) (lf 945847186716246054) (lf 417819)) (node (lf 1098979476296204436) (lf 8855392005370522796062) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510330785941) (lf 141296371826696) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943320) (lf 6272631653468280750094) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127663781805736280084) (lf 1117002669690388552) (lf 1108019656671526962) (lf 85837127663781805736280084)) (node (lf 4094074925) (lf 8855364991469339918380) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 141300800765978) (lf 14564270233) (lf 14564270233)) (node (lf 3375385) (lf 738671709728833556) (lf 3375385) (lf 3375385))) (node (node (lf 26940786663461) (lf 8855337954478412857360) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393151111) (lf 9150422830154240180278) (lf 118211393151111) (lf 118211393151111)) (node (lf 761945) (lf 1157562556744679498) (lf 761945) (lf 761945)) (node (lf 3457357) (lf 945838390623223830) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 11208302727) (lf 3490145) (lf 9224443976037650251798) (lf 11208302727)) (node (lf 828759099802173576) (lf 702645113209454616) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1663051) (lf 963870384271835190) (lf 1663051) (lf 1663051)) (node (lf 1925283) (lf 5534662808028219293704) (lf 1925283) (lf 1925283))) (node (node (lf 1216014783430770703) (lf 1080953530968047640) (lf 7305658340891777351716) (lf 1216014783430770703)) (node (lf 8781505959783715618958) (lf 918820094346887196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092016033906830) (lf 9150566958536455831630) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194289) (lf 9002677717688710758412) (lf 16175194289) (lf 16175194289))) (node (node (lf 47830836387863) (lf 918829992434565166) (lf 9224443984833743274022) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 7896026211044618059816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1157515273717448718) (lf 65426780905495) (lf 65426780905495)) (node (lf 138004951548122) (lf 909805195020877838) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 122606218043535) (lf 1117012565295038554) (lf 1099009158747635816) (lf 122606218043535)) (node (lf 8523341855) (lf 8855274920576303972398) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 1157518573862993958) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260711) (lf 7748542319452104507412) (lf 3260711) (lf 3260711)))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 91266444738586) (lf 92918464454791)) (node (lf 8633913990596238000266) (lf 7895990173451506008088) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495245659191222346) (lf 8043708259921224646714) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 8121032777) (lf 7453160220494521352200) (lf 8121032777) (lf 8121032777))) (node (node (lf 7600842271574581174406) (lf 1116982328255512604) (lf 90166933209124) (lf 7600842271574581174406)) (node (lf 16174686383) (lf 7822176178857304195102) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 1080981566635507798) (lf 16174948557) (lf 16174948557)) (node (lf 8389566517) (lf 666610813532012558) (lf 8389566517) (lf 8389566517))) (node (node (lf 963870386419859607) (lf 1080962877555081268) (lf 9076743933653255077930) (lf 963870386419859607)) (node (lf 16711622839) (lf 7822347321140702724136) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 1157536164841340948) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056895) (lf 9003083042754686468110) (lf 1056895) (lf 1056895))) (node (node (lf 1351843) (lf 7822122127965194256400) (lf 1351843) (lf 1351843)) (node (lf 1564857) (lf 7896161322331974303790) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 1157540564364312618) (lf 8389369885) (lf 8389369885)) (node (lf 3424565) (lf 1125982378402201622) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13624254603) (lf 3441023) (lf 6979731482) (lf 13624254603)) (node (lf 12684992677) (lf 954846692342661144) (lf 12684992677) (lf 12684992677)) (node (lf 14832738445) (lf 1116994970625966138) (lf 14832738445) (lf 14832738445)) (node (lf 15772246187) (lf 9076536749378697986056) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059465) (lf 89620801896478) (lf 9076743930354720194596) (lf 114908697059465)) (node (lf 64325524299813) (lf 819742002056183838) (lf 64325524299813) (lf 64325524299813)) (node (lf 133055538430163) (lf 630578723279699976) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905775308983) (lf 738668406630465550) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7969822190145161576596) (lf 918836589504331834) (lf 1098989367538040882) (lf 7969822190145161576596)) (node (lf 138001528610987) (lf 1080956278002286632) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385241) (lf 1157559254720086038) (lf 5973385241) (lf 5973385241)) (node (lf 3178761) (lf 747678904554307604) (lf 3178761) (lf 3178761))) (node (node (lf 96218610196615) (lf 8855220860888101011472) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 95665968349230) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 1157536168196784198) (lf 6375989279) (lf 6375989279)) (node (lf 3375433) (lf 9002758787979561713686) (lf 3375433) (lf 3375433)))) (node (node (node (lf 112711552835723) (lf 89619862355984) (lf 115455700910106) (lf 112711552835723)) (node (lf 97318524477583) (lf 756690507761254428) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 1080973870188331080) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058031) (lf 1071931485487251464) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004497941) (lf 783720904101576748) (lf 1107976775717503014) (lf 29139004497941)) (node (lf 31339772796967) (lf 981871588641816606) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443449557) (lf 1157562552315494408) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955257345633878072) (lf 8781388847497343172622) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121508719730837) (lf 963882481382768716) (lf 9224281872839343685702) (lf 121508719730837)) (node (lf 8389107757) (lf 963864886579478572) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978131) (lf 141303619682330) (lf 67626206978131) (lf 67626206978131)) (node (lf 3490073) (lf 747678908983590932) (lf 3490073) (lf 3490073))) (node (node (lf 57727649128487) (lf 918813497277120528) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035945575462789254) (lf 9150485880549023481910) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 106390194915959185433296928) (lf 1098993768604794962) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457359) (lf 1107967979624480790) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 13355835527) (lf 3244399) (lf 765702099425329178) (lf 13355835527)) (node (lf 1342104577880981547) (lf 7822131139562495524888) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181425459003467) (lf 9150666024534118629430) (lf 181425459003467) (lf 181425459003467)) (node (lf 860197) (lf 639585920856735752) (lf 860197) (lf 860197))) (node (node (lf 96217938927759) (lf 756694358065217564) (lf 9002758795676143108132) (lf 96217938927759)) (node (lf 3288719401) (lf 927827293467426844) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 1080977168588996686) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 747674507313201164) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 981880387217866798) (lf 945849385739501610) (lf 5838921751)) (node (lf 3825655849) (lf 819747499614322728) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415315) (lf 1157533965415399438) (lf 135804250415315) (lf 135804250415315)) (node (lf 1130536563082215610) (lf 1098956382189010958) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 999887088878010510) (lf 131952335110256) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12819292335) (lf 7600959373956556062766) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967399051466) (lf 1157533967026012198) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3522857) (lf 9224470996535902896148) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110512261111943) (lf 3187075) (lf 1125991174495322138) (lf 110512261111943)) (node (lf 33538124898341) (lf 7896026202248525037592) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027432139) (lf 927843786276061242) (lf 14027432139) (lf 14027432139)) (node (lf 66528037642281) (lf 9224047651573859532808) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175854093) (lf 774708756708950046) (lf 1125990074983792676) (lf 26939175854093)) (node (lf 11879653521) (lf 774706005648179230) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 9150666044325327929434) (lf 16174948497) (lf 16174948497)) (node (lf 136355885498580) (lf 6051207674188580175886) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1253401) (lf 837769597188259894) (lf 1125993373519118378) (lf 1253401)) (node (lf 12416524441) (lf 927833890537193512) (lf 12416524441) (lf 12416524441)) (node (lf 8191327264458147414166) (lf 1157555956050935828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105593) (lf 9224480000436622770190) (lf 2105593) (lf 2105593))) (node (node (lf 29140078370853) (lf 7379409277394614468624) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 9150548926545760272430) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 1157560355573907498) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 7305649325995941199894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 909820592747806859) (lf 734170311808974864) (lf 137447141163034) (lf 909820592747806859)) (node (lf 1433647) (lf 1080947481909264408) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 9150512912042392404040) (lf 61028197556295) (lf 61028197556295)) (node (lf 16108044460) (lf 7453232278088559411208) (lf 16108044460) (lf 16108044460))) (node (node (lf 7674638256168252833928) (lf 819747502097350696) (lf 1125990074984235044) (lf 7674638256168252833928)) (node (lf 93091568025198314593222676) (lf 837756400565698590) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486623764) (lf 141296371187720) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1117028513516142774) (lf 891790796242763790) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 50029859676187) (lf 981886984287633466) (lf 1108000964973576242) (lf 50029859676187)) (node (lf 1126004373065261226) (lf 7895990184446622285868) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564384981) (lf 1157562553255018518) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 81370839990292) (lf 3244303) (lf 3244303))) (node (node (lf 100617059360903) (lf 7896026197850478526480) (lf 100617059360903) (lf 100617059360903)) (node (lf 179226167328839) (lf 8855364995867386429492) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967070879) (lf 1157559257941311558) (lf 14967070879) (lf 14967070879)) (node (lf 3490121) (lf 7453250300183650320406) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552966797) (lf 756694357796782104) (lf 1126015363751493658) (lf 112711552966797)) (node (lf 96218744414351) (lf 7895990175650529263644) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491851) (lf 954875279644983372) (lf 131406606491851) (lf 131406606491851)) (node (lf 1080995317913796814) (lf 1098953083654569992) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 99516339658901) (lf 900814494413422636) (lf 9076689888258703278118) (lf 99516339658901)) (node (lf 65424633258023) (lf 86869875327006) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832803989) (lf 141296639623180) (lf 14832803989) (lf 14832803989)) (node (lf 136905641107641) (lf 7305658328797149446158) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8117414157133615890572) (lf 981897979403911246) (lf 1098987168515031110) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 810743598760230958) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 141304022384666) (lf 67626072694859) (lf 67626072694859)) (node (lf 3440925) (lf 765693303869227028) (lf 3440925) (lf 3440925))) (node (node (lf 89462576903014139050622984) (lf 954842294296150032) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 48933166964745) (lf 7822347328837284118582) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105567) (lf 141303216980072) (lf 2105567) (lf 2105567)) (node (lf 3424597) (lf 7748542320551616135190) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 945846087204503578) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 6715371531134182948888) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221707) (lf 100064014860342) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911015) (lf 666607518621007880) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 819744752848519196) (lf 765702103586127908) (lf 113810124955787)) (node (lf 3288702993) (lf 963856090486456348) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 8855401042256591503444) (lf 7583965257) (lf 7583965257)) (node (lf 16846315731) (lf 909804095509250060) (lf 16846315731) (lf 16846315731))) (node (node (lf 118208171548823) (lf 819754099167117364) (lf 1107978974740758570) (lf 118208171548823)) (node (lf 3825639449) (lf 8855274917277769089064) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415255) (lf 1157559254183215118) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020102025499227422780) (lf 7748542316153569624078) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270367) (lf 5829855753602429288464) (lf 270367) (lf 270367)) (node (lf 516157) (lf 900815591442022446) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 1157555957258895398) (lf 6241869909) (lf 6241869909)) (node (lf 3326251) (lf 82466727739414) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 945849385739436058) (lf 110512261243017)) (node (lf 97318390292645) (lf 7896107267041817853976) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738507) (lf 963872583295090746) (lf 14832738507) (lf 14832738507)) (node (lf 2056427) (lf 74773770223624) (lf 2056427) (lf 2056427))) (node (node (lf 44531361882121) (lf 837759151492251678) (lf 9002902910864219226148) (lf 44531361882121)) (node (lf 1378133375436881971) (lf 7822203200455068467230) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1522266157846528083) (lf 1117012562812010586) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136355885252788) (lf 7305586271203111387150) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 84628054252200188107210760) (lf 954863187500105782) (lf 108858631045170) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 8855401018067335692328) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 141297310711830) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 6272568606372032331796) (lf 3318163) (lf 3318163))) (node (node (lf 98967322140834) (lf 8855148803294062952464) (lf 98967322140834) (lf 98967322140834)) (node (lf 2105521) (lf 9150566940944269787182) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 115459526115378) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 9002749780780306956310) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42334217707533) (lf 774708755769425936) (lf 1098987168514752538) (lf 42334217707533)) (node (lf 25841409253391) (lf 6715326497336932417564) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 8855401035659521736776) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999))) (node (node (lf 679957) (lf 927833893154439208) (lf 9224471005331995918372) (lf 679957)) (node (lf 134702322458773) (lf 8043708244528061857822) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771155) (lf 141296371384328) (lf 134704738771155) (lf 134704738771155)) (node (lf 1112522164304265398) (lf 1098956382188814350) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286173) (lf 102265521160250) (lf 135247849914418) (lf 1286173)) (node (lf 4094124085) (lf 9150485875051465343020) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 10804936730) (lf 14564368585) (lf 14564368585)) (node (lf 3440913) (lf 738671706104954900) (lf 3440913) (lf 3440913))) (node (node (lf 8486285992611741450374) (lf 7600896307069098344464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 98964503232564) (lf 127008023060679) (lf 127008023060679)) (node (lf 1004422578034032798) (lf 141300801011786) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244363) (lf 9076563778673043652630) (lf 3244363) (lf 3244363)))) (node (node (node (lf 918828892453707914) (lf 819744752580083736) (lf 137447141605402) (lf 918828892453707914)) (node (lf 105015105872015) (lf 7822239228152575868956) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 112158642765900) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080995317645164718) (lf 6272532573176966791180) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 98966516727957) (lf 963864889196724268) (lf 9002920926362240368678) (lf 98966516727957)) (node (lf 93696104730989123407757334) (lf 7895990182247599030312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587159) (lf 141296640262156) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315055288) (lf 9002758783581515202574) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 52228882882575) (lf 963886879429279828) (lf 8781596046065551425610) (lf 52228882882575)) (node (lf 1564735) (lf 7600878309163263246382) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 1157540563961659428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3359007) (lf 909808493555761172) (lf 3359007) (lf 3359007))) (node (node (lf 101716168335525) (lf 1080943083862753296) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877768) (lf 927841587252805686) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777873) (lf 1157559260625666158) (lf 1777873) (lf 1777873)) (node (lf 3424599) (lf 9224281846451064619030) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 10872766598) (lf 3408225) (lf 1107967979624923158) (lf 10872766598)) (node (lf 828759099802173604) (lf 6715317487938654404632) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027399305) (lf 8855401025763917086774) (lf 14027399305) (lf 14027399305)) (node (lf 1990887) (lf 1157562559697469558) (lf 1990887) (lf 1990887))) (node (node (lf 43433863553039) (lf 954852741401444376) (lf 1126035154961088538) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 7896107269240841109532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 963883578277150798) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279995991730552880) (lf 9002650696090946486284) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1237015) (lf 819750800632234030) (lf 1071947978162110502) (lf 1237015)) (node (lf 1107989974287311014) (lf 783718702595293224) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 47834326425623) (lf 1157507577135939598) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727731871803) (lf 9002776797980024717326) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550798350) (lf 1117010366271782998) (lf 1098993765584797778) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 819750798014988334) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 1125990077601628196) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 1107966880112853012) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926082057) (lf 3539313) (lf 91262820859930) (lf 40134926082057)) (node (lf 102816082649227) (lf 6715398552731947221016) (lf 102816082649227) (lf 102816082649227)) (node (lf 1053962173263995018) (lf 900822188511789114) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 8121098345) (lf 6124994647185017716744) (lf 8121098345) (lf 8121098345))) (node (node (lf 7600770206283894702214) (lf 954852741669879836) (lf 891802890870865956) (lf 7600770206283894702214)) (node (lf 11879702701) (lf 85770363699228) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 981902374833176662) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 8781596011980690964492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782145159) (lf 954862087988478004) (lf 9076707904856236048426) (lf 118209782145159)) (node (lf 12416639157) (lf 9150485872852442087464) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 88520618557460) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711704186097745982) (lf 9224317870850037137422) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319069) (lf 5829873768000938803216) (lf 1319069) (lf 1319069)) (node (lf 1056825) (lf 9150512897748741242926) (lf 1056825) (lf 1056825)) (node (lf 6241820701) (lf 141298653085738) (lf 6241820701) (lf 6241820701)) (node (lf 3227955) (lf 1071939182068449302) (lf 3227955) (lf 3227955)))) (node (node (node (lf 900812294652559497) (lf 3359103) (lf 108856349179930) (lf 900812294652559497)) (node (lf 11611234445) (lf 927825094444171288) (lf 11611234445) (lf 11611234445)) (node (lf 1810637) (lf 1080966173472718906) (lf 1810637) (lf 1810637)) (node (lf 16040943787) (lf 738665112659066888) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429036952849072136) (lf 981874339568369694) (lf 945846088681275428) (lf 82209907429036952849072136)) (node (lf 64324987412517) (lf 7822239229252087496734) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954121427) (lf 136347898577016) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69826975031351) (lf 9002686725987477143566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119309428007063) (lf 100066497888310) (lf 945866977925742642) (lf 119309428007063)) (node (lf 67623924949035) (lf 981877086199955496) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401625) (lf 1157540563022135318) (lf 5973401625) (lf 5973401625)) (node (lf 3514795) (lf 9076473705580984451092) (lf 3514795) (lf 3514795))) (node (node (lf 161631833489447) (lf 7600842263873569800208) (lf 161631833489447) (lf 161631833489447)) (node (lf 1671368) (lf 1080959576537169966) (lf 1671368) (lf 1671368)) (node (lf 8523604055) (lf 141303753916466) (lf 8523604055) (lf 8523604055)) (node (lf 3227975) (lf 7748380190965030502422) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112709673787531) (lf 900809545336029200) (lf 1098989367538040858) (lf 112709673787531)) (node (lf 91277957943850287122137102) (lf 711654511353249820) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 981894678251782216) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648379043718479918) (lf 9224137723566407106568) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 679963) (lf 1116985077504344104) (lf 91266444836902) (lf 679963)) (node (lf 1098981675319459988) (lf 954849990743326750) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16443416787) (lf 1157555955245629448) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950943288) (lf 738668407570071566) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280076) (lf 109962102538312) (lf 1126034055449444402) (lf 85837127663781805736280076)) (node (lf 4094074909) (lf 927836089560449068) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 141301337702426) (lf 16711884953) (lf 16711884953)) (node (lf 3408153) (lf 9076536755975767752724) (lf 3408153) (lf 3408153))) (node (node (lf 31338833174565) (lf 9150485859658302554128) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575865450695) (lf 837769594571014198) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 761937) (lf 115459526295634) (lf 761937) (lf 761937)) (node (lf 3490125) (lf 82470351814678) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 13355786375) (lf 3514795) (lf 9076897045045469675542) (lf 13355786375)) (node (lf 828759099802157192) (lf 6198817661073102192664) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 50033081294923) (lf 8855419040162426601526) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990819) (lf 639585915622244360) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365067) (lf 89620399226904) (lf 7748380198661611896868) (lf 87420906365067)) (node (lf 8781505959233624260750) (lf 7822347314543632957468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 981897976786665550) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 675616913275142156) (lf 16174948529) (lf 16174948529))) (node (node (lf 47832447000599) (lf 927837191689322542) (lf 9076897053841562697766) (lf 47832447000599)) (node (lf 1107989974220062870) (lf 8855256902879259574312) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038939215151126) (lf 1157516373229092878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138004951548090) (lf 945833992576712718) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 122608365592727) (lf 119857707188314) (lf 9224480053213180903534) (lf 122608365592727)) (node (lf 12819325111) (lf 9150422825756193669166) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 91262820859937) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309863) (lf 945837292588253204) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 1071947978161569818) (lf 110510650499207)) (node (lf 8633913991695749628042) (lf 8855220865286147522584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249052440094493458444) (lf 8855364999165921312826) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8121032745) (lf 675614717875765256) (lf 8121032745) (lf 8121032745))) (node (node (lf 7600842271574514024582) (lf 89620667662364) (lf 1071946878650040356) (lf 7600842271574514024582)) (node (lf 11879686313) (lf 7895963155152276619294) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 1080981566769725526) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 7453151216593801478158) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386017198214) (lf 1116991674574110772) (lf 9224317886243199926314) (lf 963870386017198214)) (node (lf 12416622761) (lf 7896134297435675148328) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068439) (lf 945844442366623764) (lf 135804653068439) (lf 135804653068439)) (node (lf 1056893) (lf 9076870019049658892302) (lf 1056893) (lf 1056893))) (node (node (lf 1368227) (lf 7895909104260166680592) (lf 1368227) (lf 1368227)) (node (lf 1564849) (lf 954858786836348974) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 141298653528106) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 6125057705276382412822) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11476787339) (lf 3473791) (lf 130849266090010) (lf 11476787339)) (node (lf 11611185293) (lf 8855401009271242670104) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 102263038115898) (lf 1695823) (lf 1695823)) (node (lf 15772262573) (lf 9224110701968642834440) (lf 15772262573) (lf 15772262573))) (node (node (lf 7674566190327676371080) (lf 774711505823563816) (lf 9224317882944665042980) (lf 7674566190327676371080)) (node (lf 64324987297813) (lf 7896044219945569435678) (lf 64324987297813) (lf 64324987297813)) (node (lf 133055538446547) (lf 1157502079175065608) (lf 133055538446547) (lf 133055538446547)) (node (lf 135805995245751) (lf 747675606019424270) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7969822190145161576584) (lf 927843788759089210) (lf 1126010965704917042) (lf 7969822190145161576584)) (node (lf 104466222637226) (lf 1116985074887098408) (lf 104466222637226) (lf 104466222637226)) (node (lf 8120901705) (lf 1107967979624341526) (lf 8120901705) (lf 8120901705)) (node (lf 3178765) (lf 81367216111636) (lf 3178765) (lf 3178765))) (node (node (lf 127005338443943) (lf 783705508455759888) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 819754096684089396) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 1157540566243360838) (lf 8523603999) (lf 8523603999)) (node (lf 3408201) (lf 9076545764274534137878) (lf 3408201) (lf 3408201)))) (node (node (node (lf 95118293082253) (lf 89619862372368) (lf 1071972167417741338) (lf 95118293082253)) (node (lf 131403519221927) (lf 7895981168451274506268) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439695047) (lf 1117002667073142856) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191861423) (lf 1098953083654127624) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46731190542357) (lf 810742501865848876) (lf 7748524314949199642662) (lf 46731190542357)) (node (lf 34638307680295) (lf 1080950780309930014) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368533) (lf 1157503178955145228) (lf 14564368533) (lf 14564368533)) (node (lf 136905775554777) (lf 9002749776382260445198) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 990879889489035404) (lf 981896879892283468) (lf 945864780378947654) (lf 990879889489035404)) (node (lf 8389107741) (lf 1080958477025542188) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978123) (lf 141303753916442) (lf 67626206978123) (lf 67626206978123)) (node (lf 3522841) (lf 8781397857995132813332) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241161) (lf 7822347307946563190800) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575865442438) (lf 900819989354315830) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1827037) (lf 1157559258746617938) (lf 1827037) (lf 1827037)) (node (lf 3227987) (lf 1125982378402398230) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 11208417415) (lf 3285391) (lf 90163309215770) (lf 11208417415)) (node (lf 163830319906859) (lf 7895918115857467949080) (lf 163830319906859) (lf 163830319906859)) (node (lf 181425459019851) (lf 1080963974449463350) (lf 181425459019851) (lf 181425459019851)) (node (lf 958501) (lf 6051198663690790535176) (lf 958501) (lf 958501))) (node (node (lf 113810124972175) (lf 774708756574732316) (lf 9076545771971115532324) (lf 113810124972175)) (node (lf 3288719377) (lf 927827293601644572) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 1080977168723214414) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 9002758782482003574796) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 1080959579020197934) (lf 93465468092458) (lf 47832447049751)) (node (lf 3825655833) (lf 7379535391378320605224) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 1157536164438687758) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227619420) (lf 1107963581577969678) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 999903581619609750) (lf 136350381604984) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819292319) (lf 8855337970971087274030) (lf 12819292319) (lf 12819292319)) (node (lf 1126020867820241098) (lf 1157536166049300518) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195179) (lf 738672804676976662) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 93461844148250) (lf 92919001391241)) (node (lf 24741897609229) (lf 8855256894083166552088) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738507) (lf 8043744288718243676218) (lf 14832738507) (lf 14832738507)) (node (lf 62129453998121) (lf 738665108095582216) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898509) (lf 783715955963707422) (lf 7453376408669798318116) (lf 44531361898509)) (node (lf 16174686377) (lf 774706005782396958) (lf 16174686377) (lf 16174686377)) (node (lf 8855378520966094717072) (lf 1080983765658763354) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136355885498548) (lf 6124994650483552600078) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 13745439023113) (lf 900819991971561526) (lf 9224443987032766529578) (lf 13745439023113)) (node (lf 16711622825) (lf 927833890671411240) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571222) (lf 1157559254585868308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105585) (lf 675621309711040532) (lf 2105585) (lf 2105585))) (node (node (lf 3557105701) (lf 7822131135164449013776) (lf 3557105701) (lf 3557105701)) (node (lf 2105533) (lf 963865986091106350) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 1157562554597195818) (lf 14832803997) (lf 14832803997)) (node (lf 3375425) (lf 7453223278585886048278) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155085) (lf 734172510832263184) (lf 909835981346619418) (lf 1155085)) (node (lf 26941189349415) (lf 1116976278928293912) (lf 26941189349415) (lf 26941189349415)) (node (lf 43435743043599) (lf 927851482857455688) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957100478636) (lf 7748380183268449107976) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 188437) (lf 837761900606865448) (lf 9003083054849314373668) (lf 188437)) (node (lf 101716973625493) (lf 9150485867354883948574) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879316) (lf 738665108095639560) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1117028513516011702) (lf 909805195020681230) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50031738724379) (lf 1080966176089964602) (lf 1126015363751493682) (lf 50031738724379)) (node (lf 137451571470506) (lf 783720901484331052) (lf 137451571470506) (lf 137451571470506)) (node (lf 14564384969) (lf 141298250317850) (lf 14564384969) (lf 14564384969)) (node (lf 3293455) (lf 1098959680723697684) (lf 3293455) (lf 3293455))) (node (node (lf 127005875364007) (lf 9150404794865009737744) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393167559) (lf 927840487741177908) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038159) (lf 1157560357452955718) (lf 14967038159) (lf 14967038159)) (node (lf 3539273) (lf 7748398205363540017174) (lf 3539273) (lf 3539273)))) (node (node (node (lf 774704907479523466) (lf 774708756306296856) (lf 130849266532378) (lf 774704907479523466)) (node (lf 131403384971431) (lf 8855220867485170778140) (lf 131403384971431) (lf 131403384971431)) (node (lf 122609439694991) (lf 981896877409255500) (lf 122609439694991) (lf 122609439694991)) (node (lf 1080995317913796782) (lf 1107960283043528712) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108525703317) (lf 918828892922937388) (lf 7748542329347709157414) (lf 117108525703317)) (node (lf 65424633258007) (lf 7379481348182792060968) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416725) (lf 738678858970333196) (lf 16443416725) (lf 16443416725)) (node (lf 1153058410315284696) (lf 7453232281387094294542) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1302559) (lf 1080977171206242382) (lf 9076870049835984470086) (lf 1302559)) (node (lf 12685058221) (lf 810743598894448686) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 141298250432548) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473693) (lf 9002776801278559600660) (lf 3473693) (lf 3473693))) (node (node (lf 89464347826477860678582280) (lf 963849493416689680) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259986953) (lf 7896134305132256542774) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 141303619682408) (lf 1810649) (lf 1810649)) (node (lf 3490133) (lf 909809595080851478) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1122313) (lf 3441009) (lf 90166933094426) (lf 1122313)) (node (lf 96218878664843) (lf 7895963151853741735960) (lf 96218878664843) (lf 96218878664843)) (node (lf 129206375243915) (lf 8043681238323460374586) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577781959) (lf 9002677715489687502856) (lf 16577781959) (lf 16577781959))) (node (node (lf 113811198697611) (lf 837759151358033948) (lf 8781415881189735350308) (lf 113811198697611)) (node (lf 7583703085) (lf 963856090620674076) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 963886876812034132) (lf 5436416017) (lf 5436416017)) (node (lf 1126035163149394130) (lf 945832893065084940) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 100615582834823) (lf 837768497676632116) (lf 7748524317148222898218) (lf 100615582834823)) (node (lf 8120639541) (lf 9150422822457658785832) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631495) (lf 1157560353694859278) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020102025498824769596) (lf 8781559984283183562766) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270365) (lf 6420151563962208682000) (lf 270365) (lf 270365)) (node (lf 516153) (lf 7822347324439237607470) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 1157559255793827878) (lf 6241869901) (lf 6241869901)) (node (lf 3391789) (lf 891795194289274902) (lf 3391789) (lf 3391789)))) (node (node (node (lf 756688309946753158) (lf 3441021) (lf 93465468026906) (lf 756688309946753158)) (node (lf 11879686315) (lf 900803496814116888) (lf 11879686315) (lf 11879686315)) (node (lf 13758980237) (lf 8855419042361449857082) (lf 13758980237) (lf 13758980237)) (node (lf 1925323) (lf 6125057697579801018376) (lf 1925323) (lf 1925323))) (node (node (lf 44533509398537) (lf 900809546275553310) (lf 7748542328248197529636) (lf 44533509398537)) (node (lf 1482805) (lf 8043564129339985739806) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 119855224160346) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 7453160223793056235534) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107194376) (lf 963870386754863158) (lf 1071965570347876402) (lf 84628054252200188107194376)) (node (lf 34638576115755) (lf 963862687556223016) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 1157516373765963798) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 675621311321653268) (lf 3350935) (lf 3350935))) (node (node (lf 98967590576290) (lf 711647914417700880) (lf 98967590576290) (lf 98967590576290)) (node (lf 2105505) (lf 981880384600621102) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 141301337702450) (lf 6376087631) (lf 6376087631)) (node (lf 3506497) (lf 9076536757075279380502) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42334217805837) (lf 783715955024183312) (lf 1107994367903711258) (lf 42334217805837)) (node (lf 61026049810471) (lf 7379409283991684235292) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 963880279742267464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 9076545756577952743432) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 221207) (lf 954855490918711336) (lf 765703203097755686) (lf 221207)) (node (lf 846777897163456660) (lf 8855364983772758523934) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307530389) (lf 1157533965012746248) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 1107963581577773070) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 927851485340483656) (lf 137447141605426) (lf 15944730714125)) (node (lf 4094124077) (lf 7822347323339725979692) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 8657453082) (lf 16711885013) (lf 16711885013)) (node (lf 3457297) (lf 7305649324896429572116) (lf 3457297) (lf 3457297))) (node (node (lf 8486322021408760414342) (lf 7896044212248988041232) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497927) (lf 7896044233139708969014) (lf 118210990497927) (lf 118210990497927)) (node (lf 778333) (lf 1157555959674814538) (lf 778333) (lf 778333)) (node (lf 3293515) (lf 9224137731262988501014) (lf 3293515) (lf 3293515)))) (node (node (node (lf 918828892453732493) (lf 837759151089598488) (lf 1099009158747635738) (lf 918828892453732493)) (node (lf 131404458746023) (lf 7896026204447548293148) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 7896161339924160348238) (lf 131405532684431) (lf 131405532684431)) (node (lf 1076488969238724782) (lf 639588116256112652) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 116558702772373) (lf 1080958479508570156) (lf 9224281855247157641254) (lf 116558702772373)) (node (lf 101717107859607) (lf 8043564134837543878696) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1157555955514064908) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410180837560) (lf 9224119712466432475150) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 52231030431759) (lf 981901277938794580) (lf 9076743951245441122378) (lf 52231030431759)) (node (lf 4228341815) (lf 7822239238048180518958) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357895706) (lf 141298250874916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408159) (lf 945837291111596052) (lf 3408159) (lf 3408159))) (node (node (lf 92919941079177) (lf 1116971880881782800) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101532535098593320968) (lf 7896161326730020814902) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2105561) (lf 1157560360137310318) (lf 2105561) (lf 2105561)) (node (lf 3359067) (lf 9076743922658138800150) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p35665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeec0a6800b02a14b060278006a57f17ec1df83b702e54af66d98d01077a0edc6c18253046e2d6a95dc3b707621ce41a952b99bb2115470044bd897a20d639b863b0ca51fbe2c8870c8f33186433a47878e6e190c33a86070e1d1d3630d83ee805300a43c388350e991cee1de83b10036005414244bda56a1cdc6d88ddf0ca6196c302860b0c7a08c470082170f321cec3f784bd1a6a03646b544bd8e6a0f2c26884e91bd6038c2ba84bd1a9613ec3698dff0a0a374c95bc01907dd4ad639b86410ca54ace2d98172a5630e4c0cc52afa4d61eea956d26902d12b165628087157149ce2fa9272a5570ec42fa8198a53f155c94f52a9849e06ea953c55507914a8e2f692a30e494a962f692172547211c40252a181f605c294fc4a507ae102a94ec2a90396083294dc3752533069c0b85297872a49b294ad27f0b2146561dc83ad23292846043808514214a4e34a8610a523157427c5277894a174c94592770c061064947c55d07954a3634c8308a51716bc2d883caa513106424252878c8e19da942ca13010628a2941c7b907514a0608b8a30a4ef129493b8602a4ff1324265869d0b2949f62b083c8a4b7496c1d4527b835a06bc102401d8dae007436a869b000e0f7c29a52798d261b520cac1a5032949de2018484a4eb0f6c0035273890a122c32286768daf1b5c30386da9ee70bcc7b952718d321b4a937c749102149b60e58304a4d71d0c41652698bda1dcc41e8806a4cf48d40b152658b6e498e2dc83caa4c310ec242525f834e16e403a8172a4bb20f43f9480d8e8e20342f647e78be212123d1c5a9047610c43d1880f0fcd496e3db88479092211a92cc4190b21431686785772189495e106801b081549562b186fca4a718f432c4cf7855e0ddc0dc8cf919ee0f02928c2af06ee06e41294d879b0e36241e0524f835248bc2ff83c0a49b06e4107524b82d20b543ba9249905e1eb2923c6990c2149161e18102a487192c308524183720ddc170523f8ac248da91ec4f705c148ee0d28192a47318f430852378aca0f2291ac77907521d1c3df4da59b4e36941e04d8b9b1636341e05233871e0d3a918c1ad05ae07f40de51c58826471410c522f8352053a3a9c753106e1f6a00ec6210c3e0074003522d88721092915c61b0c2148561b79214a453191c9124755811a1e2c4148754a44f193421447298c9210a2281c72d0b8e1ca227ec50309fa17b2912c6190c21488e30c86dca4431494267521f889601e290ec61b21a1486e3aa873b0f16071290cc72d0b961ca290bc72d0e51485639785ad075205a43dc9213907a1dca908c4e90999483e42487fa8fd321243f4520da38a1052905c04d087601e2904c2dd037d481e39b8c9b0cc23252688c25f04ca3442902c601077e0ef403980d0962f1cdc39a8b1f162e18cc58e519d8d3646728f5d1eb07a1480e12e821aa4031b1431c83d2a3ff102c1e44cab800e002410647cb8e6e1cd4655479d8f96086c39fc73f0f3947f63098dee8e7b1cf420b51fb882e47e68e2821aa3ef46ec1e851f58e7e1e428f8c79107aa1cfc3e5519ba33635840738dbea3df20dc3a94d578a4e006409947398762355c3218737076e47c41d88d570c861cdc1db873923dd47ce0e291eb8f92200c3c747399aae190c39b873919bb106432947398e720ec46ab86430c0217ec2fa83b70b221a74387834f0362184430d8485009e33728d7c0e51ac533768d891d4982b1cdc39a86370c723052655c6370c7232aa39ccd570c861cdc1db83b123d636fc34e870d0e1e15ac2c6834f0362184430d8dc10e72477c33d47399b7236ec0d886010bea113c242804f082e1f6c39c87c507a20fdc8d78cdca3e319d433d86070e1e477c1a751ef8e221c341a7860723be19da3eec8290fb9355e31e8d570e221c3434a869d076e0ec41a791eda3da37bc8ee86171af947b607491eb81ce35828f4cdbb0aee35828f3c2530ca9477639b91dca3cb189c60c51e3881647860058006a3bf087432a51dd848a19526abcd570c7a17ec2fa91d90b21476e12f8216a3b31cdc21c8652a33703a48cd51d784ca07228eac0e101ca34f28e7cdff08aa375a8cec73507760ec436986d50a520c126abc63d0d3a1c3c2c6919d0e6e355c32a82451aee473c30b8dc49aaf18f434e858d0e1e355c8ce51d38362001c11081bea3a30bcc6a951cf8e6a0eec1db86b7102e0b7a6abc7370bf60efc1dd83b7239e1cdc39a83bb076e195412282df0d6e03946ab86171ad91d3e41a874ea39f205c32a8245048e0b840b984e90205205e39a84eb0d691ea640b87a8a38f00bc069519d867a15ac39b919d1b62471c32951cd8196002402480a8a38f377c39b842b082a1cf63ef873d0f3608648dac2310ca9467639b8653067a471c2b5842b233a1e6c39e87df082a1cd46ee86132369472e3638bcaa3931b1464c51c78e6a36bc30991b31b6547163cd91c390061f7a8e0c015000d46fe22a91bd882e0f548ddd1ab0fb546e639a85250da546de29383eea36b37848d9c4e70d6946c60088006a35f002400351ad8092001a8d5c8370f8946a64148798a34f149c26751a584be46740e491a38f2e468641b8788a33f1cdc13b8676a33b097c10d519b81ca359a8ccc0e901c236641818d46a32f0ef41d89195835e06c41425193893a0a8c31b8686a3230ef41dd81cb040d) (ReplayFast.packedGroup 6 0x4b1e07d86b4a57b0ef41dd83b70762003400b924ea5431cdc39a8cc314aa2d346368639004e33928e8cdc723a2368292bc4f70795492e3628d52a47b0d4c117519f86061b5a665c3bb076e48f416f4cab8042339263dc0eb02e131e600880d298a318041df83bd00fe01f402480d29853067c9254c1b8c8e467a606c6010bfe0ef41dd803524ad2fc600d820c97a718041df83bd00760352595c2f50e72381a55bc30715670bd411d4a8d8e1e37ea4f6c73518f61cdc63c83b70762196c4f68a8d0ca64ad431e925116560d4431a92bd18512a364f687370cb61cd463d8c7d17a631dc3538a41048a194c31e863f156e3812520c7371566196a4f6c7370cb61cd463d8c7d18f21cac2fd83bf076e015c1278c0d003e306c5f88bd306d20c7c63b8df7199618cc31a8c51165600ec01e89ed14820a94250855301921d6c3ae87410e8620ec3b4871f027e16b40758171151931de39b87350d6e182c3294bf180ae1cdc32d824f181a007c60d82470e6a17ec1df83b718ee194c305863d0c7e1ad45f892a1151931de39b865b049e31d61dd83b705c1306e39a8c7b18fa0eec1db86a10d4e1a945e98c7505d203ac07d80f9151a29040cf85ad06de05a42a98325027e304e3b9883d0ecd303639b865b048e093c39a8c7b18f20ef41dd820f165618d4329863d0c7e2adc6fd4bf198fa1cac2fd85f5076e0ec40cf85ad06de1c7c42187470ef2059c1aa85951852055c63b4af38e8a208255bc70118fa17ec2fa83b707620d542ca8c290e0e31da559c3bd076e4ad412949bf8dda0a7e1ff883110461f4a049c1070476042c04987370bea0efc1d8849d093e124c57889fd192e025c0cd40938e6e18042fa83bf077a0ec4579809303362334578829f05460a9455b8ab3137e034c0688065005a001a049c73717e223345788299054a2b0c4df80930122001a579cbf10e6e1cd43958af115e618cc1ff86890fa220bc40f4bf18bea0efc1d88196979f004c0034a3b877a0eec65549db8e921e521fcc1b905d10b4e0368006847708ec39a8c1b0e6e194c96692c70e6e08ec32982d30e6a306c60e872b0bf617d496a80eb13b61a943538c05179e03e407d8439078628ec5418bf1034216b41b783f90e821dcc41d81650e3a16446098579162b15ec6ed43f98e6e306424e873518360c940d0872b0bfe17d43b387cf105604ec1fc86eb020e143435f85371819276e96a80eb05a61cd460d8737183230743958601077e0ef49658a83033e16b41b792d30e3e0e9419183251076210c58a8a3b0e821d1c40e87790d1205a424e84a100ae2fc44ed803d01a94b2e96a80eb0e6e08ec329865505a61cd460d8c190e564b5c376882b105a20cc3a087430e8e20ec40f876d25b628ec0d0813f003e4b2c4ed82a509421a2296dcc1d0e5603dc07a8c05179e169496cc3690e3d4b5e192831f147603d45e752d5a58e1cdc11d86530caa17ec1df83b725aa4b5c541807502e94b5e169873518361cdc60c8c1d0e5617fc1df83bb0b5a0dbc38f92d310760e9419183250e822c5451d881d02a21a2401e849d17e14b5639a8c1b183a17fc2fd86a10d4a13e460252d386de16b4376871f10564b4641e883aa59b152c2a78c0507862fc2965c601077e0ef403980d4a58f1cd496391b38d2e46ca963c73518360b4c60e921f8d4637da8f2c82f107d2fce3a4876e8cfb06e410342d38e6a306c39b91e484771cd460d8737183225242fd83bf077a0eec1db83b10c0a190431d82d304762fcc33e86350c662c545f8820f040e00ec01a81e1051601240b8921e8cfb08ec169863d0c7e1cd4305867d0d6a139c6ee8dfb0bf617d42c78de90aea304a5f9c7350c16190431e82d3047619f435a863f18361cdc60c85fb0bea0ef41db82530cb60f0c2738bf10b1e18cc6098be99bf637742ba8de884771cd460d8c1d0d4608ea3d0cd390dc234ca11dc23b0e6e4b2a11dc23b05a618f4320860b0e6a306c39b8c19183a1cac2fd83bf076e05d454185ad06de1c7c41d8741103a4b1c35a92cd0786196c5f981b909322c5415186350d1108ee169860b0e6a306c60e8bcf0d6e1a9c11d92c685a71cd460d8c1d12921cac07582d303661e845e781bf0d4e0da418f864f05aa2fcc3d685a90e8620fc38f47a185a61e8431e86410e6a306c39b8c19183a0edc1d8835117d24b3c3528c05259a0f0c32d81b9162a18d495e52cd87620edc1a88be90e6a306c39b8c1917e218cc95ecdc11b5e0d1c6fd47a18c161cd416e86b685a703ac31e86410c161cd460d8c1d0e560edc1d892cd179e1adc3538369063e38146d987a10c9e2fcc2d4871f107e1d0c3d682d3068e0d445f447a18f421cdc96447a18c161cd43d084f70d691e8632087a125794b36305873507760edc96686b505c14b3631e863f0c8230742fd85f5076e0ec407d8a8306aa16545f48c1316b7055c3838d748f431cd460d8c1d07760edc35382e1179d08ee96680eb0c7a190402b873518361cdc60c8c1d12920edc1d881b3049e2d6c0df829f06da08ec3d083510e8a2fa43bb92cf0d4a301407c80fb14762a0c0d085ad02d14b3e7028db3068e3712966c7370cfa4b2e12792c98896196a33ec735183630741dd83b705d22f3c3538d831a6e0b146e2467b8cfa181433d52c7876e17ec1df817515063404962cd3702be35b2961c5ff077e)) (q (ReplayFast.packedGroup 6 0x331439585fb0bea351409d93190ece1a843a0883b0e361c042ca8d3d0af632e2211d2db0876108a1f2c7470fed0f7e39b8601077e0ef41f2800f07be325c0698c6d13fa008c0428cd088471cdc2fa83b1077e066c5788001017e29541de83bb24ae4c640868caf2636108c988800f00360f7c10692a0a637000430085f507ca4c442458645084d4c6607587350e6e330c05f8a55064a154c0d08057198a353409d86a50d4e1d9c6518bd90e8203ec3b9930915454c4639b85f507620efc0cd8af1198a1cd466185ff0a6a12fc65186a51ada34740bc8d4ca5b703ac39a8737198602fc52a83250aa6068402b872b0c0217d41df81070016004400c813b0ece1da43a087430fc620249558af1255a17b42e185cd1972325c2428419081a10bc4f652ad8e6e18041de83bf01a627f45edc5f5092e126c64b926113d902fe02b8737198a1cd4661872b0c020efc1de8bdb26224b0c08c800b023e048400892db01d62bc411d86d7195e034c551819d06320e142a285c90d8a27f42d6836f242a4ab405f8ceaa623015c5ed81070e6e2654662873519860efc0039311009601240268cdf01d64aac5518af1033e16b498487750e861fd498b931b263208ec0918caf09ee151426c8ca2a62f1cdc662873519861a943538ca301f22f623d9c7490f654c465ed810700ae1cdc4ca83bf076e0ec4003804b0092013466f92ab15462bc4988931b0476048c65785c9262e4c7a990c2631b394c7e39b8cc506de16b40cf872b076e0ec40b387710ef21d2c3a3877d1086061438d83810e020d54624531b8e6e33141b785ad033e1cac2fd85f5070a4c6c0b387710ef21d2c3a3877d1086061438d85c30e024c762ca8cb8a6371cdc1db83b1262d1ebe42487aea6331cdc1df92ab15e20edc1d88d6d262f054c98ac34f18914c4639b8cc50e6a330c1dd83b70d421a9c1718bd8a5b71cdc662873519864b0c07b92db19461a949884bdb877a0eec1db83b117b6493a988c7350e6e330c08f812104761b5c65786c51c05337e39b8cde97b71cdc4ca873519862f6c003803100660464004930fa5ba2bc496bcd4924d33464919c1791ad147fe2c987010e352f6e1df83bb0bfe053407587370bea0ec4024819b15e22f6c5518cdf80d601a432d4bdb833a012c02b8737198a1cd4661872b076e16b41b793090ee61d043dc8bdb16de337c5a6832305360ea41c28381047648cc6244cdf8e6a1cdc661803d006e31b44fe829d02fd2f6e39b8cc50b5a067402b93090ee61d043ad80490096007c1de83b100ca01b44fe89ed0936032414b8bc7106a0a2a0bfc737198a16b424f872b0a9e067c40385ed0b9232bc3dc875b06de17fc1dd80c9018a007c011817f14aa0ea49178319024608ea5e8c19f02aa170c9348166965320cc52bc80f0ed928fe14c868893d701445e744538e6e1cd430085ff0bea0efc1de83bb08160f1c1e48439089613a406a8453198631c44ff86e316a208344f58a3f19be295c673863b0c3a4b84242867494af1cd430085f50cba4c542418c98947f1cd42fd85f507ee373c6e685911ac615dc65e49eb877a1cd439b8cc30c0217fc2058c71077e03544ff82a503461274075872b0bf617d46e88ce51bd21a241fa8023103a208452b87410e8a03e407b877310162f6c55283690b5a05942c885ed0ae232f2371c63725ad114e30085ff08160f2427483c7089610e48ff87370bea0ef41dd8453090a120c31d865525c2083496e83bb077a4b841068601077e03542ff840b0e6e33946fb86a70dc631b44f58b2917a232ac07c8a3ea5c31cdc30e82810ced1b8e39b83bd076e1b8c30c8677013e028413d8253151706b400346e39bd237442ff85f50a6637e428286e288a718041de83bf0bfe102c1e3844b01aa0f2427487370bea0eec229863b0cea186430e8533041a4b746e88ce51bd237e42828c610dc727e40128b4088a747fc30085ff08160f241de83bf078e112c06a931108721cdc39a83bb261e083c1069313262e31b44f581a3054a114c3318b9d039e072c54584551baa1a9c3708bd10dc6375a545c7370e6a378435386e117a2378c371c1b925c21b52229c73718da12543958dfd1ba6377c34286a70dc6114c4108bd10e8a03ec4058a8b0b5a17b298bc7370c6627f498b83f7262a339a98bc7371baa337c353802317b203e452a531587ee115467053139ba2377422a8df4a6231cdc62b8c9713e618cc6728df700461a9c52480f917ad4c3e30085ff08164b746e88ce51bba37d422a8c57166e00944f9530d824648ba985c6a7063e4b642f286eca6130dbc0b453078e6e12642488c96a5b31a9c96c51ff8c0217fc27b91fea60b1cdc39a86b525c3182c32a52dd8e6e4b7431992e0a5bb1cdc96e8c6ca49b0ef41dd924c995718d465553038e6e1952980d2f910094bfe3b4882f10114bf602492aaa5f71d143af48018e92200208cc5f5077e0ec408c8196a5f321243be52f7800e002420551e5a3ca1fd297ac5790aea3592979c13f182605a2978c3bf07de04ac04e92aaa5df07fc96f52e78e6a4b9a976c2f704754bae39a861f0da94ba639a83bb07620c1418386930c3e4b9e29886d2a5cb1cd4971c60f0d6d4b8631c8b4ca5bf06b40de52dd8c6a2ca296dc73501ee03d435e52d7804a339296ac02319c94b363628caea5971cd466386c51965) (q (ReplayFast.packedGroup 6 0x20fc0b2871b0ae6116a05fc7350e6e330c18f8cc50d4e0dbc2d6802d077a0eec6788cf3185205040d98ccf041e07c45a64065863e067c2a980ed027500b639b8cc50e6a330c02b80bf14aa06842a9832500ca2f64060802d1a21030639b8cc50e6a330c0328bd90d4e030457880bf14aa0c942a980570e560eec1d88107021608ec18486bf0dd220ac3a08773042600b45514213834216b40769308805b1cdc016899503eb337c003417f82a63122098c7a11a6d019639b8131132a0eec1db806525520b82032c02d07461cdc4ca81310c02084c2ff80650816188c0ef8b4d01822bc439a8cc3017e295419285530342331439583bb07621a840bf81b303ea0c2435f86930da61ba435a83d7105a0f0c64b874313da1734248880907bd07d61d181c1005a1cd439b8cc3017e2954192855303422654083842313fa0084150813d03ea1dac4118792884718041df83bd235a034a0bfc73702622d341dd83b702fd019609882130e6e2d3401680bf07760edc00f8405007e108c065806502ff0b7c0bf927880cb08e4098873701822bc41d18735198602fc52a855300ae2654662872b0c0217ec2fa81bb048601940379205154627b41e585ad06de1ac433886050c3a122c21293070b221da2338c737198a0dbc2d680c115e20e8c0168735198602fc52a855300ae265439585fb0bea0ef41d881dd0c220a2c32286430ce2163c983876997a232e23a2c1a125e5108e39b8131169a0e8c0e08735198602fc52a83250aa606841dd83b705c60b8407581b3027e1dac127874516de1e4c14d81f4842700b405f8045254105fe075873701822bc40168735198602fc52a83250aa606844ca8cc50e560edc1d881070276001c3b4804b0e860d3c3dd8c4906c60e041d482a1053627f40328b6e82631cdc0608af1074600b439a8cc3017e295419285530342331439583bb026203ac925924116de0db40bf8107027604a43b481cb0e862f1c3dd838905260ea20bfc7370776492c9208b6f07460edc17081ff036604c40608af1017e2954662817f1946169498c8213084505fe39b8cc516de0db407580c115e200b405f8a550342015c4ca8735198603ec0038aa318a2019c2d68169078627f43b98c6d053a20f40bf524ba49604c293cc73701822bc405f8a550e6a0eec1d88ccb04721ad434983090476042c3cf524ba4ae00b439b80bf132a001c03584f701fd04c639b80c115e200b405f8a5507760edc16f82e3036606e45b782130476042c0988239236604a43cf51b38e6a49e23cfc7350e6e330c2ff85f51aa614dc96642398e6a46ca098c73701822bc405f8a550476042c1d1802d0e6a330c2ff85f50c0e188c31086b509ce14cc65781312495084e39b8cc506da030457883a30e6a330c05f8a55064a068402b872b076e0ec40e58bc707120a4c1d487b90e821e7c11c821104264c52943c3a9027a1eec939c82f0ed103065ed802d0e6e0302688caa30b5a03b49848c1302752fc63dd83a897b70efc97e47f786a631221d1c02d0e6e26541d1800688b71c042c98cb887471cdc1df83bd0762012c02483a3050a4aac5e38af1010627f403380650cb5108e085823a87471cdc66285fb0bea0edc1d8804b00920134687873906aa16546908c490e0e32e2060c995000d01d639b861b250d00be95783a8805b01d405f87f70e6a1cdc66186010bea0efc1de83b101a6002c017802d03364c3a03ac73713fa01d4060803518da127c2fa800907620efc005819b15e20034007801f017e29541de83bb040e116c1428bc701060e8c6878d071a22108c30c8d1a87471cdc060800d077a0ec400489fd003e01d401a8c6d093e0eec103845b050a003c30083a288b706cc39b80bf14aa068402b8cc50422090c5b7836d053a08e4064879f107a1d6a060c0750e6e27f430083bd0776030422d8c6d093e2f6c10681cd03a60e8e93983a297b7000439b8995002628ea22dcc0d00e90e8e03a873713fa1cd466180bf14aa154c0d08057198a1cac64b83a3178e19ec04382971a363454062845b08aa1d7c68b87450876202c4f683df8b5217b21d1c737077a0ec40e68285051a191c33a40c1877a0eec5f840758e6e27f400080bf14aa068402b8995169a0084150807525420e8c3a1875d0192030424b8081192e49d495643a380421cd439b8cc3064a154c0d086010bfe1da409e81070816000439b89950bea0efc1d89275002a325c668819b010a2bc203ac73713fa2d3415080bf14aa008403a80010e6a330c19285530342015c662872b0bf60efc1db80090016003c0068047074603243ae87430ed220b409e84230d7e1ba43528ca3078605c403c43a38e6e18045ed40758e6a1cdc66180bf14aa0c942a98057198a0edc075807507460dbc1b68aa316de497c03789ed13fa126c988407581d61cd439b8cc3017e2954192855300ae33141ef85e70b5a16a455189ed00ea01c45b789fd053a4c4696d8023004231b46068b4ca5b7068409f80c91a8b1da4417875c87bf02fc1ef87f7802a002400986010bfe0ef41dd820d08164a82211c7370bfe17d41dd83b10a760c34657810f04750f7e96d8737017e29542ff85f5077e0ec40cd8af108461fdc0868caf07be14d429d869b102e13a439b8cc50e6a330c65186a51ada05e468e47f781d61cd439b8cc3017e295419285530342) (ReplayFast.packedGroup 6 0x1cac2fd85f50d4208e48ff408f8e6e33142d680b50e82023c3958735198620ec96c8bd906de1c7c3508c74816f0024960408f816a1d0441d87e30e6e33141b785ad0e5618042fd85f5016e023c38e8701017627b432988350c7e10142418c97260e10b4207931c81771cdc662873519860dbc05a8741107616b4395871f0d4a328c1e1808f879206cc05a874110761eac39b8cc506de16b44ca873519861cac04780eb01762f64353831f01da1c6c1688a552586001c3808737198a17ec2fa83b707620d4c624870706920d1c65c8d5b00a6165205dc08f01d602d43a0883b0e6e33141b785ad0e56047c350871e811f02dc0d980b50e821eac3b98737198a0dbc2d6819f005a265439a8cc30c020efc1de83b707624c240b280bf17b202ec4fe80d10012030c0ff8a3b009e023c1a7817f15e1047e1dd83b705c5030e02292dd01f234ca05dc7370162016405d8b6e817f1a9c18f82d4817706e4021804701f24b0a05bc0b50e821dcc39b8cc50b5a067c0168735198618041df83bd01aa27f405b8ca301861a9c5ec80bb261201645b781b9023e31b495080f9017d047e01687370c020ef41df80d513fa33142d6819f016a1d043b980bb2612016c4f680b70786328a05dc737016e328c30083bd077e00b406a89fd0fc61dcc66285ad01760f0c4f6805b093610c2061c737016a1d0441d80c1998a0dbc2d6872b0e3d02ee39b83bf077617fc075815114aa03b45ec8601077a00b406a89fd18da4a8405d81b900b22dba05fc7370c020ef41df802d01aa27f42ff83bb02a2334c0118a54816f1cdc3f98cc50b5a1cd466186a50a96136439b85ff077e0eec07580ef016d02ee39b8601077a0efc01680d513fa33141b785ad033e17fc1dd8169199e03ac01180b782a2295205ac737198a0dbc0cf802d0e6a330c30083bf077a1d9c05a8bd9016e29542a98325027a04ec00f80ef01aa328c4fe802100462d3463680bb036606e45b78059053a0f0c4f6849b0f4502ee1de83bb041d02de39b80b517b220ac39a8cc30bfe0efc1dd83b1016e053498b80f91a9a328c2a580bb063208ec18486930d6902ee1df83bb0bfe053498b8d4d07621cd439b8cc30e561ba435f830904761e7c05cc697102d02de415802d0e6a1cdc661872b0c020efc1de80b9195e151405b89fd01aa0f7c0a08037169a0c8c67e8d330dd6057c0c140b78e6a1cdc66180b9195e151405a8bd9100e1dfc66285ad033e00b439580bf01860e7c1918319169a08ec060811b02822bc42e485ed031202ec05b8cce818720ac39b80b517b21cd466180b9195e151405f87b9198a0dbc0cf89950e560edc1d883a901864c5c37486c50476046c08f8af1000e0e241c08bc71892089c1a740c38f72067c39b8cc506de1cac05f83a9100e030496183bf077617fc0a880b10e6e265402180070e6a1cdc6618545198a16b40cf872b0c0217d40618af10b920e242f68bc70936125c4f68c97013e106c202848481871cdc2fa83bf023608ec1bf838318922f1c04d92b081830efc1dd85ff02a2007c39a873719861514403875b198a16b40cf872b007a31b424f85ed018e172404092ab15e102fe39b83bb076e0a8414e8b4d16de06e416f8141249902e639b80b517b21ee4662836f033e00b439a8cc30e5618041df83bd023a048c0908af104760c641c283a90172050406a89fd05420a745a6924d16dd02e639b80b517b21dfc0cf802d0e6a330c30085ff077e0ef41dd8151017227f406883df010234cc67e815f030102e60168737132a0a8414e8297169a2dbc5e39251043e001a05ac7b90efe1d9c39b8cc506de067c016873519861cac30083bf077a1a9c18f806514aa02fc2f085450a96153c6578ca318da030408e812315e208ec1c283a90312020406889fd016a02e2060c5ff077e0eec0a684f71a9902d639b85ff07760e8415080b5169a062401e8af1023a48ba05cc7370e6a330c05f854f18da151465785e10ece019452a831f0f721dfc662836f033e00b43958cf3023a048c578823b070a0ea40c482a101722d3401e8cce817f1cdc39a8cc30ece019452a831f198a1a9c15f882b0eb6067c4ca872b0bfe0efc1dd86ed017e03ac07981512586328c00f800701820f7c4fe83fb018603221fdc7370936127c4f683c318d9030e00f802d0e6e0ef41db83b105420a7414b8b4d16de2f1c01e821f18da094c24f92ef0186020414243df806e00e496e40c1877e0eec39b873519861d9c0328a550bfe02fc075814d063e3314353872b10561ba43dc877f06de067c0168601077a057c0c18caf023a048c578823b070a06041d48081016a03020c1c8070efe1cdc66285ad033e00b439a8cc30e5618041df83bd0d8a08ec08d8af10b9217b40c18081016e030606889fc817f1cd439b8cc3063e3314353872b10561ba4376876700ca295415f8807017e030469b87350d7a0efc1dd85ff02a2007c35f88070f9e1cdc66285ad033e330c39585f509ce34c41ef83c318da4b7401b89fd093e17b41fd8501079a14cc65743df8e6e27b41e3805b007227f2060c0bf0e6e331439a8cc30d4e0afc0608d4d074713dc35e40c18e6a1cdc661831f198a1a9c15f836f0b5a067c0ae802d0e5618042fd85f5077e0ef41dd814101aa27f402d89ed248a31b496e849f041e17b40d9810305aa1eb427487430eea)))) (q (q (ReplayFast.packedGroup 6 0xeec107840b0dc72d4c3718c728ee71cd4663802d077e17fc1de83bb003600640078207029e2d4c6558a588ed3101410740bf833e0dbc05f474b8e6a331c2ff85f507760ec429b8309196608ec36281171aa502fe2d680bf26111d261dd83b7035a0b7c9724747880a0f1a0c1d2cb030632ca061c5ad06de030a3a1c80f0ef11d0634986108d6310140224225a59632cc52c8183821e354a03ac3b7076208941a98225076e0ec434a80750ae6060c1a745738e6e181432a4075844a1a5403a83b70762088c1a7407580ea108e30480068307060c111c1b104461842168c2d115422a140ad8a6885a30b4456a81551885089611280750362001a20fccfd1ad2057c699422580ea0894047895d000d089603a86950e1e1834003411f8d2e469a047c41f011e0d241a58da6811f36dc1a28dca80eb1a842fd83bf076e0ec40b9807500a2013c047834f0afe024c2b9811f0182026c1128aa1150a29a40ad841e844b0edc1d8834f0afe024c21182390449047e1db83b1069e17ec1df8173005a1cdc12a867b023e1d0461a866319fe1ac46b547418bf60edc1df817307620d3c08f873704aa19ec016841f02ae32443318cff0d63057c69a411f8e6e095433d802d154e2a5c5508a850cc6047a2b9c3b7009e0ec41a780510afe024c040809d013e03042b98aa714d22a8454287070ce3056c6ba457f8bf617d42ca85910c7a1a743874573876e0ec41a785730126108a2b9c19f0e56313c6218ad50b5a0dbc38f85c30712055422dc845030e10b63a4878488470b4420fcd5b1aea0d1c6b0422598862b540aa8d651ace15d46ba40758e6e01d411283f9083e19521fcc7370cb5089602a81838e6e02ee320865480eb0efc30083bd01a217ec1db8173005a1cd42fa83bb0306014c112822100ea091411c82070b221c441fd80bb08460fe4552863514d9108e016873513fe18d44e143fb880a010a1fcc5fb0bea16441df92ab01760f7c1688cf51a1602cc66a43df805a1cd4626863516450b460ab815315d901d60c180530bea180410f8075091200141de83bb0c460fac0ee8405048a083a0c1c055030318fc8ec40c1818229ea0bfc61b0ce9047e3838e0081832f345e08b5b172502f60ab8d74817717d42fd858f0c020ef41df80d119fa37746728d191bd237ec059857513f502d66cd8df905ea3702047c735077a0edc27b86bd260a0b74129402d8e6e17ec1df83b7005a023c0b98aa2812718f4388408f805a1cdc6628735198618041df83bd07760edc1d8808f020e024c06a924f13fa295405a89ed00b6333c09b802119e22d3492b8d010d4e2f6432d92b524a102d639a873719860ef41d883b70776023c0838093249e295419285530c020efc01680d513fa33141b785ad017602f435286a719462f6405a83c318da4a840118ccf02fe016407583f916dd02f605d8601005a1cdc1de83b1076e0eec04781070126493c52a83bf01aa27f40ae8ce91a0204dc011802100b234dc6368b4d16de0f0c92681048177180401687350e6e330c1de83b1076e0eec04781070126493c52a83250aa60efc06a89fd198a0dbc2d6819f0e5617fc2fa86a104721c7c41d8741100e20ac37486bf0a6e32bc284850b19f6338c05e85ec8127023c0838737198a0dbc2d6873519861cac2ff85f507760ec400f80bb1946060452a8553064a047c35080c113da0f0c63684e701261c7c969883b25ba1d0441586e90d7e14dc1868caf001a0744284850d07da373a060c601077a0efc0168737033e33142d6836f003e02ec65180b50182059c02d89fd01a2002402f8b6f0856060452a87351986154c192817f01da2f6408f86a1011e041c4ca872b07760ec452086530e3e06e4302883b0e8220ac37486bf061208ec0ef82f705f2364a08fc737198a16b41b7801f0176328c05a818114aa1cd46618553064a05fc07580ed023e2f62060c737003e02ec651818114aa33142d6836f016a1cd46618553064a05fc0768bd901d60eec1db80c10d420b8a060c7790e8e210c39b80c082ff067c0bf4181816a023c0838737198a0dbc2d6819f0e5617fc1df83bb029a4c5c07580c382ca02fe3bc874710861c7a05ac0b5011e041c39b85ff0bf617d41df83bb0762065c578815302aa312465c85950b221c2c05f8a5509d2053205dc0b5011e041c39b8cc506de16b439a8cc30e5617fc2fd85f5077e0eec1d886a50a96030c0cb8af102aa32e42ca85910e0212e438d883f0e861fd426980eb01de02ea061c7350e6e330c2a58cc50d4a023c083836f0b5a067c2ff83bf0776060452a814d01d6059406187748303152c0cf832501de05fe09f8c1302c904861dd83b1060a188418440bb829a295205ac40d011e041c39b85f5077e0eec1d8819715e202d465c815502422954085823b017635d4324928d0e1902ee39b8cc5076e0ec405d41218e6e0ec42fa808f020e0efc0cb8af10b860554662836f0b5a067c2ff83bb076e053407581650ee21d2c3ff857f01771c0438387f6816b023c0838737198a0dbc2d6819f0bfe0efc1dd80bb024229540a680eb262e05946b687790e8e210c05a4121811e1cdc1d885f5020e0efc0cb810915e102fe39b83b10bea023c08383bf032e2bc44ca85ff021a042c657823b097e14dc36880be81871d0c3fa84d8817f1b3c30840bb81be023a05ac36f0b5a) (ReplayFast.packedGroup 6 0x31f402d8173154d0a7e08c83bb076e34dc1748d2517ba0b1c694422582320efc2fd83bb076e03ac0ba82e9154e03b45ee4031853e1bb4016872b077e18042fa83bd1a32374437380310d0e128424a84991402326c63e926101a100c614f81191bee1bb400f8735198e0eec1db8821104e208c3e18795044a296401e8b53064607e40d9803102821d2e69982e9059e2f72112c76b106233246e88735198e1cac2ff85f5064a154c375813d0d7e143408382248ddb00b415182a516a600ec500429f803e1cd4663802d0e5631cc24e854f053e296468c8dd107fe1f5440788250dce1a1c8c982a516a600dc50046e78c0217d432e845d0916326a372c6010bea0ef41d886e6853f0a7c01843a383322bd214fc02d18e6127400f8735198e153c08381a1064a04f43b787c30fae0ffa018c5f507620efc0cd92d715e900ae9198d48803b1cd4663802d0e560efc30085ff0bea0ec400e8c73093a18cc2a783a3003e003c005819b15ea34646e88d49053e2964015803114022d4c15280850646326c245865d0d0e208441188310dca1baa14fc735198e153c0168633093a1cac2ff85f5064a0434659853b0d7e0a7c37546e789160a341ed46e58d7e143411243a3805a1cd4663801d18e618cc1df86010bfe0ef41dd80d314020e8c00c814f25aa2962217c28d17990e8e0168735198e007463986330c0217d468c8dd107463774242845719350f6e64d802d179a198c37343a38c020ef41df80d3140200b439a8cc7003a31cc3198d1919ca02cc1e3843b19f9007630085ff003a0f6c205801d085e19741ed802d0306280425082a503461cd4663872b077e17fc2fa83b1003e002c01a803303362d4c52c8af50c6a0c8c2a986871042208c418876b0dd604f435f83a2803b18042ff8c9b003a1b9400c840a8dcf326c39b8bcd0cf6021c68d46e5993600740c18a01077e17fc2fa83bb0762053c0cd8a5915ea02146688021181a2d4a00ec01d005a12540c18a01054a068c39a8cc70e560efc2fa83b1003e002c01a819b16a62bd431a80850d0e031c2b8c8250a03203c3b04183877e18041de91c6803b00044cd802d0e6a17fc2fa83bd076219743318bcd051a4af40ea8017001a006c52c8c1d003a060a217c6010bea0f6c24543a3821a089629d8cb2830714ec0c1411982320efc2fd83b702e208921cecd490a0e37a2112c1190e6a331c01683bf0c020ef411292c314b20e8c1ce842f18e603546068a0109fb32ac5a943a38e6a331c1128aa7005a0efc2fa83b1001600240cd8af5074631cc31992d6885f046411292c314b2000455383bf0c0217fc1de839d18e6102c27e801501a601e21cec1192586296439a8cc7064a1a84016872b077e18041de8633073a34cc0118137140231e46a4439f97b601249348af4844b08945ee8aa7033e04643508735198e00b439583bf0bfe0eec11c842f18e61274319854f1a6637a42b8801f073a0ffc1cf83a506320c8c19287cd0faa1f4460e8b5314b22124407882f006e05343be88330eba2804083812302361b940648cb315ea057c28081848ae300b439a8cc70c6637a41df86010bfe17ec2fa83bd077605446728a59004e008c5a98a01249a0354628843b0a1737742c88d690aee32fa217c239044a2f74553819f02321a8439a8cc7005a1cac1df86010bfe17ec2fa83bb074605442058a5900ea0c942a9805709fa31f462884990b5649345a986351bd21bb4415882d107a20bc3f18809085e17b46b4840d0ae2164465f44fd8472046439a85fb0bea0f0c21d8ca50d6a03bc34a8d311a7634b42c78575197d0e8e39a8cc707460c8c1928b53007a29621d1c405003e08e408c86a10e6a331c016872b0bfe17d43738a590aa613f431a8b530076280415284a10e961ba435f85331966142c63e83c3194a03bc69883a31a55142e0cf85ab00b603243b1875f0f86208c408876b0bda142c09e474b805a12841528735198e154c0cf882d106620bc407875d0eda032409f805b01de31f41e18ca489fb1cd466386e714b2154c202801f0472067c08c86a1005a1cac2ff85f51a6637a437680ef105a20cc652882f101e0f0c404876d18fa04f424c85ab020e13f429a8cb28dcf101400f8239033e1a8439a8cc7005a1cac01c803d14022d4c15284a10c6a37a46e883a31bf21b9c349882d0d6a20bc1e1875d18fa016c06443a38bfe17d435f85050a6632ca112caa702321a8439a8cc7005a1cac1df85ff07760afc18f86bd044a29640a8801f073a31cc1e18c76873b1274319854f137d089639a8119198e00b407686271a65064e2838cb28233046427b930482331cd41df85f50762064c1ce84f70d7a1ad416e86970d260e8c2ff85f507760ec429987750e960c2457a8c1d023208923bac3bf0c020ef4008800b01a21dd45004773983a1b5c0c143a3803200543a5819b15e90e7627b81930e6a0efc30085fb0bea0ef41db83b10d7a1ad416e869704a60e74029804f0442087c2c8817301a206641688bcd14022bd40418d0a873b266c0034193a4ae10ec92b8073140201b41d1819282c7068c04285cd018a1d643af884910461df43bb8187073a058a1d1c73505ba0e8a0c9c99b000e1cd4663802d077e18042fa83bd07760ec43b98775001a002c0048207090a2d4c64d86351a32064c0428af48eeb00b430085ff077a)) (q (ReplayFast.packedGroup 6 0x4660b1801d01021cd4663802d077e18042ff85fb076e01240b98aa7033e0464319863518e62d4c205803b003e1bb401e8a0114b212841928553018e1d7c411876b027e03bc0768225194a2f741e181b907f105ee27c83c882c7007400a899b076e0ec4003804f00a20d3c6278161811e04c62bf80928233370400e83b70762013c1a78d691b5e0d14627407f8c3e058200ec07f003a343408c86171a3900c60258006803b04c403f80310e6a331c01683bf0bea0ef41dd83b102c618d45a9820f007600f45008a59003a066c57a8083010a2f3464d919107ae1dca00ec01d00fe0ef41dd820f006200ec500803d040e188c4cd83bf0bea0ec400384fd23220f6c1eb92f082c704646fb807f0c2e35fa098c07f00620f3439a8cc7005a31cc24e86330a9e04c41fe87d310461dac664816301d605ec52c8325027d05ee0bd8bdd00fe00b439a8cc718e618cc09881631992339424e854f00620f341fe87d1105e202439583bf0bea0ec40a080f901ea066c6a48ca5154e2bd40be85a70bd905ee098802d0e6a331c639863319ca01fc0b180eb199204646fb8d7f093a153c01883cd07fa1f4c411876b0faa203c3df801d13361cac1df86010bea0ef41d8831f059a04fc52c8141000e066c6a4839f15ea05ec06883a9054a28020b1c1191bee35fc1dd83b70e9504c6639807f077e18041de83bb003e034c5008025041e2d4a03fc01d0e6a331c4cd802d077e18042fd85f5077a04c40698a01053e001c03f8c730c6634640598cfd02c601342858de880ff0c8c20f801d133601fc003829f0c020ef41df813101a6280439a8cc7005a0eec1068b53037a06ec31a80f91a320f2c059806d19f90c8e1df80310bea0ec434283d70332107c00e899b00fe0c8c003829f0c020ef41df813101a6280408c8735198e00b457a8133060610bc0598083179a072c5a981bd037618d407c8cfd00da0f2a342c0310c46107c1918601077a0efc09880d31402007408c8735198e326c1f7811d0a622bd4042842f9a3a34643708d1e883f0074191829f0c020ef41df813101a6280401885f507622964011802118e62d4c20f842f07ae0f6c0e584fd833204a2217c3bf0bea0ec40cc812a883f18041de83bf0262034c500829f00422d4c1dd820c86470a7c30083bd077e04c40698a01034601fc0758031079a17fc2fa83bb0762053c0cd8a5915ea008c0108c7316a60c8c1eb8c9b07b60214683810b24da3072191c735198e154c1928119196604342e48d4d02761d9442487fb0a221b846a4429f826200c41df85ff07760c8c0a7829f14b10c8e08c8ce90e6a331c01683bd0776339431a86e116a633ac1068531233d0a7e0168601077a0efc09880d314020a9403f80eb076204d4191865d053e0a2c1d1c64123b90a7e32e8cd10c020ef41df80d3140217d45e683db04c6122466d81f58c9a4762098c131003e00c41e6801d0e6a331c016872b077a0ec4639849d0c66153c1fe87d5101e209468c81f51402010c15281ff0d0e366c32e8265085d07d600e899b077e18041de81f501a1058e018801d133618042fa8163000e0fa41f6804d0c3612220fac3c700ce001a0b1c031005a1cd46638c730c6600744cd8527000e0e7c6a4407f806204644cd83bf0c020ef41dd83b700fe280406980d1080a0f1c03982e3037d01fe018807f080a0edc2fd83bf00fe058c0ba8aa7005a1cd46638c730c66107a0b1c01f005a128415281a300620f3439a8cc700ae03243b187c30fae04c463986330a9e0ff2098c405006101fe018816300fe046469b8735198e17fc2fd83bb076e04c430f82e317ba1aac65284f902c31a6c8dc407f80ae07d463983bf077617fc0a88a5901621cd4663802d02c201fc27e41f5877e0eec2ff815114b21cd4663829f0059058e1df83bb0bfe054452c81b3005a17ec1db817503ea2a9c07780ed194a2f740b1805900b62dc463e81b907861b8a0b1c735198e00b41dd83b1199e0a7c0108c7316a60f0c67b83f88063180401885ff0816058c30083bd077e00c40698a010e6a331c0168c730c66346467280b319f907d66788cd3016634120b1c3bf0bea0ec41d181f50c020ef41df803101a6482c34280eb03ea2a9c02b802d0c020ef41df803101a6280425082a50e6e17ec2fa8485193602140b18d1702aa054c65f8c4f0b2a345422a87390e16346c687861d0ce91a1602b8601077a0efc01880d314021cd4663802d0bfe0eec0a88a59053e102c639429f8aa6128415281a30c66008c06483ff0ec61f0c3eb41f5803a266c0fa4161877e17ec1db8c7a80631cd4663802d077e17ec1db801f006218cc31a8c7316a61bb401e803b14b228040d083250aa6128414f80c925b61d843b1875f01d6203c3e188230f7e20443b5813d02c205c403fc0eb02320eec1db8aa701de03b46528bdd07860ba40dc807e82c317d41d883bf020e066c57a80eb0e5617ec1db8cef02ea05ec0be8aa7075205842f6429f805a1cd466380310c6631cc31a8b530076280401e8a590dda007c1df85fb076e015c14f81ff0dca197419180eb02ea2a9c02c80ed16e206e45ee4323805a128439a8cc714b2154c19281a10e5604fc3b6880f104a1a1214fc057005a1cd466380310c6631cc31a8b530076280401e8a590232089414f832318ea4afc082432380ae0efc2fd83b70786) (q (ReplayFast.packedGroup 6 0x72417a8dca80d31d2c12a83b707620d54302873700d2085432986550856497c118877284431c2c12942158bf617d42ca8de51aca377c1a5825f0ef2365c20d8161985a30d43818c3280d3095439b867b089e18143298655085608c404791c50f45012630386050e6e01a438687ab00d21ce430386050e1e0cf41de804901020ec4110873d051605843a587370e6a08546ef8d9704c6188c10d8ddd1b9a1e5c22e8837174a2e9c3e2863307a11eb600e8bc10e0e2e4a034c6050e6e01a432a42198cbe27340428ac080d3012404082210c0a1cdc0348219042901a63d6860500d2030621c842080d30edc11083b106aa0ef402480810e7a0a2c0b0874b1bbe015403480c08f5b181439b85fb0bea16543d5c41d0ca51cf602480810442181439b86e704321a22338c6131bf9058602480810442103437381610e96181c30287370ce21ce4387870d067a15ac39e845908ae36743118dd28ce30ef404083b1051610342fd85f5076e0d542ca86710f562e2461682630ee91eae20685fb0bea16541df8081255611643ba8ad101122e2a338c40d0bf617d42ca83bf01024aac3b7826308b21d7c5d58ba917461c14338441b8c0217d430e86230905012620d8051009205843d1cd651bba184c6f080e70472376a20dc04902c2181439b8d170433106c3294161889e181439b865504421d2c20686050e6e08c4329842b08261f7c401879b04320cf40b047939bf61db63098e04842b18042fa86e70911012630287370eda1e4c32a80510442181c30283b7076208c410a80490f430d3c38742d18c263782024c0511bbe35942fd83b7077e01240b982210e9617d41de83b106aa16546f280c1050e026c16840c19aca37941a585fb0bea165406087211bc618846cb825f0f3f2e2c3818b90818300b4060866318690856110874b0e6e187430c867b1b2e378c12a87391bca08546dd479585d607223c9c76d1a2e1e1630291d88edb181439b876d0ca9089e2bd82268edb181439b876d00db01b4329476d846208843a586070c0a1cdc329842b0eda1c3c386833d0ad61df690682188edb1cdc30283bd0442194c215876d04621d2c1d8877d04aa0a1c10b86230f36200c3ef84150826089c2bd92b88efb17ec1db822107620d541df81730e6e1814329842b0eda08c43a58773817a1f7c401879b0ee502f620685fb0bea165420a84130eea02f43bcc6650cc600b205ec7370182197c5c68a770e1202f23bacd6b0af638023b9c08f04311dbe6b5834b1c011db611882210e96181c30287370cf6095410b86530f3610ac40187df082a15ac38682270af615dc6fd85739be6184c11c8e04844f35d46b485750c26359c11c8d6c8443089c30386050e1e08842b9476188160f1a113c04f0c02014c30287370bea089c30d84850cf60ba610f8654844f014c2fd85f50b2a0efc02792ab076e012c0b983bd0c0203441d8848905d235946f28d171bbe1d84113828d05a30b4431087638e42378a3b0c7370ec21d8c6cb8265139a271c32f89ce8ec7188c3108dcd1bc6117439089f28ec31cdc3b08085010e2b0432f8ac285d3014c2fd85f50b2a0efc02792ab00960ef430080d107620ba43b1845908ae35ac7008dd30af6188c146876d137602244e5476d810a021c55f4763877a0ec468d8d0b1a4211542bd8d150c46187c1468d1f0e4200b43318bc085d3014c2fa804f0c0212242fd8595077e4aac1db804b02e60ef406882e91ad633fc68d8e010af6323c5498c9113e22b743828059010630b45b1821d17450ba602985fb0bea16541df804f25560edc0258173077a180406882e91a4235d42b9821f04421d7c3b089dd02a626aa3b0c75f010629c40aa8ba28ebf1cdc5708adf0cc22aea174c6070c0a1cd41dd83b70ebe15ec2ba8d67099a13a411c8d6d0ec2007464c86a717ae477417447618e121c0c9038c33044e2ea23afc7371916323c64886610e0a2e8c1138c2c8e9736bc6ad86131b6608e40738dac8e17181439b86ed8896194a373c6050c0217d4344861b09091b965ca8c570cc2314a371c623050d1a2639b83bd076219ec33a861d05091a1e39982a30c6e1a22342c6670826470c40c457d970a472c5da421585ea0d1c0e491a3042905260a481008a1712d415c80d289fb128c944445b895616c4301442f8e661a1a20fc4b301a105d60d3817487fb0dbc38e43f98b421cbc2e1819d06c61c1c0ad838108b61c7209bc123065604da1edc5570bae1294301439f8c7619fa191c5ed26020622166c15b0e0e0aec82a429f833e0d840ab8164844b06142be88010f0906f62a3810d0275064e0cf836b00b205a20bec72f0b4a1abc38f4171858e0b3c7bd41638d2e13ac266414f8bda4bfc09d41378ab6053208cc6990e1d00d66fa825f1b35007600e80810e6a331c01683bf0c0217fc2fd83b702c600d4652854b023218cc31a8c7316a6102c01d803d003e1bb45008a590346128406383250ebe208c3b5813f01d603bc0b88aa6823304640b1899b000e00741df86010bfe0ef41dd800900260044672840b041a053c6398b53004e296201ac119003a266c01a817d1a66001c0048011258633946a4813714b105f60b180351ba2046400e899b0bfe17d427480071bd200446a48535032500d608c81630e6a331c4cd802d0c0217fc319863518e62d4c2058035000d) (ReplayFast.packedGroup 6 0xec41a94ad5809218241de83bb23c20832564c7370afa19ec6eb8da11bf2113c5b749d580d2020402486090c0a0efc30083bd17022b243398bf7010a27540688ad5172b091c1164ad595aa2e025c8c0490c12181412a8b33045d2e3e6e88df90a0a37a2599d2bb156d2c7602486090c0217fc8f14b039b2a11746ce4af7876e0ec439c835493872ccc58e8dd2937726ec4e18b030c662bda5b7c7370e6a2ecc5da83d50c6a47ca5b1c59308512b062fd85f50b262b025adcb5b04ba09946d84b5ba64236325a8cd950a0a36625a7cdad0a0a36a25a5cdaf04ba366a5a3c3b1076e0d5259ec3d523561e5a599c45908ba3732598c60523b92c9e3828b4e964b14146f94b239ba614146f54b1d88ae377a3c2c785090901a60348d1301ca342a034c069009218245e74b0f961e1c3258ac275247901a6303860500d21c3439c8d9b13fa2c3e2fd85f50f771e142c846e38c3e0ec41dd83070c360f7429388130dc61ffc3dd4b018e4227fe6e186d181d237aa034c6d1009218244ff8069161d27fe368861f009218248e08d1e80d32c0403486d10c0a0ef41dd872113fe34648ee820701792c46390823b0fae366c17c8d48961f47046904b09a5ea2c546b34b018da2186c02486092382346a57fc6151b012bf639a802d197a18d45a34aed8bf617d42ca441b8836089c11d841b0e0a304256fc22708362b7c17a8d6f0af6378a56fd1e91b7d2b7639b802d196e1c1461f46d18da21ce46c980e51ab12b5630288018e6e477a3e5c73510021f2a568c6131ba91b9639b86e49583321c644870319012afe6308c5b0e06317a414d1eb03911d2e3a58227187a1c0c61d481590522052542c0e71ae92006313862b1001277631c8c928e971d2c61b46d180d22a144ee86d123352ade6cc80e71ab12ace1dd8aa4954715e41a48c3f1477189c62046d18da246bc6dc49bb8e6e1cd44dd47c99b3a370c1798d4a8dc7368c6fd87d30ffd1b4602486090e6a1b4436b91b102411b461db83b106a61864368852915461f2451d8da31b36364c3718d5894770ec41db83530fa628ec6e0860523ba18546bb4a3b85e6352469e86e386920124304873514761b8c58b870b0c6e18d46114aa5a3ba081a3e9cdcb05e635523e4c3b707620d4c39b87350f92368c6cd8d931ab20d243e947c9847613ec02486050c1208bc12a873703921e3c40187c907aa0f4c32f83f117c6305c3828dfb14761ffa551d1d51b8527764ee862490930ec41dd83071ba637646eb8d95109236e2550c721105220543344a939b8e03946b74a419bfe14346a549dd87622a1403480490c1218141db827b2479272e4e58a411bad272e4ee89ca950b01a43028d190c2a477468647b98e6e1ee45d04a7797ee1b0c6424a419b9e14246a149dd8a0a14346a347cb8e6e1f2a034c6070c0a277403449ff802a1f3a4fec61313f708e46cf49f18c0e18144eec70f139f0edc1d8834e9027204c69f91d105ee364a4e6c7d70f551c2e3eb87370e6a1c2c3828b17188a18e4610470b8e6e1cd438549cb9be2141c6a947cb967a1f2c62e47d78e6a00b496e87d70c6e31c24e3c633173920ee39b87351075270e31a8637173126fe5838b050e062bfa4ddcbc3160218e45cb48498e422aca3ddc7bb1bf120f639a802d196218d45a0483b976a2bf431a8bb290671cdc39a8c450d862f8c0e8862f163901a63c2806890631de439b8c2f0cc230d2416c6050e6e2e4c5c8870319ba2e2a415c7370e6a2e245c98b8f171a2de4361865f1bfd1ffe39b87350ffe30545f5863517d920866e5881781d237ca409d1d105ea0be46a048119ad203946e048018c522c9a3ffc7370e6a2c3c588863316111fee6da83bd07620eec1db8d8b156e36923fbcc07161a18d460447f397562ea43f1c7050e0647ea3efcb31166618cc59247d78e6a4b745a847d397c6189c5f247d18e4219a23e7c049084515f639a857c8f9b1cdc39a8ba7174a18cc5ca47bb9bea35246e0872125d91ee66448661190515f62be87b90d861b045c047b98e6a15f411d86c517711eb641b88128f570eec1d88307016a08ea3d1d1f103911e7e30a8d868ee70bd46df47639c0608e46f8474b994e1c14654473d8f1220dc3cb91b5042d1c2e6608b4b0c7231aa371c0490c1218042ff92f6883708ec5f0870317cd089e38487070039073e39a862d0c622d3a05ec735005a18ac3138b5080d317ec2fa83bd076e0ec41aa859500d202f46db8dab1ab615ec0e78db1044e188c30f8287083636d2113cdb11b5618042fa8da90906115410ac16119221c1464741cf8c0a1cdc39a83bd07760edc1d8861d0c32186c6d78d8b1b6a36a4329842b082a1f6c41b87c50f1207240e292010c5632d205ec5fb0bea16541db83b106aa085405e8de51aca0d2c6ee81cf0f3e1eb20e7cddf077a0ec414381cf0c421d8c1ef40bd842a0edc1d883550c0a1cdc1de82270ca61954215925f0462085c3cd88030fbe104c20a80bd0eea15ec14384550c46358a20dc7210f59089e10a83b707620d543028737077a194c32a842b24be08c410b879b10061f7c20980bd0dc64ae210ac61d0c3208546f28d651b2e378c1a5821b0f2e20dc3c481c905ea36ea10ac6050e6e08543298655085608c410b879b10061f7c1138414842b186430e86050e6e368c70386550462085c3cb88370f12))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc39a8c930c6e315210cc0690102012430486050e6e1cd41df822b07c20f8c30d861f1b4237e46ff826513760f6457b84591bc6109490292ab04321ed21f1c3e100d2020430085f507c61a246d0861909162c0c57b8d9a8d1301243028609257608ba015c5f50c0201a4040848b077e4aac58e868915ee00ac55d468980d218148ec89c287c708841f189fd1b350f8e1f1806904ca37d41108671847219c21f0c3e10d121e442be87bb07ba1ce44dd8d9a8f231afc3c847bb8c3608842be83dd0a4e26ec6fa8b111bf51e165be873517561b0c5d343e38e6e0f8a1f0c6bf00921814304822f00d202041df83bb07621a2430d8307257636746cd87790f0a1f7c1f083dd255635643af8179026634fa3c2c3d910761eea39ec2210c0e18142c6870c8d131cdc35f862507c719ec3008069010217d43c2422180d202043028737077a0ec4110861b0c46187c14683e309f627545ad868903c62a342be8da11b6a1cf40e24a8d8442187c311879187760ec4183468980d20884311861b13aa2d6c1f1808107620ef4146861f07762b043c88a8d0d1236d439c8e07060e273c6e38af9868e20aa344c2210c46187c034808107620ef430d828d07c627545ad84fb07761a22546c7351b36368457b8a8d0f692bde39b873515f22e9c31a8ba4951b1cdc39a86c10cbe2f0a3dac02d179618d45834791958201a411086230c3627545ad83e309f602041d883bd051a187c3038605089e0f644dd8d9b1bf236bc2be82eb03921e443c487b5106e206c3cb866924061c8419e8a8c958301a411086230c3627545ad83e309f602041d883bd051a187c1dd86891bfd2756024860500d20204110862307620ef430d828d0c1208bc30383b7161e0d4a4e5c6891bf120ee1dd83b11b3636843eb86c713a90f8e1108623077a012430483bb07c60834007800687c701a411086230c36272c5ad808107620ef414680490c0e18142fd85f510760f8c1ee89bb1b3637d456084591bba10a457b8b4e9583187c6fc861b1bea188c6cd806901020ec41de828d16a120ee03480810c460ec41de861b051a187c5dc883b1b3637d45918df8939701a404082210c460ec41de861b051a01243048605077608ac11789cb040e08340dc800f23a5272e4e580690102088431183b1077a186c1468ac107ba2e043bc89bb172337a40748dc0970308841ee861f0c46186c1dd83b11bfe36746fa83071b860bd43ff4ac1939601a404082210c460ec41de861b051a1cdc56087791766197c5dc4ac18442188c1d8861b0c3e0eec6ff8d9d1bea0c1c6e182f50fed272e30282210c460ef41dd8aa500d20204110862307620ef430d828d0c3e1eec4e583dd15821f7c6cd8df904ca2d465d58b238e421ce46fd47df8dca1cdc39a87df0fad2b0603480810c460ec41de861b051a187c1dd8d9d1bea1e1c3e681c313ab0c1c3ff49cb8e6e1cd45978c83190a1ee431a8df48f7701a4040862307620ef430d828d0c3e0eec1ec83e30f96366c6fa8df904ca1a26183857c844301a404085ff0bea0ef41d886890c3a188429987bb051627545c78b3313962b04131822108ba375c2be81d1163a26ea110c0690d12187431089d515821eec5998263171e0ef41d88081051617d4300848b0c0a1cdc39a85ff076e2e945d387cd0c6a102c57c81ff044219524eac5f50bf61814300806901021a2430e848b009217fc3108533077a0ec43dd828b13aa270c214860716462d3e387859296471eec4e749d58c42187439b87351906322464287b91bfe37d4361863517ee074459747bb8c0a17d430389d50bf61eec38647df8f0e1f7c3e64adf9ba211746fa49d58d12188456f8b2513aa17d430080690102187424580490bf6164c91389c31612085256fc6890092181430489d5045e075c2ff85f50c4214cc30e85fb0b2617d430080690102122c0248735244e1d2c4e18e0714ef29dc6444ac1964637fa4eec087011226e24eac5f50d12188430080690102187424580490c0a1cdc2fd8593244e270c4ee91df0bfe17d429989d517562ea45d18703164927762fa85fb0b2617fc29987370e6a09544ea8b25161232346458c910d8219846ff49d58f722b0470046898c0e18141db83b113aa1e841db83b113aa0d4403486890c322d6c04083bd051a17d4300848b009218142fd808f0b262e2421489c293ab181c3028b0f00921814034808107620ef43448619051a18244ea822e93771cd44dd47df8cc227723c3c7370e6a1f7a344c62507620eec18385ff0bea14cc03480810c0e18141de8787050a1b9c34489cf0e1e2b7c5928ac9166609742be882d068e371a599cb4f1b692b7e30386050f0e273c38783b107760c1c2ff85f50a662b7a3fbc7370e6a1fda56fc7350bf617d40478593187a30e45ef874b0d86381a3c3c0490c1218143c38b33045e19cc56f4b19963218d46184adf8c0e18143878b2500d22b245c783b107760c1c02485fb0bea0ef42c9922708362a9456f4b259bb22c947034adf95be2bf43638dd71b8e35bc6f1834908ae0582599c78725762b265a88da093ab0edc1a9478797220ec41dd83070bfe17d429985fb159219cc599878713aa368c2c9874a93ab17fc2fa853307620eec1838b91159219cc599878707620eec183806901020efc2fd85f50b264aac3a589d516572cac6e54b6f876e) (ReplayFast.packedGroup 6 0x12464287b9190618d40e58b2e8f77058405a81b100563804325875f0edd1dd630080b50bea120c0d8802b0bfe0eec1d88d9d1b42365c6d184550c960c1c02485330ebf1a74308404980921cd453b416183ea05821dfc4c30791076639a802d193218cc62b4161877e07643808127016a18042fd85f509061dd43af86730f2216540b04673809e19ca3dac1b10c822e523c8c9c308aa345a3c3cc8718561c1464447758e6a366c6d08d970e42115464c86e113f50efe0ec8701024e02d40d8802b0c0217d41db83b11b3a37d43ba80530c9a0d4c1178275091610a41df84c50c210efe09380b51b3a37d43ba864d00a606c438083b707620d4c1178275045a17d4300848b084a48141df81991a36370c6b583490f221e1c5204791959e30ac04289de8eeb02d46e187010e6a17ec2fa83b70762377c2ca83531ad61dd41a4877394762b7239ec7370e6a1f6c41b87c507a218b43148c928ce706c45e74121836204820ecc6410ede1c0405a81b10c0217ec2fa81d900a619cc3af822f04ea122c5b146738bfe17d42998127077a0eec6cd8da115921c84552883c83b31dbc38083b707621e220c1c637162d049e0c181270c9a06c401586730c21049e0e08183005646740ec80b50e6a18042fa84830ee61e44305864b0daa1b4c6f28dd91c020bac27d8127024a4ae43d1825504ca1cf469047918ee6180405a85f50906060c01581c1233a17ec95d81191be6163c6f28dfb1aea15dc95c87370e6a32343138c8a8ee719043b98dcd030600ac0e0919d1b9e15d46e880b51ba617ec2fa87010b1e180424183bd07761d7c0b08add0cbe47741038afc8ee71c040e08183005646741db83b10ee61e261a982158bf617d4380858f0c0202d4241816108aa36ec2fd85f50e02163c5848d6515ba0d2432f8c4282c3058411382148ee7060c01581c1233a1dbe05a89fe8ebf1c045b743e3805a1cdc61787051929060e3208183036200ac308869707c51d5e6e182f51bfd1d2e32086108e7b013c0574183a57607042ff85f50a6602d439c8849102220842fa85fb0e72164c0e083b107760c1c39b87350e96106c0c18d6f1be22a8c6e346e787ba2e3a371d1dd1af11b6e01586110cf71a4c1ee46738d260f8e1ee8df70c2e47746bf43dd8c2618548ee8d8283b300ac39a85ff0bea0eec1d883050a6a1b6a0e9c6131b89060e2828772824300ac30840b580561cdc32386770c0219d42fa827b090a191c8ec408f8eaa0722034c8030ead00ae1de83bb076e0ec40348081016a186c311861f051a0f741838813005627c45ad834f011e2de2015c0b50776188c01583bd1662081a05ac0b50056074c3e740b58056078c03480810c0217d41de83b7076202d414289f106a20f740ec812109162d6c1f18b03030607121f1cb8917562ea45be870504431f4c6d141d9816a27c41ee83b707620d4430c81d9011e08821eecad5005508861d883bb060e1cd42ff85f5102614ec11d8bdf0d822f9205ac605077a2acc01540498e6a01248e4823a80931b043638bf8805701a404086010bea0ef41db83b1009200ac30e862309160a2c4f88351016a0f8c4dd83dc816b00ac30e804900d202d41db83b1009227c41a8802b0c4617d430080690102187424586210e6a0efc955808f10620f7c6ff8833163202245698635155502d66d782631be900ae024822100d202041de83bb07620a1401589f1016a186c30f86e316b6272a05ac3b707620d4403480b516b617d4300808109160ef414283dd811e2b7c5c440b5877a0ec40348081050a1cdc1dd86190cf607646cd8b4b1ba202d4183844f0f4613ec2be41838f1220dc3cb81831bb21174700418387ba0edc1d8835503061dbc1a5845d1ac50f766d4845d1b61060e5ad83bd076202041428737171a2e4c32f821b1b6100ae1de83b1009201a4040828507760edc0c181d916b626ec01583d90c3e36d46d083071b8e1ce41a88af91c0d00ae1de83b1009201a40408285030607645ad802b137507661de83b100d2020414287370c3219ec3738db51b42371c4e7873d04ba381c1a3882c83070ef41d8804900d2020414283bb0d7e0c1c0c1861b16b626ec1ee857c83071afc024806901021894373873d011e012403480810d7e1894373873d139e0ec41dd8307077a0a1439a83df03b22c744dd87ff162e060c361870b0c6e308a0ecc3df0d7e0ec41dd83070e6a17fc2fa88130a762f9436087f6830736dc12e8da28093060c0ec81830ce6188c2fa860100d2020430e848b15be37d40248609077e4aac6b4875f02f235243c3c017000d19ce0c1867303b307643e7468988761092339c18307c60efc03480810c0a01240c186230bea180430e848b07c2270c95584250c121cdc11589bb240a021c04489bd136a18dc4d843e38c46012430486010bfe102c10cc00d000d060e0c18d9b13fa08820c1c06901020ec41de8219051a1864549881100d202041d883bd04320a3430c83bb060e181439c861b0ce601243048735077e0edc0c189cd07c21ffc36182f51b9636e422b8dbb084a0d4c955822d0e1648141f18637164e2c7a0c1c06901020ec41de8219051a18641dd83070c3619cc02486090e6a0efc2ff85f5163a001c29d88130336060c3fb823b0d822fe4565808513ad0f8e56b808513cd0f8639b878707c218e431a8c5287c3)) (q (ReplayFast.packedGroup 6 0xd46d18613017a367c33087030472163c64545018e6a1cac2fd83b7005a32644f98a490346128406383250aa61d742809273075204fc1b780eb02ea2a5a2a7c25f04c6007c1de83b716ca34846d18661239a07fc68182531b1208dc5b444538c022c942fa818109061cdc39a8ba5174e189c229449d97522eac1db83b10e0a0d545c444538e6a180459285f50302120c5d38ba9121e0124015845287ff06043008b250bea120c024802b0e6a0fc45bc845507fe1f344878ba9174e114e6d787f31bf618f4949921e87ff2de422a8601164a17d40c08483009200ac3888b6f1b5e00d41318d19002607741ff802d17022e3a1ffc0491b5e09641308cc90e221cd439585ff0776127433087e519322094413881d103e153c3ea92d124d60ffc3fe801f17ae114c926815116d229241b6832507392e3e6fd83b707620f8e1a883e296cb1cdc1de83b71b6e33b4131825f1a42368c8e681ff1a06094c6c4823716c92e0639a8737192625dc024802b0bfe17d431e86530caa4a4c308844b0d3a1a64928853317aa320c35386c11c052de66e88b6f8c022c942fa818109062d425b1c7790e6e1cd45e1865f17952d4639b87350c5218b45e1877919252d3e31e880e969718fc344c04d0d112cce00681dc96631f7c42746e58e6e1b943bc8b970cbe2e72597cce71bea07bc6ce4b27964e33940f58cd8964f07a40f88d9a964b00ac39b863b0ced2c8e31d8674963f18fc2124b1d865a1bea58cc00101a2033c15a8044962f05bc0b9837902012c562fb85f10ac2156c94a4b118b5e1652587c0a315bd2c0e028800695f3006c0f04adf8732066256bc03d066a054256ac40307912b4e1ca8acf86560c1a565d2d125052b061c9834e957706b43084837846220da55bc371069d2ace1bb82a707812aae30d83ea954b10141064aa38a0a0f4a549c4a707d52a3692d872694ef0cbc10649df93be1f82520c69d099a132c2898582947f11a44ea430f865a1be2185c30f075a0c2a51dc4e7079108962e182248b07160c2c486029423139c1e549fd8d3a133a4fdc0690f3527c607480e31fc1279e17c81c893bf1cfc10b49d7880a0f224eac40107d5273625183c693971e0c1d449c384ba07224dec0dd1d1526ee3ef85ec936b0f241e385550b6a180a4d8c14100892126183883d865604aa41dc25d042d20de0f181ba9067159c08042d985b206fa137c61d04de07ec0ee444988920f2a417c5050a123ed2416c29917e1208e0a080fe901f06b4949480b880a003c02048098072034a403c5b10b2508960ce8224900b067c93342238056088a401c367185112f622784bc8fff0ca494b47918cba1e42061c19f01851ff6398930a8fef284494247f5833e48523f6c049166506f60d081bc87fb1cbc1fe47e58e6628fa3e1c19f2611114e229801c8dd71cc43754167833e059a0b2c19f02c905a60cf81688e4b1cb439247278e5a1c9a391c72d0e451ba639886e88e331cbc38c40c983460322062c1a301891a0e3998682827f068409f413b834204ea09cc1a1027104f60d0813c8e371cbc38d471f8e5e1c7a38bc72f0e2d1c76397871c8f4b1f0c3d2477b8f861dea3eac80f0fa91e0e40787828ea3200c3a847df90461fb23e9c8230fc91f3e41787fc8f8b20bc3fa47b1905e1ec22f6c80b0bd91f0640485ec8f7f201c2f647bd900a17b21d4c7bf07511eee3de83a88f6f1cdc0158674830b06740c24187833a061a063c1a3018d06260ce81888d0f127434344fd8ba613f23dac73524a9107e0d5841e82fb0da40be429f8b460a7a3c4c019236d1e1e01592e68eeb069c959476f834a4ac239ec32f24811c463bc920681ab06ac06a40cf8356033a069c1ab01a503460d580d082df069c0b74173834e05ca37fc02b2339066e0d2819a832f06940cb4229836208a2348c7370d2105460d48150829706a40a5414d835205320edc1af03b507760d781dc8dfb1cd437f41df835e077a0f0c1af03c11bee39a86fc8df31cd437d46f78e6a1be2373c7350ded06ee0d681ba837f06b40df4199834a0662116c1b1045908ae0d8822a8dc7012c3da450b8356142a09bc1a9026d1b6e01591b28cf70dec92f4673809236a2325c61d183512361d485ed24de1f02243c7b707510e761d487c30f810a3e30d847f051300541f7422f8196029210ac5050aea46f20b0c48d0be6121a093c289075e0a3a05bc1b1016d02d66f185051bb5012632080491ba2185437140498c8200ac0d88049016a1a6c30840b58092049c01587350bfe17d405a86990daa1b4c29a8303156d02d6024802b0e6a17fc2fa80b50c16193436a86d30a6a0c0c0b040b5809200ac2ff85f5042a02d429a8303236647b20fac0e91bd102d63b782150bea180405a864b0916012439a86d7060607d46fd839d1a3211743e2878683eb07d40244215816a192c09383bd076e0ec46ce8da3051a0d4c0d8821500a608ba325c1b1076e0ec40278b150092049c0d886db1b3507d601587350cf61b4a0b0c0b5024e0edc1d88d9d0f12368a024c1f502c2049c05a81b1005618042fa84830eea1eec02486730f22192c6fd8de50e7a104c21592b48c97192c3af404982c2180405a85f50906049c3ba87bb0ce61e44024864b0bf6164438686950e2217fc29986e70f8b1cdc8ef87b8809317fc2fa85330e6e1cd47038dfb164a) (q (ReplayFast.packedGroup 6 0x1ad435b842b199606e432d401d8c261a8c6fc8dfb0e4200720aecdf71bf61c844f6844b00e9018603086131021018e30b86130a9e35fa030c03500c2018c97486930d2e1a5411083ff0e6e182c32a86530872112c0ae807504760064409415d8bf617d42c786e502ba198439b83bd07761bb43908da11bc6097c0e185750c5e2d0c122820682bb198439b8c17181e1c0c6f285771ae9018e01580350036077434986970d2a0ffc39b860b0caa194c39a844b00ea1b9422986a900e901861ff82210ef21cdc30586530856195401a802b0872112c6f08df708261f643a783dd1b3e018400d83c907da13046f780e91b8901860158d01046210ac20283c319d2018c030815d0166347400a81dd249a040c96243dd84be0f4e1ee8db284431cdc30586550ca600d401587350442006c0ee844b093a00b400e8bcb00ea0f4c6fb83e3138d12762be87370c16194c01a802b0442006c0ee83ff0caa183c39a849d25261a4c22982390dca1aa61e484f701ba1af224ec7370c16194c22580350056088400d81dd15f219542ff85fb076e1cf41f183ed07921b3c24e8123098213e40b980fc87c71cdc3058653087237842258d01006a00ac110801b03ba2be432a823108560ef41dd840517a633a410783a31b66085c3cd87512386018420980b3089e34741f183ee8afb1a8439b860b006a00ac110801b03ba195439e87350afa2f243548b748afb1a8c39a86ad16e50f4e35086a70e7a2dda110c7370c16194c01a822107a615f403f80350bf617d421c858f17822fa41ebc735179600b41de83bb07ad15f639a8221179600b401a83bd07761eac1ebc6350c662c1c5528b9c844308841e9c73707760ec434c83070d2a1cd41e98dc51c06367c6fb82f5170a189c5c143d38e72184c6cd4221806a0eec1d8822125d20c1c03f87930e6e182c32985fb0bea0edc1d884390b1e0d4c5848b8b0e0a2efa110c3ff006a1cdc39a82210afa14c4293872b170a2e0c5c3865f07a62df41eb871116f515f601a80190e6e182c329802b0e6a17ec2fa83bd077615f436b83ed1c0e3684202843919d608346fc81ef0b2a26fa395c3ff0e6e182c32980350bf617d429885270dca1bb439083d30872378c2c78575177d1bb65958da287a70ffc39b860b0ca61cd42fd85f50e421c0c21c858f1bf22ef43138bba84430ffc39b860b0ca600d439a85fb0bea0f4c03f86930dae1bb439582210eae2f143818bbb0872163a3abc2210e6a197c3ab8bc917520f5c5cd86331b3635241798dc08eaf197c39a85fb0bea1c0c3518bbd174e10642c7472b9b8a35341798d9e8ddb1cdc39a8b851706197c5be83d716f618cc5c843d38e6e1cd42ff85f510262e145c3872b0e4215f429b84c104720f4c376472b9b8e03846a947118c6637ea376cc010cc22dfa372cdf10e4237ca317cdb70e4236d2186c6010bea0eec1d880150032006c244830d0c5d1af669d87211a7118be418882a8a9f0e8c6d743ff964a0ffc0c08dde87ff2c9401a802b07fe0bac57c85019b3a0bac39a87570f9214c436b43ff806a0ffc592807f13fd114e1e186bd080a49321ffcb250c0210342fa845309120ffc01a802b15f212746e187890da112761dd83b106110ffe39b860b0ca619542299205164a346c300840d0bea12246ff803507760ec41ff801903360c3424e8ac5010a020c3c2449d938a274404489b287ff2c9468d87370c16194c32a92050c0210342fa8489006a00ac1de83bb07d6127467f83ff080a0e8c673820d165e2d6c05989c0893b1cdc30586ec88a72c946ff87370c16194c01a801508962c943058035005637d41ff86131bfa01d411c880f160238021ffcaff1be90f8e2fa83b1015a04940cb43d38d4a381201ac1810c022c942fa8483009200ac39b8735077a0edc01a8ddd1b56377c1f183d30caa08c412983ff0076365c12f82170f2e46840e2862f0c562f0a1ffcdcd1bba18042ff8ce108160fdc37243d3830200d45928ddf1bba18042fa848307a62d4437243d3830200d41e9864f1bba0f0c98282d087a7060402480350c1636ac1f18b251bbe37746e686010bea120c01587370e6a17fc32d8231078e0fc420583ff1666365c12f8af7042e2d8c3cb91ab23420f4c0e484fb0d8a1b4c6f143ff8e6e196c9288c7705a10f8e5928181009200d46ef8dab1b9a18042fa84830e6e17fc2258653078e18f42058de5239a345c3c882630939098639b860d0dda0d5212cc42b0cb500d659280351ad603946e140358302180459285f5090601242ff83ff0dca102c01a845926261de422a8b631a2a4734004825901522f4c1aa80bd04c24ae21aac737077a0edc0d6860d23cd098633980490e6e0edc1d88aed137e0d446dc8635068e2e3212cc6730302012459285fb0bea0edc1d880051ac602f495c859506aa15ec1a58b8a817b00ac31e929315a100d630085ff164a17d40c0848307fe1b94205804900561cdc1de83b708a600d431e86530caa112c12981ad0c221a7434c85330f721fb412f8ac9007707fc599403588a6180459285f50302120c02480351b6e36bc39a80bd005a189c64c40358c022c942fa81810906114c38885ff07fe1b94205801f00921cd4130825904c600d401d803d0a9e02f40168c990a02189c8e68d18817b0edc1d8866107c500d612f871100561cdc2fd85f51666) (ReplayFast.packedGroup 6 0x1cdc39a87db0fc21eb439f8217046219540dd860b0c7618f40e58df51bf61b540e9c7d11bf1073600e873b017309840034075803a095439b91a90fba085c03a841281270604227849d26250186309806080ff0e8c0248181003a00ac30085f5077a0eec103820f0c9609d40e684050981018605c81d30c820604049807f00c201241d181b100560ef41dd86110d2638140fa876907bd074e22980b880ff012403f85fb0bea164205cc093030202d405c82d08233072c36a40b9812602e40e989cf023202d40c0801d04aa0ef41d8822104760f4c1ff83df03960a1c37f849d089e2c2430991fb1b650ffe07480e11be6355418186fe87a702d401587350daa1a6c30980e91bdd08ee04980b9139e046405a8613259d088604980b9139e04640c0802b0bf617d42c7869b04421bfa0e9c093016a074a05cc093016a060400e802b0e6a0ef41db83b10c1618ec31e86d5050e072c1a8876d0afe0f7a05ac181003a00ac39a83bd076e0ec434986db0da61ad405a863b0c7a0a1c0e5835101720f7c11d8dca817317ec2fa84bf0b1d02d639a86930d6e1b6c0c0801d04aa1cdc2fd85f501724c0c329842b016a0f4c1ff856b0b1e046419e841b01d236ec8fc84148837060420d8dda87ff1a4c1db83b10e1a0d441ef882087a706e48c840b59b5a03a46d34093830217ec2fa83ff097202d431e80930d2a1fba049c09307fe02d425e863d0c260f4a260c48907d512f631e801d04aa1cdc30986550ca608c421582170f36470c20a856b0aee1c3434a8d6c816b02d454283ff816a0ffc2b9449d80561cdc59143ff81260ffc8fe841b8c7a007412a87370d2a4c0c329870f0e1a08c410e842b0ad636b44ef841487ff18f4015869d01722aec30986151b0502e601580b90e921842049c0b50302379431e87370caa194c225809305a10f7631d8610844f277c20940b5816a0844380818115da2d1c1ee822715ba189c1ff42278e6e1cd41138703188e189c62543dd8e0202d41088b4703022bb41ee802c87bf106c1ef406d8e6e01b432a4215803a00ac39b83bd07620a1c142863b0429087e0158737077a0ec430681af232e0a1c10ac47f0ce902d605a801d042a06c402486412606087c93a80070f6e04821efc3df044e2bf2229c6411002007220dc7370e6a106c1138703188e312c31a8b2088372b741ff8635168a1c1458d43ff8e6a32ec3828c40842b1c040c08db50c2636cc10a8db10c5e00b45768b4707bb189c39a8cbd044e313210ac1811b5600ac39b863b0cea113c1df8673047208546d643bf8c7600ac39b8675003a0ef41dd83b7076211fc8cb86110d2e36940748dac86ab00ac1de83b105160a1c00981de83eb007439b864103ea195410e835483eb1c040c0801d00561cdc2fd85f5036219043088655043a07d41df858e86ab089c1aa41f5983e31a43828c66816b02d4309861507fe12e43b181f504720f721f1c64115750f766c183a31b6507d6309861507ba0f8c00e825523f207d21ffc6130c2a0f741f18701030217ec2fa858f083615d41ff441b8e6e1cd4632862718c50ffe380801d04aa00ac1db83b11afa0e8c39d83511b5a0fac6138c25089e1f8a1f1c701030217ec2fa83b7076237846bd82390746163c1a88c1f06ab309c3818c24816b1c040c085ff0bf617d430980b507ba06043098355003a095410d879b238607d414687630aea105a1eec73507ba189c637870518e10f7639b802d0e0a31aa0fac181003a095439b83dd0c4e00b40fa8c6a87bb060400e82550e6a31bc63881f58e061f8c39081f5082902d66f082390b1e14cc55f80b51b990d5602487010bfe17ec2fa8db30472163c29987ed157d0a360c08de300561cdc2278b23239d088e6c08d850fa23622090c3bd0762005400d828c812700ac1de83b70d2a203c387822304a5018600e873723be024a00ec121003a18fc030802b0e6e1844329843f06a9048600e863f00c204821ebc26503890c3600783ec803b0184015801d048f06c43a5404b8c82091c025822a84b3246c32f8916844306bc30841f5885612f203ac23104b100d696887be803b018401a802b07760edc1d882610c2218f41a8801d03ea1afc18683d7060e006c0ee83e30e42088403a8db307ba371203ac061006a1cdc39a86b50d6e01d466581b925910f76390802d0e6a0f721f1c3b103ea0c3400e806100560984308863d076e0d4459287350bf617d46d88dc3068e0f8c6268c4b0e063104338858e87c71b846fe82390da10f5e18681f5003a00d4030802b04c2184431e83b707620d4459287350bf617d457c83d71b6214046e1841b068e163c5f282390dc237f21ebc1f5061a007435f803500c200ac13086110c7a0edc1d883510e6a1c8401687fb07ae097c6c983dd8c4e0d1c626430d80c200ac13086110c7a372c1108e05047708e440b42218c2600720fac03500c200ac13086110c7a07d4703807f104107d60fa8db51b8e0d1c00e806100560984308863d076e0ec41a882210972184c3b142219bc61cd42fd85f50b1e37c42ba877283eb0eec030803525d60ec43c38305038201fc0fa91991b7d07d607480e31a81007601a806100560984308863d076e0ec41a88dc11b5e00746fc807f03e9007601a8dc11bf60d1c5928df500c200ac39b87350d7e1c8418687ab189a077400e8df702ba)))) (q (q (ReplayFast.packedGroup 6 0x994262477187da12941f7409f813e086a3b6c427094610a23b4c63d0d2a1c4a3b1c66b0eaf129c348430d880a0c32325c6410c950fee251869d05a21a744fe83fb09991d4e322842883570ec42e98426834b06ac0d2801508e6029a3a8c165030a4be43b8474f86de1c6a3a5c32f064e077a0aec60b06ee1962056c5af0ba20572055c0ab000202b22d9c5b302e91d2619392de8e7b011401f85570966088a39dc2a5094210ba29ec3250aa604f46a280c68a7314f42f885388e730ca494e4737864a1ba239ac43b078d1cae2ae855507d91c46126824904411c2e028847308491bfe3008a930d211bb615684830c0211fa372c6010d2212d402146e18c42491a36dc01706020782368c2b103751b3e25980d2805b0034016833125bd00b601f841f00591af635e86cf08b2117489c46cfa296115c89f46bd9e263c2c22a8f0c8d5b091432b46a98ac61a8e2af83c88ce7155c95346718472175c1e48555044518c61e58427078e15742e985af094a088a280c5d10a01180e19583048487091432c4049848601243018631037d192e000822d045606ec0df862d06e2192a318c3710c61193e323822a8c970e44318c2a9044118be2dc81748c5b06fc19781ba8407080c96f46038486012419781be88ff006c23f460189621a422ffc1ff0bf50a06009861d050207822fdc1bb06ee4b7a229c64104820ed422945f580a610922c1c03702a115fe2ac86fc8afb188c57c45738ba6175c267454f84d20adc15981dd000208aa280c55704c1066e22c8416824b058400d83970bb60584244819b0c46129409283ec898b105c3a9808c8983176c33f44bd855e0dcc110449d8962102a246c1ab035200340ff803e86ab187c1aa4483894e19bc156869088ff188c1f5445b8c0a114e32c8655083712b434843ff8bb206521fdc55507c3175c11143df8c321b4a1edc58d084d0c3e366830e87a7156437d43c18aaa12fc29b43bf866e1bf21dec0ed0a8e04ea1ddc31f0d4e1ba21dbc5d9024a0e5c0cb43b188722c7a1d1c567067205421acc5570aca04ba1abc56702990d5600c853107dd0ba62b386fc85cf1a6491242e588960f1a168c5b10b6a133200ec01d15650a3600e89b4851700745204275803a160a130c01d08b508e600e83da844f007493b4223803a180a110c01d0781087e1a3834b1e9d08761ab83ab06b1085617383b305c9084634882ad047e08aa0fac1af13d507662398428806306c401841d38b9e0e3495141cf871a1c9a0e6c5cf071a12320c1ca650216282a0c0ca5d021a281a0aec4bf0b2104c6306860f0f41048697d87768233115403140bd89d20f2a05ac01b03bd027e4fd808c80ff0fc403ac45700c747dc209406180360fb2024c243037500b600681ff008900ae0d89242803b1cdc00e818100c20fc40158ddd005a19040248de50caa087403f87d7039e1c2c3828182809301d4016c181005637740168de50c7a273c387869505a100b63808181005636ac6ee80610e6e1cd41db83b10c5a18a46dd8351068e3112015c049013e00b40158063077e36ca024c0490056018439b8735077a0eec1d1864b040e18c43168629169101260168049005611fc04f8daf0c96366c1d183bd0776081c6bf863b089e007412a8737106a1954215920504421f6c8d081c5164e028600783fa813f00ac31d802d0092113c00e82550e6e09d2049d1f9082500ae015801d005a087c09080490c0206042fa8489013e001a015c02d005601841f8801d02420fb40c085f50e6e17ec0d88641074601fc3088655043a01d404980a11afe0f7c262858e814300b400e8121005601d432081b10c224ad421582110c2a018c6fa8df702ba1a4c6fc4093877a0eec1db83b10f3e37ea03ac01d0e6e190432a821d030204c2036c1eb0389012603083f1003a00ac24e812107d500b603681af0126374401680bd1bb100b60498dd100da01d424e8dd30092018439b87350c2618b43148dd5005a324c05a87210519024e0368075093a01841f8818101264c4c1e7845507ee339c1e3844b0142193c57f80b983fe06ea050c01d077a0ec40248075093a0a2c00981af00c20fc401587370bfe17d41db86550c22094c0ff8355008a1f2c36781230a75024e00e82550e6e024c050865504c2194a050c06107e2028432783c6814318f4305809300da01d424e8061003a095401587370e6a196c215822708261f6c3d6844b017208dc05081bb03fe072c36a81191bea074c6fd411987e20fdc0ec8ced19ce1c8467540b980c20fc467e80b907ee0f8467c81ff199d02e630a8cfc814318f4305849d00c20fc400e825500561cd46bf822302320f82049c06d00ea1274024806107e2007412a8daf078e10ac6d886290d0901d60c086010bea120c242863b25c101b6024801d077a0ec41438285093a028404f80b880c301840368239172101b6030801d0e6e37dc0e6806d0c820ba2036c0611bee07340c08ddd0e6e0ef41db8daf00ea0854049863b093a20d40368655089e10ac12981f50825024e03081cd003a00ac1de83b10516027c6b480e71bd21e2406f8d4880eb01846d781811bba3744049807504771f1c1e841cd830201846ee81cd0092024c6d780750f8e08ea13ac8350caa09862158231044d08ee1e88dd0839b07341088062844306042098ddc83eb018400e82550056) (ReplayFast.packedGroup 6 0x1b440234c23829a30862ad8561099515f62b0857c983f3bdc77d84551de906e60dc86ba98370d2c60bc347202d30561d683ab05bd304e1cb812f032930460cb8199002204ba607c00b02512da6607905716d245aa607cc0f22e615ec82c4c0f8aee15d48304c0d879e1182604c1af0609301e43f800698030dec1294a93872a2a4a5fcc2b104a52fde34b86ba85ab20fc92482d497e722f40034bed86ea0d3a5f5c4af0cad2fa625783c6978712d45e14be786f22f125f2c4f702012f8e22083c697c3188c01d47ab89c61eaa323c32b0c8d2f7e195930c93db0c9c4f64bdd8c761a3432a427f84fe1b6a5edc0fd020216dc0b946478ab64c322bec0f9029909e676c8f1d0af63c9a135c27904d5153e323861d0a9e19da0b0c161204a40742ba901a82c343142bd8579217d04960b081250bb62b7c2be4bd9856e06ea5ebd10d205e15ec87d4b2b96564414815857b21ed2cae59585790aea40a2595cb2b20692ed64e38bb4848719041214bd58b6210642ca4bd3a05e05e47e54bd1866204a25e7c5390a6e155c1f5423d83f608f25e5c01303b52f2625a86908f671ecc4294bc581ea4a623d2c7a510a52f0e15c80d0847b08f40dd4bc1872a0ab41104bbf8ac61b9a5dec6950d761ad42b183330df52eee34b84e709952ed62aa83e0976716bc2aa85d104452e765ce83c8974f0e5c1834ba58ace0ce437d4ba3835e06b4844861521bd2e862808437047210a25cec3cb0a0213325cdc5d304452e664908925079e24a210cc1af04312e5e12e826522312e560f483d697270b7496f4793870a1e4a3f6c5a70fd9074e39681d28fab06bc3ea403b801a00ea016c3b9005902fe39780be95f3005457c4a5f8c3a297a217c495085d06ae31f81aa9723097477641a5802a01440d249b58aca26d25c7c30b120d2e3633d81028dc306bc370426b84d608825c5c5f10b211d061b9834e884706c43a041a5884606925c4c4710e992e162bb9184970706b491c4b818bae1b725b9c1b116e506960288473002a06925bec5d10b250a26239828896f7185c88d4b798d2a1aea5bbc6450f992dd6968871e96e71a4c91447d58d261f525b7c57722512da62bc916c96cb0ca4183402b8d2a00aa5b1c04500820ad41034b5b8462195a5a8d1a123ad2ae60bc826515712d2617a91d68e8319043a04b47848a06ea5a2c26304352d0e2ba834723f52cbe9078510965715dc87f402f805e1ba2590c2f716411d7e321875e834b0fac0d283ee891b0d1c727424184820b6201dc48d007526fe90b8837831210b62168852834b069423989bf0e151d2e12f8217106e071205cc57b082900ee2ff803b03fe02e40ef92df054e0e543a58220964f0d1c81a401d8e960072592c6bb0d6a0ccc1e947738c8a1dca590cfab05e640ca58fc34506924292588c6490ebd2c261a282f323492c1e16490bc811b09940464b0186e20b8a57fc2f91f0d1fbe18a87ee889b11142264afd88fa11ac1114af98a5611f41f7468588b21a1257bc39505092bb617991d695bb0d248904ad7865a1bf2568c393032d2b2622b91bc958b00fc20f8044957f2fcc4224ab3858a3a320fbc1f713b6209a1efc2c7058a3dda107c51d07bd07860ee81e10652083a552d0ad03de422a54bc40907892a4e155822087ab141c1ea4a858732065a52fc27703c129762f785f70a69113622682229483174c5884a078a4e0fb24ffc2b3057201ea403c429084a174440349fb85c20de407f49f386e20b820e6c19d039927b61c7822087c310a43b683e093d717540ca49df9dae3b6c22a8ed493a33aec75c83451d65273e78982c71e5909464e78eb1058a3c52125c251049608824e7c2c7059e3ab23b9c47108521dcc21249c78b5e16d421349c58ab604024e0c525099526fe2808428936b156c1f349b3855a0a120e6c72d03991e4e0d087928fdb15343f647e583421f920e9c19d03a51fee18a87fa8fdf068c3f7402d83fe00b2024c391009118c63188424903b128c40e442f853210ba3a4c3290e9106ae21c81aa85cf190c17343bd863a0ef2061c72f01851f6632087d88dd7154c375474f8b5a1d3a105c4f70791082610583b9041120d632187988c97091432547378aa61cda1e0c5d107810f6e32483da87bf1a641ef46b1801e1ac21fec5ad07f91f0e2d687c29027005c40941a580a20692030c62300c10ba619c82e8861f1564187435786720d5a418c56515ad20ae0d69208904309140df481f8952034240ec4a5078d205e22e82650f4516661d783b90609165e2cc85ef0b2d204e310830303c120461538284901f093c0dd442f8cc610ba400c2a9072a072c14247fd87720ed416f47fb8716151c08786c70fe7070c09e82fd0f5e1d92375c3250dd51fbe1af829d07391fb6077813f09b249743b347e58aa60c9494347e38b5a1c7a3e5c6930f961a423ecc24504511f5e17a8934809b013421347d58c4218423bbc64100a61dda3e6c6190e811f2e30c83dc8f931a6c91047bb88f21d4a3dcc0db1a451ede31f87768f5b139c3d5c6970999048609080c88f431a8437e41cf8b9e073a3cfd2fb0f751e4e0858317139606223c8c6d50afe488a3c3c19f034606744d3803914bd1e162b081508ccf098c33345f58c9a17d23bcc2b101a913ce27684f304451dde21c84268ee71d342808aaa85030c0c14044c588b2)) (q (ReplayFast.packedGroup 6 0x3e5214fc21f12aa15ec2bc8f8c84b70b1416780f3229a459c828857b12fd059e0b382cb0891092e307860d03cf1c3464741b78c1a19620b3c4490b5e092c639860f0c1a1c4c0b388d311d2225446b88e302ae1c1c82a82c5058e0bea0b3c60d0b6a19640f381e50b5e31cc2cd8167036e24c444d891f06de0a7c19f860d0c1e1c4c1a0825b0e5e0a7c45587070e3a3724565429f8e5e067c94192d124260ff41a5816484b722bc4c7819f02ae0a7c6af923482cf16d42d781e503ce059c002860d0c1e1c4c4e38c7304b624c4457895b131e0b14167815720924154642857509c6412a12dc1e703ca16bc2da8c730b361cbc402819f06de096c48f892b02ae1c1c1fe9055108a0cfc1ce425b8e5e07ac0f381e5035e06c416282cf0e3e20e442088450fd22bcc1ce825b068225544a6890919262044153865d01021a0c4ab8c75129e16fc1a1c491081e117a1a0c34106864152402c0050b5e18344e38c731136227c45582c5059e1c1c8a7905522ce15dc271915682cf1834307871318e6166c1be83ab18f6015c4028c950e5e059c44d889f11560da416282cf0e0e3724565871e82cf1cbc639859b033e0dbc94192d124261c7c1fe8167192f0b3c1a5891e992b31cc2cd8931115e256c4c78367058a067c0ab8d5f246a059a402c60d0c1e1c4c6398c95126222bc4ad898f06ce055c4028d73068e357a64acc730b361cbc3fa889b113e22ac1b487070e3a21141ce8dc9068a35c2224c617049631cc2248c9511a6225407988de992b07ac63980db0c1e1aec8ad4c93835e06c41538286889331cc081860f0d76092c7c282fb18e6183c35d81eb1f250bee0d681b111d2225464980bf068a015c11b88d7119e0dcc1a783af04a5092e639824b11a623a444a82fb11be03cc3578c9885f731cc12588d30bf217bc0d786171952092c30b81af1926039464b8f6a8497185c64a85f90bde06bc12582fb0b6a16bc2248ca9858a13cc875444998e6166c30781af0c1a24c444d892b06de1c7c421874302ce015c11b88ef18f60dcc389891f0e0e40d217dcc730c1e06bc35d903084973254639860f035e092c16283451136247c0af82cb0d76112474b42cb83620874307860d0b5e1c32125c0eb18e6166c30781af000a18340d88d9121d6363c35d86b709c6271c2da85af21ca438c32c86530aee0acc455898f12560d9c0af82cb01da1c7c74a888b1072211403c835707460ce43d781070196092c1be839d05f60a544a08ca795ee245264cc60f035e1aec0818f70992f17e42f784ee992b185c63985f90bde183c0d78c951ee213cc35d4c9598e617e42f784ef0205324e47480c311292dbe5b7912e992340ec2ba903c991f06c410e4c7398e6323622383ca8b77111c2dd4c4b8362312c81e4c8b92b625643528950990b06c40ab908520860d1c8284c83a0ce41c42ba9084990300f493d405b80b2016c47b4c7d804a032263dc60d035a06c432982b304a531e600180050362222c447836f0e3e210c3a1816702ae26361a78c068f8706c44c689970f861d0c42183fd0e021c1c1a8895898ef06c4380870706a2227a63ac1af036219bc1434c738bf217bc0d684f309de08523fec1ad0ff92ade1c98ab698e306bc7a28f7105e63e12637ce591cee0bd47354c6d854a031a635c3b507720b8a634c4e9034d319e2e9822293cf279c3aac1790ea931962e985af09b62bf411182271399318e00083ef18c3181c2654b9b825604cc2b08b9a940f00645034c5d828204aa62dcc5b1c86392c1648e1698b7316c73782cf1c35316e16382c51c3d315e73a8e47058e39aa62ac5d7078e314e251828c9483132c52084ce98a303a48264c4f8d2e313627381a697b70ecc1978bda989741d41a3904a989324ec00341a7834e132a03fc3cb079210ac03f4b9d894a12c441a41a7834e2e7200ec1a700392a4e0d38a9284d7069c13544ef834e13ba5e0c1a717812ed60d38bb487c3069c1f04bb3834e2eca4f6c1a713d92e860d38ba0889b069c2264afd834e2bf23b9c1a70ee5092e0d3824a89e7069c2794711834e1c42325c1a70c951cf60d3873c8a03069c28043fb834e0fea25ec1a7097901260d380488ce3069c3384631834e18c2146c1a705190a2e0d3828a84eb069c13a4261834e098211cc1a70471089e0d382268447069c1114221834e0882623c1a717e2109421483c317660f9a5f8c40117b310cc1e347bb80a21eea5adc72d070e2fc2340c0730ef109261248bd88ccf20548d4845d04c6199c10b868116b531160958b9b865605421ecc1a7080a149c1f483ed0c0e0f641e491a705a2128c26d8b9a9887085448f46e18c7a1b82620c439079530fe30f86d287b30f641e34183830629fa61ec001008130ee21c8c398c7e194a61bc63b245530d631f8658986710e41ed40298052071a615c1b100224b02582c2372389270e5828b3501122ac23dcc6910cad06a64e19202834f06a46ae81a701ce36f20d4cc2b034f1ee40d381a909d203fa208d1bb082130c690d808a985f10e41e34c2b81d2069c0d480db1a5e03fc27b8c2a985b187455d49c3a346270a55dc63b157530ae6f686131bcd30a634e8b82984f112c12947b98f72349c06c8d5c8f7303943dc44ef89de13d41114c25866e0abc1064b0380122c0a419c56102951b462da84f88403157c41940478402) (q (ReplayFast.packedGroup 6 0x17cc3078003000a06c40719155099e09d42ea821d12a6045c5f9406d831e1a9c0018005035a17442ec80af04aa0e0407090b30eb60cf410d8797234201b48ae475b8c1e183438ec7150f550e062e8860f0c1a1c342e886a7191e0e043d59011210e148c1a2918b0aee25521c0c5d10d4e05ac3d58fab068e148c4aa857520e5063e353860f035e18340d886090702063c2e8871d024e19d41568af7050a0e4438a875b0f8605ac82f852d1f551f0e8bc852d20211d6e307860d0e2a1d6c3d5c6a722d205ac829475b8c1e183438a82f31282252449a80e50e12421a38ec18f07021a9c0d7860d0c1219fc3ad8f1b1e2e3cbc296825f0e391d6e304860d031e19fc1c086a7035e0974487845922ee458c296871d89ca0c2c1798906831f0e0435380030c1a18241f78f1b04ba063c48784590cfe45da0c7c3810c12000c1f79143031e03847f943818eb60e040d881af024e183c306860909f617442ec8675055a0a141c88715082e115c56488c112f6253c384815b210d105e3538f3502d63b7a1c0c1b1035e1d6c093865d04aa183c3d5845712e60e042678975082e15dc2838fab031f06c40d781270c1a182438e818f0d6f26cc33a44178d4e455420b871d02ee027c1a29072882f45540d7830b0d6e3ffa1c0c45704aa16f435381af0ad617548fd841712f6166c46083810fb61f843969217061647bc8d0873f10a624ec04581c50fde20ea3d5c1ad1de21eac792854b09ce185c79947ab81d23c5a3adc6a70c1a18243d5825d04be1d6a3d5c60d0c12243c22b84550eb719fc79745f98c1e17e226fc60f09be132a38ec60d0c12166c33f46b785e624ea353c1b1035a428c30a91328d070aa414245f98aba155c26545ef8c1e183438645bf8186000c30483ed1556175c2ddc469044516de22583ca8b37000c0d7812b15a604ca2a5c60f0996174426644f38c1e000c304851f07de174c26744e5835a3efc30a900689c7183c2ea84cf1f56039c7ff445f835e06b400f802108bd126e24d85a9018a1c74968875a88bf0824469444981e603c443843df8c1e06b41ddc6b504290bee001800512aa05545f942d1835a06bc10441e791ca239c31988d882db304c0cc40c383ce32342d780c30c1e18340d681b10e260b4417d83bb02da05ac2bd9099163e25520b6cc8d0b5e1eac272860d000a271c0b680c3035a42a47b082c921850eee64685af05a21eac272860f0c1a1c4c0b680c3035a42d47b482c921b90d064ae866512110bee64685af05a21eac272816d018606b480b902305923d2a0f3c60d191a16bc30781e685a318340028c8d138e16bc061860f035a06c438982d112aa092c165909906924052125c1ad05f505b6125816d24c64a2c0b685ba85f7306c165c1ad036242d458f902482db030c639860f0c1a06b42d785b70596247c0b68713068a0d1c81242d18c1e18340d6871302c105b648f889b1262183c306892b0e26055c383905482d715ec1a58954818717e42f7816b09de05ac061824b036217e42f7816d09e60f7a0b6c16b0186092c2fc85ef03623dd416784f3223505ae061824b036205ac0b683df053f446c1678f7482db31cc30786ba82d731cc306810302d605b42dc8c7b0cb1092e6468c730b6e16bc125892b113624c4307860d0362247c38981570e0e4112061d2650185059e7ab82c520a1030e0b38c730c1e06bc30681ad053e16d42d78653056e092c06186b7066e081a061cc7301860eec306829f0b5e24ac307891f0e26185c642429f8776030c0b381af035a06c414f82af05a20d0412942d198e6249c30786bb126217dc2f78057089a0b441df82fa853f31cc06189270c1e0eec35d893102ce17dc477829f077e08dc17dc87b125e03bc35280be853f31cc0618167020620c449085f7066a054401b8861093e007c493860f07761aec498836f0b3623bc1df8237046624bc06486a516ea1d6a12dc1ad03620dcc12940c38776059c63985f70bde183c30681ad0362030c32986550b6a16c4226843d055e094c35d8373053e1c4c12d42d1866a001403e8079055e00dc93d429f98e617dc2f7860f0c1a06b40d886530caa16d416885b1089a10f4157825302060dcc38982fb043e0a7c4ad895112aa1abc64140c382ce06bc0d682b701860c7619a82068187059c15b81af035a081c1dd80c3111e03b418e8c7301fa059c30781af06520cdc4a389970d6e154c30b8f851ee20bcc17a806516521ba2061c167056e0eec639860f035e18340d68207075a0ecc19b83350d6e03f422f80c30d4e1abc4c085b50b5e196422487c2818706b40d880bf01863e1402b8237068a094c1a788f288bf166c30682cf01da03cc44385b50b5e196463c844980ae31ea1ddc1670892138c2d788ab0b6a31cc44d88af06d2117c15b859b0c1e06bc002860d035a06c41038209075a0c441948337066a007c32c8c77113a22b435b80fd10e231ec38e86a70aa601e4065883f050a0944935927311320eec09e825d05ee43aa271c8af056e31cc44d85f70c1e06bc0d686bb114e0efc0be88ad107e0c7c2a59273040e082419a801f10e203c409f445f856e06bc0d68340889331cc44d81670bee17bc307860d035a06c445786530caa16d416885b1087a113415786bb114e22ac12986af06e61c4c44f8c830e0e0d148b343418766081a17dcf89058e) (ReplayFast.packedGroup 6 0xccc19683b307720eb4010886310c221ac3f48057089621a4248886d0e3b0da42d4871c8fd321840d781ad0362094c42e81b5154a0aec1a78864891b1f0c199833917ca12323e9c94112560aec4aa448d82ea1bc437a833706660cb41d983ad0c1e1aec27381ad091a235446987ab0f82185472147c1835a1f4c17a87c11c991f4e0d781ad1c7e0b1470c448d8c1a00141e18425035e06b424c848d08161f4c2f98e5f1ca638fc70c8e570a660b142828928891b1264061860f000618340d8860907de27545d982230bb214b43868351091a1ac449a810b117912660d684988f87084c0ba86f1035a0cdc199832d079213dc51d87e9126e23643a887c30f561f4c0f58e428fd31fa4013802310b51fa6304800307d61f0c3e983f70c2a39aa3e9c1ad0fa61fa43e082c511aa07ac70e47e99c2e037472247d3835a247446987ab05ea07ac72647c3835e06b471f86151cb11f0616282f51c411eae0d78c6e8f3b07ac70c44998932390a2d9c34f129512360d885b30f3a12340f58e3c8f3b0d241a28e668ecf06c41a747518042009c43346b1836238d47168e2902d6388a109c33306722f94109462f857626322d9c1af03622e8c1a38e60893306bc24c43f7835a390c85383f72159168672682f51c7d126672881eb1cd512360d681b11c821234721446189e6088a218c2f305ea3d1a1fcc8d5004e24da109c175042612bc1dc844b01a9084e10983c687ab235408788e086c30d8449f810b11890d86086810f11750cfe45088a9079e2292166c0f101da229a109c1750dea1a84061860f000606bc002860d03621824199832d06720ecc1dc83ad0966088c06a80d30816015c04083cd07de17442ec870d015e0d44143865d25320b3419f8213111621cc1fc8c06867f24ac45c83f9123d084e1b4833f0fd60d8438f884110861f4c3a1821311462294248843086c3179c2d4846112d50cfe1b492d124261c7c10985a911450b364a38931111e263c465895b115e168c1c2810b06c2054c076875082eb1bc437a86a10186000c0d7833706660cb419c8311003e00fc02284b3044616f41ea84990d620f0c27384f7067e04bc166862f02ea262444788e9021e151c271813d03861d9448c92f9232a025404088cb070a06220bac003007e0ecc1dc83690b66168444188850b5212440ba871d8e3e10c43e9884082eb030c0d681b100ae094c0ba887700be21c22d9c0c3035a06c41d983b912e625b42d484910e3e21043e9843100ae094c0ba88fd00be22a22d0c01f035e0c441d9810f0a8e138c09e876725a21c7c2d485a10b5a236c4b788a3038616cc48680cb232918be43e8939128e24fc49d81a10b52124439783690a8e2dd43df42cd8b7a030c30780050c1a06c41d983ad0ba6176c386842706a24a643ad82cd10fa241c49c889d128e24fc4a088bb0b520dbc0768389021a18ba166c2cd0e391d6e04c91948e3b21e444c89191226245445b836f0b5a03b408783850c5f05543a842cd8c1a183c386862f11d2238c45982cd11ad18be0d781c31656264444587fb130912660618003008a00fc25982230622234c498872f10f6068448e85bd003e000c0d783c3080a139c491833f0b5204bc494810f0a8e04f493984e30f82070c2488499120a2494241892c89c73f0c7e785051f8d0f5637a8339066e1bc4199832d07aa0f2a216c875038621e220bc8f100de22721eac1010186000c022803f0966088c2a5801f0d4206b40d8831107660ee420b82530c5e10141ea833f025e10b44be893d124e23ec44388a7021e03b40da8f38885b000c09781ad085a1fb444e8897113622a40da8449021e3ce2216c1ad10f621dc4448449036a3d9c4178f62882f030c0018045007e12cc11186a10622015c039807101964654080854b0006011400f81af080a0f5419f812f082e244449e8927110e25f445381c301da10b220bc003025e06bc20b8899113a226c454887103861124216c10f1e75105e2d387ed10f621dc22481b510050f5646f88750fda225219fc5d9181e14e218fc33f0b9e0c7a18ec2b7035e06b418e4381835e2d9218fc345068e06142168724843717242e7898a813f14fc2b08567127a2514355831f0dd101b6001806d0bb6175c04f83d500da105c24085d30bb6175c04f821b0c1e133c353838104be03a48c4441780da174c2ed85d7013e086c353860f000606bc30684e3026604ac1c0832b04ba0c1c1c78715082d138e04f84e487ab04cc27243818c1e000c0d7860d061604ac2cd832b060e0e3c4848715068a0d1c843421b800606bc3ad8fed026604ac0c7c38f159d027e03685d70ba6113c35381af0362041c185818f04360e040708f1722861d6c23d833d024e027c4898117120d0e0612e825f1e3611ec797421b81c2063c307806d0bae174c267844f0d4e3c5c3ad915504ba0cf43ce83d4831f183c03685d70ba6133c22786a70902063c070875b22aa458c19e83d504be1e720c7c06d0be2030c57e80e1228501b610d80e1031e0e040c6806d09c50e0610d800300da063c00280af0b360e040728faa8703038410dc00300da063c35380050702086c19e871d015e166c7f6879781be414a38ec60f0c1a175438e438180060014306860904aa097c05784c122c5086e001806d031e1a9c10d87972342072417583811fda063409943818be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4443d845f004e2184259892083db1fac5f4833906660cdc23e81ed10f61fac4908551124a0cb448e85fd091e01c40ba81af03620c441dc83ad10c21bc41509195050e020432e80c70dce12643ac875d0d7e211c939813d05e2486449947eb86720ccc19b847d03da0cb448e8071035e18340d8860907720eb425984b10de219d414346f190c2249400181af000a241405481c3010e384223ec003007e12cc022435188fa1fac2598339065a0cdc03886f10bfa05d400181af000a06b40d883b3075a1b9c2468b9d05760d444328021180d1fae23e8339065a0cdc03886f10bfa05d40d781ad07660eb4373848d057606c43f580270ea2252c25a883506a11fae001800503622204603802506a2215425a883488fb0ce4196833700e21bc40ba81af035a06c41dc83ad050e11f43b087eb0ff6200c43c88810cc6009444684b510a9200e0138751121612d433189628ff72214013895e8fd706c45d181ad035e1d840018005096602a43f588790042217a3f5c2630f333b8c30b8efc8ec3441c0f890928de321f41fc80210966218a23ec42d0386009c010890b0966217a1eac6dd0dcd07b6038832d03da0f5218fc31f1ca10f564a481b107660eb424c82bb069e25720f6c175035a316c07585fd00e206bc30681b1065a0ce418883b9075a1b9c62b8499063e07ac0f68cd71c963904161847d07aa1bd43cc447d835e06c432e828704be21e448382f316b649cc09c431f9cba0b1c71f407182ea01c418f86e687ab39243f58e6c863f11f4199833711a605d4001832d067215642b1804507a901c623e8333066e234c19c887502ea000c0d681b1065a0c441d983b90de601c418f84a9094a129c251848f007e216c46c88e50f86316c2a882a504a603ac02b92da80e31bcc06186f10672000c19b8071008a12cc11188dd0666234c43a832d11aa05d430780050c1a06b430488eb0dba14bc2ec85d1116610a4471810b0ec2103c46d83c311d21c3408088df0e0603c47a447619ff23edc1638fe280e31bc4379847d06660cdc4698175018606b419683390772316c1ea80fd0fde088c06a852b00e21d823f7c4af09660f1a3f5c2c71cf11bc619b86f308fa0ccc46981750186000c196833907720eb401f83d50fde1bc42ec82230deb12b425883c68de3216c001803f11ba21d446a8005025222cc053810b010a38321eac875000606b409783d51c4a38ac1638e3088fb0cdc19c88750666234c0ba83b9075a11f43f586f10dea12cc25887ef91ca216c46e8003035e001430681ad036223ac3cc865f050e23440548087139e3bb237ac87511b2008c5f4885a8de31aa40ba86e68b533f842828fe488fb1aa40ba86e706720cb419b81750666234c354831f0186088c2de801f10ea235400181af000a06c41dc83ad0d7e11f429585d9081623ac45988d9070e042c011885b01a602040578189050e1e0c32e8851242d11f630786090db90c7e06182230c1e18245c0887511aa030c00181ad0446176c2eb88eb02520d8447086c704273fb47df82c7201d05d6061860f000618340d88337065a0ce41d983ad0dea1bc410985a908fa235443a81750fd6088c2e985db0bae04a4459836111c21b1c7ee8fed063e235c38683508fd712a4252885b07ef008c46c4175866e0ce423e85a9042605d437886f501860cb43f583f704451fae43a88d50006176c2eb812906c223843638e328fd3183425384a30ca51f0e306865688fb084c0ba86f10dea0cdc19683390772207423e47c185ee0bcc72f447d8186000c11185db0bae04a423e887d10e6222408b849088fb030c11185d70bb60d84248871f00420fe4431840b08fa034a38fc1af035a1c7c7174491835e06b424887ab0e3f38940f58e26892306bc0d6848d09223ebc38ec1f11f9112460f484908b53084c0ba86f10dea0cdc196833911d60fdc061860f000606bc11185d30bb6175c44889490252133c1b0898b0b52102c2718969004e126417a8e328b53176c46681af03620ee41d6847b08fa0a1c069891b10de070c04180211c210fde40e8213866e084c1fb88dd0b9623aa1fbc21306660fdc49285cb12650fde1d68339065a05d410983f70dea030c2de822307661c7438f85cb0b511c7e24c81b112760aec1a7894e8b53084c19686f10dea030c2de822306720ccc0ba83f70e3a25245f285a88e3b009c010871d0b9621bc25989688e3b257c259886a892307bc17a90d2891b2a940f481f121cd0fde44285cb1121084e0d681b106720ecc1dc8213091a215444284970922220c1fb8c2710ed1686012888087ef0ce42468213110a215424b849111060cdc43a833310f60cb443e81750de2183c00181af035a18240da86bb07860fac44080250b420fda2d4c7c1093116767ac81ef1ec9124619c833710ea0ccc43d832d10fa1a8442a82a1034606b40d8831107660ee4447872f06d216a4248887704a6015c38f8841108a4bec1ce80c5070602048ca8878892310ac30682310cb1123610981750dea1a840d681b1066e0ccc18883b307721f0c24688d311ba216c24b871d04a6233c1b2829d0b3a236c02e84908b3b030c00186090956088c20583c307de237c28085d90a9a238c45988eb0b3a073238ec337091a2374109885b092e1c7422588da8e3b015c19b833311a61a84248c71d11d1123624682130d42) (ReplayFast.packedGroup 6 0x309435c49818a3e25fe270822282430a7409049778d32184430f840a92df119c21246d989d20f222ddc69d18d10e8e09783a30db111fe23d85ba80c3018462a847e92db144c111401d8c0e077c96f81dd003a06ea4b5c56b15911b6e13e86da92bf17442ca430986120eac17149318af215ec89147e78bfa1f9a496c2a71696094a48cc5d515bd076602881d8922f132c1f787710ba616bc395822286cb0a6c1b283a892230c5c087813a88b71c4422d416582aa059238dc71b23ca134a25ec39109791b3e01c86ce85ab0dc44f6417d8ba6128c11140f38d5e05f407982d4921b175c146464387560ed414244278c32190a196c69b099a132c2c08515044508b600084e92422182c21383c907861334264860b1741075e19686cb0f6907561548205075a0a1200ec1d503ae0072115c641048a2d1c116822b037e18b4154845e90db186c43692b7080614b4111490b866a083247cc7cf1099235607280e901b623547a948e187862182112c38d044922b61e181411016011c257806701a213bc29688ac915719ec2dc8a8b037e01ac45548d58c261854838901d115f13dc16e882b171a0f2a456c01102823174020818d019a13ba0aec15d037d22ae1bc817282ff161411184b102fd229e00589b0910727ec080486f876a0ee4170486d80320faa433c4e91381218658b80fe90772ed426644fd89fa0f2a367c2ab0d9d1bce2e386f286a70dc41c783528243064c02c8120877f0adc3e583be8fd72e0c12946438c8619da17ec31503860bf22d9c49f0fd507de24985b2829f06842d380ef029d009634380250c6e07da3d2c5cf011219944df4267a42e1e941334831870a17340c4482f8ba6122209cc43102723cea3aec4e107951cee238864517e2186c27084db188e088c000851f171117b6296828c8ae3305c80a44a18e7615c425043a78eba4bec93985ed074e04f219bc337044120b634b84eb09951f8e1b787e2904f172c249880c806b067c2d6803507f9209615b8600900b04740cb48038baa06623fdcb6113ba2d523f5c083052e031a191c5cd06450ce619c8567245d1f0625582228f2712bc34046f38d8e1c92378c6f10de6287c08b8a1c8de7042c0868b0c8de32abc507810f155116ce2e28c0c8b571ccc41644a1894231b22d0c3870e49163e25182230832136c32a863d0b1d11f6132825f1e11117e1b88391044110be07480e7209102d600d862303ba02d496f81bb003b0e5400e441781ce41421eac3b10f6e089c617435189b6088a18fc45504be47ea0f6c4db246d05d607280d91eb901c619686090c1e05d403881ed0be2175c1ea42f18ac607e6252822283db01c406186a9103a088a0b4c7510b42215209cc2f71ee501c603880c3000606bc196833903da0bc40b48139093207e411186f30ab21f04097871e83f30bc40388139093205a40f68175000606bc0d6860906660cb419c85f10c5e117c38f83eb05e60c7c729887b1732042c2ec88b8827305a417881ed00e205d4061860f000606b40d88609066e0ccc196833907660ee401f80450ac62efc11186bf0b7a07e4348865d073e1b748ca80950a420204065825306a204e4442897b11f22304396836505361e4a09cc311027210bc0d0810b082d10be448887710e61cb41c3921906ca0a6c0ce925a8273020406182230c5e16f40d68311027221dc23e81b51f6504e60d08139082f233445a872d070e105a09cc0c3070a06243c0878324e6214409c921901d603c427c898286a321ec492893311720e1c90c810b106d07e631781af03620ee41d685ab06a20a1c0fc887b124a24b4482866303863f2c085810f1172176449441f9836206bc2d58287035a07e42d9842f03862e8c1318ef3058e3bf2217c917085e243a2d9c1af035a16cc8488613212916ce0e182590b6510be32f891a83f307e484990af05e63eea0fcc1f903d64634163915883f307e4885416985e207b40388175000606bc0d681b1066e0ccc196833907720eb443e891d127606840b4831f007e01145df842f128616ac14389070cc6442c84981f9858e43a20b4c339065a21f40d0893b0666247417881ed00e205d40618003035e06b40d8833706220ecc1dc83ad03f200fc0228563177e088c21789430b560a1c483816903d60d443318b91213d0d46307860906a21b722d5c60d0c1219d2217c6bf127606b40d8860906220ecc1dc86910cba0e7c4a49195012a1cb406588bb04a60e344788417a4320d9414d925a83f30cb4199891d05e201c40ba81ad18ae07ac3098e4a82d306b40d8891d1286241c151842f104a209c3a189db03f206d4478825300e6015c20b893906ce03b42d581688dcf243c4bb866112f518be00181290bb204ba2d9c93b0386243a216c42d10f90bc60f6807102ea030c00186090672007c354822305e216cc42a802508be22022d9c1ed01861aa411182f1003e01c40ba80030c121d4422fc6e7081614ac1f7435d86ba0da44ad42f1877207b400f80d308be01c40ba81af035a06c43048337065a0ce41d983ad091a0bc423e802707f20aec2d9447d800600140d883b3075a18bc43e445f803e07b40388175018618241998339077221ec22f802710c22484069856305e2088a1a8c003035e001430681b10c120ee41d685d90cea0a1c05742f18ac61b9c57c840a83db01c4199833903da)) (q (ReplayFast.packedGroup 6 0x16c42e88222830706040c18adb01062e7a0c1c085010e2af20c0c9ef13462722090c7f713422674044899e80eb3afc7628eb71d7a0c7c75c404b8306060408b810f140500ae929898d0b6207340be863d0caa12b411185d50056182434a86b516f20ccc37d87cb055a0ae40558291075e162c2de86c90d96187c17386bf0e1e0dc403a86a10e02075c108834f05be000402580eb09a604cc3ba81350672082c00f83f107ca04841cf85a10a92169c26c87f10ff2211c3bd84d703262d645b88ab516ce13545ab45a18b4a13648f287168a932a545538a6714f22a0426ac3870f49048611185bd0e0217942f5854102421c5c41c88411086211c97d87430a92135454f85a114fd15264dc89dd13f113560c987fb018d0f9607486bd0cce2a3c4f7805916bd0e7e1cf8ad30b4e1694533811715010e7e26c87f10ff20f94423877b10861c5c1cf84d509ae064c55385a11501135e50085a113b113565ac811715690e7e5b689f703262a720e6c695155e1ad2015d253131a2de431e86950e1e0dc403a84b90caa00ac3088005073d01d64c686950c7a01d43088005039a13ec265802b24a619545bc870f06e20e7a20ec50d22e244ec82c911f161243ba1cfc4ad069e10741088391073d0efe30a916e80eb18f434a870f0d2a1ad431e86550c12073427d9253095a10ac5bc8371077e132c26a8567174a1f5417387cb0c3e1b2c4c682ad057215ac2d8817d044617542c5821101560004099820b07e201d426b91712276416478c90ef05e62ae226bc4d701be41ba26bc4d702323c7226bc45d07a21f1c3ee80df0336418a03acff51fe201d476044d5877e18f432a860924a612b426983af0f962ef410544d396f20dc434a86b50c7a1954929833304420ab44c685b1069e012c430443f81de2c3220ec5b10ba649621dfcb790d2a1ad41b8833305be1aa40eb42db9fe63fec22b8ec885271b1c47c850283af494c5bc86950d6a18f432a8609095a0ccc37d83bf03750736929863d0caa12b434a86b516f20ccc0eb81cd0e1e0dc414986090df60efc0dd82de839b18f434a8b79039a0dc438741cd96f21a5435a81d7131a0ccc0e68293969e0b7a0e6c6950d6a15642b185670a7e494c2d8863d0caa12b45bc83330d421c04387929b05b608843b182d508be1a441c9865d083a327c6508b6b175a31645258a9918fe2ffc571836f052616b40e6441d95a623f420e8a9d153e2a1c5058a6f14ea2a4453f8a6506da0a4c0e6c493062e073220ec19f01de28f45298a5114861cb438b882710850b6e14882b7055a0ae416d8ad3083a317c5b68a51167e27dc54e8321004e01641b580ef0e8910763978717107e210442287c525f6134c20e8a0b14de29ac53a81a106da0c841ce838b153d10760778a3d144a269450f8059093e31f216dcc9f135a32845b58b39175a292c54c872f06da0c841c58acb07f9075e4c681d70bca178429f8b7905b603ac929863d0caa12b434a86b506661a8438085b1044617542e8841d193e2b8c65087171072211c37d86bf13b91076256853f0b62088c2e885eb0bca1a8438085490a9a048438b883f0f8a135a090c33318be2db44c48a510f6a25dc5e28039003e2a7409089f683af2de416e82db01d6494c31e8655095a1a5435a83330d421c0420e85bd0be2082c22583f10f6a1afc3ea870f131a2a342ea85d10ba61dd438d929312ee0b9c3e581d704220a4415682b9000200fc3c3843f0bd213543f883e5108e210c38b8ae913ba32ca2f4cbff175a327c63f8ca116722dac1c3866506da179e18a89d2887f17a42f38ad3193e00d454c441d96f20b7416d80eb24a618f432a84ad0d2a1ad419986a10e0226342d882230ace1564265871b0c221c3c2c8841d042210fc32e861d0d1a19b43ba8a8d04420df41c9897d11fa2b4e2d385a5153923f647e84d292fb2eb45698c9f15c6328459c8a4b16d60a541b685cf0642274a47ec7f107ca211c421871715d2073c65942118d220ebc108834e8e3725f44c488fd06da169438d4b8d88120f242b08040970700643b849e784ca279a5c0c6490b1a10825bac439251e30ba371c439076206ac3714a1d943a0b241638e8896cb1a6c26746e387960f1c25284ee8afb0cc42be40498dc6012402546ad8c822d1c41286ac83970aa41ca81cb050d2d8600d862303b926f64de80e501c23e9a4decfe901be413a333c6671d36187c34980050c2218fc32080548ccf39fc00289bd1d3a014c5bb8e991d4608ee22e863f185e10e41f88667047526f673f8c4f1d3e01fc27b89bc96b7050461e4a85814e2a140544b5583d207c47b64b29a1960b248554b17909a1f3c28845038d8e140a586c10d021e2b1a57cc59308412b4e0ce81a1142926b60d1819f13592b2616282cf1fd52ace1c487a4955f158c1e44751835e06b43a8879c955703b40778926951b0adc10349f588623cfa3cece1d0f3a385a4e9c72d1519268e4fa89b71346274c1c5810b0f492aa612f82651d711d8655287611cb52a960f481eb1ce52a2e077891094773d8c7c882c71efd140e1c3850291f323e42874a1d9d262acc7524a0f8386099a4fdc027027d27b639685c70d8e4a924eec38d0e4914d62f985fd0a69276e2908835139f12b411149c184720f1a4d9c4330445265e2e985d5015d263634a863d0e191ae616e882b1726) (q (ReplayFast.packedGroup 6 0x53e0d781b108ca119c093412185e21a8a079c1af035a081a05fc60924e201c430786dd0d7e030c001860d0e021c3c386838f1812041c0958567017e05f4079815f02ae04840c0814f12ce262446589790a860f3c58b89dc8303224c4548121067e22844ee8543162d057e0d88bec8243177c090414f81e6182400180c30c1a183c38692710dba01c4387838f181204ac2b380bf02fa1afc38085ad02ae053c090c5e30b8e172c0908960829f1824938860d0c1e1c3c38686dd071e000c0388c090256159c05f80c302fa055c2d6819f01e61cb408386bf0e02053c4ee884b25a21e843a7414f918a23040a788be82af01c430781b1069e0dc437e83c30d7503ce304800301861834307870d24e21b74038870f071e30240958567017e05f408386bf0362262c466899b12f617240ce872f069e1d041da835b06e20dd44818933116216b40a78969190223ac18d81b501e60f0c4c1414f8a860f3c2498b2f0f7904b637382590cca198c4ca412192e623044bd854303a502fe304860d0c1e1c3c36e838f017e1962077c1ad13e503162368222817f06c43a0402b85f6055c0a988c6803f00ac00f8651079502ae39381cf0b8e231203ac3910e1d012e2ea876e806b0e3c183402793a201d200fc01f177a0f2200fc63d0ca61a5435a86ef131a007c13083c8803f2de434a86b5066600ac31e87d50ca61bbc0c1815f0cfa0ddc110870f0cf626342d8817d0726117c16a834d06fa1afc35087010b7a16242e884d50c12009c02580ab017e00d4062810706ae0ce416e801f04a60b4c039803301de1c9442792fb15e6048456c868715dd048608b8b8717de16cc4ec40ef983a045c57a40c58a8215240cf85a7018a03bc57a8bcd198a02243998495064503be3968725109a21443e78783101a1444228849503122bba062cbfb19362ea439287b305f900d62a084d71072211c97c87af241e1c940628035033a045c0c482e70a220bf42288baa806b1cbc5348af1006a2b82062c72f17fa2a0c01a8c18817f0ddc199822106fa1a8405f8107018a135c41c884725f21c946448aeb177202240c440c5976e2ba46598ab3190d02fe1bb86a106ae0ce407582dd04a60b4c02b8073006602fc4fb8bb718be32b460582a5039902fe26b80bf10822a4453a89af14ca2a1c97d8089052a127c06240ab86ee0ccc110837d0d4203bc0558ae3193e32745ff8a99033a1cbc3f182a3062a0dbc56540ef81de0c54090872515362ec46528ca306de0bf43d8819f0b550486425884d25a21ec417e8a7307fa2eba077cc05158e2dfc5598bf481570ddc199822106fa1a84083835701d60b74129805700e602ac53e80bf180502ae08b8315136e298c5738ae5054a1fd2025c04b16722c2c55681170155012e025872510962144968878309ae2cfc5898ab113862cd408b883080972d045a98b37169a29b42a0872f006b125401a402796f21a5435a802b06ee0ccc31e86530dde060c0af8221131a162438785d109aa18242de85f30faa19f433d85b102fa0e4c22f82d506fa1afc35087010096009c05580ef0e4a2d045118b53166e2d342a381a1025903be425884d25a249cc26b8b3f0a9228840eb8b1281572cec5568afb15662cb2013c6bf0e0202ac0d080ef003e009c01089770f26278c4f089e913ca0a640c040ef864203bc090813d0eca211c3928acd0fe62b0a090c5470a9a2b8a077c32101de04844ee884d24e604f42a3854d18fd04861908c8917562ff42a387f281df0c840778121011206243c092730f6204f417e85470a9a2ffa090ca7b179a2ec45e3872f0a9a12540a740ef93ba2acc4269273027a151c2a68bac815702ac5018a0514122acc50640ab837202ac5158a4d15662852055c19f0b4e02ac09080ef0a82294c5598a2c8373067c5238a49145228c4522836f0cc20a542f34121892a29545598a2e81df0b9c0e98a5881570e7c50b404b96f21a5435a802b06ee0ccc31e86530dde060c0af8221131a162438785d109aa187c2de85f308be109c33d85b102fa0e4c16a834d06fa1f5435f86a10e02012c0cf80ab0d0201cc068801f24a2020437880ef024208fc0dc839f943628645098299892a179211fca53149e28d45168a430532198c50741b9822e15045188a39146e04b624a82e6824328cc5258117142903be19087ed161a2b8c0858bfe815700ac5bc83770d2a1ad419982210c7a1c3c33d839305aa012c4c685b102fa117c1a686a10156309c0dc86f10792102c00f812081572de434a86b5066618f4387845f00560ddc11083930cf626342b582d5069a10ac05582dd184d02ae055812d067a08c41cf80ef1d5e1df47554183886a10f4111858b1319057e015823f075e1a5431e87410e1d0486090818306421fb2077c0ab02be01d409081830d9203bc2f4866682bf02ac025843f0bd6277c60f815f1d0a3a0c740831f1cf910fe21f8a432502284a21fc43f01de31fa364c121030603bc53089ab010629c2333ca5b010a26a22f5c12101de060a2f4c1210306022404380ef134d16763ce8b550b3917962a082e68b43020c79444d982ee13ec1b0811710f9135e2d2871685cf1cbc2d282e689ab0ccc34a82d5131a1b7437d85f71715134e159869087cb173c41b8722873f0ddc12782de85cf1efc108d2d10e2d075e2a08a8a839b0c540e180248327) (ReplayFast.packedGroup 6 0x2a425a867885fb0aa414342fb835e06c475c8eb704be3b12043c2fb116e021c42c42fb8112021442f42e79f8a115c75b42d380e20b4a16fc003096a12c402142d3835e06b454642bf8006001405284a9015d0a967cc80e51f810a8e15582848533138c14c90f50a0e440a14cc5090a1a43ba14ac2f505f216a213ac003035e00140d88287024e0aac0534261800606bc0d68b62847f27f42fc8274843706bc38f823f0435096626c836110e508fe0f4871c845f22dc0868878843706bc0d6871f1f5e07bc7dc4211a47e088a0f8c1af035a08440f781f11dc508460d781ad1dd607a477c4201895a0f1a0c7c201035e063c7794201835e097413190e8837306c45d18b971e01063e12f8f1281eb06c45d182f51fb902fe30781ad06f20b7c96382e0813f3e6417a8faa806b183c0d7860d017e00d404f80f5131606e4185893f05ea0bdc361898700e2063c494870f01de1acc26580e91f8d063e0d7830b127e0bdc0d682f51f5e183c15f82c5058e04e47e684f70d7503d605f860f000606bc30680f5031e0c2a0cfc95d0d82256207ac09f006a06c41008ba305ea03d405f80c30c1e000c306813303ca075c038821b0abe1be4359870f0e1a24740cf822f042220b4611929b09b221f444e80ed1e7908be28285091fa5086e30781b1099624f410885050a1212ec7e9819f128108460d88fd7174a1362100c09f006a03d405f81b9047e06bc18581e503ae08043638211057e08bc35080710186183c38086bb128e157c27b814d2536136443e889d0e9e2afc1de42118d8e0e3419e81e503ae01c410d860f035e18340d88701123a0af407786b30f4e1a843868947099624f48d4819f0422212c3bf87270cba2d140c48509083908462d28210840306bc18581e503ae01c4307860d12920bd417b8201126603bc359870d0996067c2714201835a06bc7d78071057e0b1409c82010df508be03886f68427084c16282c71f15084e5838f5e83a706b451d8b29035a0b1451d41b5880e2f8a04fc0bf006a027c0e981b50a0a143430781af06163f940f284cb03ae157c0388bbb0df1074e04f803501ea02fc30781af0c1a06e418581d303ca075c0cf870c83cb1b04362894883af2664363894483a706bc1858fe103a613644a486c1174a25120e9c1af1fc20be4870419f800618241f6856303ad027e4c58035017e183c001860d03a6067c04f41d3835e074c001923f0255074e185893f0d861aa44c3409f931606bc04f41bd8ad646fa0c0c32f01dd04561c8834e813f0c2c49f86c3130e01c437d403581ea02fc0018115006a04cc7f68111013d056625a8674813f045405f9053017e03d408a8035000604cc7f6823f04361c044a489dd109a49ac49f84d90c1e05e478b809f113a05544a08183128e450c2d6850709fe074c8aa848f184209d204fc0c3000600140d88375178a05cc1a7891d075a0e4404f822f245d00d605f81b1022a44740d790ed01ea000c380830b020e166c095832b006a0c1c1be905302b206020c1c0030c12060a08ac60f022a132c05f81bc80db01b47fd41cd8362045c1798953068a2e8a0dec0e501d241ca0c1c3ed0aca075a08ac60f0c1a0454387418192ba242412f825d07c9055e074850e822b02fc0018115030604ca08ac11501ea02fc0d78701061624fc089821b035e0c2c4a489dd10a21e0c1c681b11f9e3f740c4808104ba055c483411581ea086c0ce80bf000606bc0d681b105d60e1409981811316045c7e78d511fba3efc17681bd039a240c11981e5046a084c24383a912664be452b811504ba06220f2c1b11fba06b47df82331aa21c04350899b06da2b2c38c41cd83623f740d78fcf000600140d683730e820eb41d7839104a6246c0e1825d11d63b24117927a837b06c47ee81cd12b90606307860d0e0206f40c0870e837b06bc0d6810b022e0bcc44490970afa24a416282c7027213dc8874181843627744288783109a49cc1c281af035a06c47e78fdd1f7e0624176808104ba04540ab890504260b1427b813882af06bc0d883910c860d3a08ac1ad03620dc42be834f075a0e4416f891310f203ac0de40f5817e06bc0d68701118a23340dc830b11760e1c36386f3109a49cc11f811501ea21cc1b08547062e244409e8fcf1f7e03ac0f482c5116622e4197837105bd03d605f88cd01ea230c0dc823f022a231438081af061622ec1c386f310a61b1c39681ad0ac215f445c81e505e6055c84b90f5058e075c4c6818083cb06bc18588bb062606b40d88d4f1f9e3efc160839d1fba095c11981e5116e22d445983350979055e46281af061622ec36381ad05e6141c84b8157058a0b1c09c84eb0301045646281af061622ec36381151fd908fe307860d0e1d075e06180030c121dc463383ee839b0d147d541b9817e06d630780030c1a067e099818f82560cac01a870e830720f401a4157918a000c0d7813311761b1c8aa910305e63ffa07ac8cd118a02fc30780030c1a1c0438788cb02ae01c401a813311760e1c36386f310962134968927301ea1a8435780ef117103d601a88bb11961504268860f035a060435d83710e9e0b7c44980eb01ea24444394035835e00d20abc8cb09a223143078003035e1ad446486a50d82055c0c0818f026506068b281af221e0c2c80782f31175055e00181af025621cc1858361201d)))) (q (q (ReplayFast.packedGroup 6 0x1c32064c2b1019201d2067c60f0c1a057c38740c98c1a11343294075804a030c3078003035e001430681b10c120acc32882b1019e032407682230fd2029c33c8075102103b606482b3036206b419f8651006a15542ac855b003e05a4076886f180105a600180350ab601042ac834c819f03240b482b3067e0ac401a8c53019d05a60d8925102d1033e0d781b1000a009400180a7024e0acc19f8651006a01dc03885590dfa007c359816880ef033c03b43678946122c1abc5190445033e0018043000a02940a380cf11a2239433188dc82d30ac41ab8168819f0dbc06743578cf60aca158c0350c1e18342e8870c82d305a415980c30882088a064c60f0c1a0ac4064434da5c60bba19fc0350c1e1834280870c85df06bc0d68209083a0fdc1774169835a0acc3288035035e17f42aa85590ab6155c00f810304260cfc3bc8168867f000c0d681b104c201041d98bf88567183c306839f05660322043c087118221ac041890e862722f44328083121105c60d781ad1d9e383c0f48ecc828f021c07dc263121d035679686171dd903460d781ad06ad033e0f88e1480ef000c02181af035a01dc1b7876121a101de0018005014a22cc42d88d103ce1682025c2230ab6034406782b50e79009601a85d9004a17f42ab828c804b009401a85d901861fbc1114025828e00d42ec80c30c1e18240258025023a156c111807701f6035436a853a81f700d4012811d02e101de01a85d9004a04740258003035e06b403883390086065c1d78206804b009403b831306f2030c07d92988627012c1e442ef86de109a172c34d096d01de012804b05ca030c307860d02024a6c3874025809600d42ec860f000a009403c807705de0cfc35d8651042603f4189433f806a030c2aa844304450bbe002802505de01e2076c60f035a03b2177c0350bb2030c307860d035a0bbc389844504462ecc2ac80ed81fe0eea012c04b006a1764061860f0c1a06b401282ef01da0854430855504461c4c18acbd901590bbe0d88ab6804b012c01a80fd004a0bbc109801f0627096c038857e85df012c172c0350bb2030c2aa820197c6088a076c0350bb203b4118817c804b012c01a85d9018600942aa82010445009600f860f0c1a00941c9870e804b00d42ec80c3000600140cc80250446129c054868b0679009601a80ed004a012c10980fd000601042ac8751000601040d781ad041203f40018041087e234a168c4a7054f4a9c11142918c1a195212dc003008206bc0d6816985a2167420e40ed809600d42ec80ed02d20ebc159819908924a9c061822309460e7a076c0250096051c01a85d911e2000c02080ed05a2233a076c17d10ba23d424f8551062e0cfc01a80c3035a0a84076821501d6218496d813f0aaa016c3b5822315e612b434388fe82fb00d4061860d003e494c32a8555139d03b60018041035e06b407e80ed0b3905a6307860d0193096c38740258006012c0208451028e183c0d781ad03621824380887d1102215443880c910ee05a443d831306ce00943f5825b076621fc102888f06fe21d439783fd05422b2a012c291055e0a9c1598875085a00944464169836206b401a85d90186000c00283770752094c1d7886f054e1ff41598199003e1da41cf80a909e205f2064c88110aa127c43880030082114402c82d110ea05a418a8ccd01910a760d681b11d163d7411b8f74819306bc1b5829d00b2032470482ef1c150b3625f92908097030c01a82390c1a18242ec8557044612c433a804a84270b341f2889a82e30ffc01a4147876e00d206ac0030c1211ac1f5405d842645040b890a6806b00d406a814700ba030c111849305ca1824354927085cb000c11f82e48927051c01a860f0c1a2b44387445f8d5631c2228c1a303422152224c003000a0ac415380a884c706c4132826317450ae615c8bc887cb0b34555887a85cb04bc1ac927c847f06bc5d34147806a183c30685d50e19035606a83b3075a017401a80c307520f941118147032d035603883b307720eb402e80350186000c1d483e504463044193832925c608fc022856905ca13bc06a844907ef05a442d83f710e911260d681b118b624bc4698921123e126431c8e65068a38f211fc03507660ea41f280c300ba088c11f860f0c1a1c4c5ba8590887f06bc0d682cd0b3a239c46f885b112a1aac02c8e8c884f391c30b8e74883b000c02281ad10ea234c46c81e710b6008c62b43e58c1e18342ea8714859b11241668886877b2b2479f404b8c1e183438783930095017637a805d00690d5e3b08357212607bc868404b8c1e000c0d780050c1a06c4387870d00960ea405483b5050d017630686550c1e18340d8870f07261d0202dc05d00b623da1d4c1b115810e7e306865286e71824306881d0ce907960d78397159d075e0f281d7130d07960f2898b0d8624fa1b8c39707010bf60d781b107320bf21b7c36f132618dc4b2436f8c6a18e44b14357835e06b47248aa51cb50d3625187c28687008429e40ed912e23bc076887680b7017402d889680bb017402c834280bb215c02e88a2868721a402dc05b00be217219fc85d004621da01bc1af035a0ad401b8204867b06bc0d882ad050d0cce00181af035a0cd40208208854706bc30681b10c1212a4151867885df0bbc3cf43238686167c4dd432188da000c002860d0c12) (ReplayFast.packedGroup 6 0x1f40d7830b035a085403d813711e2240422f88ee826f06bc18581ad042a0a7409c891d113a017c50e412d91f6249c49e82bb053902fe0d68215056a0adc12d40ad8c1e183405680bf01de1c3a05fc003015a0ac4061803506621cf4012812d0252016c03881f1062206b410a80eb0cba1c0409b85e1017e22cc46488cd117621cc36185cb070e1c8c460884d047249cc4fd88be817f0cc42e788eb129202fc4484137815a0ac4061803500b60eb40d6886f035e18340d88609026e020414286770cfe08e416841378e02016c32e80ad025a06b410a80eb062201c4198813b026e000c15880c3006a1cf4012812907660eb402b81b1069e079c111853f0aae05c447589491122042c10d4171833a0e340e78189109a49cc0b8810b07f204fa0b8c87510ee21fc14d835f13a504ee0568331004a04b402d83110cba015c38088b51166233445d887305360e1c0d089d306da232a09bc7810f0649cc42881cf13322524448810b0aa604ea056c2b10159045608a867e815b00d405685570186015c3068223095605c2056c05b015a1a3409b805b006a030c3068609031e05ec111418f8bae19d20bdd2a7006904de05683b9075e04dc02d8025006a183c00185f30bfa05ec0dc85bf0dfa04a40f8815118d214ca056c13700b600d4061860f031e156c2df80ad07560ecc158822305d207c4299817b18d205420bdc00300860b7c06682a2815b00d40c7855b00b6030c3068609015a08840f381b70445050e33b84a70cfd02b609b818f015a00d42ad80c3028605ec10041e780b6015c30686090d1619d4251865682f7030c291817a815b016c01a855b0b7e079c1d6807103e202b429d41f18c1e182436a40ad836202b20f3c05b006a183430481b9044206de2eb8073072219fa0c7c137004a00d400181ad025206dc0c788830aaa0ac40dc418f831e0f220dcc05b006a183c30485bf0f2214ea0dbc0710675063e01a80c30aaa13e425f85ee826f016c01a860f0c1a182409b8395071e19dc33f8715094e2ecc1e44137806a04dc0db8647031e04020dbc003035e01144d88602831f00d42aa813717be033c07e41478952128c25382e4826f00d4187805b0186000c0d78137008a0f242aa84f9078e12fc1fd89db0616148c11184af095a0bba098c1af0b7e146428d830a815b0d3c0394077818619c202dc05b03620eb41d9813080b706c40a383af076a0d3c0d7805b006a051c1d783070b3214bc061851d0446048c1878057004a183c001860d035a1c5434780ad031e195c02084a3041209d403b414780b6183c306814704420e3c387418f8a0205c6258865682d30b3418a8bb282bf173c0c44147835e016c1d58307006a302429780c30a3a088c2948123025a0c3c06780fd09f2084c0a384af095612b412d414780ae06da096c60f0c1a06b443782d50e1d01ee0d68215124624e422f897080b701ec01a805b0186270206ac1af035a06c41548205075a0a1a062c22304724a9a05fc10b092101ee01a80c300b608e42eb84a3054d016e02b8025006a030c00181af000a18340d8805b024e09d4053839100e601ec14680ad896a2faa043c1af035a06c40628eec80b70094096805b0572021a02dc12d00b601cc0028025000602bc02b8035018606b40d8860901aa3b9c05f8ed31e0223b445b890902b608dc48a8e7f1696051c056859107d612c414540d580b600140128003015e015c06181b101aa057c0b488ed116e243c48385cd057624140b88ba31da20bcc0a989d111322f9c0944171870a06741af81af035a0d147678ecd1a12061c1768233139505a60d78169068a097c7674169835a06c40b4415f835a06c4484815f04be05a678386171dc9057e0d781ad0f3104b602b829080f7155c259822280e700d4307860d0ba21c5202dc02500ae00d430680730562195c0028003015e06b403d807d1786021c02d8e870c2e39ea03dc0c3000a06c41ba929b069e05cc1d6807b01de12d41118555138901ce1588073006a030c0968673044504b6256812c81a715642ad86d502522f3a039c0d3000601cc0028025015e00d406a8087095e0ac414640d3878e01ce02b802501a60ed41ba833f00e5034e01a802500ae06c41a783ad075e03bc069815f07860014012805701861834039817300f612cc3dc40d5835a03520afc005004a000c05780570186040c0808173089601ec259880881a7155c0028003015e030c94c807309560f0c111854b02be021c0698039025226f20afcedb01ce3c8a039c005000602bc03e841f010e016c7424057806a030c02b80730aae12cc158822280eb22ec49d8089120d01ce03a805700e60f1a0a3c6bd017e243a076ce6504ba385202bc0350ce6015a064c36f03cd0316772825f1dc502fe0c781b8810727341114079814e1204062405780ea015c01280c3000606bc00281b10e020ac411180c9095a27fc25384b100f2029c1bd868b024e02fc1d683330dca051c3b388b310b6234447488db11ae0a5c0418363093502fe0648075000a030c1588223095a01e407681af0362009400184a7014e06b44ff868b024e015c38080bf040e1b940a388b310b6234447488db11a60a5c04183690935051e0d781b1000a000c053812701a2051c0f8817101ca384a076c0c30562088c00284ad0c1a129c21280350c1e01c437e801f015a)) (q (ReplayFast.packedGroup 6 0x52e0d6821506da00940d8821d0186000c2ca85d50ba20cec0a583a9043e22e4494887b021a3e741a58fd0843f0ed41b681b1053e0d2c1c2821e876b00940d681b1049642621d4c1ad042a000c002891f17e6254c603810d1e7e2b247d943a786da00940d8821d0186183c0d68e3b1cc639a40b5834b0b2e16542e88c691776316c621437f8aea15ec825403986fe00e4128836d004a06c410e82cf02d606c41cfc615222d0b3e30a904c82cf0dd41b6802503620874167911b02d6059a1c8c36d004a06c410e8955123e15ec1c2c2cf20a109461b680250362087430781ad2092444c1a5895503e231a43d68f7d042a09448a6403986fe0db401281b1043a030c30781ad0b2e16542ea85d118d213cc5dd821500ba00e482491131efa325c8a64251859e247a02ec1ad042a00940d8821d05de017448f403983622dec1b680250362087401c834b0227185c8284039835a08540018005129e2fcc4a9891f08ae0f3c128894b014e00e4095811307790dfe012860f035a405c1bb859718d205d21bdc6171f090dde1b68025036208740d69017213205ac854437586da00940d8821d1e9e05ac7ba436f82da04aa1b6c025035a42d41b5c61522bd0da634d84cd176a2d92155c61d035e0aaa1b2c6d315ae1b72151c0190a4e1e241f482a30c0e10042ea897f09950d8e293801906750d7e0a8814b0656355a1abc47b0e990d462988132865b1a6c196858709990806322842108ca0802168c4b1185d084e233821285630b44158434f8a4600440c68b9a83bb31840ee434d89c205fc11182b5099d0cfe26d8a9685ab00645cd85db0baa0a8a168c4db08060f12158c2d117e20b5423782b085a30b4430583cb078e100418684ce86130c24385433b988a04ca19bc2e509d216c42e99294866700445cd431d8b6a0d4218dc2230ab2157c93f4315812a2b7a187c00f07d10c3626d817e8613181414442ef85de444456e903885df0bbc16f834b22890bbe823834720c10b9627484c8837f06fc3168b0085bf0d241a2912085a3147c289829305a2147c289829313020f2a16acbf102fe1082168c401078d0b3634b8b24857714ac1ab42b9880e088a0fcc29309c22e040fc83c6856b17442eb8420856701444b742b18eba088a155c69707b90aa628d8222854f139c00f42a3a34e149c30392b6853b1a6c634429b880a082a0e7cbdd14ed05fe2c381ce818310e40bf80c108e21914212842100022e242e88af90b5e3102149c43d136505fe39d8c40818311c406080011866006439485850b161914212817f04460a4c56a417f8c3617f425684ab106a14dc1f340c188e2191406084710c360fac5c485570c8a162c0bf42938c3611c43228001188d0a460fd81fd044104f6192813c8517184c8a4428787921b441e341f3855e0cda09fc55324d649cc37581f3027d09fe4e3855d044509ce1d68198812317dc43040458002011401f80910556107a134c2f5068e06a2133c4e900fd09865dd87ad09f625aa12dc2650eaa2bb2127c5d91009064e2ad81928437150c4f641858b9a0612109c4770445083e28a84c6840b100c28983ec840311d4111419587fe06542ed83ee83e307c48ab857b228d07c62bb8579229d079e1398220820b19ec08241cf8b02088a0dcc5db02d906de1328684831f00040974181861a10140be890d07d505f640e89d482f70e2c133415f83420e9a0a3c4a5028d027e0af809e82e3171c149416986360d920b2c3270611057e0838b2082b3168c0b24149871a057a0a1c00b18b904ee00783d8826f186c51f412d84d2153a08ac61d04fd03f6225824f019d03be3768b60819f06ec1e3865b0cb218ec41240bf8d5a0f1a056c6dd0daa297429a85d90ab2088a03ec64d0d1101ee2e98bd480e70e641ca812880b708d41ce40578cbe0342025c07107a500d62eb867e804b009401a804b0ba22632025c05702fa009602580ad00b6009409b82b100f5012e0d6804b01d6085401a85550ab6084c061807d2531012e025807d015a016c01280350c1a06c43048073026e01ec2eb811480fb0eac0674073806a155c2ad80ad00b6000c0d7860d035a1824104807316460984020875b0ced01ce0d780ad035a00d406182090aaa012c15b8207065e052494c404b80b600d401280ad009601cc03e82b100f6155c2ac80bf035e06b407783ad040d03be0568035004a016c02582b100f6155c03e80730ab202fc0d781ad040e06c41d9834e80f7030c00180050c1a182411180d3028606bc0d8807a81a711b40ac807880fb01cc02580ad00b6009401a80c3000606bc002860d036218242ad83350b0601e418e867700f70e443414073815a012c0c080fd00ae02b4061805b006a01cc03d85ef0ba22ecc18e8b9d106a163c1e3407b806a02b4039860f0c1a1c340d781ad07820504104407381fe040c19880ee809700d409b855b0096155407f404b806a04dc2ab855b0ab218343078715004a01cc05680570186000c0b480bf009601f4094807b01a604b42c840d3804a00d43078003000a1824619841901a501f60d781ad0652081a025c0350aae156c2ac85fd015a016c02b80c3000600143068609041e14540f887ff0b220ca433f8479083249ec03e804b008104de03980c303ce088a096c60f034d01ee0d7830b035a0854002807d00f604b44a8407b800a) (q (ReplayFast.packedGroup 6 0xd860b5857922fd0b863078385023a133a013c0250362087400181af000a183430480f1004e0ea41b0867f05c2253c5f9890906820ed44aa8bd7077244dc892857b20810ee601281b1043a097476d8f1f02d63cc21dac025018617542ca4361800606bc30681b10c12049c03986b685c303c4306860905c219fc0b842e1807200940d8836117460ed41a491291e1211f417043b583620ed21d4c02701e200e4001860d036218240bb812b02520b9c03a867f005605c41b083a906920ed681d8ed104c60b821d4c1b117460094822847d02b624521b0c039004a06bc1a2834720d640d4770825f05c311644874171807200941dd8345068e420a03ac1af0c1a06c430481270c8646545e08674805700940d8821d129e183430489090cfe0d040448edb1e3e3cc40b58f04804f03c401281b1043a030c00181af000a1834304836109720e1403a8c07129e2fcc01589550b2a0b9c279895312ba04342a38171121219fc044802682e306bc0d88127055a19740b889348057001401281b1043a0e140018bf3129e00ac484808905c23c24768857b1e050b8601281b1043a253c002838500062fcc0158909011215ac1d483b5126a042c170816b1d7d0ed601281b1043a253c002838500062fcc4848089035e1834304830b0f9219fc1a089df02d63c7a1d4c94f1212022401281af0c1a182477f825f0cfe3cc2015c56b000a00940d8821d070a000c5f980c30c1e06bc32182ad126a042c01582e1807206bc7d0809f1d66115c3e48f9e805700ac44f8c69253103ee01281b11faa3e6c2bd8fde80eb0d841c280f1007200940d880fb050a01d415682e117460bcc45d815b208a1c244a442e18c1e15ac26784cd0aaa00e401280c3035e06c41a2834720d63b8481a82f3127622ec2078457010a24e41778863095e1182156c1af03620ed203ac2850ad60e1401c8025035e06c41708345068e41ac770903505e6097403a890f055a0c2a170c0390c1a06c430482e106921c24768867f1236098c82042e1850a00e40d88ba305e615ac1c28025035e44a4784904500ea056c18588c1055b1f2422b82ee850b00e401281b1050a0d141a48fde850b00e401281b11f360d1c7d640fb86c20e1407881b10752274407d82e712ea231c142808912290a160d7860d036218240938675232a06bc0d886430072009410e81ad055a2f0414287d3182a058c17042e7804a030c4af40fb836227441b084b901e200e4012860f000606bc306860907de0bbc07d81270c86465432e867517821b741dc82e708ae0b6c7ea82691ff90ee6001800512e631244bd88850a8e05c207dc60d0c1219fc1dc845d01f50ee601281b1201a0d1c7ec43a986c20e140788039004a030c0d7860d036218241d4859509e6174417783b9174608542cc8af70cfe08bc1dd847d04ca0ef61a48ed0877700e401281b120820d2489b422f845e244a1dcc361070a03c401c8025035e06c41a2834720d63b8481a825d08ae085448783b58b322bda1d4c361070a03c401c81af0c1a06c430489751116231c0858941061616643e48af7132219fc48a80890cca277c1a28f04870b183c4f583ff099d0d86078802500061834304859706da05e40ca83ff24760e5c1cc867f070a0dfc1c8888b128226140878360870b0db4012859703620874001800512aa301c4a9893512120e44087825d05f505e60128597007206c410e8003000a0e144aa8bf3074e05e42bd857901c23fd20bcc3a90aee3c9c0bc900087533c840bc8ffc874f00940d8821d0b2e255401c83a701d241d21d3c3a701c23e8a1d3c575085d0e4601281b1072232448224391836224c401281b116dd0e160128597007206c41bf8385069244a48978fdf1e1215dc0bc88c6870b0dfc1b680250b2e00e40d781b1189641147cd903b1da215d41798975118e25040448599194d0dfe01c8025068a0dde0748c4a86db00942cb8039036208740d78b2b174625541a28b2686c300940d8821d0c1a182433f83611552243c48482ef08ba27421b0c039004a06c410e8139201a3f641a3825d121109660d7902f01ce440210ac36105e6096451a413981d23c8a078c00507a9017630480030bf20fac3068005085200e401281b1043a06bc0d6894b180e253c1b6821500ba247c1e78953097e14544a8830b01e204e449a436d8c1e137426585590d690d2e0018005132d00e61a5800500721834916434b86da00941a5807b0072174c30780c30b2609fc265436d81860d2c2e8860f004a164c25f81a684ff0f1c002860d094a09fa1a5c025036208741a5895506da263c3828990869700940d8821d06da0d2c4ae83758e06256a1a5c36d0e121c1c4cd429f8d521b4a128c57912a907c630780050c1a20ec26741679236245438489088107009406185d30b2900e601c80250186183c0b38a410bae08e42ca84cd0aaa020a0b3c025036208742cb836d03e20dfc4aa83770c2a059a0f8c0250b2e06c410e904904a207c44aa425186da06c4824834b2225059e1b681b1222e0d2c826414b929e25ec382897880730094061860f035a00e40b390a904a2165c2ca85d118d217c45dd814a82cf00e41d3836d004a059c2cb837f035e06b4104848d11c5087e06183c90796155c3e0416780720db430781ad18d2069c26d84e7042a052c1bb837502ce0e4449587091265) (ReplayFast.packedGroup 6 0x1ce00181af036201cc408814681eb009c0d881af015a049c0788469094a12a412a80830086113c01c8025043a0ab407582f3126a1e8c17740f1804e030c33880f106da009401380ad008600e40d8821d0c1e000c30480f50bb604ac15682150dba0a143eb806c81eb03c41b68027015a010c01c80c3000606bc304848501ea05b41f6859b06160bc410a81d709c902b602180270186000c0a580f106da02b407c80fb837204aa07cc5d705521212078c027004a030c307802b148225b424240ad8296009c0418043007200940d8821d018603c417980f901f608e42eb8485044612242898131015903ee01281b1043a009c021814b01e200e417980f90106183c0d78a4106fe0e444458941130a0c2c08680f50bb6231a07cc003035e00146038935061603d42eb85db01ef254c0868bf281eb030c30780030c12121415d8c3f05e20fb2078c027010600940d8821d050a24244aa80fb04ba3afc759857b1d9502b6056894081d7000c02080250362087400282850d62301c4a5802310c9016e02d8138812706c45d18027089e00e4012834902e20a1412d8f088087010c01385db01862074108404381e2009c0d8804301d6024c768881d004a06c48228ba3043a030c044923f044611d4820826502cd03ae02180f1004e00e4061860f035e06c43048127029e19bc23a82230ab615942b386d30b360ab404f894503ae250c49b863320f5024e02180f1004e0094061860f01d6024c07b8c21005603d207bc039004a0dda049c0250362087406181af12120c4c12e8263095240bc044847503e22554111902b0ab6158404940eb81e2009c01c80250362087406181af1dc23b3c1a3890904be3b6c23a84650112088c0f889550ab6158476c809392a612ec4a8404381e2009c01281b1043a030c3078003035e0014041804301262fcc4aa8909033a170c1c480f7029a3b5c77081871d9e34242ba856f25f2097c13c8edb0056290407c80eb04723b5424784a9094e252c3de886512ae0fd41f984a0829b03dc0218025036208740498909004e0c4c12e84a906da00ac07540f7804a06c410e80270106024c4aa804301e23b441c88313005612a40754093804e03c407b8039004a009c015837680b70d1c12e8ee0808703c4013844f004a183c00181af0362182412a81270c86465404980f90fce0bbc09c814b01d6175c015805b05d60ab44008a931052166c1f886d300860ba4105833a829720740134139807200940d781b1164e2e8a07cc47b08d203aa049c1b1035e049c013866f0c1a024c2158652812700940d8821d004e020c4aa825501e2113c001894d094603ac2eb802b06da0e9c1c8813301260bac0d48ed681ef207407540f5844612940f8807b078d03c6072803881d7030c0018609044612142ad856507d902262e98074810f009406180050c1a17cc2c9876c8057183c2b940278072009406181ad0362009c01580f1011203d40758b1f068a0d240438597076a152c4608153114a2f9c07b8925058a3de2075c0f501d600940d89045043a052a07ac1b10056009407a82ef01e200e407c8139068e3b8422b906a82733b4422b903a81f300940d88345069244a422b8f0881eb022407880030c1213cc1f785d90a5a05e2044c0f10056009c01c80250186000c0d88609011203e41a2834922523c2422b845901ea0b7a07cc08901e200ac01380250186000c0d8860901d63b4481d845708b20bbc07ac171136a04dc11140eb807200ac01283470496185483e40ad86fe0e42044c0c3004a03c42ca808712ea00ac0d7860d035a06c4304808905964114770903504ba243c09391950cea2a3483e81eb11b90226384897a810f25d4078802b004e00e41a2815b07220b844604085877a3c2202dc039004a06c410e860f000606bc30486dd02660a1402d893f013e0734462405b807200940d885070a1a312c1a2912c8057009c002860d00561094214805b086a01d202dc025036208744a7802b000a1834214805b1212000c30480390b0e175433f834117e6022409c4075804a030c30785931842088a02dc60d000a00ac21484250362009c0d78609024e19d402d84ad0325016e01281b1043a254c00280030c1a00ac214891917e606740d681af0c8624b447981270cba00e4307860912ba01d4396838d126a1b7409981170d8e140c07a8fcf1f7e214c11982ed00b500ae01281b1043a253c013860f0006001430480ad17e600ac173818312a625740428075126a1b7409981170d8e0b6a042c02b004a0b9c2cb80050362087400180ad17e6253c3068609121219fc1a08089010e185c5dd8f2c8057009c0ca855b004a06c410e8955129e001400180ad17e6173430781af0c1a18244ae802b071a049c8ca865d0cea0554425885124261e0c0428179029a133407580f901ee247c44f835d02b1055601281b1043a25541ba8726810b041c8ca81af0362190c1c68025043a030c0a48185010a0554432889f0d9e142c01b88a72531065600280250362087400180ad17e6183c2678179026601d401540ad804a06c410e894f004e00e430780030c120ed4170836d06c206541ff923b12a60e5c49a80ad05e60a5416d4361804a06c410e83b512aa009c170839112ba253c30780030c12047408d83ef12a61b7449a8b690d8e0e141b08b8523150e1676f845720d1))))) (q (q (q (ReplayFast.packedGroup 6 0x28c484895d0716171c04b8865052e176c02180810186183c30486bf0da60bc44a5849f0046031c3ac815f108e483c392850f097215b42c9895480970bac2278043004a06c410e803712a6009c04080390186183c00180050c122fcc2e4804b12ba0e340a487810f061f3c428805f0d7e1b4c90b8071181204ac2b3821315fa020c520836d12aa0e445b4825f1052150c0ab405f800606bc424830a809700940d8821d006e254c002800317e6172402180270102183c0d7837d075e0e540c4895d12120afc3c1885100960c2c0958089099e255491f8027004a030c1098afd06da0e445b4807704be1414055906f0af645f2025c95d12a6172435f92170cc21d5c4ab4043804a06c410e803712a6009c01c80c30c1e000c0d78005035a1824083804305e624d4185859900960174056805b0656113c0418a410da630244aa856706720eac1ca816107222bf448480a516d2097c065850704a605cc753917d11e6227c02f8b0480bb06bc185860f0c120e5c36980710609016e001800500ba02ba025c0250362087401c804305e624d401380c3000a1834025805b0852164c2ea834b00bb0e5413a405b820e06bc01281b1043a00e402182f3126a0c2c01b80270186183c30482130da601c42b38c09072e02b2025c107035e00940d8821d0072010c1798935061600dc01380c30c1e1824265804b0426015e2af86d28097183c2678587004e030c00180050c1a0172021c107004a06c410e803712a6009c061860f0006001430680430096015c267805b00bb109454284af044601d426f805c80b700dc30781070086015c2658025036208744a980270186000c0d780050c12084c610855f180e1b4c087830b1269015e0138037004a06c410e8953009618340d280c30c1e06bc3048299010e0a7c111404b8c1a069430781af000a182423b84290b0e17541a5829904ea0e5436e4043804a06c410e803712a6009c061860f000600141b68a41099e16541da834b17e609d408b8395126900de01281b1043a00dc48480430be6175c2ec894f04ea25741d7804b0cbe1a444ab404b804a06c410e80371212010c2eb85d904ea0e5449a895d000a000c5f9838d0ba225542f8860d01860f842de8027010200e40d7815517ae214417987830291010e01281b1043a00dc48480270186257403982230086253c02584b5019a255c06a865f01a2235a025c02503620874021894f006e24244ae80270186000c0028a85014e062c17e811d067a1cf446b805712ad010e061807300831fa41114037806e009c0018255000a0edc05780410aaa030c11c83c8806f0954013802503620874061804310fe156c01b80410bb2016c11140418186000c00280af057e175c1114037804a06c410e804310fe24d412a80270072000c00282f30386010446b811d066a00dc0524043804a06c410e89350706095401380390186183c00181ad0c1204d40d08317008604a4317818b12ba1cb403982230096016c2ca82f50386255446b85c100ee14a436a839102c2097c12b921710a60e741ad823503e623ca03bc025036201dc353825f231e15ec8404077a24e097c8c14043804a06c410e89350072030c00180050086042c1798bf30bb2016c11180738aaa087a02dc025036208744ae8255004e030c0d7804b0b2a25545eb83410cc2253c25389568097000c002860d0566119c25780a8808700e40d7804101ca3e62020c1ad036226f412f8fb10c2e3f6c02081b1004a3f7c7cd821d01863f5c2bc8b7d12a901063078c4c804f00940d8821d000606bc00280430082012c1ff805b180e2fcc013893502160214093890905f6098c03d8bd2804f010c001802503620874002805b180e009c061804b0472252c2a8804107fe2fcc2eb8073035e0ab418586cd12ba242435f89590716173c19280770cba119490b8223109a15549358c8b0dd101de02081af0616009c061804b0472175c1b383c680b7012c27d804100e6009c2278039004a030c00181af000a06c41428077068a016c09c82f30f460bbc3b984630576049c5c7407780820a1402584fb00e6009c01c8025018606bc0d88ba305e601dc042812702e2099440b890705de0c2c23182ba810b009c061804b047201cc232890c80ef00e401281b10109012e02080730086009c0d781b100ee176c23a812701920a14025822f00b6024c76840c9836206bc013807300ee11d4093802b0bb601040218025043a02b448482fb04c6096403dc25d1fb101de0398027004a183c03b81f1099601ec13f405b807200941a2805a815b000c00280f7180d01de0618073000a00942c987b6809706c40d781270082010c142817104c608ba020c043004e000c07d8073004e030c2eb804108c60aa2020c043004e175c061800300821cf411c84fb00e6113c0d781b100ee12a4253808707ee14a402580c91cb239c407687ab0f45010601385d70006010c020812903320ebc1d680f28083009c061823909f601cc021844f000601dc2fe84a9094e118c04380410a5202b4194927b075e0e02056c00300820bac0d781b107ee2c740648e591ce203b43d1407780ee009a039c043004e02b40788073004e020c001804301e212942548041036202b40d681af03aa0fdc07c85f315be00e415680eb01ea13ec10a40f9804a06c410e81af1746398471c816b1ca9) (ReplayFast.packedGroup 6 0x183c01086090daa1b742ac8935070e1afc011865d004e020401c80c3000600143068bf300f2034c2e780990446485c4a7852110a2201c3c1836d05e620c2017c0210d7e008c32e8027010200e401281b1043a000c0d78005006e0e841d2802f12b200fc1db895d17e600ac2e78909242e0a0c426885124d61e0c0a48107060a1ffc195832711ae301c48f813f05921cda017c02503620874017895c807f008430786090dbe1b4a01bc025036208744ae80210d7e008c32e8027010200e401281b1043a183c00181af000a1824396802b12120a0c01789590da60edc5f9819d0b9e0e3490b884d10a2211c93587830292041c182831106560c9c2438c07123e0b0c39b402f8046009c01281b1043a00ac484828305d6008435f865d0102000c00280710d9a30244a981070b8e00bc0c68bf3071a26fa017c023004e0094061860f000a1834304802f099e132c2ca855f042610940bf84ad0ce900be0138023051e00940d8821d12a600ac06181af0b2625543dd8b69165607243c687a9005e088c2368373129e12c41e7894a805f01c40108039004a06c410e81ad0ace157c3778951110612ec0e982bc8057008c01380c30c1a182412a83210cfe120411181210046009c06184810042183c30480c50da500860118027007200940d8821d0186183c30681ad0c1200844ae802b12121304190867f0716088c23c80970a7e020c432895503460a5c01b8935076e08fc4a98a41062201c4193816112b2067c017891e806f00940d8821d0042257401186090c1a00ac33f802708f2020c4aa85c11212025c43282970346030c2608321044614fc1c586770e5a197401c81af035a00dc17a82ed0386485c46b884d10a60b4c15b926b073a256437482c3040e0cbc48f4037804a06c410e802112ba008c304860d005619fc0138479010625542e08909012e219414b83210982197404080c302f60db4361831b12b100ae0108023004e00e401281b1043a183c0d783990056041c1858197126a17642ea82f312a60a3c2678298805700940d8821d0042009c051894f012a219424b80810006001401581e5047e0dc4603807111ae25641508342805700940d8821d0042009c051894f012a2574011865d0102030c0018005126a00ac542803704460d644a5807312a6140c59881f6806f00940d8821d004225741c380270146253c04a8865092e068c2e580230c1a182433a872d0cba020400284b1095a252c212894d076a25542cf8323043615444a9811d10fd00ae01281b1043a00844ae8023004e183c0d780050bb217540c68953051e133c3a986c700da0a62010c025036208744ae8005004a06c410e80030046009c06181af005600dc49a830b004202bc15f8481044600fc4a9812b0ace067a01fc0c30046009c24080c48043001401281b1043a000c5f98027010206bc0158037126a0c2c08381490f0249cc3c1838d0e5a067401181ad072a166c13883070702048c1d98071064e235c6038959123e154c09e816900ca0084479889f10ca01bc1294037800a00940d8821d00062fcc1c685cf0046197401380810072030c306860905ee1b1c361814912a625643c1855910a2034c11185d102a900ae0028025036208740018bf3071a173c011865d004e020401c921710a21e0c07081488047009c01281b1043a000c0028609006e254c0218023129e0fbc015895d007e016c49a81330d8e402c7f9845507623fea01fc02503620874015895d006e254c01f819f0d8e01c411f8934807f00ac0128023036208744a78027007200fc0c5804101ca4202020c95d0682197c19e8956807f00ac012803f03620874011894f0086402c0cb8399068100fe0158023008600940d8821d006e254c01380390c1e06bc01f893512ba1b1c02085d5031a133c4aa809f202215e47ff4041804a06c410e8037004600fc49a802b000600e40d78133009500ae01180370c1e182401586dd007f009c02d818d00b900ae35f802503620874011894f006e009c040860f000606bc00281ad0c12257436e86d300b60e5c02e811b180e00ac18a81cb067a219446b803f12ae008432f8e5b1c9207ac250402b804a06c410e80270046257401b8953129e171404080c30006001448480a906820e2c90b884f0fbe07dc4a584b30ac6088a011c0370c1e182401186dd004a06c410e8023126a010c01b8953004e000c4ae86c7008211dc2ed802b06da04cc0364041804a06c410e803712a6008c49a895d0d8e01d402f80c3008200940d8821d126a010c01b80390186183c00181af0ace157c09784cb013e40447ff859304a101d61c3895c80bf00940d8821d0046256402f887f006e254c49a86c50632151401380390186000c03a81330146025c4848865034601ec03b8297005e084c042891e80ef00dc01281b1043a183c0418a4106da01dc4aa40858ac205141ef407b835e06b40d8909721b2097c851402f8e620b1c160802e80eb00940d8821d004624d401c81af0095017e01281b1043a00dc49a8039000606bc09a812f0097039404f4023808600940d8821d006e254c0138039000606bc00281ad0096028c04b839700ba2424432811b052e2574603872d0716008c183838100e20c9c46b803f12b2067c48f80210fca0b047264023804a06c410e803712a6000c002804b00ba046c6038547004e)) (q (ReplayFast.packedGroup 6 0x149c5038789044e0b947a6419f81ca03847cc419d81ca00aa0cbc6130c2a3bba0c2c6151f6502d6311803b0f12281c293801b040a02d411381fd011200840a8818506dd065630991668327184c30a90b0831b184c30a90a0829f1a7409d8c69029d062630986152129061e26d834c830b149c16a4183866a2f6a020c0411055060626d898082fb1a6c43340a981b202a2055c0e70155012e0258b9282f710e461a4179886e0f2a00fc1b3003d034e0698eea824705e484840958246427201bc40d006e039404a41798c2e442201bd0ad02f2149c8738623006e04c20bcc40d012a037c7f3417181ae3e1a0b6c0d71f1105ae00f8167215505a630990c282cf01340b0c0e5018501ce072807282bf184c8a9415b81ce030a0acc0e9077d007e026801f0185055e30b8f1482ab1164209415381ca037c75d414f8d3a00648d385270b12132c1b78b9b0f0a0eb4401414d9d86184c763401f829a16ec00f414d81b2039430a8f808007186c00141498c2e46020a3c0d91ee9051606c8f8082730a2c8a641318c2e456a096c6152291048617591d6803f039c00f80e50201007e00f84f701b204c2049c6170125046630b811881a7185c79540d18c2e4532049c615230d021630a917a809b013403bc69d0b1a192426784cd0aaa10e45c0834d094a30ba026c04d028a04e480e404d80ee013404980510c921634214847703b21eec3b683db0d3a0704312831d041e0a4a026c04d00ee051409680d301a2021203bc145025a01da042c077010a313c0a440859d221a742c682370c2a021426784cd09f6155409084e10872080483b4085810a047e21c82b081a704b40a280d300ee034608f869d01a1034e0968145209616343bb80d2823f1a742c684cf099a145c08f4145828e0514037414b8c2a3c420a3c0e9028d052630b8edc828f0b3c0a2c4b9027104fe7dc86131f7904f677786131dd504e60728138826b04d485d4139825a039c85541358c2642f2099c0d91efd04c630a8f8e825b039c30a80e501b245447c0858d0d3a4842091c6172261048622e8b3d23b5047e29181f8823b1854895411b846e476a08cc6151e55045e30b861522e9043e02983d4821b185489e404d8c921cd421d8689044e0132085c61522a1041607280d901be3cfa080c61722a503ee027827b0c9d03e627b801e81e7413c30d90468187030c30a904d005601ca061c0c30057025430a901701e600aa07bc56b234d0256015860718d2025207ac613206103ce3038c6901b63d2a03ac075054e01ea03ad01f054e01d206acbbb01aa1eb2042c617054e4172015c02b010a03cc211807a81e70214015901f0c26108c81140c381d6030a076c01704ee04b40f040eb81d24072061c2cf202d01ce07480c2805701cc01582cf01c218547d2406389ee082c1e583f10856018a06ac4fb037901ce01580ea80cb038480b402b810a019401c803f01aa01cc01580ed01e303a403b40ed80e60b3c015c0ed10260954812901d2032405c5a18455005501ce34c807281db204c181801706aa0d442ed8b0e812f185404b40eba02e03847cb40d5a02a034e30a903e81a303840548c691e6d03363098f5681973e94064c6131f51031e34e805e81872354836403f8a5200fa057d0770c2641fa032c065018602143498247015e00e40428693018e01cc0648615097200e480b9019204a058480a8347063e020c81040c9a0b641f481f904d0aea0d1c18f808320ed031e0428693015e01e4104824700f212e401c80c70b2e032430a821d0b2e38dc8128161202a07bc60d8b1a8193087480f8e3d20fa40fc82681e90aea0d1c58d40c78d2601ca062cc4f018701ec03a901e815f02bc03b80af189e01ea057d01d203e313c03a40ad836a069c27084db044614841b240ab81d203747a740a981ae036c7ce400380061d7a053c003186d029600191b08147000c5bb409f80062c0a04cc0030f99024e0018b10800f000c003408780061842042c0850126021a04bc0e31f49025682680db1ea9024e30a8c50810f0214043807a811302f429383370f11021e042808100ed0216037901f00ea020480e408380060f72040c4e7059a2eea03dc6150c2e41e203cc00f030101de30a906c80eb184c8114073800648e2038c003006247840a08b1916b501be074901680db149c01b406b95421e2a032d02d0c2a404a02fc0190a4e245c8d3405d8e22195202dc04f0455012e16e882b041600f40204023800605048f084f70796208c08083790045011e30f8405001e0fb40be852b0519010e001874713ae22b48f0400b801610144eb8747050e146c5c68561061e019c023812b013a207a01cc42f0071010627b8105079500fe310869b06061b7201cd06320ca313c3099066806f1a5c00c8917023d00be16b82028057115c81082811d99009e20482b8804b0f2421583f10231008e2dc806b02e5008629384c8800b10c457f89f48007000c30a80048007000c01c8025035a06c458f8571059500160018039004a00141a2834720f900160018039004a06c481f83492269000e01281b1043a00bc49a80210d7e008c32e80270c1e000c002860d0c12257436e86d50e5a00ac1c38071121209c4141822106b600dc04a824f01462194603894f0cea486416988d708a20c5c42982a1073900de01281b1043a25740158909005e) (q (ReplayFast.packedGroup 6 0x13605380a1016e01e421c80bd0c7e01340308051047604f205bc40d00b2027606d80e51e95022e34b8c6880f301e421c83cb09ee00a203ccf5b01b24052035c439036a061c1e5406188721edc0d58593138e0f2a02cd0a900b201b421c80dd24ae3d7202cc0592155017e2fa886103da0a4a02cc06d008f10e450840438c7e01441098293084900de21d80bc804313dc2db400f881a0582005c0370072031c0458061012a00dc023800f000e10141e3842b079216d403c8003079a03cc0108ed301c63e74021809d0015011e04a8037209a003c0458079080a0f1c21583c90b6a011c0308095006e0f3481b80f3016e00c4769806b00be3a440db845904ca010c5d2862b0c4e18a4618816f048a2a2402c8b5c818f025401b80032095018604a8037080a0184813409d89da2bf41f481b50bd90256001807280d7101403583c88117030c01bc0e7006d01ae410857d00bd00de00180e522a2184c8a9829b026500860aa91c3006d005607291510c2a42aa001c06b0a4e000c00a802108e60a2418483e90c0e0f0c2654089811e022a010c003002a02540448021000e01ac2938003013a0a8c26d8c62804301ac2938003002a04ac1b18333162a008205fc0f52059022603580b5011102ce3098f548163313c0364067989e019a053d0d70c264342050c18902450256001840513ae1d1c27084db08822bf40c0830e80d702540358c4f209a184c8284095989e01ac07080ca811b036c79b406b81be313c072808c8053063404a4003823e02840148003189e01aa050c00301c2313c09c408f8c2a0522045c169218101d687c861321f901ae7fc86131fed019e875861321cd00a6014806a800b06548af4003989e000c0338005081a01ac0a64067800a000c20680a70d2e00a40a640378f1e1e6c3a54005820e000c07081531da5000e00280670c3e149434e80370162001403380030c3e031c4de4067800a028434e803700ce053c15380750f2e022a03ac0e100e9019e01b80a1000a1c0425c814f0b760a9c033808d0c7a035c0598f8280cf038403380e505ea11641328b49011e1e3c3c591c3102a05540cd86690b3e0892059c69d022215ac386408ba2c63fb407b808a8143000c002407581a6403a034c641048a02fc5a38655056e106a033d0090c26400a02fc00f080a1d1c4058007095e019c58c4005989e0014034861f0d36017c0468075000a01a430f869b0a4a00dc05080b18f9215ac0cd87db2342048436e40a18c3e1a6c02f829d01b63d0a034c075081a01ac034408b84ca066c26287db02ee46843ca8d5680d70064293813b024a181c26781a1034d01a603a8005006e01ac0848fed1fde3fa422c82650fa2206440d806923ea022c1eb80b103c6203c74780b3014238aa084c005189e039406540d38c26401a05ac60718d101d6035861b01a604fc03a861b000a103405a808d9fd6184c7f340758c3600140358037081a039405a81c11f5a3eac13480751f3500a630d80b4800b03840148037000a035c3e4856b022205f47c140058052041c035803701c2023434b80d7000a31a47c1400584ca04240e291d703c62e4c002410988b21e3c3c591c3102a066c334856b02c605c4390816c811b038401b80df011a0be48b286132099023603580370052038408381c1061606143c780692386064c132808d02aa042421583cb048602f43a38833024e289a0c9d1610c2645620c2c1c70392078c5a38b968053186c035802901a71a6c55d402981c204fc01491650c264572014c06b027e00dc070861b05f203f403c80df01ae41343098f851d4a39bc27480b303de0f241f8802880eb091430d882100f2073c0dd406b806e01ac00f80751dce00dc035801f00ea03840a78eb480eb00dc035801f01a6187c0638075030a03947d9418581be01d2046c4590119034e0c2803700d6007c0c980d3029e3eca069c03700d606140c9801f0d3a053c0694193803e064c07090af08b2279c03a419381c242ca0c2c00300d504fe34b80a68263036c75440d398d2036c79c406b989e01b4098803701a6187c30d813f0c2a184c86b90dd00d6436a09fc61f0c0e04fc90e90d321aa01ae22c826500d62d2209fc61718d2036c7c9413180da04c434d805f027d04c601b81c1081a04c40c2813f00d90616293801900be2e0c50387890c1620bc24480210bb6355c095832b060e0ebc37f83c30ca504c60c2806d80da064c0984185881a02d409f40d3832e034a09fc0e1027e185c30a90048223066c26287db02222d42092c52717061e2424485f10bb6022409d8362816b149c00c83570032149c09d820506de02241af827302a101b60c990ac806f067c00d8623081a02d40c2852700da281c3c48037024a04ac2b2808906c62f840c94125824a176c08a8198806f067c01b8185816a067c0d280a9030a04160828f4e830b061400d862300f208140d14185881a00ac06f818482db05b47f7417182e23fb20d2c0b51fce037c82640b5833e103407281a5016a00aa01bc40d016a00da0d2c0db01ca03840cf801b0c46103403c820500563cdc0d1d23109d202f491788ab01fd067e0cf90e70346149c0d286070996184c27390ea834b439c036861321d5068e7e080df204d067e070819f0c0e0a942938019234e132c09d81a198d2319426d82a30675067e06d80e5033e) (ReplayFast.packedGroup 6 0xcc4081403381ca4532007c00b09d202f421c804d0116000c007808e804713a402a88610066001a010c00300ae1b6200cc08b09d2220c0f6922e801f045c03f8118801707040078041001e008402d800f0042070400c8241168e01e432088210c96012412282430882060c2cb865500d209245e1826b044208343ec800b171a01841c983530dfa088c011869f0a722aec33585dc8047186401a86d6801f003c00cc06b0041003e00780dd012a0212007c019004203740288023001e042a011d2570856082c1f880630536008c03280970aea024c4f8406380c60222032c61501c6400a031d2570856018c03d80648127115420883d080f715d461584150c2a1f6c07491a11cd62e5478840658c2a003c8af40638c2a003c8ac401981ba006404280dd012a0066028802101ba003c0858b73001e495c215820b07e20dac2ba84150c2a1f6c03c91ab0031014606e806501250086028802101ba0474074839e80430374010843924ae018c018402181ba0084085800f0109008606e80990042025403292570856025c03d86150fc21cfc074915902363a82010c02100c9026606e80790c760194105925701320fc42158095012e01ec3ed91ab0c2a03a400cd15d1546038c89e80191fcd025e30a80e922bd0256074812c80c730bc0318b75087230e4168840b0c7e01e411182b5040217540a180930113039c04b407d8c26416a028c07d115e014203ec0e9115e01f4043c613082d020e89e8613228102063058607050619da03ec0e7209901ee2ba841480a301cc8a9861322a1006600c861b026e01443958ad48083012c4158b9300820abc485406f831601f2021c04301ca020a007c1b3001d010616e8040805b00b400d403f807e006a02fc081003501662708178802b005400d404d809a016402f8ee90116029a02fc04d01d23b9a02cc13d009b013403780592172017c03190be80bf0134037840d00bd01b6072806c80f3111c27a83ca80c703040184059809a006c02c806f211e05ac84790ab219e01e485f845700c501e601480a3219a09a484d80530dc601e202cc05900cb03a40364059818e0136026805900f6000c045806480f7000c8534059809a000c09a404d809a10e405e809c809b0674026805880e310e41e38b75093a30ea018cc3b05a2035a00dc087006201c4773801b00f60134854407b80f6021e0188071215600c4037406380c601e2038c16100e201ee00d8031005210e40778b7507961384261820080e300c405b4061828223840384047828a4132021c0a9020900c603d801b0062010c061808900c2412c34b8087008d018603080aa8113010c03d8112810f08ec7694047810e413a021c07b0296022403d801b0086011c06c808b04c23df2023c089008e010e00d808900f6010c044807b01ce03640308f7e811b10e405e408980f601b2018c07b059e01ec018808901ce313c787408980f6055a018c07b003602340188c4f0087039c06c914701123dfa018c08d00f62dec04a807b01b2037c021861722c23e147f580170061010e00d807b01b2010c012837a808701ec06840318062010a04ac07b01ce0402046c07b021e023407391150116051a046c07b021e2dea044c4f700fd01ee0b08089008e039403d40878c3a1914043408981ca03c2041c0e1011901ae02986e2803701ac00d901901ca429a035c01b0006032c001801b016d010e30e806b01d9006e00d810d0036010a02bc5650815006e04a80030216056c060801b1875014623f886c808702240ac403f802a0204310869b010600540408043007e01440148057081a037c01540578c2e313c7f54051802a020401f804300a207d406f8fe280a300540fa802a8087010c05880808087010c04080150c421a6c62780ac808703dc0408015008600fc06d80e1053a3d0c06a86171e89010e00a80810d3631a400a80810c42036c07080d31e82014434d863f06d216042c380430bfa145402b832c81ef020401480b18c42005434d80828103005404080b08113313c08b4081801e07d400a808105560222040c01503ea020400a8003011e00a485b40f581f201b2079c0e718a103be30e808281af05ec2698c3a802b035c0fa80150185017e02f90aa81af07d40ad407d860209f41cd401b8036188c07782b70dfd019606d8f5e80bf003c85f4029805242bc0729020805300a420680dd01ae00aa014c02902c242a2014c0dd00520f34032809d00a613a40038179045a13f42c3807d00bd019605280651f6603947cb40eb8a2e088a06ec0b7019701bc855406581be0192053c1311dcd02760ba809d202d01be073806e814b01440524029819600a462780a6809b0984036402981960134014802b2152035e012817481a7188434d8017060614a41d140cb809a00a40ad90aa818f432c30990c680d713a40a0882324c62182012c4e9004a0f2a026c161005300a40268047014d013601490af01d24322014c04d079a00a484c806b0196086406340cb8dc63d7406e90aa80d7014411d8ee68053013405b8047005210e431f80cb036a01ac19f83c702fe181c61d8421104a120c59940cb88720f34063805104760f2c76684e901b23aa2063c43907621edc0d58c3b05a2122c1868013078a4a7c412848303b902de07280ea80f3036c0748f6280c313dc620404d809a011c206807300b1)))) (q (q (ReplayFast.packedGroup 5 0x3940078fa501c203940078c4f0191003e009800501ca006c00780be8037004c072800f2462006c0128061015d008e05a803a8037004c06d80e500063d440078022802703940624001800a0002005c523025d00060058001002600a41228c4f037e18b4035400b804e0006000822b002500060008013005208f41228079003618b4035800b071e297a00dc07b002700a400d804f0026001a014c041009200a40178c4f01f601f430b8613048a4242017c071005e012c01e869700fa184c873826700fa184c06d8f6c807b313c03e803d014100a60238003005200bc025806921d2016c038826701b63dba034c02f0096009403480811ed501a607280db1e9900f63508c6907c6190401e406180d20182032c06500c1018e03180608093000c0244047989e01f2015c02b008d0126627804880eb313c03a40138026006a02fc6e100bd020606c902680ff313c00180828053185c014407da1d60394818407583660282025c075009643da03acc4f00e900a6014908c80f7091405d4079a4621c4402681ba805b00b417140719d9e0394779406d800e03f402a406b847a01ac3ec845303cd01ae13b87d880d30454031804d0bf501960318c2d049a0572031c01704de045411082ff0c3a045414881de80c3006c140805e80af0c9c5e84053818201c2028c74906021c42026c2910e220b62025c0e921c50126878861321e5010602080e501d240aa020d02701ce4392017c053005d00f61228821037e18b411482e308a619b432a4035a47e0542019c4410e22033a002c033007a001401a80050c26011a01ec033000a036c0728f5701ca036c00280b2806b3e1406c90508067001462780278156009a017c63f087218c2015c0db01ca3d52013c02701b6036482540279efe03947a9400f89d60b745fb400b8836090a002c0050b76009c005800e804f00140b3800b80e60704002800b001300240af80870011008e03e905c801f03d4002400b8d2a13dc02586b8801303cc8a84005801e03f400584e9079202f425580030056002c007802309d202f40458003001222ac4118005010603940708f9e800b003c017800b017a0a7427483c90046027c00488ab01fe00f40dd87110382208c185805b043a01e4013819118d21944040839b04aa08c4215808b0066009405780350172039400240358fc21cfc10b80e5223100ce01c80330c2603948a44023801613a41e480bd0956000c011802b8816008404840238016003c27483c9005601e40118b47007a2182015c08d0015006603c80bd08820f2402b8860801f002c00780190056022c036401989d20164052809f003200dc1d9886102e6) (ReplayFast.packedGroup 3 0x17c00f80748027004c011c005001e019a009c5bb00861a7407780770002005c03680070026004200dc1ff101e086497785ff004600b40ff8011802206ec2fd92df00a2076c00d809b00ad00861e481a70c02182c037805c803b138426d834f044601bc019401383fe07ec0fe80110d3a16ec61481a70f0a074422d818b0251003662781ff001a00ec00e862118d2004c0d3401b84da09f4110401383fe003410c92ef18d605942be8ac5008a2f2a007c01301c20394007801b000a02f4634803700b213a4219860710c2008401d81411f31006e01580e501b6006a007c0db01ca00e40078f550037313c066400f81c2)) (q (ReplayFast.packedGroup 2 0x1e430386db00a9002e0098023001e00fc00f8017000e002c07e8001043a015400881fd03f60074010400b803e005c003863b0c3a018c0328115076617ec2208447009a00d40058739004a04ac260831d24fd0096291828d253e19fa005c18f001603aa007c00f00fd007e0298030802716ec009809d0026) (q (ReplayFast.packedGroup 1 0xe02080018002008c007803f01fa313c00d800c8003008c007803f01fa000c00084e9003100060218023001e00fc005801f002e001c07e800118d2) (ReplayFast.packedGroup 0 0x280030002009c000800700160004004400b800201ca003c8af0029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35665 : (runProg 6 (evenMask 217) (s35665,get4 s35665 0) p35665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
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
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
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
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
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
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h66 h77 h89 h98 h116 h118 h126 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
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
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35665 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3741,Z7382,(R u65 Z24 65)⟩,⟨Z1027,(R (R Z4903 u126 126) u127 127),Z1027,Z1027⟩,⟨(R u98 Z1845 98),Z5689,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2484 112),Z6700,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z300,Z4082,(R Z7484 u77 77),Z300⟩,⟨Z1193,(R Z5136 u126 126),Z1193,Z1193⟩,⟨Z2023,Z5823,Z2023,Z2023⟩,⟨Z2840,Z6892,Z2840,Z2840⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4358,Z7614,(R (R Z509 u66 66) u73 73)⟩,⟨Z1403,Z5336,Z1403,Z1403⟩,⟨Z2201,Z6092,Z2201,Z2201⟩,⟨Z3105,(R Z7107 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z745,Z4662,(R Z7805 u116 116),Z745⟩,⟨(R u32 Z1575 32),Z5526,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2326,Z6388,Z2326,Z2326⟩,⟨Z3463,(R (R Z7242 u89 89) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z158,Z3829,(R Z7407 u77 77),Z158⟩,⟨Z1076,(R Z4950 u126 126),Z1076,Z1076⟩,⟨(R Z1918 u97 97),Z5713,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2616 113),Z6762,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z345,Z4150,Z7509,Z345⟩,⟨(R u32 Z1218 32),(R Z5186 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),(R Z5842 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,(R (R Z6986 u89 89) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z547,Z4430,Z7659,Z547⟩,⟨(R u32 Z1430 32),(R Z5371 u126 126),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2227,Z6168,Z2227,Z2227⟩,⟨Z3222,Z7151,Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4743,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),Z5560,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),Z6444,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3531,(R Z7299 u77 77),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3877,(R Z7430 u77 77),(R Z189 u66 66)⟩,⟨Z1126,(R Z5028 u127 127),Z1126,Z1126⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5744,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6794,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z374,Z4222,(R Z7540 u116 116),Z374⟩,⟨Z1312,Z5231,Z1312,Z1312⟩,⟨Z2112,(R Z5869 u126 126),Z2112,Z2112⟩,⟨Z3005,Z7061,Z3005,Z3005⟩⟩,⟨⟨Z593,Z4494,(R Z7702 u89 89),Z593⟩,⟨Z1480,(R Z5407 u127 127),Z1480,Z1480⟩,⟨(R u48 Z2243 48),(R Z6252 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3331,Z7180,Z3331,Z3331⟩⟩,⟨⟨Z936,Z4785,Z936,Z936⟩,⟨(R u96 Z1658 96),(R Z5580 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),(R (R Z6512 u89 89) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3619,(R Z7321 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3998,(R Z7460 u77 77),(R (R Z270 u2 2) u5 5)⟩,⟨Z1163,Z5065,Z1163,Z1163⟩,⟨Z2002,(R Z5778 u127 127),Z2002,Z2002⟩,⟨Z2796,Z6817,Z2796,Z2796⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4290,(R Z7579 u89 89),(R u9 (R u1 Z420 1) 9)⟩,⟨(R Z1355 u89 89),(R Z5291 u127 127),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u98 Z2167 98),Z6000,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3054,(R Z7081 u77 77),Z3054,Z3054⟩⟩,⟨⟨Z690,Z4566,(R Z7727 u89 89),Z690⟩,⟨(R u32 Z1522 32),Z5482,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),(R (R Z6308 u77 77) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3397,Z7207,Z3397,Z3397⟩⟩,⟨⟨Z988,Z4860,Z988,Z988⟩,⟨Z1801,Z5658,Z1801,Z1801⟩,⟨(R u48 Z2457 48),Z6620,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3670,(R Z7344 u89 89),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3760,Z7392,(R u65 Z115 65)⟩,⟨(R Z1038 u116 116),Z4913,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z1859 98),Z5695,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2514 113),Z6718,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z320,Z4098,Z7489,Z320⟩,⟨Z1197,Z5154,Z1197,Z1197⟩,⟨Z2027,(R Z5827 u127 127),Z2027,Z2027⟩,⟨(R Z2866 u54 54),Z6903,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u9 Z513 9),Z4378,(R Z7620 u116 116),(R u9 Z513 9)⟩,⟨(R Z1409 u89 89),Z5353,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2205,(R Z6111 u77 77),Z2205,Z2205⟩,⟨Z3121,Z7117,Z3121,Z3121⟩⟩,⟨⟨Z749,(R Z4686 u126 126),Z7828,Z749⟩,⟨(R u32 Z1580 32),Z5534,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,Z6400,Z2333,Z2333⟩,⟨Z3500,(R Z7247 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3854,(R Z7415 u77 77),(R (R Z164 u2 2) u3 3)⟩,⟨Z1090,Z4971,Z1090,Z1090⟩,⟨(R Z1923 u97 97),(R Z5724 u127 127),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u50 Z2640 50),Z6767,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z349,Z4166,(R Z7514 u89 89),Z349⟩,⟨(R u96 Z1232 96),Z5196,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),(R Z5856 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u50 Z2961 50),Z7039,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R Z559 u73 73),Z4446,Z7666,(R Z559 u73 73)⟩,⟨(R u96 Z1444 96),(R Z5381 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2231,(R Z6192 u89 89),Z2231,Z2231⟩,⟨Z3236,(R Z7159 u116 116),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4754,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1642 32),(R Z5564 u126 126),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),Z6460,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3559,(R Z7304 u77 77),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3881,(R (R Z7436 u77 77) u89 89),(R u65 Z221 65)⟩,⟨(R u118 Z1134 118),(R Z5035 u127 127),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u98 Z1968 98),(R Z5749 u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2724 113),Z6802,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z379,Z4242,Z7548,Z379⟩,⟨Z1317,Z5252,Z1317,Z1317⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5930 u116 116),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3033,Z7066,Z3033,Z3033⟩⟩,⟨⟨Z605,(R Z4510 u127 127),(R (R Z7706 u89 89) u116 116),Z605⟩,⟨Z1485,Z5412,Z1485,Z1485⟩,⟨(R u48 Z2253 48),(R Z6272 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3339,Z7187,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4819,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z5584 u126 126),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2408 48),(R Z6529 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3649,(R Z7326 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z281,Z4014,(R Z7466 u77 77),Z281⟩,⟨Z1175,(R Z5072 u127 127),Z1175,Z1175⟩,⟨Z2009,(R Z5782 u127 127),Z2009,Z2009⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6831 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R Z4306 u126 126),(R Z7584 u89 89),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1359,(R Z5301 u126 126),Z1359,Z1359⟩,⟨(R u98 Z2171 98),Z6020,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3075,Z7088,Z3075,Z3075⟩⟩,⟨⟨Z697,(R Z4586 u127 127),(R Z7732 u89 89),Z697⟩,⟨(R u32 Z1532 32),(R Z5487 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2292,(R (R Z6328 u77 77) u116 116),Z2292,Z2292⟩,⟨Z3434,Z7214,Z3434,Z3434⟩⟩,⟨⟨Z992,(R Z4866 u126 126),Z992,Z992⟩,⟨(R Z1813 u97 97),(R Z5662 u127 127),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u48 Z2463 48),(R Z6632 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3680,(R Z7349 u89 89),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3764,Z7397,(R u65 Z125 65)⟩,⟨Z1042,Z4923,Z1042,Z1042⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z5700 u126 126),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6735,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨Z329,(R Z4118 u127 127),(R Z7495 u116 116),Z329⟩,⟨Z1201,Z5166,Z1201,Z1201⟩,⟨(R u48 Z2032 48),(R Z5831 u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2891 u116 116),(R (R Z6935 u77 77) u89 89),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R u9 Z524 9),Z4394,(R Z7634 u89 89),(R u9 Z524 9)⟩,⟨Z1413,Z5360,Z1413,Z1413⟩,⟨Z2214,Z6124,Z2214,Z2214⟩,⟨(R (R Z3155 u126 126) u127 127),(R (R Z7122 u89 89) u116 116),(R (R Z3155 u126 126) u127 127),(R (R Z3155 u126 126) u127 127)⟩⟩,⟨⟨Z770,(R Z4706 u127 127),Z770,Z770⟩,⟨(R u96 Z1600 96),(R Z5540 u126 126),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u77 77),(R Z6407 u89 89),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3506,Z7275,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z175,Z3862,(R Z7420 u77 77),Z175⟩,⟨Z1095,Z4994,Z1095,Z1095⟩,⟨(R (R Z1950 u34 34) u54 54),Z5729,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u50 Z2644 50),Z6776,(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z353,(R Z4186 u127 127),(R Z7519 u89 89),Z353⟩,⟨(R u96 Z1241 96),(R Z5206 u126 126),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),(R Z5861 u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2982,Z7050,Z2982,Z2982⟩⟩,⟨⟨Z563,(R Z4462 u126 126),(R Z7675 u116 116),Z563⟩,⟨(R u96 Z1451 96),Z5393,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2235,Z6208,Z2235,Z2235⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7169,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4768,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1647 96),(R Z5571 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z6480,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3575,Z7308,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3885,(R (R Z7441 u77 77) u89 89),(R u65 Z233 65)⟩,⟨(R u118 Z1141 118),(R Z5045 u126 126),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1984,(R Z5760 u127 127),Z1984,Z1984⟩,⟨(R u118 Z2776 118),(R Z6807 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z403,Z4258,(R Z7553 u116 116),Z403⟩,⟨Z1329,Z5263,Z1329,Z1329⟩,⟨Z2136,Z5960,Z2136,Z2136⟩,⟨Z3045,(R Z7070 u77 77),Z3045,Z3045⟩⟩,⟨⟨Z617,Z4526,(R (R Z7712 u89 89) u116 116),Z617⟩,⟨(R Z1514 u89 89),(R Z5416 u127 127),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2260 48),Z6287,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3378,(R Z7193 u77 77),Z3378,Z3378⟩⟩,⟨⟨Z971,Z4841,Z971,Z971⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5616 u127 127),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),(R Z6580 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3654,(R Z7332 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z288,Z4050,(R Z7471 u77 77),Z288⟩,⟨Z1184,Z5107,Z1184,Z1184⟩,⟨Z2015,(R Z5787 u127 127),Z2015,Z2015⟩,⟨Z2829,(R Z6850 u116 116),Z2829,Z2829⟩⟩,⟨⟨Z475,Z4322,(R Z7599 u116 116),Z475⟩,⟨Z1372,(R Z5309 u127 127),Z1372,Z1372⟩,⟨Z2178,Z6036,Z2178,Z2178⟩,⟨Z3082,Z7093,Z3082,Z3082⟩⟩,⟨⟨(R Z720 u77 77),Z4610,Z7778,(R Z720 u77 77)⟩,⟨(R u96 Z1546 96),(R (R Z5508 u126 126) u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2308,(R Z6345 u77 77),Z2308,Z2308⟩,⟨Z3451,Z7224,Z3451,Z3451⟩⟩,⟨⟨Z1005,Z4878,Z1005,Z1005⟩,⟨Z1818,(R Z5671 u127 127),Z1818,Z1818⟩,⟨(R u112 Z2473 112),Z6648,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3707,Z7363,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3824,(R Z7402 u77 77),(R u65 Z129 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4933,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1899,(R Z5704 u127 127),Z1899,Z1899⟩,⟨(R u113 Z2612 113),Z6751,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z336,Z4134,(R Z7501 u89 89),Z336⟩,⟨(R u32 Z1210 32),Z5172,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),(R Z5836 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),(R Z6971 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z543,(R Z4414 u126 126),(R Z7639 u89 89),Z543⟩,⟨(R u32 Z1420 32),Z5365,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2223,(R Z6148 u116 116),Z2223,Z2223⟩,⟨(R Z3180 u54 54),Z7138,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z774 u77 77),(R Z4726 u127 127),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1606 96),Z5548,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2347 u77 77),Z6424,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3521,(R Z7294 u77 77),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z185,Z3873,(R Z7425 u77 77),Z185⟩,⟨Z1116,(R Z5000 u126 126),Z1116,Z1116⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5740,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2648,(R Z6780 u77 77),Z2648,Z2648⟩⟩,⟨⟨Z359,Z4202,Z7532,Z359⟩,⟨(R u96 Z1247 96),Z5223,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,(R Z5865 u127 127),Z2083,Z2083⟩,⟨(R Z2996 u114 114),Z7056,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z586,Z4478,(R Z7697 u89 89),Z586⟩,⟨(R u96 Z1458 96),Z5397,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2239,Z6228,Z2239,Z2239⟩,⟨Z3320,Z7174,Z3320,Z3320⟩⟩,⟨⟨Z920,Z4778,Z920,Z920⟩,⟨(R u96 Z1652 96),(R Z5576 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),(R Z6500 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3615,(R Z7314 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z261,Z3982,(R Z7454 u77 77),Z261⟩,⟨Z1152,(R (R Z5056 u126 126) u127 127),Z1152,Z1152⟩,⟨Z1993,Z5768,Z1993,Z1993⟩,⟨(R (R u118 (R Z2785 u114 114) 118) u126 126),(R Z6812 u116 116),(R (R u118 (R Z2785 u114 114) 118) u126 126),(R (R u118 (R Z2785 u114 114) 118) u126 126)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4274,Z7562,(R u9 (R u1 Z411 1) 9)⟩,⟨Z1350,(R Z5275 u126 126),Z1350,Z1350⟩,⟨(R Z2162 u34 34),Z5980,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3049,(R Z7075 u77 77),Z3049,Z3049⟩⟩,⟨⟨(R u9 Z630 9),Z4542,(R (R Z7719 u89 89) u116 116),(R u9 Z630 9)⟩,⟨(R (R Z1518 u77 77) u89 89),(R Z5452 u126 126),(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨(R u112 Z2274 112),(R Z6300 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3392,Z7202,Z3392,Z3392⟩⟩,⟨⟨Z981,(R Z4847 u126 126),Z981,Z981⟩,⟨Z1797,(R Z5649 u127 127),Z1797,Z1797⟩,⟨(R u112 Z2434 112),Z6600,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3661,Z7339,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4066,(R (R Z7476 u77 77) u116 116),(R Z295 u66 66)⟩,⟨Z1189,(R Z5113 u126 126),Z1189,Z1189⟩,⟨Z2019,(R Z5813 u127 127),Z2019,Z2019⟩,⟨Z2836,Z6878,Z2836,Z2836⟩⟩,⟨⟨Z501,Z4338,(R Z7606 u116 116),Z501⟩,⟨Z1380,Z5332,Z1380,Z1380⟩,⟨Z2185,Z6048,Z2185,Z2185⟩,⟨(R Z3100 u116 116),(R Z7101 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z735,(R Z4642 u126 126),Z7796,Z735⟩,⟨(R u96 Z1557 96),Z5521,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,Z6368,Z2314,Z2314⟩,⟨Z3456,Z7237,Z3456,Z3456⟩⟩,⟨⟨Z1015,(R Z4893 u127 127),Z1015,Z1015⟩,⟨(R Z1839 u34 34),Z5684,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2478 112),(R Z6668 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3715,Z7374,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R Z7384 u116 116),(R u65 Z26 65)⟩,⟨Z1029,Z4904,Z1029,Z1029⟩,⟨(R u98 Z1846 98),(R Z5691 u126 126),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2487 112),Z6704,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z308,Z4086,(R Z7485 u77 77),Z308⟩,⟨Z1194,(R Z5137 u127 127),Z1194,Z1194⟩,⟨Z2024,Z5824,Z2024,Z2024⟩,⟨(R Z2862 u54 54),Z6893,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4366 u127 127),Z7616,(R (R Z510 u66 66) u73 73)⟩,⟨Z1406,Z5337,Z1406,Z1406⟩,⟨Z2202,Z6100,Z2202,Z2202⟩,⟨Z3108,Z7110,Z3108,Z3108⟩⟩,⟨⟨Z746,(R Z4670 u127 127),Z7813,Z746⟩,⟨(R u32 Z1577 32),Z5528,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,Z6392,Z2327,Z2327⟩,⟨Z3465,(R Z7244 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z159,Z3830,(R Z7408 u77 77),Z159⟩,⟨Z1077,(R Z4951 u127 127),Z1077,Z1077⟩,⟨(R Z1919 u97 97),Z5714,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2617 113),(R Z6764 u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z346,Z4154,Z7510,Z346⟩,⟨(R u32 Z1219 32),(R Z5189 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),(R Z5849 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u50 Z2957 50),(R Z6988 u89 89),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z548,Z4434,Z7660,Z548⟩,⟨(R u32 Z1431 32),(R Z5372 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2228,(R Z6174 u77 77),Z2228,Z2228⟩,⟨Z3233,Z7154,Z3233,Z3233⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4744,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z5561,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2352 48),Z6448,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3533,(R Z7300 u77 77),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3878,(R Z7431 u77 77),(R Z190 u66 66)⟩,⟨Z1127,Z5030,Z1127,Z1127⟩,⟨(R u98 Z1963 98),(R Z5746 u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2718 113),(R Z6795 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z375,Z4226,Z7543,Z375⟩,⟨Z1314,(R Z5234 u127 127),Z1314,Z1314⟩,⟨Z2115,(R Z5870 u127 127),Z2115,Z2115⟩,⟨Z3006,(R Z7062 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z594,Z4498,(R Z7703 u89 89),Z594⟩,⟨Z1481,Z5408,Z1481,Z1481⟩,⟨(R u48 Z2247 48),Z6260,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3333,Z7184,Z3333,Z3333⟩⟩,⟨⟨Z941,(R Z4798 u127 127),Z941,Z941⟩,⟨(R u98 Z1749 98),Z5581,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2405 48),(R Z6520 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3620,Z7323,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4002,(R Z7461 u77 77),(R (R Z272 u2 2) u5 5)⟩,⟨Z1164,Z5066,Z1164,Z1164⟩,⟨Z2004,Z5779,Z2004,Z2004⟩,⟨Z2797,(R Z6818 u89 89),Z2797,Z2797⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4294,(R Z7580 u89 89),(R u9 (R u1 Z421 1) 9)⟩,⟨(R Z1356 u89 89),Z5292,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2168,Z6004,Z2168,Z2168⟩,⟨Z3066,Z7082,Z3066,Z3066⟩⟩,⟨⟨Z692,Z4574,(R Z7728 u89 89),Z692⟩,⟨(R u32 Z1523 32),Z5483,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),(R Z6316 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3399,Z7208,Z3399,Z3399⟩⟩,⟨⟨Z989,Z4862,Z989,Z989⟩,⟨Z1808,Z5659,Z1808,Z1808⟩,⟨(R u48 Z2458 48),Z6624,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3672,(R Z7345 u89 89),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3761,Z7393,(R u65 Z116 65)⟩,⟨(R Z1039 u116 116),Z4915,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1869 u116 116),(R Z5696 u126 126),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2515 113),(R Z6720 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4102,(R Z7490 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨Z1198,(R Z5156 u127 127),Z1198,Z1198⟩,⟨Z2028,Z5828,Z2028,Z2028⟩,⟨(R u118 Z2869 118),(R Z6906 u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z518,Z4382,Z7627,Z518⟩,⟨(R Z1410 u89 89),Z5356,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2208,(R Z6112 u77 77),Z2208,Z2208⟩,⟨Z3151,(R Z7119 u89 89),Z3151,Z3151⟩⟩,⟨⟨Z767,(R Z4690 u127 127),Z7832,Z767⟩,⟨(R u32 Z1581 32),Z5537,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,Z6402,Z2335,Z2335⟩,⟨Z3501,Z7262,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z172,Z3859,(R Z7416 u77 77),Z172⟩,⟨Z1091,Z4972,Z1091,Z1091⟩,⟨Z1924,Z5726,Z1924,Z1924⟩,⟨(R u50 Z2641 50),(R Z6768 u89 89),(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z350,Z4170,(R Z7515 u89 89),Z350⟩,⟨(R u96 Z1235 96),Z5197,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),Z5857,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,Z7041,Z2962,Z2962⟩⟩,⟨⟨(R Z560 u73 73),Z4450,(R Z7667 u116 116),(R Z560 u73 73)⟩,⟨(R u96 Z1445 96),(R Z5389 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2232,Z6200,Z2232,Z2232⟩,⟨Z3264,(R Z7160 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4760,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1643 96),(R Z5565 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),Z6464,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3564,(R Z7305 u77 77),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3882,(R (R Z7437 u77 77) u89 89),(R u65 Z226 65)⟩,⟨(R u118 Z1137 118),Z5036,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z5750 u126 126),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u113 Z2725 113),Z6803,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z380,(R Z4246 u126 126),Z7549,Z380⟩,⟨Z1321,Z5255,Z1321,Z1321⟩,⟨(R (R Z2133 u73 73) u97 97),Z5942,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3034,Z7067,Z3034,Z3034⟩⟩,⟨⟨Z613,Z4514,(R Z7708 u89 89),Z613⟩,⟨Z1486,(R Z5413 u126 126),Z1486,Z1486⟩,⟨(R u48 Z2254 48),Z6280,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3341,(R Z7188 u77 77),Z3341,Z3341⟩⟩,⟨⟨Z967,Z4821,Z967,Z967⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z5585 u127 127),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2409 48),(R Z6532 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3651,Z7328,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z282,Z4018,(R Z7467 u77 77),Z282⟩,⟨Z1178,Z5082,Z1178,Z1178⟩,⟨Z2010,(R Z5784 u126 126),Z2010,Z2010⟩,⟨Z2819,(R (R Z6833 u89 89) u116 116),Z2819,Z2819⟩⟩,⟨⟨Z459,(R Z4310 u127 127),(R Z7585 u89 89),Z459⟩,⟨Z1360,(R Z5302 u127 127),Z1360,Z1360⟩,⟨Z2172,Z6024,Z2172,Z2172⟩,⟨Z3077,(R Z7089 u116 116),Z3077,Z3077⟩⟩,⟨⟨Z715,Z4590,Z7769,Z715⟩,⟨(R u32 Z1533 32),Z5488,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R Z6336 u77 77),Z2295,Z2295⟩,⟨Z3436,(R Z7216 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z993,(R Z4867 u127 127),Z993,Z993⟩,⟨(R Z1814 u97 97),Z5668,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u48 Z2465 48),Z6640,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3682,(R Z7350 u89 89),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3820,(R Z7398 u77 77),(R u65 Z126 65)⟩,⟨Z1044,Z4929,Z1044,Z1044⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5701 u127 127),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z6737 u89 89),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z332,Z4122,Z7497,Z332⟩,⟨(R u32 Z1203 32),Z5167,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),Z5832,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2921 113),Z6956,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u9 Z525 9),Z4398,(R Z7635 u89 89),(R u9 Z525 9)⟩,⟨(R u32 Z1414 32),(R Z5361 u126 126),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2217,(R Z6128 u89 89),Z2217,Z2217⟩,⟨(R Z3156 u126 126),(R Z7124 u89 89),(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨(R Z771 u77 77),Z4710,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1601 96),(R Z5541 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u77 77),(R Z6408 u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3512,(R Z7280 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z176,Z3863,(R Z7421 u77 77),Z176⟩,⟨Z1096,Z4995,Z1096,Z1096⟩,⟨(R u98 Z1951 98),(R Z5730 u126 126),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2645,Z6777,Z2645,Z2645⟩⟩,⟨⟨Z354,Z4190,(R Z7520 u89 89),Z354⟩,⟨(R u96 Z1242 96),(R Z5207 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),(R (R Z5862 u126 126) u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,(R Z7053 u77 77),Z2988,Z2988⟩⟩,⟨⟨(R Z564 u73 73),(R Z4466 u127 127),(R Z7676 u116 116),(R Z564 u73 73)⟩,⟨(R u96 Z1452 96),Z5394,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2236,(R Z6212 u116 116),Z2236,Z2236⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7170,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z883,Z4772,Z883,Z883⟩,⟨(R u96 Z1648 96),Z5573,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),Z6484,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3579,(R Z7309 u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3886,(R (R Z7442 u77 77) u89 89),(R u65 Z239 65)⟩,⟨Z1142,(R Z5046 u127 127),Z1142,Z1142⟩,⟨Z1988,Z5764,Z1988,Z1988⟩,⟨(R (R u118 (R Z2781 u114 114) 118) u126 126),Z6809,(R (R u118 (R Z2781 u114 114) 118) u126 126),(R (R u118 (R Z2781 u114 114) 118) u126 126)⟩⟩,⟨⟨Z404,Z4262,(R Z7555 u116 116),Z404⟩,⟨Z1330,Z5265,Z1330,Z1330⟩,⟨Z2159,Z5964,Z2159,Z2159⟩,⟨(R Z3046 u127 127),(R (R Z7071 u77 77) u89 89),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z621,Z4530,(R Z7715 u89 89),Z621⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z5417 u126 126) u127 127),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2261 48),Z6288,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3384,(R Z7195 u77 77),Z3384,Z3384⟩⟩,⟨⟨Z972,Z4842,Z972,Z972⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5624 u127 127),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),Z6588,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3656,Z7334,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z289,Z4054,(R Z7472 u77 77),Z289⟩,⟨Z1185,Z5108,Z1185,Z1185⟩,⟨Z2016,(R (R Z5788 u126 126) u127 127),Z2016,Z2016⟩,⟨Z2832,(R Z6870 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z478,Z4326,Z7602,Z478⟩,⟨Z1374,(R Z5311 u127 127),Z1374,Z1374⟩,⟨(R u98 Z2179 98),Z6040,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3088,(R Z7096 u89 89),Z3088,Z3088⟩⟩,⟨⟨(R Z721 u77 77),Z4626,Z7781,(R Z721 u77 77)⟩,⟨(R u96 Z1547 96),Z5518,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,(R Z6347 u77 77),Z2311,Z2311⟩,⟨Z3452,Z7225,Z3452,Z3452⟩⟩,⟨⟨Z1008,(R Z4882 u127 127),Z1008,Z1008⟩,⟨Z1826,(R Z5679 u127 127),Z1826,Z1826⟩,⟨(R u112 Z2474 112),Z6652,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3708,Z7368,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3825,(R Z7403 u77 77),(R u65 Z130 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z4935 u126 126),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1901,(R Z5706 u127 127),Z1901,Z1901⟩,⟨(R u113 Z2613 113),(R Z6753 u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z340,Z4138,Z7505,Z340⟩,⟨(R u32 Z1212 32),(R Z5177 u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),(R (R Z5837 u126 126) u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),(R Z6983 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z544,(R Z4418 u127 127),(R Z7640 u89 89),Z544⟩,⟨(R u32 Z1424 32),Z5368,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2224,Z6156,Z2224,Z2224⟩,⟨Z3181,Z7143,Z3181,Z3181⟩⟩,⟨⟨Z775,(R (R Z4730 u126 126) u127 127),Z775,Z775⟩,⟨(R Z1624 u127 127),(R Z5549 u126 126),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2348,(R Z6428 u116 116),Z2348,Z2348⟩,⟨Z3524,(R Z7295 u77 77),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z186,Z3874,(R Z7426 u77 77),Z186⟩,⟨(R Z1121 u54 54),(R Z5001 u127 127),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u98 Z1957 98),(R Z5741 u126 126),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6782 u77 77) u89 89),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z360,Z4206,(R Z7533 u116 116),Z360⟩,⟨Z1255,Z5227,Z1255,Z1255⟩,⟨Z2084,(R Z5866 u126 126),Z2084,Z2084⟩,⟨(R (R Z2997 u114 114) u126 126),(R Z7057 u89 89),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨Z588,Z4482,(R Z7698 u89 89),Z588⟩,⟨Z1463,(R Z5402 u127 127),Z1463,Z1463⟩,⟨Z2240,Z6232,Z2240,Z2240⟩,⟨Z3322,Z7175,Z3322,Z3322⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4779,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1654 96),Z5577,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2399 u126 126),(R Z6504 u89 89),(R Z2399 u126 126),(R Z2399 u126 126)⟩,⟨Z3616,Z7316,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z262,Z3986,(R (R Z7455 u77 77) u116 116),Z262⟩,⟨Z1159,Z5059,Z1159,Z1159⟩,⟨Z1994,Z5774,Z1994,Z1994⟩,⟨(R (R u118 (R Z2786 u114 114) 118) u126 126),Z6814,(R (R u118 (R Z2786 u114 114) 118) u126 126),(R (R u118 (R Z2786 u114 114) 118) u126 126)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4278,Z7564,(R u9 (R u1 Z414 1) 9)⟩,⟨Z1352,Z5285,Z1352,Z1352⟩,⟨(R u98 Z2164 98),Z5984,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3050 u127 127),(R Z7078 u77 77),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z634,(R Z4546 u126 126),(R (R Z7720 u89 89) u116 116),Z634⟩,⟨Z1519,(R Z5453 u127 127),Z1519,Z1519⟩,⟨(R u112 Z2275 112),(R Z6304 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3393,Z7203,Z3393,Z3393⟩⟩,⟨⟨Z983,(R Z4848 u127 127),Z983,Z983⟩,⟨Z1798,(R Z5651 u127 127),Z1798,Z1798⟩,⟨(R u112 Z2436 112),Z6604,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3663,Z7340,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4070,(R (R Z7477 u77 77) u116 116),(R Z296 u66 66)⟩,⟨Z1190,(R Z5114 u127 127),Z1190,Z1190⟩,⟨Z2020,(R Z5815 u127 127),Z2020,Z2020⟩,⟨(R Z2837 u127 127),Z6887,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z504,Z4342,Z7608,Z504⟩,⟨Z1381,Z5333,Z1381,Z1381⟩,⟨Z2189,Z6076,Z2189,Z2189⟩,⟨Z3101,Z7103,Z3101,Z3101⟩⟩,⟨⟨Z741,(R Z4646 u127 127),(R Z7797 u116 116),Z741⟩,⟨(R u96 Z1559 96),Z5522,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6372,Z2315,Z2315⟩,⟨Z3458,(R Z7239 u89 89),Z3458,Z3458⟩⟩,⟨⟨Z1016,(R Z4897 u127 127),Z1016,Z1016⟩,⟨(R Z1840 u34 34),(R Z5685 u126 126),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2479 112),(R Z6672 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3716,Z7375,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R Z7385 u116 116),(R u65 Z29 65)⟩,⟨Z1036,Z4907,Z1036,Z1036⟩,⟨(R u98 Z1848 98),(R Z5692 u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2511 113),Z6708,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z309,Z4090,(R Z7487 u77 77),Z309⟩,⟨Z1195,(R Z5147 u127 127),Z1195,Z1195⟩,⟨Z2025,Z5825,Z2025,Z2025⟩,⟨(R Z2864 u54 54),Z6897,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z511 u66 66),Z4370,Z7617,(R Z511 u66 66)⟩,⟨(R Z1407 u89 89),(R Z5338 u126 126),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2203,Z6104,Z2203,Z2203⟩,⟨Z3109,Z7114,Z3109,Z3109⟩⟩,⟨⟨Z747,Z4674,Z7817,Z747⟩,⟨(R u32 Z1578 32),Z5529,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,Z6396,Z2329,Z2329⟩,⟨Z3467,(R Z7245 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z160,Z3831,(R Z7410 u77 77),Z160⟩,⟨Z1078,Z4960,Z1078,Z1078⟩,⟨(R Z1920 u97 97),(R Z5715 u126 126),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2626 u116 116),Z6765,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z347,Z4158,Z7511,Z347⟩,⟨(R u32 Z1221 32),(R Z5191 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),(R (R Z5852 u126 126) u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,(R Z6989 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z557,Z4438,Z7663,Z557⟩,⟨(R u32 Z1432 32),Z5374,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,Z6180,Z2229,Z2229⟩,⟨Z3234,Z7156,Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4745,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z5562,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),(R Z6450 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3543,(R (R Z7301 u77 77) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3879,(R Z7433 u77 77),(R Z191 u66 66)⟩,⟨(R u118 Z1128 118),Z5032,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1966 118),Z5747,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2719 113),Z6799,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z377,Z4230,Z7545,Z377⟩,⟨Z1315,Z5250,Z1315,Z1315⟩,⟨Z2121,(R (R Z5871 u126 126) u127 127),Z2121,Z2121⟩,⟨Z3009,Z7064,Z3009,Z3009⟩⟩,⟨⟨Z595,Z4502,(R Z7704 u89 89),Z595⟩,⟨Z1483,(R Z5410 u126 126),Z1483,Z1483⟩,⟨(R u48 Z2248 48),Z6264,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3335,Z7185,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4814,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z5582 u126 126),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2406 48),(R Z6524 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3644,Z7324,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z276,Z4006,(R (R Z7462 u77 77) u116 116),Z276⟩,⟨Z1167,Z5067,Z1167,Z1167⟩,⟨Z2006,Z5780,Z2006,Z2006⟩,⟨Z2807,(R Z6823 u116 116),Z2807,Z2807⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4298,(R Z7581 u89 89),(R u9 (R u1 Z423 1) 9)⟩,⟨(R Z1357 u89 89),Z5294,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2169,(R Z6008 u116 116),Z2169,Z2169⟩,⟨Z3073,Z7083,Z3073,Z3073⟩⟩,⟨⟨Z694,Z4578,(R Z7730 u89 89),Z694⟩,⟨(R u32 Z1530 32),Z5484,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),(R Z6320 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3432,(R Z7209 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z990,Z4864,Z990,Z990⟩,⟨Z1809,Z5660,Z1809,Z1809⟩,⟨(R u48 Z2461 48),Z6628,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3675,(R Z7346 u89 89),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3762,Z7394,(R u65 Z117 65)⟩,⟨(R Z1040 u116 116),(R Z4920 u127 127),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1871,(R Z5697 u127 127),Z1871,Z1871⟩,⟨(R u113 Z2517 113),Z6732,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4106,Z7492,(R (R Z326 u3 3) u5 5)⟩,⟨Z1199,(R Z5164 u127 127),Z1199,Z1199⟩,⟨Z2029,Z5829,Z2029,Z2029⟩,⟨(R u118 Z2870 118),Z6914,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z519,Z4386,Z7629,Z519⟩,⟨Z1411,Z5357,Z1411,Z1411⟩,⟨Z2209,Z6116,Z2209,Z2209⟩,⟨(R (R Z3152 u126 126) u127 127),(R Z7120 u89 89),(R (R Z3152 u126 126) u127 127),(R (R Z3152 u126 126) u127 127)⟩⟩,⟨⟨Z768,Z4698,(R Z7837 u116 116),Z768⟩,⟨(R u32 Z1582 32),Z5538,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z6404,Z2338,Z2338⟩,⟨Z3503,Z7265,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z173,Z3860,(R (R Z7417 u77 77) u116 116),Z173⟩,⟨Z1093,Z4973,Z1093,Z1093⟩,⟨(R (R Z1945 u34 34) u54 54),Z5727,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u50 Z2642 50),Z6771,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z351,Z4178,(R (R Z7516 u89 89) u116 116),Z351⟩,⟨(R u96 Z1236 96),Z5201,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),(R Z5858 u126 126),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u50 Z2964 50),(R Z7042 u89 89),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R Z561 u73 73),Z4454,Z7671,(R Z561 u73 73)⟩,⟨(R u96 Z1446 96),Z5390,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2233,Z6204,Z2233,Z2233⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7167,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4761,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1644 96),Z5566,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),Z6468,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3566,(R Z7306 u77 77),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3883,(R (R (R Z7438 u77 77) u89 89) u116 116),(R u65 Z227 65)⟩,⟨(R u118 Z1139 118),(R Z5041 u127 127),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1970 118),(R Z5751 u127 127),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2726 113),Z6804,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z386,(R Z4250 u127 127),Z7550,Z386⟩,⟨Z1325,(R Z5257 u127 127),Z1325,Z1325⟩,⟨(R (R Z2134 u73 73) u97 97),Z5955,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3035,(R Z7068 u77 77),Z3035,Z3035⟩⟩,⟨⟨Z614,Z4518,(R Z7709 u89 89),Z614⟩,⟨Z1507,(R Z5414 u127 127),Z1507,Z1507⟩,⟨(R u48 Z2255 48),Z6284,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3351,(R Z7189 u77 77),Z3351,Z3351⟩⟩,⟨⟨Z968,Z4822,Z968,Z968⟩,⟨Z1765,(R (R Z5586 u126 126) u127 127),Z1765,Z1765⟩,⟨(R u48 Z2410 48),Z6572,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3652,Z7329,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z283,(R Z4042 u126 126),(R (R Z7468 u77 77) u116 116),Z283⟩,⟨Z1180,(R Z5087 u127 127),Z1180,Z1180⟩,⟨Z2013,(R Z5785 u127 127),Z2013,Z2013⟩,⟨Z2820,(R Z6835 u89 89),Z2820,Z2820⟩⟩,⟨⟨Z471,Z4314,(R Z7586 u89 89),Z471⟩,⟨Z1362,(R Z5306 u127 127),Z1362,Z1362⟩,⟨(R u98 Z2176 98),Z6028,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3078,Z7091,Z3078,Z3078⟩⟩,⟨⟨Z716,Z4598,Z7775,Z716⟩,⟨(R u32 Z1534 32),(R Z5497 u126 126),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2301,(R Z6340 u77 77),Z2301,Z2301⟩,⟨Z3437,(R Z7221 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z996,(R Z4875 u127 127),Z996,Z996⟩,⟨(R Z1815 u97 97),Z5669,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u48 Z2471 48),Z6642,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3684,(R Z7351 u89 89),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3821,(R Z7399 u77 77),(R u65 Z127 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4930,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5702,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z6742 u116 116),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z334,Z4126,Z7498,Z334⟩,⟨(R u32 Z1206 32),(R Z5170 u126 126),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),(R Z5833 u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),(R Z6960 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u9 Z528 9),Z4402,(R Z7636 u89 89),(R u9 Z528 9)⟩,⟨(R u32 Z1418 32),(R Z5362 u127 127),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2218,Z6136,Z2218,Z2218⟩,⟨(R Z3157 u127 127),(R Z7125 u89 89),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R Z772 u77 77),(R Z4718 u127 127),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1603 96),Z5543,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2345 u77 77),Z6416,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3515,Z7291,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z177,Z3866,(R Z7422 u77 77),Z177⟩,⟨Z1100,Z4996,Z1100,Z1100⟩,⟨(R u118 Z1953 118),(R Z5731 u127 127),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2646,Z6778,Z2646,Z2646⟩⟩,⟨⟨Z356,Z4194,(R Z7521 u89 89),Z356⟩,⟨(R u96 Z1244 96),(R Z5220 u126 126),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),Z5863,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2993 u114 114) u126 126),Z7054,(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩⟩,⟨⟨Z565,Z4470,(R Z7677 u116 116),Z565⟩,⟨(R u96 Z1456 96),(R Z5395 u126 126),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2237,Z6220,Z2237,Z2237⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7172,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z894,Z4774,Z894,Z894⟩,⟨(R u96 Z1649 96),Z5574,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),Z6488,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3613,Z7311,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3974,(R (R Z7443 u77 77) u89 89),(R Z244 u77 77)⟩,⟨Z1148,(R Z5053 u127 127),Z1148,Z1148⟩,⟨Z1989,Z5765,Z1989,Z1989⟩,⟨(R (R u118 (R Z2782 u114 114) 118) u126 126),Z6810,(R (R u118 (R Z2782 u114 114) 118) u126 126),(R (R u118 (R Z2782 u114 114) 118) u126 126)⟩⟩,⟨⟨Z405,Z4266,(R Z7556 u116 116),Z405⟩,⟨Z1333,(R Z5267 u127 127),Z1333,Z1333⟩,⟨(R Z2160 u34 34),(R Z5972 u77 77),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R Z3047 u127 127),(R Z7073 u77 77),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z622,Z4534,(R Z7716 u89 89),Z622⟩,⟨(R Z1516 u77 77),Z5425,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2269 112),Z6292,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3385,(R (R Z7196 u77 77) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z979,Z4843,Z979,Z979⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5628,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),Z6592,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3658,Z7335,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z293,Z4058,(R Z7473 u77 77),Z293⟩,⟨Z1186,Z5109,Z1186,Z1186⟩,⟨Z2017,(R Z5801 u127 127),Z2017,Z2017⟩,⟨(R Z2834 u127 127),(R Z6871 u116 116),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z497,Z4330,Z7603,Z497⟩,⟨Z1375,(R (R Z5312 u126 126) u127 127),Z1375,Z1375⟩,⟨(R u98 Z2180 98),(R Z6044 u77 77),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3094,Z7098,Z3094,Z3094⟩⟩,⟨⟨Z723,Z4630,(R Z7784 u116 116),Z723⟩,⟨(R u96 Z1548 96),(R Z5519 u126 126),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,(R Z6348 u77 77),Z2312,Z2312⟩,⟨Z3454,(R Z7227 u89 89),Z3454,Z3454⟩⟩,⟨⟨Z1010,(R Z4888 u127 127),Z1010,Z1010⟩,⟨Z1827,Z5680,Z1827,Z1827⟩,⟨(R u112 Z2475 112),(R Z6660 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3710,Z7370,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z139,Z3827,(R Z7404 u77 77),Z139⟩,⟨Z1070,Z4940,Z1070,Z1070⟩,⟨Z1906,(R (R Z5707 u126 126) u127 127),Z1906,Z1906⟩,⟨(R u113 Z2614 113),(R Z6758 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z4142,(R Z7506 u116 116),Z341⟩,⟨(R u32 Z1215 32),(R Z5181 u126 126),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),Z5839,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2936 113),(R Z6984 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z545,Z4422,(R Z7641 u89 89),Z545⟩,⟨(R u32 Z1425 32),Z5369,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2225,Z6160,Z2225,Z2225⟩,⟨(R Z3182 u54 54),Z7145,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4734,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1627 32),(R Z5550 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),Z6436,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3525,(R (R Z7296 u77 77) u89 89),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z187,Z3875,(R Z7427 u77 77),Z187⟩,⟨Z1122,Z5015,Z1122,Z1122⟩,⟨(R u118 Z1958 118),(R Z5742 u127 127),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z6787 u77 77) u116 116),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z366,Z4210,Z7536,Z366⟩,⟨(R (R Z1276 u17 17) u57 57),Z5228,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z5867 u127 127),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z2998 u114 114) u126 126),Z7059,(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨Z590,Z4486,(R (R Z7699 u89 89) u116 116),Z590⟩,⟨Z1466,Z5404,Z1466,Z1466⟩,⟨Z2241,(R Z6236 u77 77),Z2241,Z2241⟩,⟨Z3326,Z7176,Z3326,Z3326⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4780,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1656 96),Z5578,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,(R Z6506 u89 89),Z2401,Z2401⟩,⟨Z3617,Z7317,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z263,Z3990,(R Z7458 u77 77),Z263⟩,⟨Z1160,Z5061,Z1160,Z1160⟩,⟨Z1996,Z5775,Z1996,Z1996⟩,⟨Z2787,Z6815,Z2787,Z2787⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4282,Z7565,(R u9 (R u1 Z415 1) 9)⟩,⟨Z1353,Z5287,Z1353,Z1353⟩,⟨Z2165,(R Z5988 u89 89),Z2165,Z2165⟩,⟨(R Z3051 u127 127),(R Z7079 u77 77),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z671,(R Z4550 u127 127),(R (R Z7721 u89 89) u116 116),Z671⟩,⟨(R u32 Z1520 32),Z5470,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R (R Z6306 u77 77) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3394,(R Z7204 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z985,Z4851,Z985,Z985⟩,⟨Z1799,(R (R Z5652 u126 126) u127 127),Z1799,Z1799⟩,⟨(R Z2453 u127 127),(R Z6608 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3665,Z7341,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4074,(R (R Z7478 u77 77) u116 116),(R Z298 u66 66)⟩,⟨Z1191,Z5131,Z1191,Z1191⟩,⟨Z2021,(R (R Z5816 u126 126) u127 127),Z2021,Z2021⟩,⟨(R Z2838 u127 127),Z6889,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4346,Z7609,(R (R Z506 u66 66) u73 73)⟩,⟨Z1385,Z5334,Z1385,Z1385⟩,⟨Z2193,(R Z6080 u116 116),Z2193,Z2193⟩,⟨(R Z3103 u116 116),Z7104,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z742,Z4650,Z7799,Z742⟩,⟨Z1572,Z5524,Z1572,Z1572⟩,⟨Z2318,Z6376,Z2318,Z2318⟩,⟨Z3460,(R Z7240 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1017,(R Z4900 u127 127),Z1017,Z1017⟩,⟨Z1843,(R Z5686 u127 127),Z1843,Z1843⟩,⟨(R u112 Z2481 112),Z6692,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3719,Z7376,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3759,(R Z7386 u116 116),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨(R Z1037 u116 116),Z4909,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u98 Z1857 98),Z5694,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2512 113),Z6712,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z310,Z4094,(R Z7488 u77 77),Z310⟩,⟨Z1196,Z5151,Z1196,Z1196⟩,⟨Z2026,(R Z5826 u126 126),Z2026,Z2026⟩,⟨Z2865,Z6898,Z2865,Z2865⟩⟩,⟨⟨Z512,Z4374,(R Z7619 u116 116),Z512⟩,⟨(R Z1408 u89 89),(R Z5339 u127 127),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2204,Z6108,Z2204,Z2204⟩,⟨Z3115,Z7115,Z3115,Z3115⟩⟩,⟨⟨Z748,Z4682,(R Z7820 u116 116),Z748⟩,⟨(R u32 Z1579 32),(R Z5530 u126 126),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,Z6398,Z2332,Z2332⟩,⟨Z3498,(R Z7246 u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z161,Z3832,(R (R Z7412 u77 77) u89 89),Z161⟩,⟨Z1082,Z4967,Z1082,Z1082⟩,⟨(R Z1922 u97 97),(R Z5716 u127 127),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u50 Z2639 50),Z6766,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z348,Z4162,(R Z7513 u89 89),Z348⟩,⟨(R u96 Z1229 96),(R (R Z5192 u126 126) u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),(R Z5855 u126 126),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,Z7018,Z2959,Z2959⟩⟩,⟨⟨Z558,Z4442,Z7665,Z558⟩,⟨(R u96 Z1440 96),Z5379,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2230,(R Z6190 u89 89),Z2230,Z2230⟩,⟨Z3235,Z7157,Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4751,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1638 32),Z5563,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2361 48),(R Z6452 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3557,(R Z7303 u77 77),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3880,(R (R Z7435 u77 77) u89 89),(R Z193 u66 66)⟩,⟨(R u118 Z1131 118),(R Z5034 u126 126),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z5748 u126 126),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u113 Z2720 113),(R Z6800 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z378,Z4234,(R Z7546 u116 116),Z378⟩,⟨Z1316,Z5251,Z1316,Z1316⟩,⟨(R Z2130 u97 97),(R (R Z5872 u126 126) u127 127),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3018,Z7065,Z3018,Z3018⟩⟩,⟨⟨Z601,(R Z4506 u126 126),(R Z7705 u89 89),Z601⟩,⟨Z1484,(R Z5411 u127 127),Z1484,Z1484⟩,⟨(R u48 Z2249 48),Z6268,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3337,Z7186,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4818,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z5583 u127 127),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2407 48),(R Z6528 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3645,Z7325,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z277,Z4010,(R Z7465 u77 77),Z277⟩,⟨Z1173,(R Z5071 u126 126),Z1173,Z1173⟩,⟨Z2007,(R Z5781 u126 126),Z2007,Z2007⟩,⟨(R (R Z2810 u51 51) u53 53),Z6828,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4302,(R (R Z7582 u89 89) u116 116),(R u9 (R u1 Z424 1) 9)⟩,⟨(R Z1358 u89 89),(R Z5296 u126 126),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u98 Z2170 98),Z6016,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3074,(R Z7084 u89 89),Z3074,Z3074⟩⟩,⟨⟨Z695,(R Z4582 u126 126),(R Z7731 u89 89),Z695⟩,⟨(R u32 Z1531 32),(R Z5486 u126 126),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),(R Z6324 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3433,Z7213,Z3433,Z3433⟩⟩,⟨⟨Z991,Z4865,Z991,Z991⟩,⟨(R Z1812 u97 97),(R Z5661 u126 126),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2462 48),(R Z6630 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3677,(R (R Z7347 u89 89) u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3763,Z7395,(R u65 Z118 65)⟩,⟨(R Z1041 u116 116),Z4921,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1873,Z5698,Z1873,Z1873⟩,⟨(R u113 Z2519 113),(R Z6733 u77 77),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z328,(R Z4114 u126 126),Z7494,Z328⟩,⟨Z1200,Z5165,Z1200,Z1200⟩,⟨Z2030,(R Z5830 u126 126),Z2030,Z2030⟩,⟨(R u118 Z2882 118),(R Z6921 u89 89),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z522,Z4390,Z7630,Z522⟩,⟨(R Z1412 u89 89),Z5359,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2212,Z6120,Z2212,Z2212⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7121 u89 89),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z769,(R Z4702 u126 126),Z7851,Z769⟩,⟨(R u96 Z1599 96),Z5539,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,(R Z6405 u89 89),Z2342,Z2342⟩,⟨Z3505,(R Z7272 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z174,Z3861,(R Z7419 u77 77),Z174⟩,⟨Z1094,Z4975,Z1094,Z1094⟩,⟨(R Z1946 u34 34),Z5728,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u50 Z2643 50),(R Z6773 u116 116),(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z352,(R Z4182 u126 126),(R Z7518 u89 89),Z352⟩,⟨(R u96 Z1238 96),Z5202,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),(R Z5859 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,Z7045,Z2965,Z2965⟩⟩,⟨⟨(R Z562 u73 73),Z4458,Z7672,(R Z562 u73 73)⟩,⟨(R u96 Z1450 96),Z5391,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2234,Z6206,Z2234,Z2234⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7168,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4762,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1645 96),(R Z5570 u126 126),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),(R Z6472 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3572,Z7307,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3884,(R (R Z7440 u77 77) u89 89),(R u65 Z232 65)⟩,⟨(R u118 Z1140 118),Z5043,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1977,(R (R Z5752 u126 126) u127 127),Z1977,Z1977⟩,⟨(R u118 Z2770 118),Z6805,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z401,Z4254,Z7551,Z401⟩,⟨Z1327,Z5262,Z1327,Z1327⟩,⟨(R (R Z2135 u73 73) u97 97),Z5956,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3041,(R Z7069 u77 77),Z3041,Z3041⟩⟩,⟨⟨Z616,Z4522,(R Z7711 u89 89),Z616⟩,⟨(R (R Z1513 u77 77) u89 89),(R Z5415 u126 126),(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R u48 Z2259 48),Z6285,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3372,(R (R Z7191 u77 77) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z969,(R Z4825 u127 127),Z969,Z969⟩,⟨Z1770,(R Z5597 u127 127),Z1770,Z1770⟩,⟨(R u48 Z2411 48),Z6576,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3653,Z7330,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z287,(R Z4046 u127 127),(R Z7470 u77 77),Z287⟩,⟨Z1181,Z5096,Z1181,Z1181⟩,⟨Z2014,(R Z5786 u126 126),Z2014,Z2014⟩,⟨Z2823,(R Z6836 u89 89),Z2823,Z2823⟩⟩,⟨⟨Z472,Z4318,Z7598,Z472⟩,⟨Z1371,(R Z5308 u126 126),Z1371,Z1371⟩,⟨(R u98 Z2177 98),Z6032,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3081,Z7092,Z3081,Z3081⟩⟩,⟨⟨(R Z719 u77 77),Z4602,(R Z7776 u116 116),(R Z719 u77 77)⟩,⟨(R u32 Z1535 32),(R Z5505 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2303,(R Z6344 u77 77),Z2303,Z2303⟩,⟨Z3439,Z7223,Z3439,Z3439⟩⟩,⟨⟨Z999,Z4876,Z999,Z999⟩,⟨(R Z1817 u97 97),(R Z5670 u126 126),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2472 112),Z6644,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3701,(R Z7352 u89 89),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3823,(R (R Z7400 u77 77) u89 89),(R u65 Z128 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4931,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5703 u126 126),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6750,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z335,Z4130,Z7499,Z335⟩,⟨(R u32 Z1209 32),(R Z5171 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),(R Z5834 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),Z6968,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4406,(R (R Z7637 u89 89) u116 116),Z531⟩,⟨(R u32 Z1419 32),Z5363,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,Z6140,Z2219,Z2219⟩,⟨(R Z3179 u54 54),(R Z7126 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z773 u77 77),(R Z4722 u126 126),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1604 96),Z5547,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2346 u77 77),Z6420,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3519,(R Z7293 u77 77),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z184,Z3868,(R (R Z7423 u77 77) u89 89),Z184⟩,⟨Z1101,Z4998,Z1101,Z1101⟩,⟨(R u98 Z1955 98),Z5738,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2647,(R Z6779 u77 77),Z2647,Z2647⟩⟩,⟨⟨Z357,Z4198,Z7531,Z357⟩,⟨(R u96 Z1245 96),(R Z5221 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2079,(R Z5864 u126 126),Z2079,Z2079⟩,⟨(R (R Z2994 u114 114) u126 126),Z7055,(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩⟩,⟨⟨Z567,Z4474,Z7684,Z567⟩,⟨(R u96 Z1457 96),(R Z5396 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2238,Z6224,Z2238,Z2238⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7173 u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u50 Z898 50),Z4777,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1651 96),(R Z5575 u126 126),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),Z6492,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3614,Z7312,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z247,Z3978,(R Z7453 u77 77),Z247⟩,⟨Z1149,(R Z5055 u127 127),Z1149,Z1149⟩,⟨Z1990,(R Z5767 u127 127),Z1990,Z1990⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6811,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4270,Z7561,(R u9 (R u1 Z408 1) 9)⟩,⟨Z1347,Z5274,Z1347,Z1347⟩,⟨(R Z2161 u34 34),Z5973,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z3048 u127 127),(R Z7074 u77 77),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z628,Z4538,(R Z7717 u89 89),Z628⟩,⟨(R (R Z1517 u77 77) u89 89),(R Z5429 u126 126),(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6296 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3388,(R Z7199 u77 77),Z3388,Z3388⟩⟩,⟨⟨Z980,Z4846,Z980,Z980⟩,⟨Z1796,(R Z5631 u127 127),Z1796,Z1796⟩,⟨(R u112 Z2432 112),Z6596,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3660,Z7336,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4062,(R (R Z7475 u77 77) u116 116),(R Z294 u66 66)⟩,⟨Z1187,Z5111,Z1187,Z1187⟩,⟨Z2018,(R Z5810 u127 127),Z2018,Z2018⟩,⟨(R Z2835 u127 127),(R Z6872 u116 116),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z498,Z4334,Z7605,Z498⟩,⟨Z1376,Z5330,Z1376,Z1376⟩,⟨(R u98 Z2182 98),Z6046,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R Z3099 u116 116),Z7099,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z724,Z4634,Z7792,Z724⟩,⟨(R u96 Z1556 96),(R Z5520 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2313,(R Z6360 u89 89),Z2313,Z2313⟩,⟨Z3455,Z7235,Z3455,Z3455⟩⟩,⟨⟨Z1014,(R Z4892 u126 126),Z1014,Z1014⟩,⟨Z1828,Z5681,Z1828,Z1828⟩,⟨(R u112 Z2477 112),(R Z6664 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3713,(R Z7371 u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3828,(R (R Z7405 u77 77) u116 116),Z141⟩,⟨Z1071,Z4946,Z1071,Z1071⟩,⟨Z1907,Z5712,Z1907,Z1907⟩,⟨(R u113 Z2615 113),Z6761,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z342,Z4146,Z7508,Z342⟩,⟨(R u32 Z1216 32),(R Z5182 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),(R Z5841 u126 126),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2942 u89 89),(R Z6985 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z546,Z4426,Z7653,Z546⟩,⟨(R u32 Z1426 32),Z5370,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2226,Z6164,Z2226,Z2226⟩,⟨(R Z3184 u54 54),Z7148,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4737,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),Z5559,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),Z6440,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3528,(R Z7298 u77 77),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3876,(R (R Z7428 u77 77) u116 116),(R Z188 u66 66)⟩,⟨(R u118 Z1125 118),(R Z5020 u127 127),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1960 118),Z5743,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6793,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z372,Z4214,Z7539,Z372⟩,⟨Z1307,Z5230,Z1307,Z1307⟩,⟨Z2110,(R (R Z5868 u126 126) u127 127),Z2110,Z2110⟩,⟨Z2999,Z7060,Z2999,Z2999⟩⟩,⟨⟨Z591,Z4490,(R Z7701 u89 89),Z591⟩,⟨Z1477,(R Z5406 u126 126),Z1477,Z1477⟩,⟨Z2242,Z6244,Z2242,Z2242⟩,⟨Z3328,(R Z7177 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z4783 u127 127),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1657 96),(R Z5579 u126 126),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),(R Z6508 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3618,Z7318,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z267,Z3994,(R Z7459 u77 77),Z267⟩,⟨Z1161,Z5063,Z1161,Z1161⟩,⟨Z2001,(R Z5777 u126 126),Z2001,Z2001⟩,⟨Z2795,Z6816,Z2795,Z2795⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4286,(R Z7572 u116 116),(R u9 (R u1 Z417 1) 9)⟩,⟨(R Z1354 u89 89),Z5288,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2166,Z5996,Z2166,Z2166⟩,⟨Z3052,(R Z7080 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z676,Z4558,(R (R Z7722 u89 89) u116 116),Z676⟩,⟨(R u32 Z1521 32),Z5481,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),(R (R Z6307 u77 77) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3395,Z7206,Z3395,Z3395⟩⟩,⟨⟨Z986,Z4853,Z986,Z986⟩,⟨Z1800,Z5657,Z1800,Z1800⟩,⟨(R u48 Z2456 48),Z6616,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3668,Z7342,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4078,(R Z7483 u77 77),(R Z299 u66 66)⟩,⟨Z1192,Z5132,Z1192,Z1192⟩,⟨Z2022,Z5817,Z2022,Z2022⟩,⟨(R Z2839 u127 127),(R Z6890 u89 89),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4354,Z7611,(R (R Z507 u66 66) u73 73)⟩,⟨Z1394,Z5335,Z1394,Z1394⟩,⟨Z2198,Z6088,Z2198,Z2198⟩,⟨(R Z3104 u116 116),Z7106,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z744,Z4654,Z7801,Z744⟩,⟨(R u32 Z1573 32),Z5525,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2319,(R Z6380 u116 116),Z2319,Z2319⟩,⟨Z3462,(R Z7241 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z1018,(R Z4902 u127 127),Z1018,Z1018⟩,⟨(R Z1844 u34 34),Z5687,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2482 112),Z6696,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3733,Z7381,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35665 ok35665)
