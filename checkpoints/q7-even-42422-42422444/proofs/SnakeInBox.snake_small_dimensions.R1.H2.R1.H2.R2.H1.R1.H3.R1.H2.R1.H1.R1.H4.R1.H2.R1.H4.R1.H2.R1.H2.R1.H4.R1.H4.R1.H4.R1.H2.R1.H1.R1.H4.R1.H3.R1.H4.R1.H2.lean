import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s25170 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 6641539514444890226704) (lf 1106053) (lf 1106053)) (node (lf 86441664369572614550765582) (lf 141296774234126) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105535) (lf 90165457010724) (lf 2105535) (lf 2105535)) (lf 136905372803241)) (node (node (lf 5167751181) (lf 7379409283991684235292) (lf 5167751181) (lf 5167751181)) (node (lf 97318121808009) (lf 141300398506052) (lf 97318121808009) (lf 97318121808009)) (lf 8560262142083443769480) (lf 69827377979451)) (node (node (lf 10134659219) (lf 8043699245025388494892) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 666609716167868428) (lf 3691421747) (lf 3691421747)) (lf 1522266157846528083) (lf 3178789)) (node (node (lf 84122774184073) (lf 9372081006510169096264) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 882786896328556564) (lf 12416622745) (lf 12416622745)) (lf 6241820701) (lf 3359063))) (node (node (node (lf 10134560903) (lf 9371783738148436525072) (lf 10134560903) (lf 10134560903)) (node (lf 1319069) (lf 1157516373765963798) (lf 1319069) (lf 1319069)) (node (lf 178126521434181) (lf 91267652993062) (lf 178126521434181) (lf 178126521434181)) (lf 69826572574767)) (node (node (lf 918828891648401540) (lf 9297996768450533867548) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12483674284) (lf 8187887649) (lf 12483674284) (lf 12483674284)) (lf 114912724033677) (lf 14093889002893577273406)) (node (node (lf 117110136283283) (lf 9371864819434403758126) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 801717707673583628) (lf 101716973740181) (lf 101716973740181)) (lf 14564384967) (lf 3457325)) (node (node (lf 50031738740763) (lf 9371927887421373104206) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 738672810448420886) (lf 1548349) (lf 1548349)) (lf 6376087583) (lf 3178861))) (node (node (node (lf 1188989886728962057) (lf 9297861658262689251352) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 98967322140804) (lf 84669643366426) (lf 98967322140804) (lf 98967322140804)) (node (lf 118211393167559) (lf 97863917518898) (lf 118211393167559) (lf 118211393167559)) (lf 1007699)) (node (node (lf 113810124972175) (lf 9371765731446508404766) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026184060967) (lf 17247977580) (lf 61026184060967) (lf 61026184060967)) (lf 114912858267791) (lf 3416479)) (node (node (lf 7822230220957885309060) (lf 9371900852629469298742) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638307680295) (lf 76974002126860) (lf 34638307680295) (lf 34638307680295)) (lf 8120901657) (lf 3440961)) (node (node (lf 15944730714125) (lf 141296371245064) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 747682208726433818) (lf 16980091037) (lf 16980091037)) (lf 778333) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 9371765728147973521432) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241189) (lf 141299190153266) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 7248429130) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 17047683254)) (node (node (lf 44531361898505) (lf 9150368779262130241576) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288702993) (lf 747672310437429256) (lf 3288702993) (lf 3288702993)) (lf 7583965257) (lf 3277079)) (node (node (lf 100615985488019) (lf 8855401027962940342330) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282290327) (lf 891790799732785166) (lf 12282290327) (lf 12282290327)) (lf 52232909840411) (lf 3342663)) (node (node (lf 8117414157133615939732) (lf 1157507577001721868) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325167) (lf 84669777985562) (lf 17114325167) (lf 17114325167)) (lf 2105565) (lf 3539327)))) (node (node (node (node (lf 9463472261) (lf 7822131135164449013776) (lf 9463472261) (lf 9463472261)) (node (lf 105014031999119) (lf 1157552657113350158) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105533) (lf 90167201906724) (lf 2105533) (lf 2105533)) (lf 136355549880488)) (node (node (lf 42334217805837) (lf 8855148809891132719132) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447385737) (lf 1157552660871446598) (lf 128104447385737) (lf 128104447385737)) (lf 1486237360290627659) (lf 8523833435)) (node (node (lf 12013723795) (lf 9371900847131911159852) (lf 12013723795) (lf 12013723795)) (node (lf 102816485367955) (lf 7231817308207136849932) (lf 102816485367955) (lf 102816485367955)) (lf 12544200349672429731860) (lf 3309861)) (node (node (lf 6789122479188201341064) (lf 9298122895628379537484) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 1044916484390404116) (lf 16711622809) (lf 16711622809)) (lf 14832853205) (lf 3318163))) (node (node (node (lf 11208351879) (lf 9372080975723843518480) (lf 11208351879) (lf 11208351879)) (node (lf 29140078370853) (lf 82472029798422) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 91267653058598) (lf 117111478853765) (lf 117111478853765)) (lf 1648379043718479918)) (node (node (lf 5301739535) (lf 8043699236229295472668) (lf 5301739535) (lf 5301739535)) (node (lf 11068532865974057410572) (lf 17247862866) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 114362968211596) (lf 1056893)) (node (node (lf 99516071190661) (lf 9372080992216517935150) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685058227) (lf 882782500966400012) (lf 12685058227) (lf 12685058227)) (lf 14430036119) (lf 3277107)) (node (node (lf 120407194837147) (lf 9372026969911710318676) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107765) (lf 801723202547367958) (lf 8389107765) (lf 8389107765)) (lf 6375989279) (lf 3211631))) (node (node (node (lf 92919001325703) (lf 6862900447727854010392) (lf 92919001325703) (lf 92919001325703)) (node (lf 1324087980348211239) (lf 1157552658589745188) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 963883583378350214) (lf 97864723038258) (lf 963883583378350214) (lf 963883583378350214)) (lf 16980582581)) (node (node (lf 113811198697607) (lf 9371783745845017919518) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879702695) (lf 630578722809937928) (lf 11879702695) (lf 11879702695)) (lf 114363102445710) (lf 3547567)) (node (node (lf 47832447000599) (lf 9372080996614564446262) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 693632416128122894) (lf 101717107957927) (lf 101717107957927)) (lf 14564384921) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 1157502079175065608) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 801725404254978074) (lf 4228309039) (lf 4228309039)) (lf 761889) (lf 3187075))) (node (node (node (lf 7379454317793297612932) (lf 9371864807339775852568) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 89462576903014139050622984) (lf 141299190218802) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128106595147973) (lf 8188166218) (lf 128106595147973) (lf 128106595147973)) (lf 2039929)) (node (node (lf 82209907429036952849072136) (lf 7600959370658021179432) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7583703057) (lf 882780299258789896) (lf 7583703057) (lf 7583703057)) (lf 14027448521) (lf 3408153)) (node (node (lf 118209782145159) (lf 9371927876426256826426) (lf 118209782145159) (lf 118209782145159)) (node (lf 8120639543) (lf 78073513525262) (lf 8120639543) (lf 8120639543)) (lf 67626072629275) (lf 3195211)) (node (node (lf 17044242358287) (lf 891789696731193356) (lf 17044242358287) (lf 17044242358287)) (node (lf 516145) (lf 84670583521306) (lf 516145) (lf 516145)) (lf 2105553) (lf 6862873421732043227152)))) (node (node (node (node (lf 10000375941) (lf 9297870661063897497616) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140627843104910) (lf 88520216494094) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1450145) (lf 90168141643812) (lf 1450145) (lf 1450145)) (lf 68727060930637)) (node (node (lf 112710479126669) (lf 8043537106642709839900) (lf 112710479126669) (lf 112710479126669)) (node (lf 8560081976655523119240) (lf 108859839004705) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 59928551710789) (lf 14020102025499227422780)) (node (node (lf 29139004497941) (lf 9372062976718496792620) (lf 29139004497941) (lf 29139004497941)) (node (lf 102266662445202) (lf 738667310205927436) (lf 102266662445202) (lf 102266662445202)) (lf 14295802005) (lf 3227943)) (node (node (lf 7969822190145161560200) (lf 9298140910026889052236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11585104751533025091610) (lf 81372048621588) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 16980353237) (lf 3490145))) (node (node (node (lf 13356032135) (lf 6420169582758764707864) (lf 13356032135) (lf 13356032135)) (node (lf 160532187676709) (lf 88520753365014) (lf 160532187676709) (lf 160532187676709)) (node (lf 112163609419908) (lf 882803391687327794) (lf 112163609419908) (lf 112163609419908)) (lf 62129856946257)) (node (node (lf 3154370575) (lf 8855419025868775440412) (lf 3154370575) (lf 3154370575)) (node (lf 11879686285) (lf 141302814310504) (lf 11879686285) (lf 11879686285)) (lf 1695823) (lf 2105597)) (node (node (lf 117108525670533) (lf 9371864822732938641460) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973625493) (lf 76973062307852) (lf 101716973625493) (lf 101716973625493)) (lf 5973401673) (lf 3506485)) (node (node (lf 120407194820755) (lf 9150666044325327929434) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107373) (lf 82468875616278) (lf 12685107373) (lf 12685107373)) (lf 17114587355) (lf 3408241))) (node (node (node (lf 92918464454789) (lf 8855148807692109463576) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617059377319) (lf 141298251022372) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 1044942872669470788) (lf 1646665) (lf 1646665)) (lf 138555109834932)) (node (node (lf 927837190414786694) (lf 8043708244528061857822) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11745419407) (lf 666607519828967432) (lf 11745419407) (lf 11745419407)) (lf 1712209) (lf 3293449)) (node (node (lf 100615582834835) (lf 9298077849736501100602) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841255) (lf 747675611656667150) (lf 105015642841255) (lf 105015642841255)) (lf 16711885001) (lf 3260741)) (node (node (lf 103914386186389) (lf 1157532865501102088) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325111) (lf 891797393581326362) (lf 12819325111) (lf 12819325111)) (lf 106390194915959185433296928) (lf 3416479))) (node (node (node (lf 221197) (lf 9298275989428408090648) (lf 221197) (lf 221197)) (node (lf 101716168335525) (lf 141299190546482) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125705) (lf 8188166226) (lf 119310502125705) (lf 119310502125705)) (lf 13872528070709319761976)) (node (node (lf 114908697059469) (lf 9150512894450206359592) (lf 114908697059469) (lf 114908697059469)) (node (lf 16174686383) (lf 74774173335560) (lf 16174686383) (lf 16174686383)) (lf 16174948557) (lf 3391773)) (node (node (lf 7896026202252887867526) (lf 9372062984415078187066) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825541145) (lf 6567734525950431543316) (lf 3825541145) (lf 3825541145)) (lf 122060556427418) (lf 3490125)) (node (node (lf 52228882915343) (lf 76973196189708) (lf 52228882915343) (lf 52228882915343)) (node (lf 466993) (lf 7305712384087305895972) (lf 466993) (lf 466993)) (lf 66528037642313) (lf 8855121781696298680336)))) (node (node (node (node (lf 13221666949) (lf 9371765723749927010320) (lf 13221666949) (lf 13221666949)) (node (lf 270365) (lf 141297177182228) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 882796791933206566) (lf 1613893) (lf 1613893)) (lf 1639378441600868428)) (node (node (lf 112711552835717) (lf 8043591149838238384156) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550791341) (lf 141302814277706) (lf 12550791341) (lf 12550791341)) (lf 100344827939109294114947140) (lf 2089087)) (node (node (lf 99516071190675) (lf 8855337970971087274030) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363464596172608782372) (lf 747674512145039372) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 52232641470487) (lf 3424553)) (node (node (lf 3959660571) (lf 9298276018015710412876) (lf 3959660571) (lf 3959660571)) (node (lf 105015911276699) (lf 693636811490279446) (lf 105015911276699) (lf 105015911276699)) (lf 16980353181) (lf 3211625))) (node (node (node (lf 40134926016521) (lf 7600761203478323494936) (lf 40134926016521) (lf 40134926016521)) (node (lf 99517413499013) (lf 141297579540506) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 97863917453362) (lf 47834058006599) (lf 47834058006599)) (lf 140753663492304)) (node (node (lf 87420906365063) (lf 9372026939125384740892) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390243469) (lf 7382859809) (lf 97318390243469) (lf 97318390243469)) (lf 61029271330891) (lf 3219847)) (node (node (lf 7822122132367603810436) (lf 8855274924974350483510) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685058197) (lf 76973196591116) (lf 12685058197) (lf 12685058197)) (lf 8120901717) (lf 3359035)) (node (node (lf 981886983952629915) (lf 9372081016405773746266) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 738675006250450970) (lf 12685058205) (lf 12685058205)) (lf 14967038111) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 8855193843688383250456) (lf 110512261111941) (lf 110512261111941)) (node (lf 100066833784966) (lf 1157552658723962918) (lf 100066833784966) (lf 100066833784966)) (node (lf 57729796874311) (lf 108859839037510) (lf 57729796874311) (lf 57729796874311)) (lf 17114800343)) (node (node (lf 9346855575561) (lf 9372080983420424912926) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719405) (lf 8559982879317617229832) (lf 3288719405) (lf 3288719405)) (lf 5436465169) (lf 3440913)) (node (node (lf 118208171548823) (lf 9298086856935755857978) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388631) (lf 801718807185211406) (lf 12282388631) (lf 12282388631)) (lf 67626206978123) (lf 3211591)) (node (node (lf 121508719730837) (lf 141296371875848) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819292335) (lf 84667898871834) (lf 12819292335) (lf 12819292335)) (lf 2105567) (lf 3539325))) (node (node (node (lf 614427) (lf 6346391615862070296604) (lf 614427) (lf 614427)) (node (lf 128104984289447) (lf 1157552660737228868) (lf 128104984289447) (lf 128104984289447)) (lf 128107132035209) (lf 16712016057)) (node (node (lf 6493974569610265067656) (lf 9372062974519473537064) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879653521) (lf 5682236762817187397644) (lf 11879653521) (lf 11879653521)) (lf 16174948497) (lf 3359007)) (node (node (lf 13745439023113) (lf 9150512912042392404040) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639145) (lf 738671710936793108) (lf 12416639145) (lf 12416639145)) (lf 8389369947) (lf 3391829)) (node (node (lf 86440483642843358226989070) (lf 725164211931660302) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564861) (lf 882795692421578788) (lf 1564861) (lf 1564861)) (lf 1621361844068098088) (lf 8043483056850111528976))))) (node (node (node (node (node (lf 1204357) (lf 7379409277394614468624) (lf 1204357) (lf 1204357)) (node (lf 87421577519247) (lf 88520216166414) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548473) (lf 90167201841188) (lf 1548473) (lf 1548473)) (lf 132506789159081)) (node (node (lf 24740957921293) (lf 7526983236581629083676) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104984289445) (lf 108856617779233) (lf 128104984289445) (lf 128104984289445)) (lf 8560262142083443753096) (lf 8389615707)) (node (node (lf 10403094675) (lf 8855355984270085161004) (lf 10403094675) (lf 10403094675)) (node (lf 1378133375436881971) (lf 666609717912698892) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1744981) (lf 3195173)) (node (node (lf 101715094462613) (lf 9298086866831360507980) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 891794095583313940) (lf 16711622837) (lf 16711622837)) (lf 8389369933) (lf 3424599))) (node (node (node (lf 11208302727) (lf 9371864802941729341456) (lf 11208302727) (lf 11208302727)) (node (lf 1319065) (lf 1157532866440626198) (lf 1319065) (lf 1319065)) (node (lf 178126521466949) (lf 1044926379995054118) (lf 178126521466949) (lf 178126521466949)) (lf 62129856700463)) (node (node (lf 918828892453707908) (lf 9371783744745506291740) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 10805526602) (lf 1417261) (lf 1417261)) (lf 121509793800333) (lf 140754602934462)) (node (node (lf 86321931657349) (lf 8043708253324154880046) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416622771) (lf 882782497745174540) (lf 12416622771) (lf 12416622771)) (lf 14564384919) (lf 3506477)) (node (node (lf 6107389979) (lf 9150666037728258162766) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 747680007018823702) (lf 8389107771) (lf 8389107771)) (lf 6376054863) (lf 3195245))) (node (node (node (lf 84122371432583) (lf 9371648634557661675544) (lf 84122371432583) (lf 84122371432583)) (node (lf 98967590576260) (lf 141297579819034) (lf 98967590576260) (lf 98967590576260)) (node (lf 113812943986823) (lf 97864722825266) (lf 113812943986823) (lf 113812943986823)) (lf 1007667)) (node (node (lf 113811198713999) (lf 8043618172535514284062) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123585063) (lf 8188182561) (lf 61027123585063) (lf 61027123585063)) (lf 122609439662223) (lf 3449251)) (node (node (lf 1237015) (lf 9371909859828724056118) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 666610815679496206) (lf 30239992635415) (lf 30239992635415)) (lf 14564384981) (lf 3473729)) (node (node (lf 51129237020685) (lf 141302814277665) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341815) (lf 7231925402294775332890) (lf 4228341815) (lf 4228341815)) (lf 778329) (lf 3473785))) (node (node (node (lf 6198790635083801870468) (lf 8043618169236979400728) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 97862038208545) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 7382646858) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139654621479094)) (node (node (lf 82208726765350394861289480) (lf 9371765736944066543656) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7583703085) (lf 801715505965973512) (lf 7583703085) (lf 7583703085)) (lf 5436416017) (lf 3293463)) (node (node (lf 118208171532435) (lf 8855419042361449857082) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 78070829105166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 67626072694859) (lf 3424585)) (node (node (lf 8117414157133615939724) (lf 1157522970164740108) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325151) (lf 84670583291930) (lf 17114325151) (lf 17114325151)) (lf 1810593) (lf 5756068777307456864272)))) (node (node (node (node (lf 10000343173) (lf 7895918111459421437968) (lf 10000343173) (lf 10000343173)) (node (lf 7010483411371519295630) (lf 141296774512654) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515697) (lf 90167336124452) (lf 1515697) (lf 1515697)) (lf 131957033337000)) (node (node (lf 86321394720901) (lf 9150296715071022415900) (lf 86321394720901) (lf 86321394720901)) (node (lf 128105521160329) (lf 108858899480609) (lf 128105521160329) (lf 128105521160329)) (lf 1679437) (lf 8523833403)) (node (node (lf 12013756563) (lf 8855419034664868462636) (lf 12013756563) (lf 12013756563)) (node (lf 102816619585683) (lf 693631313932140556) (lf 102816619585683) (lf 102816619585683)) (lf 12544200349672429617172) (lf 3326245)) (node (node (lf 7969714099905612644488) (lf 9371909871923351961676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1531963) (lf 81371108884500) (lf 1531963) (lf 1531963)) (lf 14832853197) (lf 3408225))) (node (node (node (lf 13355835527) (lf 5829873772398985314328) (lf 13355835527) (lf 13355835527)) (node (lf 1315079681447624741) (lf 1157552657650221078) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747289221) (lf 882803389002973234) (lf 117111747289221) (lf 117111747289221)) (lf 1648386740299874350)) (node (node (lf 25840603766799) (lf 9371864809538799108124) (lf 25840603766799) (lf 25840603766799)) (node (lf 11068532865973856010252) (lf 17247879250) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 120960239378572) (lf 1056889)) (node (node (lf 117108257235077) (lf 9371765743541136310324) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 891789697536802828) (lf 99517816152213) (lf 99517816152213)) (lf 999917878962077846) (lf 3391797)) (node (node (lf 102814874558611) (lf 9372081013107238862932) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107757) (lf 801723204426416150) (lf 8389107757) (lf 8389107757)) (lf 8523603999) (lf 3244399))) (node (node (node (lf 110511187370119) (lf 7526983234382605828120) (lf 110511187370119) (lf 110511187370119)) (node (lf 161631296618535) (lf 90167201529889) (lf 161631296618535) (lf 161631296618535)) (node (lf 113263121064070) (lf 97864723054642) (lf 113263121064070) (lf 113263121064070)) (lf 16711852213)) (node (node (lf 113811198828687) (lf 8043699237328807100446) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702671) (lf 639585919380340744) (lf 11879702671) (lf 11879702671)) (lf 122059751022734) (lf 3383707)) (node (node (lf 1252047979033067543) (lf 8855337977568157040698) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 101717107957911) (lf 738668409717555214) (lf 101717107957911) (lf 101717107957911)) (lf 14564368585) (lf 3178821)) (node (node (lf 85837127663781805736280076) (lf 1157503178686709768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 882790194326568986) (lf 4228309023) (lf 4228309023)) (lf 729169) (lf 3219847))) (node (node (node (lf 7379454317793767399558) (lf 8855419023669752184856) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 89464347826477860678582280) (lf 1157552659529269298) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 110514274869385) (lf 8188182602) (lf 110514274869385) (lf 110514274869385)) (lf 1693423836756508760)) (node (node (lf 82209907429036952849055752) (lf 9371846801737359360040) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879702701) (lf 882780301943144456) (lf 11879702701) (lf 11879702701)) (lf 16174948559) (lf 3424537)) (node (node (lf 6715326495144419672198) (lf 9150666026733141884986) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639465) (lf 1044913187063660558) (lf 3825639465) (lf 3825639465)) (lf 14899970267) (lf 3244363)) (node (node (lf 34636696870935) (lf 1157552656979132428) (lf 34636696870935) (lf 34636696870935)) (node (lf 516129) (lf 747687703600218148) (lf 516129) (lf 516129)) (lf 1712289) (lf 7526956208386795044880)))) (node (node (node (node (lf 11074117765) (lf 7527046280379342618640) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140627843072142) (lf 141296774627342) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105521) (lf 90168141660196) (lf 2105521) (lf 2105521)) (lf 68727060930605)) (node (node (lf 112711552868493) (lf 9371702679952213475356) (lf 112711552868493) (lf 112711552868493)) (node (lf 8560118005452542083208) (lf 141300532723782) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 42336231399437) (lf 114852675792889672121417788)) (node (node (lf 46731190542357) (lf 9372080991117006307372) (lf 46731190542357) (lf 46731190542357)) (node (lf 102266796662930) (lf 738667312890281996) (lf 102266796662930) (lf 102266796662930)) (lf 990910679573102740) (lf 3260711)) (node (node (lf 1269787) (lf 9150666036628746534988) (lf 1269787) (lf 1269787)) (node (lf 12685107379) (lf 81372048637972) (lf 12685107379) (lf 12685107379)) (lf 14832803997) (lf 3514795))) (node (node (node (lf 1122313) (lf 6862891440528599253016) (lf 1122313) (lf 1122313)) (node (lf 99517413531813) (lf 141297311498262) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561655931012) (lf 891810588257730610) (lf 116561655931012) (lf 116561655931012)) (lf 111225898279995991998988336)) (node (node (lf 5301854223) (lf 9150566931048665137180) (lf 5301854223) (lf 5301854223)) (node (lf 12684992677) (lf 141302814326888) (lf 12684992677) (lf 12684992677)) (lf 52232104534087) (lf 2105593)) (node (node (lf 117110136348821) (lf 9372026952319524274228) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622757) (lf 76974001831948) (lf 12416622757) (lf 12416622757)) (lf 8120901719) (lf 3359031)) (node (node (lf 120409073901723) (lf 9298239996915272777818) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 82471559970838) (lf 12685107357) (lf 12685107357)) (lf 14967070879) (lf 3441009))) (node (node (node (lf 110510650499205) (lf 9297870665461944008728) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218610196615) (lf 1157522971909570598) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 107760327475268) (lf 48933166964805) (lf 48933166964805)) (lf 16644735156)) (node (node (lf 927837191354318991) (lf 9298140884738121613342) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819226767) (lf 675614719083724808) (lf 12819226767) (lf 12819226767)) (lf 5436465229) (lf 3326217)) (node (node (lf 118207768879251) (lf 9371864826031473524794) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292339) (lf 7231925395697705566222) (lf 12819292339) (lf 12819292339)) (lf 14564270233) (lf 3293509)) (node (node (lf 103914386186381) (lf 1157533965012746248) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 891797394118197274) (lf 12819325103) (lf 12819325103)) (lf 1827037) (lf 3441021))) (node (node (node (lf 614413) (lf 9372062965723380514840) (lf 614413) (lf 614413)) (node (lf 92919941079177) (lf 1157533969039278148) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 8188182610) (lf 128106595147913) (lf 128106595147913)) (lf 13872528070709319761976)) (node (node (lf 97316511015049) (lf 8855419032465845207080) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686313) (lf 74774978641928) (lf 11879686313) (lf 11879686313)) (lf 14027432081) (lf 3440925)) (node (node (lf 7896026205551489900678) (lf 9372080998813587701818) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8120639529) (lf 693635711978651668) (lf 8120639529) (lf 8120639529)) (lf 14765744282) (lf 3490127)) (node (node (lf 34636696838159) (lf 141296640409612) (lf 34636696838159) (lf 34636696838159)) (node (lf 466977) (lf 801730899128762404) (lf 466977) (lf 466977)) (lf 66528037642281) (lf 9297843639466133225488)))) (node (node (node (node (lf 13221798021) (lf 8043618164838932889616) (lf 13221798021) (lf 13221798021)) (node (lf 270361) (lf 141297177280532) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 891803991187963942) (lf 46734412161093) (lf 46734412161093)) (lf 1639371844329504812)) (node (node (lf 112711552966797) (lf 8043600157037493141532) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433773) (lf 7248363553) (lf 1433773) (lf 1433773)) (lf 100344237589254090412032012) (lf 69827243663455)) (node (node (lf 117108257235091) (lf 9150485876150976970798) (lf 117108257235091) (lf 117108257235091)) (node (lf 11363464596172608782356) (lf 801717704452358156) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 47834326425623) (lf 3457321)) (node (node (lf 6107144219) (lf 9372062994310682837068) (lf 6107144219) (lf 6107144219)) (node (lf 12819325083) (lf 8559982887014198624278) (lf 12819325083) (lf 12819325083)) (lf 1826911) (lf 3228009))) (node (node (node (lf 40134926082057) (lf 7895909108658213191704) (lf 40134926082057) (lf 40134926082057)) (node (lf 810742502202318980) (lf 88521021472794) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 179225630408775) (lf 97864722759730) (lf 179225630408775) (lf 179225630408775)) (lf 140753663492272)) (node (node (lf 96216999387271) (lf 9372080982320913285148) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915460010125) (lf 17247879276) (lf 103915460010125) (lf 103915460010125)) (lf 61028197556239) (lf 3252619)) (node (node (lf 7822230220957885309074) (lf 9371846809433940754486) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148056213) (lf 76974001897484) (lf 12148056213) (lf 12148056213)) (lf 5973385241) (lf 3522875)) (node (node (lf 981886983818403986) (lf 9372063014101892137072) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980091061) (lf 738675006787321882) (lf 16980091061) (lf 16980091061)) (lf 17114587343) (lf 3375481))) (node (node (node (lf 92919001391241) (lf 9371702677753190219800) (lf 92919001391241) (lf 92919001391241)) (node (lf 100067236438150) (lf 141298385125414) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729259986953) (lf 108859033796678) (lf 57729259986953) (lf 57729259986953)) (lf 17114800311)) (node (node (lf 26939175854093) (lf 7527046293573482151976) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719377) (lf 693629117593239560) (lf 3288719377) (lf 3288719377)) (lf 5436448841) (lf 3457297)) (node (node (lf 100615582834823) (lf 9371873833230728282170) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015642742935) (lf 882783597793673230) (lf 105015642742935) (lf 105015642742935)) (lf 52232909905995) (lf 3227975)) (node (node (lf 121508719730829) (lf 88519813840904) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819292319) (lf 84670583226394) (lf 12819292319) (lf 12819292319)) (lf 1826977) (lf 3359103))) (node (node (node (lf 1155085) (lf 6420178592157042720796) (lf 1155085) (lf 1155085)) (node (lf 101716168335497) (lf 107759387836449) (lf 101716168335497) (lf 101716168335497)) (lf 128107668906121) (lf 16712016057)) (node (node (lf 7674638256168252850316) (lf 9372080988917983051816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686377) (lf 6567680478356856487948) (lf 16174686377) (lf 16174686377)) (lf 50033618231379) (lf 3408159)) (node (node (lf 84628054252200188107210772) (lf 9150666034429723279432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639129) (lf 801722103035740180) (lf 12416639129) (lf 12416639129)) (lf 6241869853) (lf 3424597)) (node (node (lf 86441664234464075638292494) (lf 1157522970298957838) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564857) (lf 882795695105933348) (lf 1564857) (lf 1564857)) (lf 1621357445551554600) (lf 9371648630159615164432))))) (node (node (node (node (node (lf 1204359) (lf 7526983229984559317008) (lf 1204359) (lf 1204359)) (node (lf 105014032031895) (lf 78073983287310) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548465) (lf 90168141365284) (lf 1548465) (lf 1548465)) (lf 136904835670185)) (node (node (lf 42333143965709) (lf 7822131141761518780444) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716168319113) (lf 141300532330566) (lf 101716168319113) (lf 101716168319113)) (lf 50033081294923) (lf 8389615675)) (node (node (lf 12013707411) (lf 9150503889449974857772) (lf 12013707411) (lf 12013707411)) (node (lf 102816619602099) (lf 666609718852222988) (lf 102816619602099) (lf 102816619602099)) (lf 46734814781461) (lf 3227941)) (node (node (lf 101715094446217) (lf 9371873843126332932172) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 81369363988500) (lf 12416524441) (lf 12416524441)) (lf 6241755165) (lf 3490135))) (node (node (node (lf 13355786375) (lf 8043708236831480463376) (lf 13355786375) (lf 13355786375)) (node (lf 1319057) (lf 1157533965952270358) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 91266713534502) (lf 117111747322053) (lf 117111747322053)) (lf 69826438094895)) (node (node (lf 7527046286980976582788) (lf 8043681221830785957916) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 59926403915789) (lf 17247977546) (lf 59926403915789) (lf 59926403915789)) (lf 120960239378628) (lf 2105473)) (node (node (lf 99516339658901) (lf 9150666020136072118318) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996995749) (lf 882782498282045452) (lf 103915996995749) (lf 103915996995749)) (lf 14967038151) (lf 3359023)) (node (node (lf 87421711769747) (lf 9372026966613175435342) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094074925) (lf 747680009703178262) (lf 4094074925) (lf 4094074925)) (lf 6376054815) (lf 3244397))) (node (node (node (lf 92918464454791) (lf 6346391613663047041048) (lf 92918464454791) (lf 92918464454791)) (node (lf 1368103) (lf 88521021800474) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 1044932977467654194) (lf 118210990497927) (lf 118210990497927)) (lf 679987)) (node (node (lf 96217938911367) (lf 8855274911780210950174) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049777679) (lf 17247977582) (lf 61026049777679) (lf 61026049777679)) (lf 122059751022790) (lf 3482023)) (node (node (lf 30238650343447) (lf 9372026953419035902006) (lf 30238650343447) (lf 30238650343447)) (node (lf 93694038668630720082395158) (lf 666610818363850766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14564384969) (lf 3506497)) (node (node (lf 85835946946058649289785356) (lf 17247862817) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228341807) (lf 801725401033752602) (lf 4228341807) (lf 4228341807)) (lf 778321) (lf 3506553))) (node (node (node (lf 7379382255801213173892) (lf 8855274908481676066840) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 97867340070962) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 8187953226) (lf 114912455614661) (lf 114912455614661)) (lf 16644751542)) (node (node (lf 82209907356971112272592904) (lf 8043618178033072422952) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3288670225) (lf 801715507845021704) (lf 3288670225) (lf 3288670225)) (lf 7583965201) (lf 3326231)) (node (node (lf 100615985488007) (lf 9150566947541339553850) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655861) (lf 78073513459726) (lf 3825655861) (lf 3825655861)) (lf 50033349713947) (lf 3457353)) (node (node (lf 8117414157133615890572) (lf 882794047046451212) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516157) (lf 1044919784133427226) (lf 516157) (lf 516157)) (lf 1777873) (lf 5829855753602429288464)))) (node (node (node (node (lf 11074084997) (lf 8043492064049366286352) (lf 11074084997) (lf 11074084997)) (node (lf 8191075032088930599054) (lf 141296774529038) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515681) (lf 90168141430820) (lf 1515681) (lf 1515681)) (lf 136355079848104)) (node (node (lf 95117487743109) (lf 9297870667660967264284) (lf 95117487743109) (lf 95117487743109)) (node (lf 6789194545579406164104) (lf 141300532609094) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535388921925) (lf 69827243499579)) (node (node (lf 801725406134829203) (lf 9298140892434703007788) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 102266796671155) (lf 693631316616495116) (lf 102266796671155) (lf 102266796671155)) (lf 14564368581) (lf 3162407)) (node (node (lf 7969822190145161576596) (lf 8855419052257054507084) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 67623924949019) (lf 81371243102228) (lf 67623924949019) (lf 67623924949019)) (lf 14832853149) (lf 3440993))) (node (node (node (lf 11208417415) (lf 6198808653873847435288) (lf 11208417415) (lf 11208417415)) (node (lf 160531650773029) (lf 141297311383574) (lf 160531650773029) (lf 160531650773029)) (node (lf 116561924391109) (lf 882803390747803698) (lf 116561924391109) (lf 116561924391109)) (lf 1974385)) (node (node (lf 43432789811215) (lf 8043735265026314502172) (lf 43432789811215) (lf 43432789811215)) (node (lf 90673421238059478307602444) (lf 10805526610) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 120960037978252) (lf 1056881)) (node (node (lf 117110136316053) (lf 8043618184630142189620) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170917) (lf 891789700221157388) (lf 12148170917) (lf 12148170917)) (lf 1777753) (lf 3424565)) (node (node (lf 120407060603027) (lf 9372026971011221946454) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107741) (lf 801723205231722518) (lf 8389107741) (lf 8389107741)) (lf 14967070935) (lf 3285391))) (node (node (node (lf 110512261111943) (lf 7600770210677578252312) (lf 110512261111943) (lf 110512261111943)) (node (lf 161631833489447) (lf 141298250907684) (lf 161631833489447) (lf 161631833489447)) (node (lf 117661167575174) (lf 107757643055172) (lf 117661167575174) (lf 117661167575174)) (lf 16913465556)) (node (node (lf 783713206245908614) (lf 9298077834343338311710) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318524477583) (lf 639585922064695304) (lf 97318524477583) (lf 97318524477583)) (lf 999913480378695822) (lf 3178761)) (node (node (lf 1252047979033116695) (lf 8043699252721969889338) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639155) (lf 738668412401909774) (lf 12416639155) (lf 12416639155)) (lf 16711885013) (lf 3195205)) (node (node (lf 85837127663781805736230924) (lf 1157506477221642248) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 882790194863439898) (lf 4228243487) (lf 4228243487)) (lf 729121) (lf 3375485))) (node (node (node (lf 7379454317793767399556) (lf 9150666008041444212760) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 89464347826477860678565896) (lf 141299190431794) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035271) (lf 127550597431378) (lf 128107132035271) (lf 128107132035271)) (lf 1693423836756508728)) (node (node (lf 79724190736521) (lf 9371864816135868874792) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702697) (lf 74772294221832) (lf 11879702697) (lf 11879702697)) (lf 14027448465) (lf 3490073)) (node (node (lf 7895918115861830975622) (lf 9298239979323086733370) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 5682272796012252938260) (lf 3825639449) (lf 3825639449)) (lf 122060556427418) (lf 3391821)) (node (node (lf 52228882915351) (lf 76973061971980) (lf 52228882915351) (lf 52228882915351)) (node (lf 499761) (lf 747687706284572708) (lf 499761) (lf 499761)) (lf 9445732885817342951584) (lf 7600743184681767469072)))) (node (node (node (node (lf 13221601413) (lf 9371720687753653223440) (lf 13221601413) (lf 13221601413)) (node (lf 1318945) (lf 1157552657516003348) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 801731998640390182) (lf 2105505) (lf 2105505)) (lf 62129722466349)) (node (node (lf 95118293049477) (lf 8043555121041219354652) (lf 95118293049477) (lf 95118293049477)) (node (lf 8560118009301034123400) (lf 10805198922) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 59928551710733) (lf 14020102025498287898684)) (node (node (lf 46732801155093) (lf 9371765740242601426990) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 6567788564747913576460) (lf 1482805) (lf 1482805)) (lf 1761367) (lf 3309863)) (node (node (lf 32437673631771) (lf 9298239989218691383372) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107355) (lf 6567734527049943171094) (lf 12685107355) (lf 12685107355)) (lf 16980353229) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 7379400274593406222360) (lf 22541666230281) (lf 22541666230281)) (node (lf 95119098552453) (lf 1157522971104264218) (lf 95119098552453) (lf 95119098552453)) (node (lf 116561924366468) (lf 891810590942085170) (lf 116561924366468) (lf 116561924366468)) (lf 111225898279995991730552880)) (node (node (lf 5301985295) (lf 9298140883638609985564) (lf 5301985295) (lf 5301985295)) (node (lf 11611185293) (lf 127554154348648) (lf 11611185293) (lf 11611185293)) (lf 61028197556295) (lf 2105585)) (node (node (lf 117110136283269) (lf 9372080995515052818484) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622741) (lf 1044912086343893004) (lf 12416622741) (lf 12416622741)) (lf 5973401625) (lf 3473719)) (node (node (lf 837756402579759250) (lf 9372026973210245202010) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16980091067) (lf 1044917583902031894) (lf 16980091067) (lf 16980091067)) (lf 14967038159) (lf 3482023))) (node (node (node (lf 92919001325701) (lf 9371657641756916432920) (lf 92919001325701) (lf 92919001325701)) (node (lf 100067236446375) (lf 882796790993436705) (lf 100067236446375) (lf 100067236446375)) (node (lf 57729259987013) (lf 1044942873877610564) (lf 57729259987013) (lf 57729259987013)) (lf 16913170612)) (node (node (lf 927837191354310790) (lf 9371927861033094037534) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015105872015) (lf 7305604282303086018568) (lf 105015105872015) (lf 105015105872015)) (lf 5436465225) (lf 3375377)) (node (node (lf 87421443301511) (lf 8043708259921224646714) (lf 87421443301511) (lf 87421443301511)) (node (lf 100617327796375) (lf 801718803963985934) (lf 100617327796375) (lf 100617327796375)) (lf 16711884953) (lf 3342661)) (node (node (lf 121506572230797) (lf 1157552656710696968) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 8560181047596826542106) (lf 12819325087) (lf 12819325087)) (lf 1827033) (lf 3473789))) (node (node (node (lf 221199) (lf 9372080980121890029592) (lf 221199) (lf 221199)) (node (lf 128104447402149) (lf 107757643005985) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 127551536988264) (lf 128107132035269) (lf 128107132035269)) (lf 2040041)) (node (node (lf 114908697059465) (lf 9150666016837537234984) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686289) (lf 1044909888528777224) (lf 11879686289) (lf 11879686289)) (lf 16174948553) (lf 3473693)) (node (node (lf 7896026205551422750854) (lf 9371864833728054919240) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120639513) (lf 8559982885914686996500) (lf 8120639513) (lf 8120639513)) (lf 14899962010) (lf 3277139)) (node (node (lf 52228882882575) (lf 1157506477624295438) (lf 52228882882575) (lf 52228882882575)) (node (lf 401441) (lf 801730901007810596) (lf 401441) (lf 401441)) (lf 62129453998121) (lf 9371630615761105649680)))) (node (node (node (node (lf 7231862348606289805445) (lf 8855274904083629555728) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 270353) (lf 1157509776696098838) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 891803993872318502) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1639378441399271468)) (node (node (lf 774704907479523460) (lf 9371765730346996776988) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1532077) (lf 17247862858) (lf 1532077) (lf 1532077)) (lf 100344827939109294114947084) (lf 69827243663423)) (node (node (lf 99516339626131) (lf 8043699246124900122670) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363464596172608667668) (lf 801717704989229068) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12617996333166656897046) (lf 3375405)) (node (node (lf 50031738724379) (lf 9372081008709192351820) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824091) (lf 693636814174634006) (lf 12550824091) (lf 12550824091)) (lf 6376087639) (lf 3309929))) (node (node (node (lf 1188972293469110281) (lf 8043483061248158040088) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 98967590600869) (lf 141297579606042) (lf 98967590600869) (lf 98967590600869)) (node (lf 179226167279687) (lf 1044932977064820786) (lf 179226167279687) (lf 179226167279687)) (lf 140753663295664)) (node (node (lf 113809185431687) (lf 7379454321087469649950) (lf 113809185431687) (lf 113809185431687)) (node (lf 846773498580074636) (lf 8188166177) (lf 846773498580074636) (lf 846773498580074636)) (lf 61028197523471) (lf 3318163)) (node (node (lf 7822230218758660702340) (lf 9371864823832450269238) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 1044912087552032780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8120901705) (lf 3350935)) (node (node (lf 981886983952621714) (lf 9372081028500401651824) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12684992669) (lf 738675009471676442) (lf 12684992669) (lf 12684992669)) (lf 14966972575) (lf 3408249))) (node (node (node (lf 110511187435657) (lf 7527046284777389129752) (lf 110511187435657) (lf 110511187435657)) (node (lf 1384489) (lf 141298385141798) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 108859839103046) (lf 57729259970569) (lf 57729259970569)) (lf 17114521783)) (node (node (lf 44531361898509) (lf 7379481348182792060968) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583703087) (lf 738665111182671880) (lf 7583703087) (lf 7583703087)) (lf 7583965261) (lf 3490065)) (node (node (lf 118207768879239) (lf 8043735281518988918842) (lf 118207768879239) (lf 118207768879239)) (node (lf 12819292327) (lf 882783600478027790) (lf 12819292327) (lf 12819292327)) (lf 67626341195859) (lf 3260743)) (node (node (lf 6936696433977169445004) (lf 141296371974152) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325175) (lf 1044919782925287450) (lf 17114325175) (lf 17114325175)) (lf 1810649) (lf 3383707))) (node (node (node (lf 3020038157) (lf 6641539521041959993372) (lf 3020038157) (lf 3020038157)) (node (lf 128105521160359) (lf 141300398391364) (lf 128105521160359) (lf 128105521160359)) (lf 8560262142083443769540) (lf 8523849851)) (node (node (lf 7674638256168252850312) (lf 9371765739143089799212) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16174686353) (lf 639588117866725388) (lf 16174686353) (lf 16174686353)) (lf 5839167571) (lf 3490079)) (node (node (lf 84628054252200188107210760) (lf 9372026963314640552008) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 801722104914788372) (lf 16711622839) (lf 16711622839)) (lf 6241820749) (lf 3490133)) (node (node (lf 86441664369572614550798358) (lf 882783596853862414) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 891802891676336164) (lf 1564849) (lf 1564849)) (lf 1621361843598065704) (lf 6198817656675055681552))))) (node (node (node (node (node (lf 9798992004) (lf 7600770206279531741200) (lf 9798992004) (lf 9798992004)) (node (lf 122606218076303) (lf 141296774299662) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548449) (lf 1044925280483426340) (lf 1548449) (lf 1548449)) (lf 136355549880520)) (node (node (lf 42334217707533) (lf 8043492070646436053020) (lf 42334217707533) (lf 42334217707533)) (node (lf 128105521160357) (lf 141300532396102) (lf 128105521160357) (lf 128105521160357)) (lf 5302231115) (lf 68727731871803)) (node (node (lf 10403111059) (lf 9371864818334892130348) (lf 10403111059) (lf 10403111059)) (node (lf 100617462112403) (lf 675616918106980364) (lf 100617462112403) (lf 100617462112403)) (lf 12544200349672429731908) (lf 3260709)) (node (node (lf 119309428007061) (lf 9371900864724097204300) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711622825) (lf 81372048343060) (lf 16711622825) (lf 16711622825)) (lf 8389369885) (lf 3539287))) (node (node (node (lf 10134610055) (lf 9372026932528314974224) (lf 10134610055) (lf 10134610055)) (node (lf 1351717) (lf 141297311105046) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 91266847752230) (lf 112713432342661) (lf 112713432342661)) (lf 1648386740367253550)) (node (node (lf 1171471) (lf 9371846795140289593372) (lf 1171471) (lf 1171471)) (node (lf 11068316686594672459788) (lf 141302814277714) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 990906280989720716) (lf 1056895)) (node (node (lf 117108525703317) (lf 9372026949020989390894) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915996995733) (lf 882782500026875916) (lf 103915996995733) (lf 103915996995733)) (lf 122609976533143) (lf 3506479)) (node (node (lf 102815008792731) (lf 9372081009808703979598) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074909) (lf 801723202010497046) (lf 4094074909) (lf 4094074909)) (lf 8523604047) (lf 3309933))) (node (node (node (lf 110510650499207) (lf 6420178589958019465240) (lf 110510650499207) (lf 110510650499207)) (node (lf 30239724216359) (lf 141297579933722) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393151111) (lf 1044932978272960562) (lf 118211393151111) (lf 118211393151111)) (lf 16980582613)) (node (node (lf 113810124955783) (lf 9297996769550045495326) (lf 113810124955783) (lf 113810124955783)) (node (lf 11142328850567662002190) (lf 630578720125583368) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 999913480378695822) (lf 3514795)) (node (node (lf 47830836387863) (lf 9372062982216054931510) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437260579666835947542) (lf 693632413443768334) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16711885015) (lf 3522881)) (node (node (lf 85837127537679366701088780) (lf 10805583994) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228341791) (lf 801725401570623514) (lf 4228341791) (lf 4228341791)) (lf 778273) (lf 3539321))) (node (node (node (lf 7379454313395251101828) (lf 9371846792941266337816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 97865192587314) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 127551536955466) (lf 119310502125765) (lf 119310502125765)) (lf 17047404726)) (node (node (lf 82209907429036952849072140) (lf 8855274917277769089064) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7583703081) (lf 801715508650328072) (lf 7583703081) (lf 7583703081)) (lf 14027448525) (lf 3375385)) (node (node (lf 118209782210711) (lf 9298140900131284402234) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655833) (lf 1044913185855520782) (lf 3825655833) (lf 3825655833)) (lf 67626072694811) (lf 3490121)) (node (node (lf 1302559) (lf 1157532865769537548) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 84670583504922) (lf 516153) (lf 516153)) (lf 2105561) (lf 6346364587667236257808)))) (node (node (node (node (lf 13221568645) (lf 9150296708473952649232) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140627843104918) (lf 78073513123854) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105529) (lf 1044925281691566116) (lf 2105529) (lf 2105529)) (lf 1117024664621220008)) (node (node (lf 95118293082253) (lf 9371657643955939688476) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118009301034123428) (lf 141300532625478) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 51132458688581) (lf 2072701)) (node (node (lf 1220629) (lf 9372026947921477763116) (lf 1220629) (lf 1220629)) (node (lf 100067639189650) (lf 6567779557548658819084) (lf 100067639189650) (lf 100067639189650)) (lf 14832804037) (lf 3211559)) (node (node (lf 7969822190145161576584) (lf 9150566957436944203852) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11584834534455804051482) (lf 81372048408596) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14832804045) (lf 3473761))) (node (node (node (lf 13355901063) (lf 6346382606463792283672) (lf 13355901063) (lf 13355901063)) (node (lf 160532187643941) (lf 141297311399958) (lf 160532187643941) (lf 160532187643941)) (node (lf 954875284611965060) (lf 882803390882021426) (lf 954875284611965060) (lf 954875284611965060)) (lf 62129856946281)) (node (node (lf 43433863553039) (lf 9371900838335818137628) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686309) (lf 17247977554) (lf 11879686309) (lf 11879686309)) (lf 990906280989720716) (lf 2105599)) (node (node (lf 99516339626117) (lf 8855274923874838855732) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170901) (lf 76971317477388) (lf 12148170901) (lf 12148170901)) (lf 5973401685) (lf 3473717)) (node (node (lf 102815008776339) (lf 9372081014206750490710) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107381) (lf 891795195094941718) (lf 12685107381) (lf 12685107381)) (lf 14967070927) (lf 3375473))) (node (node (node (lf 84122371432581) (lf 8043492068447412797464) (lf 84122371432581) (lf 84122371432581)) (node (lf 161631833538599) (lf 90167335747617) (lf 161631833538599) (lf 161631833538599)) (node (lf 117661570228358) (lf 107760327409732) (lf 117661570228358) (lf 117661570228358)) (lf 16913465524)) (node (node (lf 927828394321764486) (lf 9371864810638310735902) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819226791) (lf 666607517144612872) (lf 12819226791) (lf 12819226791)) (lf 122059683840142) (lf 3211529)) (node (node (lf 87421443301523) (lf 8855355991966666555450) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639143) (lf 747675608972312590) (lf 12416639143) (lf 12416639143)) (lf 14564368537) (lf 3227973)) (node (node (lf 86322065875085) (lf 1157507576733286408) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341855) (lf 882790197547794458) (lf 8523341855) (lf 8523341855)) (lf 663585) (lf 3391869))) (node (node (node (lf 122893) (lf 9372026936926361485336) (lf 122893) (lf 122893)) (node (lf 97318121824421) (lf 97867340398642) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906183) (lf 127551536955474) (lf 128107668906183) (lf 128107668906183)) (lf 1693423836756377656)) (node (node (lf 97316511015053) (lf 8855364989270316662824) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702673) (lf 74774978576392) (lf 11879702673) (lf 11879702673)) (lf 14027432137) (lf 3522841)) (node (node (lf 7896026205551489900690) (lf 9372026955618059157562) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8120639541) (lf 6567716511551922028564) (lf 8120639541) (lf 8120639541)) (lf 122060556427418) (lf 3457357)) (node (node (lf 34636696870927) (lf 141296640294924) (lf 34636696870927) (lf 34636696870927)) (node (lf 499745) (lf 7231925407792333471780) (lf 499745) (lf 499745)) (lf 1908841) (lf 8043465042451602014224)))) (node (node (node (node (lf 11074183301) (lf 8043564121643404345360) (lf 11074183301) (lf 11074183301)) (node (lf 270367) (lf 141297177165844) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 801732001324744742) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68726792233005)) (node (node (lf 112710479093893) (lf 9371720694350722990108) (lf 112710479093893) (lf 112710479093893)) (node (lf 8560118009301034107016) (lf 17247649866) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 59928551661581) (lf 140754468700348)) (node (node (lf 86321931657363) (lf 8855274920576303972398) (lf 86321931657363) (lf 86321931657363)) (node (lf 29140480991253) (lf 747674509460684812) (lf 29140480991253) (lf 29140480991253)) (lf 48934106587159) (lf 3326247)) (node (node (lf 50029859676187) (lf 9372026965513663807564) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325107) (lf 693636810953408534) (lf 12819325107) (lf 12819325107)) (lf 14832738461) (lf 3178857))) (node (node (node (lf 40133852274697) (lf 7526974227183351070744) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517145063557) (lf 88521021407258) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 97862038405170) (lf 1630279) (lf 1630279)) (lf 111225898279994892218925104)) (node (node (lf 43433863667727) (lf 9371927859933582409756) (lf 43433863667727) (lf 43433863667727)) (node (lf 12684992653) (lf 141302814425192) (lf 12684992653) (lf 12684992653)) (lf 43435743043599) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 8043618185729653817398) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685058213) (lf 76973062373388) (lf 12685058213) (lf 12685058213)) (lf 5973385289) (lf 3522871)) (node (node (lf 981871590655615122) (lf 9298276025712291807322) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685058221) (lf 82471560036374) (lf 12685058221) (lf 12685058221)) (lf 17114587351) (lf 3506545))) (node (node (node (lf 110511187370117) (lf 8043537104443686584344) (lf 110511187370117) (lf 110511187370117)) (node (lf 95668787273862) (lf 141298384912422) (lf 95668787273862) (lf 95668787273862)) (node (lf 40136939708425) (lf 108857154682950) (lf 40136939708425) (lf 40136939708425)) (lf 138555109834932)) (node (node (lf 1187857) (lf 9372026940224896368670) (lf 1187857) (lf 1187857)) (node (lf 855780697969049742) (lf 693629114908885000) (lf 855780697969049742) (lf 855780697969049742)) (lf 7583965263) (lf 3408145)) (node (node (lf 100615985504407) (lf 8855364999165921312826) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388647) (lf 801718804500856846) (lf 12282388647) (lf 12282388647)) (lf 1794139) (lf 3162439)) (node (node (lf 103914386137229) (lf 141296371859464) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325179) (lf 891797396802551834) (lf 17114325179) (lf 17114325179)) (lf 1827025) (lf 3506557))) (node (node (node (lf 614415) (lf 6198817663272125448220) (lf 614415) (lf 614415)) (node (lf 97318121824393) (lf 141300398178372) (lf 97318121824393) (lf 97318121824393)) (lf 128106595131529) (lf 2040025)) (node (node (lf 97316510998665) (lf 9372026945722454507560) (lf 97316510998665) (lf 97316510998665)) (node (lf 16174686381) (lf 74774978871304) (lf 16174686381) (lf 16174686381)) (lf 14027399313) (lf 3490077)) (node (node (lf 1253401) (lf 8855365006862502707272) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 693635714663006228) (lf 12416639157) (lf 12416639157)) (lf 6241869901) (lf 3293523)) (node (node (lf 52231030431767) (lf 1157507577135939598) (lf 52231030431767) (lf 52231030431767)) (node (lf 96718788214909369626001440) (lf 801730901813116964) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 66527500509225) (lf 5829873768000938803216)))) (node (node (node (node (lf 9597689991) (lf 9297996761853464100880) (lf 9597689991) (lf 9597689991)) (node (lf 1319071) (lf 1157515274254319638) (lf 1319071) (lf 1319071)) (node (lf 178125984563269) (lf 91264968638502) (lf 178125984563269) (lf 178125984563269)) (lf 69826572574799)) (node (node (lf 918820095555379332) (lf 8043618171436002656284) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1532079) (lf 17247879242) (lf 1532079) (lf 1532079)) (lf 100344827939109294114897932) (lf 14093889002893577404478)) (node (node (lf 117108525670547) (lf 9298077843139431333934) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 801717706868277260) (lf 101716973740197) (lf 101716973740197)) (lf 12617996333166656798742) (lf 3391789)) (node (node (lf 6107160603) (lf 9298140911126400680014) (lf 6107160603) (lf 6107160603)) (node (lf 855787295844221082) (lf 738672807764066326) (lf 855787295844221082) (lf 855787295844221082)) (lf 6376087631) (lf 3342697))) (node (node (node (lf 1188989886728896521) (lf 8855139800492854706200) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 94569275629700) (lf 1157552657918656538) (lf 94569275629700) (lf 94569275629700)) (node (lf 179226167328839) (lf 97863783301170) (lf 179226167328839) (lf 179226167328839)) (lf 1153054011328954544)) (node (node (lf 96217938927759) (lf 8043564129339985739806) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 10805526636) (lf 1433647) (lf 1433647)) (lf 100949364644900102929465358) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 9371873831031705026614) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 76974002110476) (lf 1499191) (lf 1499191)) (lf 5973286937) (lf 3408193)) (node (node (lf 1286173) (lf 9372081032898448162936) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 747682206042079258) (lf 16980091053) (lf 16980091053)) (lf 17114587295) (lf 3424633))) (node (node (node (lf 110512261177481) (lf 8855247886883911794712) (lf 110512261177481) (lf 110512261177481)) (node (lf 22542605918217) (lf 1157533967831318578) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 127550328815690) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 17047683286)) (node (node (lf 26939175854089) (lf 8855220874082240544808) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288703017) (lf 738665113867026440) (lf 3288703017) (lf 3288703017)) (lf 5436448785) (lf 3522833)) (node (node (lf 118209782161559) (lf 8855392020763685584954) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292311) (lf 891790797048430606) (lf 12819292311) (lf 12819292311)) (lf 52232909905947) (lf 3293511)) (node (node (lf 8117288054694580748428) (lf 1157506477490077708) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819226783) (lf 84669643767834) (lf 12819226783) (lf 12819226783)) (lf 1810641) (lf 3408255))) (node (node (node (lf 5167521805) (lf 6862900449926877265948) (lf 5167521805) (lf 5167521805)) (node (lf 128104447402121) (lf 107759522054177) (lf 128104447402121) (lf 128104447402121)) (lf 7969930299079227113608) (lf 69827377979483)) (node (node (lf 7674638256168252833928) (lf 8855274919476792344620) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466419) (lf 639588121087950860) (lf 1466419) (lf 1466419)) (lf 6107603027) (lf 3522847)) (node (node (lf 84628054252200188107194376) (lf 9372062992111659581512) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622761) (lf 801722105720094740) (lf 12416622761) (lf 12416622761)) (lf 8389369941) (lf 3539285)) (node (node (lf 86441664369572614550798350) (lf 1157533965415399438) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 891802894360690724) (lf 1564833) (lf 1564833)) (lf 136905372803273) (lf 6346391609265000529936))))))
set_option maxRecDepth 524288 in
private def p25170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110c01f8a0b14b624fc0578248813307dc01986af0d6a251435889490bd2179c2f086131a8223f46968819097212bc241847f00f6026404d85ef113a2a344a0863318ef07dc01986af0d66251c2f38415081e14cc2a0894310c211140c8811b000d18ce35886af12920eb42c386b5128a1394174821d0d66251c35284150c652a3635886af12920eb42c386b5128a1394174821d0d66251c35284150a7218ce33987bd0f7e1b0436186f10db21e340e580e70ba2064c0f880a71a16230225cc6af0d6a251435889490c2623f46a081f700661acc4a386a50bce178420a840f0812106421289410a7215fc25c85ef0ce61ef436087790a16043c0c88861022634ca25cc6b10d5e252421286b30d6a25140fb80330c2623f4209840f1a760a5a0fbc6af0d66251c35a89450d6225242f485e70826103c54685ef0be6238c0fb89d709060a5c309861111fa24f411984250cad07de35786b5128a1acc4a38a8d0be6238c2f786b112921a9469e8061009a017c02c88611032086c2a084e503ee24f42c186111a7201ec07586d70db61b7436086c50d8e1db43c787b7093e12742e88633083212e449f8c770cc534e635786b5128a1ac44a4861113de02146a841f78d5e1ad44a286b3128e2a342f988e300be2064030886100b201346a18d3d0bd217840fb84af084a34e46a688fd0106354644e8d4f9a36001a6a6c6af0d6a251435989470be6238c358841308120af469dc2330cad34e635886af12921acc35a8945082610244f786130cae23f43a1c233057907de35786b5128a139435989470a82086c358894900f603ac36b86d90db61b0436186c50de21c7c37587430f1e05f40fb889d013623f430983ab055107de0a186b10d5e252435285d9082a10042c383ad0ba2072c1fb81f70326083c4604a8d8d5e1ad44a286b1129217a42f385e1151a184c30888fd127a34fc69d84af00f6024c04d8819113a08741748587075a34e436b86c10de2352e0e6810f0a25350635786b5128a1ac44a4861311fa1acc4a385e7082a103c1b9837506de350c4718861125634340c88cc3025200b464f4d3f8d661ac43264d3980f6024c40c821d1a712a3635786b3128e1ad44a286a513ae2ac423984771a7a34fc3d986c30f7e350c54689410a7219ca546c6af0d66251c4eb8d43156211cc23b8a7d151a11442818d410a66352621e8d478842351664687569a870dcc1ba88e300c221826a0c9d7156211cc23b86af0d6a251469e8d3f0f661b0c3df86b3128e1a943394d3f8d5e1ad44a286a50bd217842ec863709ba135c272893d127e206425780ed099934f617382e911c6017c40c4d3b8d5e1ad44a286b11292109449e861113ae11dc5584d3989ca03aa69bc569152d34d61d486949a67227404d81e49a630eb42c386730d2a1ef4697c7d10f9d34b62f484150826024c07f4d299a52108a695c3150c9d34a63aa8ca7046132ce659824c8d7f292453c86bf04551d4e384870b8f121d4a35fc70b0d7e108a377c6c90ddd349e19d864e9a4b14443264d23927e16a44604d218b0e0732660ccc10f79347e212864c9a3b179c20a840f031a00840c84d1b8bc2105420481e50206078a68cc40908020e7a68bc26111ed26c654984b51589263e35a86b3131e18444d84d15840606da689c5e90bce00540048482995b00fc38686cd8f921b3238bc717195a10f2688c02f089d2aae3208aaa9a1f1abc2dd85ec99fb0bcc1198cfc9a1b0bcc119828c9a0713bc6814cef99de0732685c4010bb20842684c1ab000d279e110858d13cd341e11083b307a2105a682c3d9062233d2681c42508fd279e2d785ec8c7f1ad427a863e93cb27944f384169a031ad431f4cff8e7e0fda67ec25b051933ee119829699f3110c0034cf78d921e5267ac25106c533ce3388cf18d861efa677c5d10de21f443c54cd199a20712676c3f7054e1cfc3e8871e99d708842cb809b03c533a63e887788f231b1c3c885d08e47160c30b82ad093e1c8c3b8c7930ee11f6e3ee87da99cf30342b28c0499cb1f443954ce3852a00c42404ce18d821ef43374cdf8a2204e266ec2231986179c20b4cdb839a0c743798cd98f821cb266bc3b705e6105a0c4c2230311335610f820a99a7152c27784250905334637b83f70d8e1d12667c27104813336196830c99970cb41874cc98446154c0c74cc38446063a28cc3ad1985145e28c85170ba1331e3ee8738998b121424d4cc38d52161c1fb81cd0e7e33063e886f0997f1f443d84cbd856a02723c0c7dd0f011e863e487a08f5b0cec12147138e261b863d686e0997717a42f08021000e003c65cc009095d32de20984090036005415e4cb58f121d7a659cc970e191afe35f875499631afc38b4caf8e2e10fc656c6bf0ec132ae3af87890e2932a600780068ed71ee43b54ca78d7e1c2a652c25d047d328e01080068eef1e243bb47758f5a1dd2650c4690c0d327e0808006993b0d8c3304c9b88aa10ea64cc015000d325e3e48700992b0cf432747298f5a1ca2649c0ed003e0342648c6b30d620cb43274c8f8056001a3b4c7590ed132363e4874a9917009c0034c898012321e00f8006990b12442114c838d661ac432747598f961d62640c65f06b214aa63fc6150c2e26ca387c7cb0e1d31f625a843e98f70d5c3304c7989c20b9c2fa863498ef17a42f3844108f9) (q (ReplayFast.packedGroup 6 0x104c2078297051e008c49d89750be2270c270853d08120af4004800700f61ac44ce86a50bb2105420082ff14320cf408c810f024204740808065130e22ac515820f01da16041d68cef119e07d45044a198e3a10242098059057a01ec20782970d661abc4cd86b5132e0a3c011893b12ea17c44e18a490a7a002400386b1133a1a94498865107520dbc18b8673142a1ef408f86c111561bc469049d18e3a1acc357899b0d6a265c02c8413081e0a5c1478023127625d42f88a4908120af400480070206042c50a833d14d624fe18b893092771024209871d057a1abc03d80330d66266c35a89970d4a017c030882310d2087417484e501d615041ba874b927e1b6202cc71d0d5e1acc4cd86b1133a1ad44cb8413081e241c3098ab10be217cc4ba88ed12920a5c02f80591046029445580a11a9d1c7649d80130e3a08fc15a893a8e3b24ec03d82270d5e1acc4cd86b1133a1ad44cb86a50e3a25d427085f10e96241c1198c828e970b8c30983ab055a18dc65f871e8e3b1abc38e805f0e96208a4a0c02701f91c7649d801300f6089c35986af13361ac44ce85e7082a103c3a588230e3a22ac0518587075a08cc498836f13a2043c088894093a3086466d471d8bd2104c20a80fd014e24ec009807b044e1abc358899d0d6a265c35285e70bc2103c204808f120e0b8c30983ab138a275c156871d0e42090c36586c506761be43ea8191142e078434a886902f2064c2e08a2d03f6080c4674985824e19423a5c0d71276004c3a5494587ee1d0449fc6c30f7e19ba49dc2270d661abc4cd86b1133a1ad44cb85e70bc210542078409127617c42f9897511da24fc411821d128a08d41198931075226140f288ab13a206444348111143218bc50b49d186de00cc03088690a8204440bf831d19ca1ba24c2c6b30d5e266c1b786b1133a0ea435a89970be623b42f88975021e0c7439586c10dd22614019806110d215040bf49858bde17a42f384830a2210d24a4c5e90bce104c207804d19c5251e0188294928b1abc359899b0d6a265c49d85f112ea17cc476893f10461ac44ce85e1082a1024483861313de020c45581e512870cec00b8242927f17a420a841300be03fa49dc93b0d5e24f449886b30d6a178420a840906760794455893f0c1125060c88868927f1abc49e893112761ac44ce86b5132e17a420a8413046608dc144890701fe0294411493d8d661ac4695493b992229ac3228aa69257107c48ac753045923f637887d10dd1238e49080af1309230601480fc913b0dd469848618a8234c240cc4130812001c11c81bf80120af2052c1bf0546184c04180a513dd1ec64e989d108aa27523b2c67308c61f0c35fc7b50ec91ae600980068caf006c00782968c67104c207828f052a003464341f78d6a1acc119860e813307dc35986b50132181a25cc5e7082a103c0c68d1d084f042400341f79a7e140c35786b5128a1acc4a38099127617c429e86b1129217a42f08ab10c26184447e893d03ee12bc03d80930136206444e863306e60dbc471892b04661afa0fbc6af0d6a251435889490d66251c04c893b0be22ac4308893d0c2623f469f853d0bce105420784090a2207dc03d80930136206444e86330c9e0dcc1ba88e310c208cc0c8818d067a042465d41f78d5e1ad44a286b3128e026449d85f1142a1ac44a48ab10c2224f430988fd0bce178420a8413081e102415e89eb03ca22740e08a3f03ee21840c8818d020e32ea0fbc2270d5e1ad44a286b3128e026449d85f10a7a1a941ba81110ce624ac3e182330d8a238c38d82e7007609b204cc6b30d62193435786b5128a026449e84dd0d622524308858303ee00cc35285e90bce178420a84090972106421384810bde195c35c881905d218dc3d886c10eda127c03d8085113a14440f246b98d5e1ad44a286b11292026449e861103ee00cc2f48415082603f405d80bd122a24fc3118aba8caf17a40fb80330bce109c24085ef097210a420c86af0d6a251404c893d09ba1ac44a486110b061a9432b807b093e1db43b786c10d8a1ec43ea863707da1a52213c4b90852106435786b5128a1ac44a48099127a18444e284dd0b0607dc01986b3128e1a94209840f08d2109c55885f311c60a5c14a825b0cae01ec24f8c770eda1b043c585d10d721d2e15a80a08d731abc2f48415082603f406180bf1a45195e3578099127a07dc01985e9082a104c07f8d39103112e635786b5128a1ac44a48099127a18440fb80330bd2179c20a841308fe109c32b84b901fe27bc40c80851a7204c444e44b98972195e2f385e10a2512e60fb80330bce17a423f8427090617bc35786b5128a1ac44a48099127a184425c44278d5e1ad44a286b11292026449e861103ee00cc2ec84150826103c2048401005600bc222821319ba28b44a188c1028e218204cc1f700661ad435985e90bce026469f842504931824241409983ee00cc35786b30d6217a42f385e1082a104c2078409013209242f7848309020a5c14a8425084e00c44a086570676285c0c88861022605e444e8a2d03c210760838006849317a42f08d3f084a12bc04c825d091607dc01984510bce178428184251a0629f420e874b0e9a1adc35c870d0d9e092428984b98d5e1acc4a386b112921a940088c77000e048408f892b113a0dbc698424983ee1144357802b0062) (ReplayFast.packedGroup 6 0x1764209840f02ca3474434821b0a8219cc3df86c30db225d4460882305d2139407580e70066029c146803104a61334471416580b21ad4359860905ce1c7435786b5132e1ac44ce81650c26241c00380590812104c05286b30bd2179c2f08415081e23b4085864f0c9a07841838513013e10c423b80fd051a0b4467e48ed8e3a1ac420486b3081e325231bc71d0d5e0b9c359899b081e10241b9837506de0da447688691262026431b80070232262e183833c918317a420a8413081e0114460828c930f19cc39587d10f7918de35986af1336179c207837506d221a404c804902b6330a0b2c1650c6d25d602c89538d6a1acc30446378c6e34fa49fc753083d18de38e8a4d0d661ac4281863714fa34ac49d46378c6e29b438e8a4d0d5e1b7c49883170a22285a36fc40f0812144419e46378e3a293417380590d661ac431b864f0c9a0c5428186df04ba24ec53e8477086124ee21187538ea608ba36fc0590c6e1acc358864f065e193435a85e70bc2183c23b85128c6f18dc173842713ae18dc17386af0826103c2048401145a33744348179000e041450b46378dbe24ec01680290c6d24ee4eb871d149a1abc209840f127d18de02c85ef0d6a1abc4cb85e90826105407e882305d21a9427286370f661b0c3df86b31336103c204840119ba21a42a083750ce51b7e17386af0d661ac42f385d9082a10040128021003e28b410988cf0c9e0cbc25c8869028e14ac4c540a585ce01642f7871d0d5e1ac44ce86b5132e1a942f085d9082a104c2048401057a241c17186130756271436f8823014a1394455863703c6346c3d787b70326001c36586c70e721b744ba80330042007c49d80e9145a084c17f839d119e254c0f9838e92eb0b9c38e86b50d5e265c358899d0812104c15e89070c261b7c41180a51156346c00389ef149a103c4eb80d9141600a449fc28d14b6097c476493b94da103c20080230042296c1b18a2d0686026236fc71d0d6a1abc4cb86b1133a102420982bd120e184c17385e90bb2105420080ff01f6007c0038d1b11561b7c0818101020a290c10788cf032a34644a9492185a2095a36fc6af1a3622ac35a89970d62267420484130e3a0af4483861313de29342078a170382290c085893f14d90b9e02c871d0d5e1ac44ce86b5132e1acc2f084150826102417386df057a241c30989ef13ae002c0f288ab0106208c02880530c1d1b7e17380590bde1acc357899b0d62267435a89970d4a179c20a840f00f6002400889d7138206443098869120e15041ba808d0ce6208c3e382e909ca03ac1e1c6c90dbd0b9e02c85ef0d661abc4cd86b1133a1ad44cb86a50bce1054207803305ce00440c888690a820dd41e18823011a022c48388ab0c2634c21e1c6b30d5e266c20a840f0066179c1738011032221a41ba8541043601642f786b1133a1ad44cb82e909ca0f0c483809511560eb402c85ef0d5e1acc4cd86a50ce61efc14d829d0d8624844a98741078a0fda1e1c6a50c2618dc67987b285cf00cc20784130e3a1abc0b288ed051a0004358899d0d6a265c2f485e1082a102415e80ff120e208c30989ef010603644558a0b03c60b4415081a701990596359825d00b21ad430440598e3a1acc357899b0d6a265c209840900b20af449d88ed0be605946898009011a25d44ea8039104505960b289d10d661abc4cd86b5132e24ec47685f3142a261c38e8a49000e12e443483c314560b9c0bc801f13a90f0e010802d13aa097c52c42e78d5e1ac44ce816513a21acc4cd86b5132e24ec47685f3130e001c1738a3f073a254c1d184b910d2150417f83730d4a176420a84010426233c1e38673071e331c3dd42e78e3a1acc357899b0d6a265c49d88ed0be629242ec841508020b9a0b2c9870e3a1acc357899b0d6a265c49d88ed0be6292402c840908260af42ec841508020044003816505cf064c5588a5904be2754010801f1519059653589870e3a0164357840908260af40088007021e1acc4cd86b5132e24ec47685f313860b9c1b9807b0d62267435285d9082a100451f81cf073a22ac04f8953036a0eb466883c3017202640b2821294d7261c38e80590d5e102420982bd0022001c08786b313361ad44cb893b11da17cc4e18a4905ce0dcc03d86b1133a1a942f484151576064c0e788ab013e0eb46688a6b00462302535ca6b081e100452c825f0682275404c802106c52aee35986af13361ad44cb893b11da17cc5358a3f1a322adc1c6895295631acc357899b0d6a265c49d88ed0be628fc2ec8415080200b40148a8d9456083c50481e9119d261e35986af13361ad44cb893b11da17cc4e182e706e61024209871d00b20af403d86b1133a176420a8401000600144c389d1021e040c0808a3f1456083c46781eb0a3222ac04781171046018c4348a19806a27524e8c6b30d5e266c35a8997127623b42f98a6b0e3a29242078409142a24fe19e893e930f000c35986af13361ad44cb893b11da17cc38e80590812104c15e85e10bb2105420081050216042425c8a1503c228fc515820f10d2027c0bc88cf1432275249dc71d00b2102420982bd0d5e1acc4cd86b5132e176420a840f08020a5c14780230012001c49d89750be2274451f898714d6041408484b91456083c03288cf143303b40f48a08930f274435986af13361ad44cb80590e3a))) (q (ReplayFast.packedGroup 6 0x1efc0be81431382287424049c1800a000435a86af0bb210542008cf9005626944e58213015a235a4c3c6af0d6a209c47b82e50a3221bc01a86b313760dd42a0821b00f61a9400f8025130e1d2e3a580ea930f1abc35a85e9138125fe35786b5104e0fb400280010a3221bc2f485d912fe261c26f84d909c601644d2897d19f2292447b8035139a007c2634a498002001467c86b10d66179c0268d030c9925fe1f686af0d661ad44dd851910de0dd42a0821b0d4a104c20782db05ca0b8449388f7121e094c4bf817f0dda1b1c3e282b5051e28762f78670930f1abc35a882707da1acc4dd851910de0dd42a0807b0826103c4e88033006e00d44be88f7129217bc50e828d12fe243c35886af0d6a26f41d582270d6626ec28c886f06ea150403d86a50ce61ef4360871f054d25fe019840f08261abc35a803511ee28741468227006e25f44a485ef0d6626ec1ba85410d4a25fc6868933130e0c7250ec6b50d5e176420a8401005200b412989f50426249c05588d692ff1ac435786b5137a178420a840f08120eb41d483a3117224cc4b781e11a1a069c014825311ae27d4055892687db1abc35986b51376146443783750a8201ec35889bd081e1024087897f07da0eb41d483ab117224cc48781cf026633ac0478059104e137c4e88033006e00d44be88f712923434380803110d125fe35786b50d6226f44bf858711c622e24e8c21b02fe03ac37587c10db125fe35786b30d6a26ec28c886f06ea1504352897f13a200ac00f8029143217bc339810f0d5e1acc35a89bb0a3221bc1ba8541043601ec35889bd0bce176420a84010f7a1f1436086c70de21bb43d8817b1172073c10788d7028e14ac4d64a198bd2179c209840f052a120417349d192fe1abc35a851910de179c2ec84150802084c46b8a19028e27444d64a19821e1abc35986b51376146443783750a82086c03d86b1137a1a942f085d9144e05ec37486c10de21f3c3d886911172073c2b88a1d141715a44da49d1938a14aa3bec6c70ef9271635a86af0bd210542098447004a11144d280fd12fa209c01b80ad139525fe08786af0d661ad44dd851910de0dd42a0821b00f61ac44de86a50bd2176420a81430042009c017817b0dd21bac36086c30de21e343d888b9039e342c46b89c30ba216a44bf49c38d5e1ad42f48413082a03f441389c18bb213644bfc4c71349146635786b30a3225fc0ad815d0cc525fe28c897f13371abc359815302a2198a39bc6c90e6d25fe00385e7082a103c008800903211466209840f0812100466e800900f61ad435786b1137a1acc4dd85e7082a103c0c6810f12fe001c024804b1182010c00f88f70c1e11fc46b882706e6270c5158a0905ca07cc0f48519147e073c45c497f882a103c2f3818d0d621acc08d81190ca125d614b86d7006603aa498c5e90bc21bc43d8807b095d241e1ba866f02fe23e63e288ed8f261bb201cc5f50071218601480068f630eb40e6424984921ec4539845b14f111fe35a86af08fe17c4430447f8d6a1abc23f897c91d7104c2078cfa919f17cc50c46c58d8a1b6a460c5e70bb21054207840102aa330c00f821291571be40ff48a78fba1be2380c01908691ade35b87010459216e35986af10b5224e449889d8d661abc33048938d661abc207840106c6216e294865e84931ec422e8248823b1ad435886af023a216c4de403b80761acc35888738c9e1934411c1351045219e35986b1065e193a094c129000d21862fb88f690470484003447f8be623aa229c6b30d62049c0928650807300e44ea41658d621abc35989bf0d6a26f42f485e7090626042f8803713a900ee471882300b21ad435986b10d5e00ec4de89bf1176137410c858502ca0094010801f08fe23ec1b985f310c21ac435785d90802105410988d90d6626fc35285e90bce11f45048a79151228ac4c081f508a617443398cf10f19218623f895290b71854489447f82ca11fc01186b50d66104c207828f009a181a38ec9290c46269a23fc00500020cec09b80490481059601d88230d661ac4693800100b211fc04f816488ff1ac435786b3137e1ad44de85e90bce105420988c101fa23ec01580bb017a17cc23f8929134e183c3118ab282cb1ac435786b5137a17a420a8413081203fc15e88291226021c30a89ee807734fc01d8c82823b1ad4357811c8077208c02c86b30d5e179c2ec833b065e04b40b2803b006200b431bc52b0cbd092622b8a8880771ad435985e90bce104c207828d0492103c209828d0d6a1acc357860f05ce184431b897f10e623e42fa803a8c6f103c209828d05ce1ad4359860f0d5e1a9431b88eb114e219c1b985f310c118de2078413051a1abc352853d0be2292452c89d504be224c44e885a85cf1ad4359860f0d5e26ec43788f712fa17dc01dc03b13a905960118021081e10041b186b30d5e00942f385d9023f14ac331411d8c22185c48740598d6a1acc38e805905ce02940b2811d000e23b4304411d82ca043c31b80a500f601642f786b30d5e266c358899d0d4a176420a84010206040410788cf042e04744558587075a073437886c10f7a19b208ec6b30d62047c08e865091db230404f88e38d661ac469f81330c9d21a635a86b30bd2179c23f86069047144469f41658c6e029403d80590bde1c7435986af13361ad44cb86a50bd2) (q (ReplayFast.packedGroup 6 0xcec01d82510cde1ef436088e31172161c49842518d661ac436f864c83e71abc35a840f08120cf4119890f113a1ac435786b5137a0eac0f988d7018a1acc4dd851910de0dd42a0821b0d4a094449383cd05b22512155c7c10dd50326207840900260044641833d0d5e1acc35a89bb0a3221bc00983750a821a942098009081e032414b85ef0ce61efc36187410f761b2c3998c8303e6235c062824505fe0aac04c814507960d120f9c0b903e60e3c0038011017207cc1c782c3000d0e3e2ec841508020424085820e85871acc35885e70bc20054160c5130c990aae06286af0d661ad44dd851910de0dd410d86b1137a1a94182825112de249c1d183c507ee0b6c16c8827011a243a064c0090a321ad435980c883e7227406280b90bb21054207840908020d84107816303e6001c64c8013067a1acc35885e70bc2144c32841f38d5e1ad405c84010bb2105444e80c506c2083c0b181930d6626ec28c886f06ea150410d807b0d6226f435280e31172161c1d681cb198219ba0b1c0110206001a071c5e1082a10240d281e0818b02e435a86af0d66038c062800703e6235c0b081630cc5098e1c6896e83e71abc35a851910de1acc4dd83750a821a9467086b10d5e1ad44de8409018a038c05c8007020e178420a810103c222e41d685870a3221bc10d807b0bb21bc40e581f1832e15bc4da40c5818a0396207840119220d8c44e40c58a32031435786b510de02e4071800701ca320c35a86af0bb21054207840908020cf4183810b0132083c0a288d681cb1ad435785d9082a103c2008103020a083c1b188d7028a0262071c6b50a321acc209840f0026002414680c985ce182468940c583e2104c20082d70172032435786b30d6a26ec28c886f06ea150410d807b0826103c05380c500660024076817d104e018c03286eb08e61b0c14786d9056a038c170890e818b03240628013056a1ad43598413081e08fc0728ca1052907c651086af0d661ad44dd851910de0dd410d807b0d6226f43528927145e0b1416182c113ee07cc0628227056a243c1d58cec81cb289c51685e90bc2288c252849100b1032635786b30d6a26ec28c886f06ea150410d86a5019200cc0be86ed0d8e1f1450e86af0d661ad44dd851910de0dd42a0821b019200cc0be86eb0d861e3437486c10e3e1bc42ec8401082a039410988d713ee28945108413081e28ac0f8828f1a2e287a0f8c6af0d661ad44dd851910de150410d807b0d6226f43528227056a243c1d582a705560b84131811d104e23dc02c805f012225f445c84590b0e072c0f885d081931004072841305ae0322072ca21144a0e3c15f80e5018a004c15a823f145e097412587110d761eac31340e5814e02e435786b30d6a26ec28c886f06ea150410d807b00660024076817d104e018c03286eb04ba1144361824b0db21c5407286bd09b21d7c21d438f8d5e1ad449380c903e7029c35786b30d6a26ec28c886f06ea150410d807b006603b40be88270dd60b6c36186d901c5032605c86af0d66103c20080c500260ad4003824305420c2464e40c5939e288435a86af0826103c1468a1f04be23da05cc6af0d6a146443780c5019200ac01380bd134a02e45128a2f096a289a05cc6af0d6a031428c886f019202e446b80bd134a16a405d8927079a00ac00f8029143217bc01380a707da1acc4dd83750a82086c03d86b1137a1a942f08415081e10242008145013219c41b187bb0f7a1b2c36086f90de207fc0c981e11172161c0ca87b112de0444182893281931abc35986b513760dd42a086a50bd2176420a8413081e100407e80210046011c022821308fe183c46b8a2b141205140f981e9013228fc33883630f761b2c39c82ff0d621abc35a89bd073a25bc1d1838e818b1abc35a84130802209c4c380c50066007c011804d12fa138c06485ef0b8a0b5c49345c58d5e1ad435989bb0a3221bc1ba8541043601ec35282db149203aa064c6af0d6a209c4c380c5009a25f427180230066104c207828f044e1abc35a851910de086c03d86b1137a0ad448783ab05c20a9c07580c78e3e1f4436b40c5930e1abc35a88270a3221bc4e180c512fa00dc06389cb13a61ad435785e90bb213344ec84bd1349031e00286b50d6600a43038632818b261c4bf86af0d6a209c1f686b31376146443783750a82086c35285e1082a103c20489490bde27fc0538029018e269426c85c5124e031446b85a901920fa4170890f1a1a24cc088867311721eec0f086cb032622aa064c6af0d6a1464437821b00f603222e2c6af0d6a1464437821b00f60b6c064ca4d01cd031e4ff80a7130e25242f786af0d6a1464437882712fe1acc4dd83750a82086c03d86a5018e032446b8927079a0b6c52680e701c617140bc82010df21b2c3dd8672949b1abc35986b513760dd42a086a5149333cc36c49ff8d5e1ad428c886f104e261c4e185e90bb2131c4c386af0d6a209c4d28253124e02bc50689ff096a28024e2c5830ba1094e209840104a60b5a4e1c00500021ad435786b30bb21054209840f080200bc015803104260a5446b89c50c0e26b467c8147134a02b44fb49878d5e1ad4413800500021464437821b00f623dc01a82e5130e0b9c52486c30db203ac07184d9014e269467c89c2949300d435786b30d6a26ec1ba854104361a942f485e70dd6) (ReplayFast.packedGroup 6 0x1004090812b8326083c0f888d682431abc35986b5137614e435889bd0132050c1d68587043202e42f485e70bc21054207812110de063408781c90de61b0c3bd850b0832129c01d41218a7208641ba811301bb05fc47e81c881b70c141cf4099817217842f484ab013202e435a86af0826102402c82bd121e047404489ee8133037406d80990d821de435886af0d6a26f42c380b90d6626ec2f485e70bc210542078121095e106421289a90a72142c087811310de06340a78cba8243036c04c86c10bce1784090812b0076144a095c0db01321b0400687cf0de21ac435786b5137a0eb42c386b313761a9434881cd068a21bc2a0812a839b1ac435786b5137a0eb42c382190172102420081cb032632441cf826313c504ae35786b50d4a036c006803304321acc4dd834510de0dd40be86ed0d8e1f14337412180b200343e786b10d5e1ad44de83ad0b0e1acc4dd86a5135214e434a81210ef21bc42c382190f62125c28541218d6a1abc08781130399037606d800d01321b043e787790d621abc35a89bd075a161c05c86b313761a942f485e112fa14f406e89a90d2a10cc2578059083604742858651046604aa06ec0db001a1abc35a80dd021e04ac0908933022207364378d1d000e053e20a840f021e179c4cd818c8257036c00680b90d6a1abc35989bb08fe183c51589eb0042070420e8a3e8243026436087cf0d621abc35a89bd075a161c05c86a50bd2178411980e10d29037606d85e90826105405c86af0d6a1ac44de85870432026436086f10f621acc4dd83ad0e56089c06f893301ba209c07d801f025607dc119881908fe048450a412b8d621abc35a89bd075a026436087cf0b0e1a9434a80b90bd21784070c11d014b12ac05240dd8d6a1abc06b808301ba243a06fc36f06390376006823300ce01b40968d1c81b71ad435780990d8203744d486f101be036c35786b5082a103c2f3810f032221bc08889330bd2104c05c80ff104e25f417380e10466020c48740df8d5e1ad42f48413082a02e407f88270d6226f42c382190bc21ec404280a5095e10944be85110d5e1ad42f48413082a02e407f88270bce103c0c889cd006e21ba06ec6af0d6a17a42098415017203fc41387790de21ac44de858704321acc4dd85e10a72037c3d8850b010a106406e40df8d6a1abc2f38415081e043c08980de81c31abc35a85e90826105405c80ff104e1ac44de83ad0b0e08642f3840f039a2724087803701bf064443740db8d5e1ad42f48413082a02e407f882701321b043b686f10d6226f41d68587043217842ec80db0832109402c808509be072c24d819313e615c450540db8d5e1ad42f48413082a02e407f882701321b0437886b1137a0eb42c385e101b6021406ec4af0149036e10c85e70bc2352a04cc6b10d5e1ad44de83ad043202e435989bb0d4a17a42f3841508261ba43de80db12660264437854106ea05f40bd8033022603fc4d48827006a00dc47b897d01ba089c119890f0106037c50e848281bf0b8420c842500b2137c39140dd8d4a104c2078a1d052d026635786b501b624cc3de86b31376179c20a8413081e10242008099031a337408c800b025a26a429c80dd06e623dc024800681bb1abc35986b5075626ea04cc7bd01721abc35986b513761a942f484150826037c4d685330132209c07f838f00b623dc1b9867081331abc35986b51376037c4d685330f161bec35889bd0b0e086405c86a5029e0f9c1b9836911ee026409581570302235c2d285d10402038406e89c8829f1abc35a80df135a1ef435786b30d6a26ec29983aa8257105420785e70322347435786b30d6a26ec299878b0d6226f42c382190d4a018402a897d09c617442d288d7029e001a06fc6af0d6a036c49987bd0e7e1ac44de83ad043202e435989bb0d4a17a420a841302b2054c0af815d11ae02641b483cb07ee037c0c0812d01fe26a4413853905ca0b8433988f7121e17bc47540df8d5e1ad437d821901721acc4dd85e90bce1054209840f0322037c095882700b603ec1c7860f014e28544f581c103f104ae35a86af05ca23dc02a800681bf1ad4357805d00c2209c17288f681b71cfc37d86e90d621abc35a89bd075a086405c86b313761a942f4841508260dbc062886f078a170c29985390a7a26b44d4897d07da04ac0ac815f11ae02641e583f70402029c07d882701b6037a095c5e7082a104c20784090802063466e812b0096001a1f6c5e7082a103c0a9811b0319036e35a86af0bce103c1f482e501b623dc100806111ae056466140df8d5e1ad435989bb078a14f44be8533135a170c37480c510de0dbc39f86fb0d6226f41d6821901721a944f0815902be235c04c83cb07ee080417280df11ee01844e443c58d5e1ad435989bb06de1ef41d5c6a50cdd0e3e02d805d08fd0d1635786b500b210c4042805d104d03161b782190a8204440bd40b98d621acc32780c5017207ce35986af18f502e635a86b303e6182405c42518f1a2712064c7b50e3502e605c825103e603241c740b983e602e406485e90bce103c204848300660d1419e838f856a08fa1a2c6af0d661ad44dd851910de150410d86a5021e241a05cc0c90172146403482e685871ac435786b5137a161c2bf88b9026626a20f9c1f3021e1abc35a86b31376146443783750a82086c35889bd0d4a)))) (q (q (ReplayFast.packedGroup 6 0x1acc4df8099033b26042f880b98d621abc2f385e10a2602e44d540a58d5e1ac401c86b3137e02643528419014a260427085f10a7a067401984630ece1e4c3e2866a833b026435886af0d6626fc2f88aa7142a10542f485e70bc21764209840f0322275443a803702f220a451580ff1932041c54c856d147e15944dc40a58d5e1ac449e89351176086401c86b3137e026435284150bd2179c2f085d9081e04ac0c8848110ea02241ba8541002a063c4ce80a309ba161447588fb0be628544ea8aa70ce605e43df8a2b0f82001c3c681070ba228fc2af80a4831f1acc3588d1e82571ac435786b3137e04ac1b9837511f6018443a412b80661ac435786b3137e0264352812b10ea15040c785f311f6017c414866f0132139417486b10d5e1acc4df854104321efc3e287c10f261b6437680eb02fe0214089899d084a26aa0c7c6b10d5e1acc4df812b10ea15042358033043200e404c86a50bce176450a8aa70ce6044c3df87c513561f043c984250f1a1bb44ce817d09ba16140a18517025f14ac4d7412b8066086435886af0d6626fc04c86a500ba018441488fb05d213942f9866d0f7e19343e084250db2267404280ea825313842f8853d0ec9044608580068173285453c8505154d00ee5448aa71456146c4d740398d6204a401d86b10d5e10542f48413081e00043d68039006200ac012828d01fa20a44a980b8807300e406ec6af0d66179c2ec8636807300ec35886af00021eb435984150bd2104c0138021005e03f441480391a4a21a201dc6b30d62193406e803b0bd2178408841298d6621ca08cc1190251037604c86af0d6200ec049882909ca0ba404d88bb002201ec08786b3137e1a9420a85d9080204bc06e819302c6040c09585ef031e07144d3819d11b2230410988750286053a0e2c5e90bb2132a0c7c4150bce103c00f802b004e063c66f8868833b087405685a901ce1b5436d87dd0f6a1be437a81ff07ca0712095c6b10d5e1acc4df8099082a17a42ec8413081e100405c80390046008400f828f098e084c47d89a711b217cc0568a0881bb04ac06e412f8d661ac42f485e106761294288865082571ac4357812f1372043c20a85d9080217bc0958007033a23641088027041d067604c84e505d2087435886af0d4a17a42ec857b032e071c51c86f70de21e4c3e887b70dae18d407384bb014e132c4d3412b90ce1ac435784150bc2176420081010ada083c4dc88d9032e28f43228a3481bb026427282e9043a043c35886af0d6626fc20a85e10bb2104c207840101ba001c080856d041e26e446c857b032e071c51f86f10be61f444ba88fa81bb1ac435786b3137e026420a85e90bb2104c2078401017200e40118021003e0a3c26388fb134e17cc504820b015a236201cc0990d621abc2f485e70826103c14b848111f600e44c040b98d621abc35989bf013210542f38413081e00c40178025051e063c47d88cf10e902962b689b881131acc3588089007634940ce408981ba04ac35785e90bc21054209840903ca029408381c900b2039405c80ff000e003c04441c9823a0672072c0e500b1047635986b1081e102408e80070856006c19e8650814b17842f480dd0956029208ec6b30d62042c326842b000d029620a840f0bce063420485e103ca1abc2f4841300b2047450b8a2d13de029404481a101fe275c0bc87f48343003c2358430811304745548a170d5e179c2f0851314fa14144578089121106762f485e1094d053e10d83750a8205ec47c8672826711ac0344121824222dc45181a1111d048609088c9032e25a2095c12f0bc2102420a81e30d5e17a425580590076037408e8a4302562b0454e8569116d037635986b10c9e1024209829b057a08cc12b80dc825f17842ec856e825b1b2437f412b948627bc0e08a16824306740ca88d481bb324444940b9814a1fec0448814814b0214043889681331abc35986b51376102405c85e1082a026445c81e5021e114c437821b014a00cc3528541120d029605280b90d5e1ad404c88b90812178420a81e50d621acc2f480dd0ca2044628884ae81bb1abc35a80991172102405c85e1082a079406e84531a36044400386af0d6a21bc2f48413082a02e407f8827138600bc47b82e7006a2702088c6b50d5e102405c85e1082a026445c81e5026626a416180dd0d6626ec229886f06ea1504052810f0d4a17a42f384af0832142c219877909021b042f787bd0ce5037635986b1025e04c432840a58d5e1ad420a80b90bc2102404c88b90076079204cc0b90d5e1ad42f484150826103c20484010132050c05280ff19ba209c43780dd00b202144e481790076277a072c11d13dd038620984090e8503762f480b90bc212aa052c0b90bd2178405282190d621abc35a89bd0b0e0eb40198121135204ac09681cb01c221bc35989bb0a820dd406e8111126602640a180b90bd210542098409010a0224413890f01f6007c15e823312420392096c6f10d821ef435786b5006604844d480e110de1acc4dd854106ea0eaa06ec21901b90386095809902861ac435786b5137a0eb42c3821901721acc4dd86a50bd2179c2f084150826103c204818d025a043c49981c90de61bdc36186c70e5a1f5c06f8695044e0af4070412b8132050c35a86af0bc2176420a84010255048604c81430d5e1ad42f085d9082a) (q (ReplayFast.packedGroup 6 0x2684340899e839b263c4db41cb992229c20e4c6b10d5e25544ad867f12b1071633e896683871ac402c89510cfe25320cec455083d063e4f984951581059631286230131057e0af880d016e205a0afc0ad015e22fa036c991131a184c480406b80da0004035414f8432044c1b8817e826304c41de812882830bd407d413b87821a5a097c0090016077a095c4f701f504a611081e4823b229c37340e98282000c09d40e582be0dec05d40e38ba6175c25540e18a8a16d427485ec81bb106c26d849e81b3009c06640c5880e1014279809101fd02f6354857f0d2902ee2a4818c8173008421340a58e2e0932045c46b052d020e35a86b31941013648a8420808b0044003403b8f261b7201cc6b10d5e1acc4df80990d4a00e401d85ef009a347443a821b06ea150433987bf0f821b643d9808300f6022c022882905d2139431a80eb006e00d44c088fb014a269c12980d8814b17a42ec84430999011635a86b3082a17a420980fd008e0114307408b810601ec35886af0d6626fc01c804d1a3a21d41ba803b0bde1a942a086730f7e1f043d986d9043602640538085105202ec05e8929134e0b7426b86230c69021617484e501cd020e35886af0d6626fc01c804d1a3a21d41ba803b0bde1a942a086730f7e1f0436c821b013210542f385e1081e10240f288bb011620a417484e5014a02e4053802b0052039c0748083010a00dc01a8913133a260447d8d0d1a06194205cc0990d5e1ac4026808b10520ba435286b3137e00e468e887506ea00ec2f785410ce61efc3e087b309ca18d42f485d90826100405c80c5005e00b426682d70e3903663118928818b031406c89f502f227da062c9df02f2278205cc6af0d6201340458829014a026427284090072178420a81e511761acc4df8d1d10ea0dd401d85ef0d4a150433987c50f261bb43df87c10f1a086c2ec8401139627244e6817d0386050c2e8821303ea2362052c09905d21a9435886af0d6626fc01c804d1a3a21d41ba803b0bde150433987bf0f82139436c821b082a17a42ec8413080200cc01280230042007c0748213099a0b5c46c89a7016e24a2045c4150bd2104c07f801f01f5013601d804d011611dc01c86b10d66179c2f082c08117102401c840f0076013435a86b30c1e0a24358864f067a022c35780a5097221d2052c039009a1acc3588d3f0d5e260401989bf01321a942f385e106ea04a420c851281170134019803b0bde00e435886af0d6626fc04c86b50d4a10542f084090006002464181e51176086404589810c1e138429e805500a221d4414837505d219cc3df87c10db203ac04188191225022e35886af081200e42f084150012079445d8219001a00cc01d85ef0d6626fc04c86a50826015c029887510520dd42a082e909ca19cc3df87c10db203ac04182bd1225013601c86b10d66179c2f082c10d621abc35989bf082a103c01c85e7032221d42a08375007617bc35286730f8a1e4c376821b0116050c0be804d0f7e1f043c687bd0fa21db42f485e10826102420c80a5017210944ce80dd03ca03fc45d8829018a00d4042893511f6038407240dd8132137435886af0d4a10542f085d9081201ec20e81e1117616142e8849b0ada26e42ad8561147902e635886af009a0294352803b0bde105420780390bce064443a86b3137e022c0a1814f0bc210244d58435022622ec0f08107023902962148d3e8117013435886b30072179c01d85e101ba11a416040898d661abc32f404d8d6600ec35a8606807700e435886af0d6626fc04c84150bce17842078409011207840f2803b009a064443a80a5130217c450a89d5006e05e44148a2b01161072052c6b10d5e1acc4df8415081e00e42f3804d032221d42a08375007610242f0808903ca01ec0f080990d4a17a424184811a26106400381ad137219bc326865f0f7a109422087d1133a269c3b684dd0aee3312026c03b081200e42f08415011207940f081930d621abc35989bf01321a942f385d9081e00cc00480071a12038c0d6810712e623644dc818d078e085c2d0887506ea1504337864d0f76144c3ee84190df204a40fe8981028e11ac097403b80721ac435786b3137e02643528d1d10ea0dd405280330172029401080250d621abc35989bf0132179c2ec804d11f614ac2f9803a814b1abc35880391a3a21d435989bf013210542f485e7082605944c08949090223ec01588cf01fa20a2044c0390d621abc35989bf013210542f484130112347443a812b02ca02944c080ff129220a446788fa82571ac435786b3137e00e40448d1d10ea0dd445d80990d4a00cc012812b017326042f88129083202e2095c5e90bce04ac23e40a58d5e1ac401c80891a3a21d400084150bd2179c20980a502ca2604240818f005603f404f41658d5e1ac401c8d1d10ea029420c86b3137e0dd404c86a5082a17a420985f10252285401b81791052250451540a58d621abc20a85e90bce104c2418165130220a4124802b01f9022635786b100721acc4df80990bd2179c052808909060672044c0a50d5e1ac445d82190d6626fc04c86a50bd2179c01981c506ea15040e485f10be6260447d847d00be0224414807b05d213943a541c9814a00e405c41c78012001a0e2c0a50d621abc01c86b3137e026443a81c500c223ec2f980b8838b00e435786b1014a) (ReplayFast.packedGroup 6 0x1ee63dc899283871ac402c89910d02070a036c6b50d6201b23ddc413081e102420087bb092a279424887ba8f7f063403247bb94fa124c4f74459801211623dcc6b30d622664309890482cb112c3c581648f6f00c412c47b5839e028a3d9c011039e040c09f40398132184401c47b190b6047a3d6c10b073a06f23d5c25f01491ea601180068f3300dc4e84427856a004c11f42538bde109c12945f1891606842f8471d879e19ca364c6c907ed07d60fa811e8d5f00343cc41f583ea2a940fa807300ee01e435986b10bce1784207840903961abc4f98a13148e1934327833d0a2600ac38e46af955e219c0f244278826103c21345f1954a12445404427889600944a341f583ea026433e84268abf17a42f08433085a0054255442783ea1ad435885e10bb215ac213412d825a157a213c683136507d62f884270d661abc1c7861303ea19f44b8829d1221109e2f886b30d62109c34189b68caf104c20786568f4b0984125479984e608fa3cbc641156d1e56658879e8f270cfc18a830e8f1f00940e3478d854608b23c5c413080200ac01882d68f1309841264785858a092a3c1c02508991dee01287798016001a0e5caaf0c8a072a11cc00304720c42231c46315491dce387871a8edf10ec3b6c6270ec11d9e1b0825a8ecb09cc3b146838d061a2401c47638046095a0b2c2c102ca094a3afc4550e97107c6a2843a8e932764559826514b91d1e3eb863c8e8b164c3a1c3b303c51d060138c9e86570cac188473f803610c239ec2f109ad1cee018825a8e731434233801508651cce228860a8e5b0bbc07f472b8b761312392c2a319491c8e1db82eb082d1c8651e8a3b082d1c7e17b84d68e3b042c64c471b867e093238cc45715b11c5e2c784aa8e0313ac22546ff84ea095a37ec45d08510cce1bf8294850f0a1c19982408df7145422646f9806200ac5a746f788ee1b7237ac00901f51bce077809c8de313ac26b46ed8c5e17ea375c27904ad1b6e01886da8dcb119422546e388d2112a36fc25f04591b7600784328db711a422646d388b610f2368c45d15a91b3e1998cce8d9713cc07e46c99a5e19aa251c4a308691b1e22b843c8847124428284228d87099c11646c18a2a12c422746bd8e9e161430e46bb8d1e18b430c46ad803610d2355c10b06211a8e00d82428d43041c645469f8206073c0dd4697805e107234ac5110e010ea61bc8d04829f14ec0a740df8752037a099c00f026503762be80dc8d271aac69a469186fe335a345c37919e919c635586708ce71a9c350466f8d4e1a7a336c6ab0cdd03ae10e80ea81cf0874073417f843605fa0bdc21b02f505f610d817c8cd71aa4348463d8d521a5231dc6a90d2518e63a4873a8c6f1e4c3c246358f261dca319c7930df918ae39e86e48c4f1cf436946238f121b8a307c7890da117d63da876e8be71ed439045d18f821e0a2e2c7c10ef5170e3e087628b0b1ee43d2457b8f961e622bbc7cb0d9d15863e487968abf1e542e8453d8f1e174228cc78d0ba10fde3c585d084031d141fb41fb842e07ea0fec21703f907fe10b81fe8263085c100412f844204ba04ac095026104ee358813a828308940a0412b844a04aa05dc2230175145e00d8432817b0ea405e4085843a0212270c37f1a1913760098cbc81ff089407f40f9844a03e207ec22501f9078611081e081f7089407d41df8442077a0eec22103b9078e11081e28427087c109420f843e083a26bc6b50c79133e35a863a89931ad431c44c78d5a31e20c8c2230321062e111818a831b088c0c6420d843e0832108c21f042112e635786a2896f1ac434b40e584460392253c3bd19d5127e3e0871889370fdc2e88cf70e8d11fe1fb87490e8d11f610180ce88b303b40504443899e175c26444298922107a20ac1e911a10f963ee8724871b1d6438142dd8032001a161c2d10052035208fc11f0d661abc2f385d90886198432f852b06c20f920fbc2d104910726168802904b505a66a3843a823f0914221811f0d661abc2f485d9098a0724330865f154a2a4c562833f0a2a05a40b389b104160afc16280d5142507963228a708393110c0e48a870c8a297a0e4c5e90bb213141228443023e10242008aab03920e7c14f824905ba0b0c1628458839317842ec856b0bd213140e482c3096a298450082630bc217642b586af085228e420a838d0c3e25a20e4c1c903ee0792231c641152d110e35986af0bce176422141e58d621abc0f2411f8d661abc2f385d9081e10041b1811e88b31acc35786610cbe114e19f85150415110e640866084a71ad412984430bee17cc4bb44438d6a1acc4d185f512f110ae132824c85831acc16042538d6a1acc12942c3888610ac54742c185820b0c47085f111b9110e25d84bd150910ae25b8a9e811b023415e4429885234dc51e44298ace158c51c44278bc217642b544158d6a1ac404c89b30d02258a1f2ca530c8a295a1e2c641154d0eae523807915490e3e3208aa886e71ee43d543458e1e1d32182c6430c8229a2160c6b50d660b020bac02702e90b9e3dc87ab0c550b76503864513f50b0e2f985f512350b0649288df0bee24620bac107040605d2131c107040606f2129c8ef11e217c44744249804e080c06a42338f961ea2105ccaf049d07e600f8ca883ef1a34343803883eb1a2c342803883e3069406641e58392))) (q (q (ReplayFast.packedGroup 6 0x88403584b7116901ae10f8221110e0f1c0ca83a300d622cc1ba8541013105162a0869081331aa411082250ff208542f580990bde19c43e3847f05c20ba444a871f116102663548221044a1fe410a85eb0822340430088b080d70e8c354821f0442221c1e382250ff2065404582150bd610440a28121157e01ac6808ab5116218bc174866f0fbe1f84697847f0cd60db42bf88990c9622b2035c08b157e088411287f9043e221c0b788b10c22184c04c889500d6276c01b8035114a1814448406b844a17ac2f18223038a01ac30284771972018a035c225080e1044111806b00ca0a240df41c5803e008450881e9146105be11082250ff2088c05b85ff112201ac01a89da828b087c1108887032a022c111865b0cb2226c0b781451461022e2ed83ff0972022a0e0c5190ba21472042c3ad06ea150417481c507861bbc23f81ef03d602140e0817a8c030ba44a241c58f8e19b20cac21f0442088c4278195107902de2f584110c023402045c21f044204842f18407096e02dc04581c4816f087c110868d0d0202da045c21f044219fc04588c680d30964034860d06f60732241c7cf09051fee10c821d042e1fdc02e88808fbb16b429547d18b220f0409381288bd306a42c681e282cf059c2dc820e8137026c2f4450f8a1a143c09647cf889a13a422747cb8af61c0a3c1c46b0f050cae1ce832a8f93000c68a42d385a60b2c08f44a3802a128a3e2c10b06220ddc18947bb800606ac051444587a2090c22282408f73119c21947b18016328a3cbc34d06460c32305c4690c151e2e19682408ea7190450844178216105a3a4c6750c9d1c966468c970842045411747238cea183235ac4b90cc11ace1bd82588a2f13b428b46b186fe0ddc12c456d8b1216b42b646a5836a1a762c681288d3711cc012844a891f12f464d448d891a123c28c469186ea19b2341c5bf04250aee12d8259061e0c4c1e982ed06fe0ca408f42b985720aec08f467d8e161e7232bc63f0e023402318c02d06b6096a315c4eb099100e612c83d906ee00e2241c483089917c61f185bf042108de000823704ad17b6167811e8a2f0bbc06180fa81c303842da85170a8604b22f4c59702510a1600682850481179e22e841e8bc30ad4009842706fe090a2b8c00d04e615c22ecc58f025915c611f83b7048112b62948170895312b42ef84a88abf0acc26e80130772090a2acc5bb097114ce1d9809c88c7189c3aa444782f20102222c379076110761ed81670b72084a1d8c2f30762047a204c0290811104e1128223004600342094417843e08841ce81b4882709cc031440f844a087c204c2d101991006537864114c90fb6322864114dd0f1622a85fb08760eae65a879c871f13d42644305829a10fc31587608583008420e408d85ea023214cc0ed0012116404f83bd03c1055e0ab818c84a70dbc33641f5877e12da0f9c555071206420f2c329061907362aa818c8397002c004812882e7004409b4083805e020a0b7c16f000a05ca0e1c0a3013e0bd407e4197827e04e41c08cc2831f09f41a78258807300e439140e1807203820b2c03913cd054e01c8690826700e4683412d807217b208fc039082d032e0a980ba816f1f04469408b832e2282044c753084101662fd87250c3500e602c80390f6228ca041c529089d0166041848b016e050c02c8039023e022423186b30d62179c2f085d9081e063c2f88cc313ba022c0bc8a1b02c6291c2b88aaf0aca0732045c6b50d661ac4436861110e1020e04180390395020e05b80cb02ca17a42f084a5002a0224003811f010600e4044808b04ba04b42358133089a0fb42af408b823e020c01c8ab703ea02dc02c86b50d66104c2078ac50c5e23d4045897a82cb02dc02c8039023e1ad435986b1132626643098a5102ca1824303808304ba11444958a8082cb00e402c80b70d6a1acc4c98ab70c5e2b12096cab713ba099c52840cb80b21ad435985e90bc2104c20484ab057a1ee205bc143023e17a42f385e10826103c05b812d0106006465b8015001e006c065818d095603fc0b281c300b200e44f982a514a1070e35a885d1026240c46788da82cb02dc096801508c600e40c7412d825a02da09ac5ab079e126a096c6b30d62179c2f0864d0c9e04d428940cb8106195a05bc089000e00e455780b70216079205bc0390755026645488cb032a2532036c0ed00c901665608039871e17a42f0811f0132020c25286b50d66181c2398413081e182423185d900b20a3401c87bb0ad602dc2b182b502c900e655585e90bc2047c04c8083094a176401c856b00d900e602c8aab0bd2178408f80990106129401c869d0d361ad4359860708c61ac43528413080215642b4867f132a266431086310c3e247c4c182d70196110405388cd1312085c0ff8533025901660f98304807300e402c41658d6a1ac40b28901121a1844485406d8d6a016403681c3131a0a64310891c82cb0a8c35a86b118fe01b204cc3c515561a0c2f085d90ad61ad43588641155218bc04c867d136502de554849114ed022608f81650d6a1acc0188089088e111430380b714b1059635a86b302ca181c129811e82cb047c0b28253888a02220b2c1650f2e2a9a0b2c2450112111c05bc1f504a6104c2078025052a00ac2ec8401005e084c3c5816505821d2450680b711791f064b381951169) (ReplayFast.packedGroup 6 0xe637f8275048200e411f48c7866e090a036c8c700d90c2600182b50bc2090c184832505a60a82471c2a30541236622e88d88cfb19f447188b111d701e443948e38cfa236c321807911c32e3c0818be28f4f1244002844d08a2236233ec67d11c223ac471478b8922000c196878b04860974151861b0f461e9c2bd870b0bf2321433485030ca523ae248810f00f201cc03b888f119e239446c862f11d331040858be091cb225c0a1800508a2117422685210e422b8c0858ad691c719f44708bf302161d9a470c67d180230dc00188dd952a0cb412182af05660a743cb8ccd06a6047a33ec67d10b9236600188d88cfb190c17f88df18ca19f40028003155a01cc03b8b3b16d20ad421385e104860cdc16982a11a120e6c26e82f9023d19f6248810f000a2fa446e8073089a2c342288427083e097433e48df80f2236a46ec5290219236e3218c6491b3107c3a6874f0af6161402c482190420424082810b16d919f633e86ec91af0e4c0f248d580f22ec2469cb97021622ca468c5210e41233e5a3810b16ad133e0028003099e0e3c17e827700cd130e076800519260334261820e919b117422348cb8a4a130c22748c98976316a463c5490e41174616485d0918701c457e48c18cfa2062360c00509121b0428045d1859e174245fc64118690a6614c8720917b114439084718a4211c422648bb8cca0f742ac446f88de22e6290844c916f116c0bc826500810a662ee85e5094a0a62458cc37020a2e12410c8b1104122d6267838f05fa0bec03348b3974e041c5e248b1820604045ca48af991a108a456c2170f2105be317816e915730dc0858bd891532eec0838b9e914b19145fc48a3855605fa450c0791799227e5ee8107176914ce2998626913b01c4597489b80ea2d8a2bac1790ae9067e0cf814c91332fcc0848b9e912f225c0838109178d225e5cc810b175122563218bb6912716f410748918f1209843868c9710e121ce439810502062f1a447cb0b1103042c58e41eb86ae07ac0f6487f845209a243ac1ad03bd067624b819c90e72dec0858b7290e30c5c117486d8c8631ca434c25f10cf32cc11742318d1e08c2431cbf310bb190c606485b987a190c637478986861e22414c33f0609209e1a1824c904b03b404e482196de041c5b8481f869e096a40dc315045d206613086ec8e37098438d474b88ae1d2a40bc2d105c9205612b825b06f20a5a409c43b07561bb2304c6090c351fe65ab87df8c862da23e7c6410c8a2d623e3c4570f831414337472181da001400187208f6b115c21d476f88b61dbc34147b198021d9e03c8bba8e4301b40f4c1e900cd1c162e985df09891bbe32480628d97115c0b4416f8c5205bc3d246ab82f22162353c26104ce2b82348c35703911a2e282826702f211740f784630081033e00280ce8d07116c133844687bf146c21f40cf81da324c06783df041d19be2108d450cb7146c21e46598a0a146c22a8d488c9306240c6855300cd191e2e985dd0a55189e04e80a10b2e078209cc1cf0271070e2ef858f0385028e04e86cb014517fe1dc83b70bfe10141dc83b701fa027230ec279023d09561ab8254826b085c09a423184621874304c5850e090e361c6843a8c0312940e143e187c219822ffc0a309e602722f6c3d1023d0f4e1e9825a8ba3047c1a7827b04b1161e1f084b88b030ac408f457584be01022b9c49109111506008813c89cb189c3cf449b801202e2208c02508e61132206c39d0d550226130845501110f3e19f8664878f115c12f8088875b15bc01a41358d4e04d20d1c4e703450cae085832a874f04043d842c180120b021d1c2cf04ad01b6004806c86eb00a449042938032144421942918526102c148437180221ed20abc37b02ad0ba61ec868a85cb00b43b3414f8212053a144c3d70225059e1ed816681370ef404d422387c61a0a0e6c389039907d62ca81f4812b164c04a413b8b3204ea0f7c45d084107b612c825b04e209bc2f641eb87260c9418641e9870a06320e2c4ed01f506fe1df81b98b2212da0d1c4e90861066e25e82c5041506661fe840b06c506562ba85d30ae505be1b98710829f0d64187412184360db467f41138b6212e205bc3c9093502ae3c887468133089410f88d1104a02ac491408b81161a1c33f88208117207c3468828810b19d4303406b8cea182201ac21f044206e401a8a45006a087c11081b9081a101c20883ff0c821c8201ac06b034600d2035c035043e0884035819b10fd01ae0cf803580d617ac208803509ae258a01ac22300d6218c01a89650132088444f82251036087c4618215080e178c04284b70f8100d604c806b0446218c11082251036087c461808b032a00d41b8836706da239449b892d016e196c4b1812109ca16ac11188630442227c10f88c3042a192c324895d0f82160429d86c88133022c4e3403580d606640ca80990446218c110889f044a206c10f88c3011608541008cff11da34bc08988e5006a053c0b7895c822701ac0cc81950132089440d808b016e044c27289628333087c4618221079e0f2c090865b126d0656110806b113e087c46183a7075a24b432487c08227088c4318221113e087c4618215040233fc4768d2f02de25742c0853b0226126c0f6817a82df191c3e085870cd50266112881b05ca0ba447280b712c501ae0cc85e3080e)) (q (ReplayFast.packedGroup 6 0x2bb423884630e4203b40678c5f08a212c4130881902de1e7c15f8ca7098608b41fc82a30c4d016612f8059088e15dc30787030e9a1e74117842110320c5428188b318bd0166228845d0896016462f446388821a6a0cfc06d0b022a5433e8c37000a0d5c12d825905da0b3c14f876480db01a4320867d00f230ec0848105170e141401c8775176601c40028b3300ea2d943d382a3033e319c220806d08962bbc228825f08c610820cfc03900e2190459981050326000c130868b033e2bbc19f80ed11ae189a3d3c641166614140828109007200143d38c67088201b42258aef08a2097c02647a78a0a0014130868b009a22f4577477580d219f403c864118763084002835704b6096417682cf053e2a8c3b2c79703ca047a33ec64511b6160603c806980d219f43b288ab112e050c439810f092200e40028077119e01cc44788e90f4e042c3ba8bdd088201b4225858115ad1e9e24880050072225c4748073111e01dc467814310e6043c3ba8c3d088201b4225858115c51dd6439810f00722394460841e8ecb19f448980690cfa24640a186410072001403b807311fa043c21187a70e9a15dc2bd876502162d24586877517ca1104036844b10422b6a3bac641021e050c01c800504c21a2c37688bd15b51d9608781430c8200e40028b210f9e1d94623844100da112c3ba882188a215d23b2c10f028600e400282610d161bb445e87748cfb01a43b2864511b6050c322864305fe00e4002807700e623845b48b3b021e224442d844100da112c579858188a2097c2318428899f32cc4384069904201a4267867d0c82248a267c82100d20c2e3218645185101a62c0830b115601dc46781c906ae0c2c2c08005115601dc46781c906ea0de4168840f028621cc0878003021a310c465835d0972133c034844104f2112c068811f08da23c407f44cf90e6043c0a1810d04ba23a44558491083230f431788bb15c6133c13b811f072a23c415084a9077e253c4cb8681132922ee22e84630df90c2e2c081430072190447e890f021e108c03b8755194e22ec085830b169122ee320810d14de1f3c0e4837505a20d741a7825d045a0a8c1508395035e047c17c84088b0300e4321864511b623845f18aad00ee0c5c5b481c906ea0b4419f835d069e097443887070e5201cc1818b3b071623c42c082a090431d9448f88968ecb190c32287648f1b16dc25c430b83920dd4168830b04ba1e34150477786c20d5c08645918cea22cc32785910a2519f65df810b1829110602c867508820bae45d865e84630c5411840598cea021430682fb0de100e602c867d120600e4175877710421244282891a8f17191446947778cfa0164481807905d71ddc01cc2eb007201e447e47758c8a1d463208ae68e9f190460b46c18c823082175c03905d60414200c641170d0bae32281eb8c8230ea01cc03903d6124428284230e9e1dac3a887750d82158c03c840109221414211874f0ed61d443ba86c10ac6191462541eb800a191432081eb187500e649084910a0a108c3a7876b0ea21dd4360856300f21914491803909220bac0858be50c5e1e2a175c005000629bc62382eb0c5e236457349239782042c60b4039800a000c01c49218c8a1904487810f028600140c9810d03d7308455181ea923f191448cc64111a7234c0838109179122ce33a865280b319f402c89191166208632288209167141445984911237108c3a787510ed61dd4360856312360424083891d8c8a2f2248dc4230e9e1dac24885050ea21dd436085630c8a234e5ce810b175922ce32288b30212234a48cc0590cfa01e43bbc6450c822ecc0848c3a80b3240c33e877700b223f248ac2b5128523f6322864111a32344082810b16ed23465bf81031791016648a84230e9e1dac24885050ea21dd436085630b0a1d342bd80770c8a01643d3cc4b0803042c5f4405980e6043c0a180590802042c5a48a4506122c32200c003021a10045ac8b2111fa311a02cc10f0922050c001862f122201643c587a715ce11445ac88d11641245632289138c82243a488c45d04ca07bc231c463088d243e61d810b17b51dde481867d0eee1914320890b020a243603c8c3a921701e45c347778326050c001810f021a01e4038864116660cb4280c2b50485067e2828005049a1c54311870b0eee1084228844d0a2a067c28046378c6e1cc2481c9030cfa1914483810b121319045de49078c822fda482c6411825240e33e890180f223763208c04913f01d4501467d913e19f4439864311c1227e33e807911b622c23b2cbe3020e2eda33ec8dd0cfa1d9444f890105fe042446ac8d5112d24064548079112e01dc039864312022f8a454c8db186d227e62f8079113d1d9646e8765115123de631807917c123d633a824311df194c0dfc1bf0c9d237633e88ef11ba23d403b807311ee240c17f810b111e233c51d83089207043c0a1810d1203000c48086431102299447e88ce92032ab459d8b6911fb109c15a85e10506090c19b88fb823e0b4c47cc39b054123de5ee810b10b523d646d88aa91bb050c0878193021a000c03c88dc91e30e5415b82a091df1d945dd810b10c501b6002841108e601b2034c47304fe01a23b2c079180109d603a8b4a807309d401c823f0bd61c7c03542eb8ae21d9413986af04b2090417583d90d62047a37fc6750cbd) (ReplayFast.packedGroup 6 0x854424808f012604ec429829b097221142eb85b10e7a213c4288687012b184c55e40938436085c02a8855042a0864415821d0fca015c0478849043a085c10d87e505de0864415829b027621144298681157a185c309884b10a213cc26b408f85420bd41de808f023e0ddc14240578436086410b882b07fa0f641e883dd108e212442a813b10a61a0456186250c422134378885080ab086410e821700aa015c04a83f907fa0f641e882a101261fdc092812704d9024e0058219042e010c02d805d000e046412081030236045c15e8195110a10cc3fd8093110e159c20d888282830c440a041578c221a1c55e414184ae0d8a04ac095042a015402b800b0432087410b815700461ea408c811b022e1fdc3fd888500b6017412b83750ba20a9c15b8141077e019c279888d111210bc4418611083629ea153c219042e21dc43e8879047608a44558195110d055e04a805500ae0604005810f06f617342e483f507e60fbc10c821d042e0d8c17f8105000e012c02480430ffa1fdc4018125024e0c44400880907660c6c39787310be61df4285841b100a129c2cb87ff03c608a403d82a6812b015402b818100160dec10c821d042e040c00387a900860d8c3fb839d024a0c4202bc18100160f6c02b8cd50426040c2d987a902060dec1b1839d062204940dd4057803e0f6c0c0800b06f6321c082810306c6083c16883750b7a016c068405581ca01541ed81570baa155425c865e80ab0dec02b854f031a00840a88055000d019e27c82fc80ab087410b800f001a002402a804f06d21ff404a87d10b261ffc4088539100212a411488050c2e292a02bc0e5043a085c0338057009e202c401821d042e20241b4800f05d2032600481cb0a720322174c21d042e165c2c68805101a106c27d8a7484d70ef415040678432087410b806704d61fdc021800702a2073432983bb0c9909ae03383b901930f0432a406784d6086410e82170192019c136c13b0ca9019e135806704da04ec32680b9039909b610c821d042e03261e287f680cf0854135806710820dec10c8217067a03241368281023e17b41ec835b05d21fec442888310f6321c20d89fd14aa0b1453f435b856a0a82174c1dd0d3a06f2140c2af050208fa136c35b046e047a064c37b019109ae1bd8151019306340e685dd096e1932033c84106f617341fa83f30432085c019864908c2001c0a8818d039a17742f2806700b60ba43fd8877111617dc33887c3019209ac1368245044e1afc4c586528d7f0fe41b183290ca50ba604884ae80cf0dec3248461000e05440c685dd039a086410e82170fee019c04d8653060e0ee417487811a120a82230c0e50b9e17341f9821d042e00cc0128021003e012402181cd0ffa202c401880f0bee19c43e186bf08c210e422188068c930dec324484186f610cc324c05d00c2012c324866d82a2001a222c32d088918560b080068ac30ef408f82f305ea018a29cc3b902510f16021800686d3086c10c821d042e20ac02787f685c7056c00342a98436086441e88410cfe210a040c26108aa1d7c1e28615087605a43ab8761192e1584658822f0bfa09341d283690a72020415487c30cd90aa617185f3055118563af8615078922ee1e681fe8bdb0ddc2f64321869a0c8418748b1826e04f42c981e2915f0d5c15d4567915e22c42b28567189d22c66298569189922be5e78bcd0ac62f2a455c8ab177a2eec2b18bb89157339c2b485671801224e00d824089d713ac39e4871865a08f23e3c0090f5108de164823686970d2c1c0816a811f0bd404782bc864b0acc192824300060c4211bc26f046d1eae066889301a11e9e001830e8f1716640f14237855e08da3c0c12503c11c961ce82a0841b16f4060820c85fb0bf407d471f800a0004196830f088b111418847018d9a097c39280408d5f0f64178811e8c9f16242a185ad0259181e1bb837d86fa193a2ecc4330862150c2ec446d88da1c0430346598676090230ec4570f5509ce01182728c13004c45545718056232a1bfc2fb06fe0a3227ac1cf0369130e028881489630984034440f89ea1c7a13ec3750052103c16a827d0c3908de11e8237047d0f3e28a83ce882712d421d43a389621d64387843b0986092a139c571082609cc35782af0745108e2118d4518f9147e1cb851e851721c4320878b10e2190432288d10f022f240818609186a050c32c87c7188e2b9c3e084510cea021430682fb05161e9c26b48ab8482090c13882b885ab0d7416a825a87470e8c08f489b810a223e30682fb09ad21c63c088218c8a190448647bf8cea19323d3c0050006179427c87be8f03190408582ff0c121e045eb88d311a2146c5f48bdb18fa2f9c45787568f031904082890b0e661e04320810b020a042420c87c70f8201e4038845100ea2bbc599829916c91e0632086090eeb01e462c476580f231a2399c641021201e45d9467d8ace3162304c0cf007219046248c69021601e45f3458180ee01bc58d451f86a63332063c0c70559130e12e8732896318b4314447182f2052a203c64315590ffe03c889a875b190c579419f8c862f8a0b7c7810a3d033e01c86430c8a31c2036c3ff0bc6101c1cf83ac80d332cc11640598c1208b201cc06d0cfa01a40c98039000a000c2c08c37116204240828bb1033e307c47b807500e22d8c59788cb00b2))))) (q (q (q (ReplayFast.packedGroup 6 0xcc14b412b99ca1ef40a240c787820ee42ea83c50ca9014e1d983b9125e0e841de88ff129e0f044b6861700ba21941b6821b0066160c3548403080a0fe4063881d00a6017c47382df045218f43e987d50fb2127c66c85f308fe09a418c831d055a091417f8341021e045403d893912be04ac1b1859307cb1a840ef40c78c2e160c170808701d60da436b405d8066018402e88e7103a0b7c11484df018d0f4e1de83b311fe0f044b683b9125e100c1d0852d0b9614bc298853512be252c43281270322018402e803311ce207416f822907a6253c30b80c7810e031a1e9c52f12be14d443281270b2614b4289852f0a62257c212894a878b165c2778425095e075c28943bf89ce05920b6c291052a0bcc4a1402d805a0d540b6415f87a6057a02cc2a5092a18bc02c43b18c5e1bb430d85850f350e46276808e85af10141fc82d705410df62fa87d486d334bc31e4309880a102c19e42fd8bca148426642f78702062204cc02701310536127871302990bbe2df83e309710ba61ce831284f70ac416482a084ef09dc13d811e85a7139c165c47508610b1e657824a806b00d422242c1806a1c7a15dc0350bb10ae601a86ae855300d432742a7806a17b2136c035115d089601a8560844300d4304421f806a23ea10cc0350611085601a85d0841b00d428741ed806a07b20f1c035057106c601a82d282db00d415d415f806a0ec2070c03501c1054e01a8d0e828300d40a9412d806a04b208fc035023d04be1ac83128133080c0ba816d06f6064201ac15f006901b6234842c806b01b42ed85eb006a0a7c09784cb0282291451d8a37013227e20d6c62f0d5504be2ed8225043e17ac09740c7818e03aa0afc417035900d601a85db043e08842f1815f0add06b61f6840714c902662ed85e30ac615ac04c4171995a09320b3c25f04950586234843280db176c036415f821606d204cc225043e057c04c4157862a24ea0a0c89f00ea1d4a097c0cd01a600ac2624125805e12b208dc38702330bcc14a41178a9e062a071c271063e03263d38240813714443294095865a194a049c35704b20bb412d408f85f203fa045c02702e10086010816a80cf019c5e8867d18ad019e0338c5d0ad22f4a033c5650ac62f5a02bc00700a2050202ac54f0ca1011e0d68006801701541fa83eb0436086410e804700161f8c0338057014e03b405f80c101e603d4643808b106220e402980510cba20d441688430c4a0b1c1f287af098e135c41f405780ce015c10c821b043a015400587e3008e0f6c20e808f042600841608007001e014c10c821b043a1f8c04984ed0995024e10c821b106a20ec41c8449087212a44f48a8b1506125441b408f843608642e985b30b7e16f40dd8839072a12dc154811880cf015c0c9800b008e0f6c02a83ef07d6171c10d8219035e05840d88833107a019c11180931085019e10d8219036220f40d78833043a1f8c06080f301ea081c41c84d7097220fc421861f0d1a2b0a02bc2190436087402a800b0fc6011c1ed85cf07ea0fac2e380c900ae05841068cd5041e20e405380bf0b6616fc418883d1086189407182c7106e1c9c2428635097d015e02381670432086c10e805500161f8c1ed808b19aa17c4108806700ae008442185bd107e0bd400388390c3e20bc0068ab913e20a94527408b8432086c41d821d0fc6007c0608c871072003c02984a9106a112441b843913d22a2c24a8a828017011c1ed82150116025408d8161022e026c005815703ba02fc1d9808e82370f6c66a820f01da02fc2e98743011d026e04a808b008e0f6c02a8215022e026c1d981dd03c622c42e985ed01e6084208bc047012a022c064c0ed01ee015a04ac08b008e0f6c10a81a7034a023c05f82ef012a1ea416b409b87b6023c17780bf01f6175c6518212812b011c045821507b6069c04780bf05de003c005800901f6177c2f285130191022e02383db00aa086c10e809b022e046c0e587ef011606946438c89001e0492045c08b0016002409781dd0b2616641dc86548117015410d821d008e0f6c04d811703961fbc08d87e7042a018c003837902c2083c2eb85bf0b7a034416982cb07660f0426b87f3011602543f841cb87b606a42d9858d041e04bc30a411b80aa011c1ed809b022e086c10e811b02c2001c007800902ae06a409287ee82af08442e9812e824b086c10e87e7034e04ec3f487f309521a1c3f586171579046e10d821d19aa084c11181a7035216f43fa87e90fde1fb43468119941e2a8425d8ac2822f086c10e80250042007c66a82130446069c0d485bd0fea1fa43f787ed0d1a2a4455084b51585026e02383db00aa086c10a821d0136002408c8021003e33540d4811681370ef402383db00aa08542f4809b0232007c010821b043a045e08b87ee8233018c1bc85608137086c10e83bd0bd21fbc006800b03960af40ee809b0b320bdc0d387eb0fe61fc40ab87e8822f0f6c1f783eb0b8e086c10e8cd50446064c0d387f50fd2024e34683910ce618e43f0405787b63354108802102c2175c37a8006808f086c02a8219042e20ac09d805700aa085c10d8853043220ac1d9821d0fca085414e88450126212c30b8a9b008e03dc09985ed06f9011e4f6849314f6003c2188435008e34243a2409389e602442cb84aa80af015402b821d042e086c3f282191056) (q (ReplayFast.packedGroup 6 0x11c4328057118a031c04b4057880a0ecc01b881d077224bc1e0896d077a23fc029894b00ba011c43280bb01fe03ec00f836d04361aa41d080c1017e255c48b84d500ae23b415582010a320f242bc89390396258a02bc3b300a6252c01b881d080a0ee449783c112da0ef447f859300ba011c43280bb01f603044ab84d5017e245c07f8033003e0db410d86a908060e841fc817d02fe050c08781df035206944b180570af202dc49c40bb843602b605687d701bd013e2eb803301ea05f40a18212808f164c1d98037103a0ef447f83c112da0ee44978403080a049c2a7819103be010c05d805b009e011c0e280fb11ce08ec4b1895709e608a44a78617090a300a04bc7d7042e1aa41d0840506da08041e689170a2e255c06f80ff0066025a06fc3a1019713cc4a785830289025e1d0809712c204ac0a3843902de1b9a063c21700ba164c1d98037103a014c4a583c112da0ee449784030742101447680ad01f603fc01980bb10ca0db4095809712c102ee2c981270a9e013c1f2818c815b1aa426884f301be1e4204bc543025a0aa42da85b712c6255c4b7857909aa04d2043c63311da05ec0fe810f0326077a02ec3b3006e2074029894b080614b4298853f12c2219409380cb017605740c8804f000d00de1d983bd11fe01f401b40558b46167c07581cc809325842d288c4807716942ce8096806f0ecc029894b09c60ef447f82e1043a0f044b686a9077224bc02a86d70db200ec3628d2f19e2021c024803712be15fc05e853d0c2e166c4a7859700ba255c273812d015a21942aa825312d502b608a80c680bb166c2cf80eb00b9012620183a10a5a14c429f896110ca06340728159127223141b283cb040100de02a86d905561b5c69786c50766014c4a583c112da0ee449783bd07420124091857912c606a446280ad0a9e150c432896106da00dc095c14702f902b61d98049078225b41d083bd077224bc029894b00aa1b6436286d71a5e021c0e981230af2258c0d488c50b2621d42c1894f0b82064c24f86d5114e23fc170840307f204ac1df831112ae02b40ff81fb11760f9c1e58143122e24e41d4836311ce091443f41238b26138c47f821d12da1aa429e859b01d6255c091812d09ce253c0a2c6170c79048e678854f0a9a21940a2896a81d716a42cf8097918a06a44b140498b26021c02a86d905561b5c69786c50766014c4a584e3077a23fc10e83c112da1aa41dc892f07420fe40ef80eb0a7a166c31e8617129e025c0248123025a139c4ab85a30b3e07364b0856d12c503ae2c9808703be015436c85c305560ecc029894b09c60f044b683b9125e100c1fc85790b06258c4a780970092048c075812b806600dc0c88864824717542a7854310ca258401b817d028e050c10788c481d7164c1df851312ae1064250845f055210e44b0404986ca0db41b7836b127221944b588e703e60734024866c81bf160c4a740c789c6031a043c0550766014c4a584e3077a23fc17083c112da0ee449783a1021e07440ec808712be049c432853f018f0db43cc40878dae33a469786c509c6087435485370afe142429e866b0b36157402ec56f12c5015604383b307720f0402e80531296138c1de88ff05c203ac01b88650066100c02a8190810f0ecc1dc83c100ba014c4a584e3077a23fc17080eb006e2614432405d8766014c4a584e3077a23fc17080eb006e219401980e7014e08741e0896d0d520fe42aa81f3021e07440eb812303b2049c4af85370afe01744a7808707ee33a42858419095e175c273821112ae02b446240878b3604b410884e7118a16a44ab405d8916185c20d842f164d014e1de83b311fe0f044b683a107f2031c4a785830c2e01742e580530bae13a427b8957103a0b8404383690dae039c05380ad025623144b1821103a6037a095c0a7015a23140d4821081bf255c4a784851661014e1d9805d07a6258406385cb00a614b41e0896d077a23fc4a7861703b616d42d685b712ae258c4b784850cfe31a202ec3b3078225b41de88ff018e253c30b8583077224bc1d080df05be255c274812b025a076c2c9803300ba257c43280bd06da045445187d282570e842a985510a9621944b5895f06da0454349812b1a5e09a418e41db87660f044b683bd11fe253c30b83b9125e100c202812d03b607642c980ff0322257c40e8865010e045458142df81be0ecc1e0896d077a23fc063894f0c2e160c35483a109a6014c16f863d09a61f543eb86c50f22168c2d485a70b3e2584462896f12c615142c681a9025a17c427b80a7103a0b8404380e685bf0ecc2018405043a086c40e886509ee03fc2a981d70321037e1d983c1018e253c1de80df07660f044b683bd11fe031c4a786170b060e8431e42ad8cfe258a06fc59b12da160c3548d2f01be258c2d985af118a255c10b84d307ed037e4b686a90b061f5c06f896f0f9a1f6c697859b11fe185c33f8abd07ee134c4ab85bd0e3a231206fc5d50b36175c2e981530b7e255c46284d31159031e06380de84d30dbc3de86710bde100c20282270452239c14b806110ca045413440df89de165c1de83b311fe0f044b683b9125e04b429685530aa2152c2a2886512d6257c4b0836d022a15fc09580df044e08a4473826919d2142c284841909f612bc4b181d30add09a620184050f7a1ba4338817f0bde) (ReplayFast.packedGroup 6 0x1a8a1a4c0010575013e17d804f0de2112a1a2c4a10e7d0d063ca82e2864b11a444d4321800610ca111c22302590c7624b841e863319045e742fd86260ebc18742e9868a179a171c2650bf50af612f822e84df0f641e883fd07f20af4150422184de09c411082df866e047a0a5c44702f2114437d814a85b302ec288809b020a0cbc644804b0a8108c645982310f7d0b56197831085a7128400a80a085932c943208b28855b01e403b8af881e7047c0d8801f01e61eaa155c641165d0aa61648393023d0a9e29385af1a210a3664284910d7902ee19780ba8503190459e41c58a92071213bc2b705ad09a6021837b198505362a2852a816b0ff413440b384ee1d8a058c0b1029a02d418240b181621d84059843e816332c4058824e84eb09d45dd418984a60622134c2f90f55099e23388b884a70e143594251871e18ac225424780ee313211dc0030a6508a600280ed02ea0f54066421d834207b210bc13d01d2040c25341a58922321420f850308a20692089c6750dfe19941ee8112842b00c4007878308d6030610980c10895084e0d186e4814f009c053416d870e05b204cc1070131031608480c48177144405d421182120d2a090c1030241058600881608403042c17441ff820a0c8204dc32f013507f6006828083f70e4c192412f821204ba0f0c6750c9a0eec45941df8cca16dc33040ab88b6099405586d283b7001400180f881f710c407d80850cea175c447412d8cce198432381350b72151c09641d98c822fb20ebc29705220de439d41d38b6a04b429084c483a30cd408f41cd8aaa19920e5cafb00522c520e2c58b0b5a04b20d2c7bf0d760212062c02f06b2031409741a186ba0d3c08f418d86460ca408f417f8012323a0bec641174905ee191834d061d05d600f80ed0f5505ce3aa8ca70e9a1c3c1268793045d05be01880cf000d05ae1c2818882cb00c412b4161839e02720aec4bd0f0a0b1438883730c5103e623480f882b3190458e41538c822c820a8c64117f5051e1ed811e828b22945f7413f8b2a12da09ac5d70bca14aa098c26110cd04ae00085af0b660352093c675010a183417d828c82370cec4a180b70236194a091c6650cc20f5c3c64121839e05ca08ec01b02c103f6232812c81f710cc04284f1041903e6226844b05a60302010c181004100de01b8263076604a2016c109005903c60138c9881d70cbc18740e580520b52071c3d107b606d206fc105006903762af862681b70d5c33240d981fa177c0f040cb82ea05ac2918190818f0d2407140c5889e199c2dd83d70971030e1d782a6818316d415d40bf801e104437b81a10d36150c2c785b505a604b205ec4a3025902ee329865500320a4c082813d06220c3c09f8389076a1e2c684803b008d01ee03d824a816f005c32c40af870a0a52056c45b071a1b0a055c76d0081029e06c839101a9025e04b84550e31025e3688bd4809306dc02481ba81231f2c2fe408788ba099c49f407b815e00fa02ec3550e75016e1bc811e80af0ebc1e880da80ab008c10a40538c82247201ac0351995013e17d86030c7d012e1c48555198501261ea8212808f012c664403b82a20b8a01bc7c90d41002e1e083b9077a0ecc497896d11fe014c4a58037103a011c4af80490016185c4a7859709e6031436e84ae80170ecc1dc892f078225b41de88ff00a6252c01b881d008e257c024857f0a6e1aa41d0840507f202f43e987d70fb234bc24f803b0b2e13cc06280fb0016013c4ab84d50f22166c2d480eb118a077c1d3820e809f145c0608917118a0f3416c847f02420dac432805b11cd002e019821704360fcc1fa800b118a219449c80bf00b6245c473824710fd00ee4b6895f017a1f542fa87d30b8a1f5c47f894b009215fc29b86a9129e136c20d84990a16141c087811510ca00ec3c8842d14f500ee2ad89630b1a077c075803b12ae2584276854902c9012603d8091129e185c06e837d0179011e1d98037103a014c4a583bd11fe0f044b683a10b26017402483f505b2245c0238091129e185c26d804f118a01542cd85a90b4a16ac4ab896112de13b406182fd02a501562c186a90155013e1d98053129600dc40e80470122253c26d83c112da0ef447f86170b06074c02482d9122e0fd402e86a907420fe404b80bf0f2208442f887d70b6625bc156863a808f0ecc1de88ff00920b6448b83f107ea017401b881d00a6252c1e0896d0d5210141fc80470a2e21944ab84d500aa015c46280bf01f603e4279804f129e0aac12840578766164c01b881d077a23fc02482d9122e145c4ab805500a6252c26a83f500ba0f044b686a90742015c4b08543015a04b415485b712c625bc2bc867f0d91015e1d98593006e20741de88ff00920b6448b851712ae0154023886507e20fa402e83c112da0e842028147010e1f5c065814701f603fc05380330262047409540498b260ecc01b881d080a015c2cd80b700aa255c27681c5025a03042a18048816f015c1d981d3012e23142d285a10399025e1d98037103a02440e9859b077a0fe4108845901e203040ed89570a86168c4b0405780ba0ecc01b881d00a6252c1e0896d0d520ef447f83a100ae01ec0e98091129e160c30b84db012e1dc43c8849d00f2290204bc94f0c2e160c3a3405780ba164c1d98037103a014c4a583bd11fe0f044b683b9125e))) (q (ReplayFast.packedGroup 6 0xcfc10043738bae18021aec073161d0d3e0398b108693130437240bd841a02f218cc0771695011e19a8046807b05e401e42fd80f20bf20d1cc9301da068c1ae42fd986e04245d842f784ba0bae391840f00d50b8e1a184ce84f309e43e042a980f2313214fc07116450a5e23b800f01f509e6228872284b71a940de425980e62bea058c51b0161095633a86ff08a619820f2c07900ea230a01bc02702fe00da0d0c51b0609067e22d82e2827b0414049412f867e0ee205dc6c71a8a0e1203dc25f0f6a115c03d4093803e1de201dc0bb0075024622e88c10df9019622b87b50e021d5a02fc065012204bc0cf805300ab0d5c02f802304b6015414f81e480bf0d5c0008005012609640d08387052d00061ab826d061e0f34000864b086610d427785510901014601480e506ea07241688361016a1eac40a805100be03b407a8861069e1c5c190412f827a04ba029c053077504be0488065025e0dac1ab81f280bb00c41ba82d1018220541fe8405016a0bcc02e839f054107ce33a81a0833f0244032812f027b19140cf412f86d603ae018834903b609b204bc02919310246075831901d6019409e843706fa014c145835704da0c3c18982fd00460f3418a83970cd20e0c154811f04aa097413c822f012e0244097413d80ca03ac175828b006209b4029411780520b3437540eb80ca04941dd869107ad029620482d106ea0be4261800680cb01945e08641177e0196052805300c902e6106864c814b07cc0528117001e01940758125025e242413080bb017204f4320891f17ae2f9c5f4851b00b208a404d8b0d08a22d240ffc3210a1a1c8209ec261001e321c3208bd717ce2fa45a4862f02b902ee00781ff020a0a4c05d813d074e011c02241f3814a030408bc06501d602940928291022e0df409781f306e50bae3208bd683e709843208bd708b62f9c1148be8825f19045f24117824a0df408b803b025e0ea4228837304c2190448f8be716ee111c307879d0dda2fa2097c2610c822f9c5f48059161a005464780771691045e0928ad904be06545f2856315b2031401d8b9b16ea05e442b81f305ee045c3294065877603ac0528bbb025e019211dc33f076901960928bdd17a609845ef82eb17c2003c5e982610c5e0164114815d161611445a3849b191203b41908293003e08ec03242eb95ae116c5f08229896a204a097c0a501d62eec09280c501822f7414886a700762f845cc80c115ae2dcc0bc8bdd17be18bc02c8b0b002a1ce40c58859071e1324250843081d704bc075805282ff040416e41738d2a14440f0813f0f7d03ae09280a5025e0efc05f80eb121219045eb8be916ee2e7425a83df0eae01cc3668b0d002a03ec22884770aea2b6a097c3bb014a02fc5dd8125077e2f4c5b980eb17322f8425a812f000603ec228847708762b5c3ab825f0d9a111a097c3bf16e62f8425a807300ee2c2c5a38015191203ec56b845104be10ec3b6844681d704bc1ac8216817f02fc23483a0814b08a4029822906320bac1148195024a2424320828b17ca09840bf8bd708aa05cc210850516ee03ac19f8359014a146c5ce417f97ca0984145817f09fe2f9c2488c8512761d3418a870f0e360c3a0bfc28b17ca09845f38be517d218bc03b805916922c34015817f04a20a4447942eb84520bac18c40838cea020a175c229078a014a041c0830a520baa1e2c909024a190433a8be7034a08c43ac870f05460f145ce83d304ba097c3068adb08a211cc32d8bd687a7092c12682bf067e048c1504229979a04941148bbb17ba2f7c1e98bd301022f821e9c3d315ae0f545f043d780ee2d1a1eac03904c201643c78b0a87a7098422e86fd0e9a15ec3768be0845304945dd83bb07a62f4c5ef849105fe19d411881a505460a945858be1078a12d411983d50e960afc16288cf15ae08a415043d5892212d4119874b058a2b5c6448b4687a70eec5ef80390cea0694387846315ae097c126833f079b048c18943cb88ae1c02040c26101010f1609783590245020622a84b50876020435b8756878301cc58440c58a5203121d1c011191d0a3625a875e834b1d343d181a4846312441188503051a34a434783150e9108ce11983a2877f0a4c23b803a877b00ec1d382d887772f8c3218bc687730c5409843b5862a21a21a4c35700621edc0498215052e1ac41c381230619036e33a8357005a036c0ef8135029a226a0d0c6610cca077c2c382e504b604d40a68348831f19d401886db076a11b40c7852504f2068410681e0876b00c4371816509d6182a0d0c1a1023e0f8439d43b3831a0c42092c12517b1018619d8943052601840e640c1801e11ac01280c08157146c05543a980060014060c0c108990e8633a81270c1a0fec1bc81df0d69085e33a8122827b1444197813c839b006c28882170d59026e25e82c5058d00ee0828019013603ac1978511027a00ec02541258c822f6a017c529005e04940e68482871b0c5428188b2871311bc2c8438588ae1082055c17901550cc6198828486fb24245dd41e9873a04ba0a5c24d0e2a183c311814a80cb07a4032423b8a9e152c03241dd804e0ecc0038741047607721b9c64115b50dbe657824c86db158c2b48bc686d7014c5e34369851600e40678c3e83730ed40dc435d819a16f4262434f800610c21a5c02708f907d60fa84b70776) (q (ReplayFast.packedGroup 6 0x205c00e82d102a600a416688150ae20394220820f0585007640b812b0132054c00e804f012e2fd461c8b7d15ca31045d58c450d1601cc1824097809e04ac04c864500db05bc631404f805204ac04c801d014a0b440b2815303ae0bcc15081b3102e03942b884b90312013c0368097175230f46218b7b187e2b8c317817910de1a24435409780da04ac1f4806d022204ac04c801d05a205940a9881704ba190461d8c47175a2b9c624868b00b230c404b8b2080db04ac04c81b507cd00760958099191e15c4168815304fa09ac478856b003a162c2c4806c825704ac0cd82d1005207241ba881f06a202d408f839306220edc150412b86aa072204cc099022e0f1402f4099822e0b2c08b8383022e02644308265025603fc1ba825d0282190c6198c37187a30fc25a876f00b22b8c3e38b1c8257218462e8c65176e12d407f837518de31c412e876f00b22bcc3e38b3a822f0c640ce86450c82205c5d688610a3630ec03c84b500be0fbc07fc37505a200a413e811704fe09ac478812b01fe15aa04cc2d1005207dc1018705019a13b426285d50b5e16d409480ed01310e0e5c7864316f50d3e13f8c3c801303b400486ee80c703b400480628683190c5f943198c8a0f02182cc2f012e2c7a177c51b08e10ba632282cb90da3102153c19d037b30cc3218c5c833b191445f416b987a30ac61f819d163903fe2ef870501fe03420a0c895175104ce0de8133036d04460a08c010ece05046008319073e09940a0810b180200ac08881c7069d04460a0839f04ca30040b5802b0222063400e416b8056042c64c834e82830fcc17382cb073e0a9c1ce810b04ca00ac0b588dd0c8205020c6c39d02160c4410087c506a606320a0c10b174205040e3838e82832de45fd8505073a042c56f8911181e0c440a082008597099416582e78c822d3403b8c0485970e7c320802b021632641f842a783b20994018839f021609b20c6c329031a06c4158872484cb000417442638bae083a12ac16f1801093e00a803101f23264168881501fa0ea413d82b119a61eea0f0c4a30f7e078425b40a78406029a124c5af0ad504a609481bc81fb10cc3dc84a30ae203f2108c2a70491082e1ce82d482831f141a9832903621c940a082ea83370b44100840d0e4a0d440a0837482a3128416540a7804e0b4405382568003066c00081510516082c08587b0841700041ea815182a2300400084b5181212443a58add069e322418c415182a20e7c00083f304020cfc105864117423014608851b07be0c143ad81e70ed61eb42ab8572841712d446e4151873e0d64100815083e7093c12a82e70e210006000819b920a302a000c33d00020d040c7c10b02a3017c03c8210800300040a88bf880030cf40008bf318020c6460083e50d222fac0fc8add04020cfc604818f180e18bc131418f896a063c28a81130f5a0bbc37f418f84020cfc105836f057e0974132872505d6301a011c073180100061df851b120e000401188dd0c8201e45f68b4d00be0e0c0cd4023877e241c28d81f911ba12d43208c7d15be1d74370807900be0e74100833f07e211c4182818f16f10006483843700460d5c0f98000877f0efc483835904020fce480805e87e30e3c602426388b6098a1f7c029014a07240f3882884d70b4413e839504d606ea1edc5dd0baa15aa05cc67701710f561458862877f19045d0439f90c60d2e32289068047008c136433d8c860cf21a0cbf70c822fca19ec64518190b9e34c82e685d32ffc3208bfc85bb0cfc174421191ba3002065c10b029e0d64013820304220cbc06542a78e5a0d2a131c3410855094602580e882d7098c10182a702d506d6322816e82530e5409481b682df2174043c1b502de021c1ed8643075a0f5c638825f034a020c3878827176d05be0b781b5817e021a0b7c08700ee190c614864316d21be41ed83d707ca05bc168827d11e20e540f08675003a0a8441181be82d715ac2c681b4810f021c03b80730c862da459d80bd8ae20d1439c80bc810f0bfc42d808707de190c1eb8c73012231c2043c3d507de00c417f83db0c86021c128885b00ee31c45b4805106ea0b441cf82dd02d6207c40a8b8f176e31cc202831702f218bc19e885e810f190c1f7803105fe216c03c807300be31c459d83d70922058c1df808687df0f6c1d642dd82060b721cfc03106ea0b443188815080a0bcc17c82a10812080c1cf43ed872a0a821f2c07900bd054e0a983e503d707ac61b43b9877230aa1f5c641188d0fa63208b7e82a703041f4815307ca0a2c1dc4153804a071c1f483e500e6054a12cc07704b10fa61f28c2b07ca00940398b1d06d2071a1f3c64511b50f9632288db07b703041ed43e18c862cea1edc645004a0f5c06781c70c860f660398b3a87af190c3228c5287ab190c61443d380e62c5a1e2c07911510f063208c4a877f0c5c5c743bb8c8a0ee63208c30876b01e41e0438f80e62c4a166c02b059a02d40b242e985d210aa06ec00d056a03b406e4349802614021a2c02b0691094e1298cc280df01bc599424188ca0d1208cc2410232090a11dc40d04760802195c39d06561eb40fd86a4831f079c13440b585da02d205fc18f017d07360e689428273040c09c41f58b2a07d2030c061016d0ab603982ac84d3040c27a415b82b609a2010c10100410b5608282d48707) (ReplayFast.packedGroup 6 0x9c00681ab06920cdc2f081cd00f20daa013c00d004e06ae03b80b2804f046c0098349048a109c199813705f2137400b8337056a189c0d580a1034e0bb41fe800d004e034c0cc855909ce13142da8666837b01cc0d941bb801a01cc01041b983be08320a6c07716bd046e04a80ef801a02e204ac0730366025206fc0711665025604a800d00e602e204ac00d0041009e01386b88037004c077400d865a003400d800311e9006e06f832d19960c441cb8393023e181c33d81b901290036196840d06920b04006801b02360a2c18883970726053c0bd811f055e21c405a810082370cb41a4840d02362274092411b865a0d24206811980e60532006c32d001a07f408d82430566147c08f401b865a091400d840d06920ed414f81248037006c351889302320e1c477418187c6035406684ed0e5505fe0ff81fb028f0e7410087c5028d05ae1ce810b0375053603c8b0a826b04d40a682ba82b31904627411b863e0a1206fc2af050621c205bc01303c6014408f406187320c4a01acbb716d21a845f1402182b22c8200bc01701be008400c820e8043005c06f8915023605fc01a8331002e006419d8943016e23d4477825d10b619a416581bd00c211543fc85fd00421e743cf81410e1632c4126834302d505fe1b4877a82db0da4647411b848a046a01ac035051609143bd811a826f0abc11f82ed054100d61458017006a005c0ce86410c8a0cec48a8943016e02bc47a8b210546097424b8c4708aa0ec418c410183ca0ab40924021803e04040c08137044a0d7c010411b867602dc4a1801711ea046c0b681be82d705ac619417380e62caa09fc073189903be0f1823e80c30184247403b840a09a200cc03b003202e61f381ea80c332ac3c240198526114401d806102e603bc42d82cb003202e41d38141027e190c3c48cab041104fe34a848b0526114401d8c43186607d4039836d008e2c7205cc17305261a5427785110902154405c8653067204fa00cc03b0032043c043807702fe2d5a077c03b02e60a4c228864106321914623826101de067411480ae81df190401d81730c8a311c1308c4900b201e459080ef00a508262098c5c83eb12d421d8769091105fe647808711d502be320864518910086104802080c309140bf806103ea02ba0e6c427056a0a0c10f417f81ee07340bf82d90c820d020bfc02702fd073607b8c0d077a0d2a057c943016e073417980ae842b0e6c08f41f58a220a4c05b8695067618140fa86508013007c00440fd802a03f2107c3d7077102e62ea80b883ff042c1954063803e018a043c227010d073619d81cc8273004409c41f797d6007600e802c83bb1a840ee4117852607fa07bc0f705ce2d2a07bc11101ee00045fe811705aa0e7413a41958ba60dca07bc34b02220b541ce8075121103be00c8697008f011c0b14093872a09da016c12b012600b41ab83ff04022d1a075c0f702c100b6075802d051604ac1ab831300f20e7402f40eb8126036e3208b64805b00b406d824716b5036e01680930c822d72049c12b06ae080407740558c822bba016c02d086e04ac06d805480cf1904566402d805a019c5af864116c1019e01680eb16ba19045ad4031857e1c92016c031088604ac0fb8c57012600b41ab8baf0446080402f819500ce10520fbc03102560d5c100805f03af19043ba4031806204ac136810b01dd03ae075812a836b0fa45bd41b38c8a0f820c4c07718c904ae0958189016506a618c8c40831301dc0c4419b88a203ea0c4c12b03d505963a88ae28257029c03b83e681ff19141d640ef80ea017a074c64315fd039603c8b64808f004428882930f66011c09c40b396b219045ab40a78c8a1f7a049c8c916bd017625a8c4a80a303bc313401d8d22024c00e805106d2029c0c9805d01d230aa02ec1db00b9029e049805105a2045c0a9816504ba00741b4805f014e30ac6208c37187e076c1278c3d00b22202053c09300a2013e321804e80a3024c02880a7186630ac61b8c41096a0dd461f84910e960a341a78ae2814f024c46f8643012603fc05340518166064c00e81c900a205cc3bb40b38256024c05382d1003a017c07286431866310461b889710e612d40398b1d11e209f4059885b0ede2b8a095c093014e007407f8193102e01440b9810c81ff024c6218c6505a20074014805f11c20c5c072881f03920dd419f825d045e01cc3838b3b0e5223c4181811f071609ea074c16f019e3132049c691003a024c074801d005208540ed82d106ea017440a82f905e610240d782a081d31a440ce882104ca191432082d1003a312c02f8c3b11a2234c25a8073164223c4072827d0166311c3b78ae681270a2c1dd404f98ca05bc621401d809e0074014804503920dd4049826f102e023e16880290f560e4404782630585029603c8c4e809f00a4136801d00520294168816301d2059412e8117009e04ac61b8b1d188230f402c8c3e81d30294053801d0052058c430837501d230fc12e80ff186e2c746208059187903a6052801d0052058c074412b82de236a08bc25517e503a632183d918c9029e0008bfc814b007408b83a30c8a0292027c5710ef60e8c168804f014e00a4135827d08de15ac0d981a904a6162415083b701d102963208b2100e630ea04cc2070ad5025e3828248809f00a406a80cd0722095a00ec12b0132)))) (q (q (ReplayFast.packedGroup 6 0x2e2052c079123d028604f801d000a000c17283610536231c0f6409f8016027c32286411759027e0058140813b0acc1f6404780160a9a01cc2b30439002e01c804700161cca01cc039044e031a023c10900160bfc46a4039831e0034005809f021205f4005809f02120bfc5d1800d1131002e052809d013e002c00680b30432011a005c0a5013e088c052809d020a04240858005022200e400580e300ea2d8c0758aed014211ec23b86750b220c8c194830701e606c40c086608143027408280a50212042c0508299113903ae04e80e318ae002c12f80eb08a2115c0508c4c81d702740828b8518ae111c30786cd0e2a1d5c12681bb0879028600180fa8017027407180a518ae317c631807516c601c45978c65020a2e1408580050006318431780d315da22d407680eb057e0a6c3d288250142189c386800b09161e84342861881a7034c34140eb8212042c00280ed02ea03341a981810259038e03c80a48073029403c8105013a044404f8109000a000c6308b8518c600e4626821303b6030413384c918be0a440c586a7035a2bb2059c09d07fe029604e809f02162efc006805e813b190404f809d0216088c5e0409d851619040d380e300e203ac32080e3014a04140848005000604845c38c6b166602cc633807516ca045c62c82130139045e28d80ab15de045c228843d07562062059c641020a2e1c0528005000603e407d829718b21144059412180f2038a075c6410eca038e00680c78216017a052c641001a042c02f828b0149027e00e832d018d02660b78c14812b190460e4093876e0ebc16b404b80e60822024c3491852190c1968c14808f01c458b4045865e0944329404385d206a201dc85b012a0faa008c0110a22040c0088c99027200ec0aa8046807704e43d983810022040c64c81cf04d206dc1ca839b07b6047c04f82b1094207140b0828902b6199a008c045027200ec04c839b072a04840e7801100861bcc0e84043808a04e401d809907360e5409082b103a100ee0218045027200ec0e780110206070c0ca82288087011409081031912071c3e3809300860e6c19a811f056203aa022c103008a012464481c70442061404982150085012601d81cf0022040c0258195009215ac1ed81c3032d026634f82690b120262025c103074600ec022804b02d6038c0e7801102c60f6c0cb87dd0b1215ac2d8866282c7040c1d1803b008a058c15882b7009605ac07181cf0d3e06dc1cd8207023e061c29584b90cc5058e01d81cf0022040c1b8823d094a17742c78196808b073c0088103003a218411b82b50442028a01dc045007604840b182b1056e07420b1c13906e208f42c784a4808b00ec0e78103030601141ca811f013e0ac411e84a50b16058c0aa81b6808b040c1348155008900ee1cd803a842b0ac410a423d82c213cc1b842298ad6012204fc1cf0022027c17a83708087073c00881030d3e09a42d9856b0bba16242c58139013e0554021819682d7073c1ce816b04d216cc2b585890b161ecc1b883270562051a112c0770411088e03c82088443040c0b08043038d038e0e7810301c60d8c1bd8377024108263608c1e80c30d4c03042058cea19941ee86fe8193032460f41fd80ee07c20afc30b182903262488c2480c70dec1bc8062805b00b40fe80c7818e0d5c18780c9061a000c002815f048507f6196802c83eb09c4358823c83e32d3c3208b5080c3042c030401b80261b3c110801a83d701fc07341e583ba10640d381e500ee01d46338c6518d6049413086450f0a30ec3868c97103610320f2c1dd0832069c0068b6516d62da403c864500be07545ac406f80ee01ba0f1c26104be2bd20eec00d017d0756206812f04010736575801915a100261478008837f0afc00f41bd86161d3c60a41bb8cea0f3a06fc64101bd06ae03b8c5e834f00345fd81a3803204420cfc7cf0ff1019e0338aca82db190457b41379682190459c411d85022cd208dcb930c822e3207ecb370c822cfa077cb910c822e2a070c4770e4503760008bf08187190459640b38cb61d5c32086cd0aea2bba053cc2d051630fa04ac64510b5009e3228643171d005e0398b00801b03bc00b800d004e025400980c3050e0fe41fe82b500ee01e4029821f014d009e00b800d004e06ec00980c3050e0fe41a480dd00ee01e4070816d016503865e181cd16a50376120811d0c960c9204ec57101b9005e03b811b01c2003401381530026005c12282b50692109c07e833305f204dc04e8d090056029a08dc1bd01c103f600982b50692109c19b833305f2189a070c1bb002600340138153048a01dc03c80e1056a0d242f084270f9e014c19b83330056323c0d882f903e21bca070c01316ae05b42b8820f0482037610680fc804f009c07740d389ca067a061c013050e078c00d824305060b7a00fc01f034502de19f81de804f009c05b8077014d02de08d842706920cdc2f08017048a03740d8835b01a602dc14a80c3042d02de0d8835b056a004c1fe82f90de602dc05081d5034e06aa069c11b0bc20d2419b81b106b6034c0e68057042d034e00b8349066e03742f081b106b6109c00982b5001a091419983fd05f21bcc05b81d503ba069c169819901a6038439586668357129427380d2804f046c00b8349066e009c06e800d035503760fe85e1056a087c06e40278236) (q (ReplayFast.packedGroup 6 0x1bc061864100e63162037c17318ad01b6038805e80972bc40538b38809304f40034039863614243be8730805300140068079005100b617b87248053075402f402780ea039200dc0a703122da200bc0730041004e0368c4080132b6c3208ad6800f0024003840080170d3433c80c680132e14003c11b0012190400584b5000a001c00681111712004c5c0801b159e009c2288723010a0974316815d1686029c00b4027801612d40038b8900262e0421d8759034a03ba00dc25f0f6a1b2c3ab8503192e206c4594013800a0034088800b000e2e2425a8245052e2b3c1d0825f08a210ec3ab8761192e32c436f80790496009c1518b73057e1c945bd400b8016001c002800d02222e245c180870cea118c05f8b7b17162b3c5c080c7034a097c3b9400b8c820026002800d00f201dc039805f168a2c140c6802716fd001e002800d022209840038867062a009c0da840d0012242c5bb40098c822dcc03c8b84800f046c002800d02220984003822f004e06d419f80a10e0615ec077862f0bf219a40914007867e0c54180809f03690016002801d000e001411b800b04e6006c15a80130692037405185ff1286002200dc005001609cc003810105a203741ba8235054207241e88361011d002e003800504e217841ba8100801303643134007800a0024003801b059e23e2003c00b000a00240148237005a01bc321817f000d00b6039807715fe00b432181ca8017001400481f5000a00240148237001600e4167811f03f6001c024864300dd0126039807701d100e604e88f9023d00a611b802905a202740fa821e8013001400480290071002600282b5046e0acc025806f00120122037c06f16c9012e0398077005a2bfc024c643000f160412c8b54800b001c10481fd041200140af8223177e309c25a840d06520e743cb804b009207dc06781b115c21c9415184e1015a0bac611404b9832012c58b80050412032461384b50e962b8405381fc800b001c1048005012a02640788079177d03c6104807703e201cc0c68b16800b0254113800501e2012c58b40f18412004c02d81fc812b025460d40038006071a076c00304b5022e001808a81d7000c64c40e3800604ca070c00307650376001886081ab000c09440d3800605ea067c00303f1033600183a2818f000c1e640bd800603c2017c003005d02d6001877a8167000c2a040a780063222052c003190d02860018312813f000c187404780060c42003c641000e011a005c0030d71001e104800b00f2001c5e04039855e00e204dc4df03d500860d98020810303fc0b24063802a054202ec00d06f9016e0018c8e808f012c58c400b8616305a003c077031a07c2002c005000e0764001802b001607ec1968ccb10e20c440a7840d07a202d402d4007800a0764003800b8c82191460b40078056000c14e8239000d00260a381fe800b08940f8400380061914004400380120a2c005820f00c6002c0de800300ba02ca001c0050102000c07c804680bb026c05080810012027c005851b0c820594052825f067e01741b7409b800a020400180f90136002c06e40a18102000c23b80fa8103002c040803a8137018c005800d0e9e0022040c06301020024005874e81030204004800d0016241a040c0090516002c1078261013e0024040800b003219045bf80ab02ca002c004809f0a361904625809b0f9e10dc00180b9096a01cc16381bf0041020600582a7001a0024145800b0102068c5f7408180160024145820f04c2002400586410172312c62481e500b202f401040098012040c005805300f202ca004c063001600240698c15001a2fca004c081001602846198b7b06d20022050c08100160a9c01380cf00110206005809f0286043405080c701a62fcc5bd800b001231040538c3d010230da053c00b0012310420c8675014e30dc06681a5096a0cfc1198123057e0382066c00b0012310421b8005186e020425a8c3d00ca2b8c07182bf058a03845ab839b035e033406a80f50e0a15640e986fe81c712d40f940e18012106400582a1054608c405340d3804e002c04f80a1018e0d0c06980091122133c20c825d04be00ec07f872300d611ec23c85910612135a069c0a10679031e03180e28143018c00680e280c700740028003046e00e41218337046e0872024c20900920f4a00fc10f02210026113809f0016000c00e80a1182a30ac6208c3f003e03846198009187a0a5c07d8ae308a230dc12f84470eda031a004c227003a027c0a1800b03320cfc60a810f021a064c2f782610c5e12c4069815d054a2b8c467888100c60022070c227003a027c0a1800b021e30fc00f81991882001400180f904ce030432b803b03162b8c14886a70359007e005810f013e050c0868227003a305462080a5007618bc1308003186e0164440801f103217e4228866908620c840ef84a10419007e0058c37021e027c0a1810d0326089c00e8c1500061e743cf860f00ee32c446787a5017a0afc619801f116e2b8a063c00b1882076c6198003096a066c21d40a1844e0074050830a814b076c04f8143000619d40ef81350cc90286005820f013e0d0c267825f04ba2244005803b01c203fa04fc0a5013e041c06380a1001a1ec2050c0a1014a038e005815e818f029404f8107044e017c46f80a5013e041c11382fd00bd029605280b38016) (ReplayFast.packedGroup 6 0x2c0378005001a000412f801f0032008c02f802511ae027c0508323072e0a7408f802d006201e4155403187ca2cca016c01500a100960028019000e0034000825f003e017c011833f049a1c5438680790c1e188c64b8025008e0e4c14e802d0c820d641778bb2805b2cbc05e80151762189c06b803c804b0c5402b8329064608ac0d888e2803f007c0024023800a0034000825f00e2017c00fc39d081a08043cb831506520cfc0d8824d0e4a1c341518c970455002e00f800300162c94626818d1141002e0018641189e002c59440098006002406780a70592007e001801f0c8201cc627401f800604fa004c0050006002400f806f0022008c1ce80cb081a08040178329067e05b432080ed096a2b4c0f381a08047001400683e4803f002c008c05515d9002e002800d031a0f92004c10f003207343208ae88007002c0088009000a00340018265000a003400f40038012008c0378033008200b40128003006101060168005081a080418a833f0262118c3208c66805b00b42828073004a000c002800d01fa118c2488079023a017c1308157081900ce0378033004a000c08c8025000600142068201062a0cfc098807308c60472019c02500062cbc002800d08c6317c6308261054a01a4038833f0402017a016c0b5000d008e0048023014e00b401981e9000a003402f803f80f22272019c1e9006500b60048023014e00b40198023014e0014024840d040214143208315067e0224433825d007e009c13c8c66807f19040398137160e03f428d84228067001400683e50063037c092402d8012008c0538005001a00c4597806d000a0e7420682010f2e0c5419f83290262219c0d8802d18bd00c60048023014e0014006802900f2017c2068201062a0cfc433825d00e6080419f800500962cd425a82eb006207ca011c023000a0034019803987fe017a019c023000a09141ce840d04021e5c18a8093067e04c4433825d006600e45b34033835608041ce87970071008e002800d048a1904011805f073a10341008797062a024c19f813110ce09740198b6b007301ac17582b90e4900ce00280b100ee009e0f48bb280471904013400980461904577800900ee019a004c0230c822bbc0398ac900f20634004402380462bb40178079001100be0c68073158d008e033807715d9004600580110101005e33a8c41196a31f420980790a2a11445e381130cca1bfc10280850e460de425c85bf05f6038a008c0b9002e004200fc0b50221005e05c80a7002d007603b8b56802301dc0cf400b803e008c039802f000a097c005801d007201bc20c800d0c821914057849100f2017c0088b7f0a0a01dc49d819f062a00ac1c48319012200ea017c00b0041008e01c806f000a003407b800b003a191408880cd06b9007e05c800b803a0014006801f11ba008c00f8005003a00cc0068245007e1c2c320842103de11440058c668047007401c806f0066140c2828007065e1954062813b0089007e00e801f0a0a001c002800d00f2082c02f401f800a0074019800d048a007c01f870b0c82108464281ef18ea1144005401f800a003400f800700f2082c02e401d808202e401c802300820074026803900de008c04380050066106461f8083092200ec16e802e803b0104002802304be00743a687550e1e329c0b3824d045a02e415f833f06860a8c0218c3f0542024410b8c3c809b01bc5d88087175100760208005004600e40378033001a02e40438c3f0dfa10a46428c3d08a2140c00e88b280830014011803f007201bc062804d000a008c12f870b0082008c00280650dfa01e411d8bdc80cb00a463640418e16183c6308c5f1762117446681ef063a01045c28503165e05dc19780b2809b008c0028033001a091401f870b01a619d409380c708a20cfc210838d10d100fe12f87090e2a0af4047824c804700e40378005001a03dc08880cd00462c4201cc005001a0004026803f08ae001412f807b00ca1ed43a587570ec215f43668c971962010415e822d049a14ec1b383a5060200e203dc00504be013401f845700fa107c03d8703057a08b418a83a500fe1b1c30e8757067e0d9418086cd0796027c18d80410172299c5318cd90a7612cc246407f88ae01f420f857d0e060af418a825f045a14bc03f824d02e21c3417083cb0a121dfc1e180a9013501fe19f809f090e02e203dc457000a00fc026807d083e15f4269825f0eb215dc387843d00f6010412685150a5e168c0bb821b02920cfc0e08a05011628a203ec25f08ae1d343aa87590aee1c3c653843d0082093415e822d0a5e168c08a814906ce0c041d2851d0c6e0c6a026c03f08ae001404a80bb078e097c1c281690e9a168c2bb870f0082059c126853502920d9c1e483010a3a0d1c39b8786807f0014006807f0002115c337825f070a05a402686450e9a1d642bb870f00f6010401f8167049a0d9c16d84d900fa0f241a380e70d8a1cd203fc457000a140c282809504be190432284fd0d8e18743ab833f0d9a325c6468041007e0af420f817700fe0c5400380b3013e2c8204ac005001a0002047c315067e027a00ec01d0e460dfc0424037819e02f410885df0bae15ac01b400b8016049a037c08f18ae001400682a700f2017c047806f031a0532047c06f000a003404781d7033a063402f408f8c822d8403b8c5880df))) (q (q (ReplayFast.packedGroup 4 0x140068bf900523132000c001002200240058003001e0aa45e640118012002c0018b5b0012000c123800b8012000c0ac8001001600240028003001a19045fd807900be003c100840d025e3152007c02b00b60014006839d081a1e5c19481b10e4a023422080d08017002c004800302b1002e00480030015002600080050012003c1a2801e801f000400281dd0002002401184c9018a00040048005001a0064088805b002a003c002800d003200ac003864103c600441f2807304022b24583833f029500463208005048a003400782910032001c0088c6b18ce31a45d980d304ce18bc0bc819110b1008e00f8004801f001400780a5003f19040f2400980020014006800900be03040028019001a04442068201062a0cfc4348aed00ee00bc565400980020ffc02d8015007d0006002800d0002002400f8039000a003407b840d04020c5419f802304020cfc002840d062a04c40d58201067e103418a800510ce09741ce806100d60bac07082f10e49008e002800d01ee04c45b388690045007e00f80db003e01e43208005001a03dc5a4840d04020c5419f813110d22dac011c29700cd007e03b800500de01d40928201067e02c432080268013000c0048641189e000400180090017190403b8b5c8013000c6268001000601dc5ad40018012) (ReplayFast.packedGroup 3 0x18c0f08715041a02dc12640078002014c00580050032004c00380bd0021001e00980cf000a0064003800d001601bc00480010c82010c05c8081175a12d412f80ab0a3601cc1b7803b00420cfc33a81e100c606e2009c00102550036322800c8023080c01b80970e0a0352006c00f0012001400c80070002190c03981b3002a006c040807704be0b8c01a400b800a0004006800b009e0014006800102a6002c0048c3715c6097c05f8c3d187e004c02c8b1d01d600ac00e400b800a002c00f400f800202e2005c001017201cc000805b002a0082004c005001a068c002800d0002000c0a240018012000c005800118a2)) (q (ReplayFast.packedGroup 1 0x4067801c800b001c000800d186e01cc58e8005017a0072002c009000a097c0068001000e006461b800b00de310425a8b7b17521dbc01d80170cea) (ReplayFast.packedGroup 0 0x8079001d00060008003041e00340008007186e00240028ae28013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25170 : (runProg 6 (evenMask 217) (s25170,get4 s25170 0) p25170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h85 h105 h117 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s25170 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z749,(R Z6140 u101 101),Z749,Z749⟩,⟨(R u96 Z1647 96),(R (R Z7539 u101 101) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2672⟩,⟨⟨(R u5 Z257 5),Z5063,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨Z1027,(R Z6568 u125 125),Z1027,Z1027⟩,Z1869,Z3109⟩,⟨⟨(R u65 Z434 65),Z5476,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 Z1258 57),(R Z6910 u105 105),(R u57 Z1258 57),(R u57 Z1258 57)⟩,(R (R Z2105 u9 9) u33 33),Z3488⟩,⟨⟨Z593,Z5788,Z593,Z593⟩,⟨(R u96 Z1451 96),(R Z7250 u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2361 48),Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z6244,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7611 u101 101) u125 125),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2796⟩,⟨⟨(R Z296 u69 69),Z5146,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z6625 u101 101) u125 125),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z1963,(R Z3234 u59 59)⟩,⟨⟨Z495,Z5558,Z495,Z495⟩,⟨Z1336,(R Z6991 u125 125),Z1336,Z1336⟩,(R u123 Z2223 123),Z3531⟩,⟨⟨Z634,Z5831,Z634,Z634⟩,⟨Z1519,(R Z7319 u125 125),Z1519,Z1519⟩,(R u48 Z2405 48),Z3810⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4919,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z933 u81 81) u114 114),(R Z6329 u118 118),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1796,(R (R Z7714 u105 105) u119 119),Z1796,Z1796⟩,(R u57 (R u49 Z2910 49) 57)⟩,⟨⟨Z335,Z5257,Z335,Z335⟩,⟨Z1155,(R (R Z6688 u118 118) u125 125),Z1155,Z1155⟩,Z2010,Z3331⟩,⟨⟨Z511,Z5692,Z511,Z511⟩,⟨Z1371,(R (R Z7033 u119 119) u125 125),Z1371,Z1371⟩,(R u48 Z2261 48),Z3616⟩,⟨⟨Z676,Z5874,Z676,Z676⟩,⟨(R u96 Z1561 96),(R Z7422 u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2456 48),Z3861⟩⟩,⟨⟨⟨Z187,Z5001,Z187,Z187⟩,⟨Z993,(R Z6504 u101 101),Z993,Z993⟩,⟨Z1843,(R (R (R Z7798 u101 101) u105 105) u118 118),Z1843,Z1843⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩,⟨⟨Z360,Z5337,Z360,Z360⟩,⟨(R u32 Z1215 32),(R Z6811 u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2047 48),Z3427⟩,⟨⟨Z550,Z5739,Z550,Z550⟩,⟨(R u123 Z1406 123),(R Z7144 u125 125),(R u123 Z1406 123),(R u123 Z1406 123)⟩,Z2310,Z3651⟩,⟨⟨Z720,Z6040,Z720,Z720⟩,⟨(R u96 Z1607 96),(R (R Z7470 u105 105) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2479 112),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4777,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z767,Z6148,Z767,Z767⟩,⟨(R u96 Z1651 96),(R (R Z7547 u105 105) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2676 u114 114) u115 115)⟩,⟨⟨Z267,Z5069,Z267,Z267⟩,⟨Z1031,Z6580,Z1031,Z1031⟩,(R (R Z1892 u33 33) u53 53),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z446 65),Z5493,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1286,Z6936,Z1286,Z1286⟩,(R Z2159 u58 58),Z3495⟩,⟨⟨Z612,Z5805,Z612,Z612⟩,⟨(R u96 Z1458 96),(R Z7272 u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2375 112),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4903,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z894,(R Z6267 u105 105),Z894,Z894⟩,⟨Z1753,(R (R Z7617 u105 105) u125 125),Z1753,Z1753⟩,(R (R Z2810 u51 51) u53 53)⟩,⟨⟨(R u5 Z304 5),Z5160,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R Z1119 u21 21),(R (R Z6636 u105 105) u118 118),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R (R Z1973 u101 101) u118 118),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z499,Z5586,Z499,Z499⟩,⟨(R u122 Z1340 122),(R Z7000 u125 125),(R u122 Z1340 122),(R u122 Z1340 122)⟩,(R u123 Z2235 123),Z3559⟩,⟨⟨Z648,Z5849,Z648,Z648⟩,⟨(R u32 Z1532 32),(R Z7346 u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2410 48),Z3820⟩⟩,⟨⟨⟨Z175,Z4926,Z175,Z175⟩,⟨(R (R Z957 u3 3) u17 17),Z6380,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1813 u97 97),(R (R Z7726 u118 118) u125 125),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u122 Z2985 122)⟩,⟨⟨Z345,Z5267,Z345,Z345⟩,⟨(R u85 Z1175 85),(R Z6730 u125 125),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R (R Z2026 u101 101) u119 119),Z3339⟩,⟨⟨Z522,Z5707,Z522,Z522⟩,⟨Z1388,(R Z7081 u125 125),Z1388,Z1388⟩,(R u112 Z2275 112),Z3620⟩,⟨⟨Z694,Z5956,Z694,Z694⟩,⟨(R u32 Z1577 32),(R Z7443 u125 125),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2464 48),Z3866⟩⟩,⟨⟨⟨Z191,Z5028,Z191,Z191⟩,⟨Z1010,(R Z6508 u105 105),Z1010,Z1010⟩,⟨Z1847,(R (R (R Z7811 u101 101) u118 118) u125 125),Z1847,Z1847⟩,Z3052⟩,⟨⟨Z378,Z5374,Z378,Z378⟩,⟨(R u32 Z1221 32),(R Z6841 u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2061 112),Z3433⟩,⟨⟨Z558,Z5746,Z558,Z558⟩,⟨(R u32 Z1420 32),(R (R Z7157 u105 105) u125 125),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2315,Z3663⟩,⟨⟨Z735,Z6065,Z735,Z735⟩,⟨(R u32 Z1629 32),(R (R Z7485 u119 119) u125 125),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2484 112),Z4740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4782,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z774,(R Z6166 u125 125),Z774,Z774⟩,⟨(R u96 Z1655 96),(R (R Z7560 u118 118) u125 125),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2748⟩,⟨⟨Z288,Z5083,Z288,Z288⟩,⟨Z1038,(R Z6597 u125 125),Z1038,Z1038⟩,Z1930,(R Z3181 u58 58)⟩,⟨⟨Z471,Z5507,Z471,Z471⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z6952 u105 105),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R u122 Z2182 122),Z3501⟩,⟨⟨Z617,Z5809,Z617,Z617⟩,⟨(R Z1490 u21 21),(R (R Z7286 u118 118) u125 125),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u112 Z2386 112),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4907,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6290 u125 125),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7696 u125 125),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z2843⟩,⟨⟨(R u5 Z314 5),Z5183,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u85 Z1124 85),(R Z6656 u118 118),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z1977,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z503,Z5624,Z503,Z503⟩,⟨Z1347,(R (R Z7011 u101 101) u118 118),Z1347,Z1347⟩,(R u48 Z2247 48),Z3569⟩,⟨⟨Z657,Z5863,Z657,Z657⟩,⟨(R u96 Z1547 96),(R (R Z7370 u101 101) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2430 112),Z3827⟩⟩,⟨⟨⟨Z179,Z4933,Z179,Z179⟩,⟨Z967,(R Z6400 u125 125),Z967,Z967⟩,⟨Z1818,(R Z7748 u105 105),Z1818,Z1818⟩,(R u122 (R Z2995 u121 121) 122)⟩,⟨⟨(R Z349 u69 69),Z5287,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1186 85),(R Z6763 u125 125),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2030,Z3357⟩,⟨⟨Z541,Z5723,Z541,Z541⟩,⟨Z1397,(R Z7106 u125 125),Z1397,Z1397⟩,(R u112 Z2285 112),Z3637⟩,⟨⟨Z703,Z5992,Z703,Z703⟩,⟨(R u96 Z1599 96),(R Z7453 u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2471 48),Z3875⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5054,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1017,(R Z6532 u125 125),Z1017,Z1017⟩,⟨Z1853,(R (R (R Z7826 u105 105) u118 118) u125 125),Z1853,Z1853⟩,(R Z3077 u59 59)⟩,⟨⟨Z383,Z5394,Z383,Z383⟩,⟨(R u96 Z1236 96),(R (R Z6865 u105 105) u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2070 112),Z3452⟩,⟨⟨Z562,Z5751,Z562,Z562⟩,⟨(R u32 Z1430 32),Z7191,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R (R Z2345 u101 101) u125 125),Z3677⟩,⟨⟨Z739,(R Z6085 u119 119),Z739,Z739⟩,⟨(R u32 Z1636 32),Z7513,(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2645,Z4747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4848,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z6220 u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,(R Z7590 u105 105),Z1712,Z1712⟩,(R (R Z2755 u50 50) u53 53)⟩,⟨⟨Z292,Z5122,Z292,Z292⟩,⟨(R u85 Z1070 85),(R Z6608 u101 101),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z1945,Z3211⟩,⟨⟨Z488,Z5547,Z488,Z488⟩,⟨(R Z1329 u58 58),(R Z6970 u125 125),(R Z1329 u58 58),(R Z1329 u58 58)⟩,Z2202,Z3510⟩,⟨⟨(R u5 Z626 5),Z5814,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨Z1504,(R Z7300 u105 105),Z1504,Z1504⟩,(R u112 Z2390 112),Z3794⟩⟩,⟨⟨⟨Z160,Z4913,Z160,Z160⟩,⟨Z926,(R Z6320 u101 101),Z926,Z926⟩,⟨Z1770,(R (R Z7708 u101 101) u119 119),Z1770,Z1770⟩,(R (R Z2887 u118 118) u119 119)⟩,⟨⟨Z331,Z5189,Z331,Z331⟩,⟨Z1133,(R (R Z6673 u118 118) u119 119),Z1133,Z1133⟩,Z1991,Z3320⟩,⟨⟨Z507,Z5659,Z507,Z507⟩,⟨(R u122 Z1352 122),(R (R Z7018 u105 105) u119 119),(R u122 Z1352 122),(R u122 Z1352 122)⟩,(R u48 Z2254 48),Z3589⟩,⟨⟨(R Z668 u69 69),Z5868,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1557 96),(R Z7403 u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2434 112),Z3854⟩⟩,⟨⟨⟨Z183,Z4948,Z183,Z183⟩,⟨(R (R Z986 u81 81) u115 115),Z6428,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1824,(R (R Z7775 u101 101) u125 125),Z1824,Z1824⟩,(R u123 Z3031 123)⟩,⟨⟨Z354,Z5312,Z354,Z354⟩,⟨(R u32 Z1203 32),Z6787,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2039 48),Z3394⟩,⟨⟨Z545,Z5730,Z545,Z545⟩,⟨(R u123 Z1402 123),(R Z7127 u125 125),(R u123 Z1402 123),(R u123 Z1402 123)⟩,Z2303,Z3644⟩,⟨⟨Z716,(R Z6016 u119 119),Z716,Z716⟩,⟨(R u96 Z1603 96),(R (R Z7461 u101 101) u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2475 112),Z3879⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5058,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1022,Z6548,Z1022,Z1022⟩,Z1863,(R u123 Z3087 123)⟩,⟨⟨Z400,Z5416,Z400,Z400⟩,⟨(R u96 Z1244 96),Z6886,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2076 112),Z3460⟩,⟨⟨Z567,Z5765,Z567,Z567⟩,⟨(R u96 Z1444 96),(R Z7214 u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2351 48),Z3708⟩,⟨⟨Z745,Z6110,Z745,Z745⟩,⟨(R u96 Z1643 96),(R Z7524 u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2650 u50 50) u51 51),Z4763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,(R Z6142 u105 105),Z761,Z761⟩,⟨(R u96 Z1648 96),(R (R Z7541 u101 101) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2673⟩,⟨⟨Z261,Z5064,Z261,Z261⟩,⟨Z1028,(R Z6569 u101 101),Z1028,Z1028⟩,Z1870,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z437 65),Z5477,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6912 u118 118),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,Z2136,Z3489⟩,⟨⟨Z594,Z5794,Z594,Z594⟩,⟨(R u96 Z1452 96),(R Z7258 u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2362 48),Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z6256,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7612 u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2797⟩,⟨⟨(R Z298 u69 69),Z5147,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1095,(R (R Z6626 u101 101) u125 125),Z1095,Z1095⟩,Z1968,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z496,Z5561,Z496,Z496⟩,⟨(R u122 Z1337 122),(R Z6993 u101 101),(R u122 Z1337 122),(R u122 Z1337 122)⟩,(R u123 Z2225 123),Z3533⟩,⟨⟨(R u5 Z638 5),Z5832,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1523 32),(R Z7325 u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2406 48),Z3811⟩⟩,⟨⟨⟨Z172,Z4920,Z172,Z172⟩,⟨(R (R Z934 u81 81) u114 114),(R Z6332 u118 118),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1798,(R (R Z7717 u105 105) u125 125),Z1798,Z1798⟩,(R u57 (R u49 Z2911 49) 57)⟩,⟨⟨Z336,Z5263,Z336,Z336⟩,⟨Z1166,(R (R Z6697 u119 119) u125 125),Z1166,Z1166⟩,Z2021,Z3333⟩,⟨⟨Z512,Z5697,Z512,Z512⟩,⟨Z1374,(R Z7046 u105 105),Z1374,Z1374⟩,(R u112 Z2269 112),Z3617⟩,⟨⟨Z689,Z5930,Z689,Z689⟩,⟨(R u32 Z1573 32),Z7434,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2457 48),Z3862⟩⟩,⟨⟨⟨Z188,Z5007,Z188,Z188⟩,⟨Z996,(R Z6505 u105 105),Z996,Z996⟩,⟨Z1844,(R (R (R Z7799 u101 101) u105 105) u119 119),Z1844,Z1844⟩,(R u123 (R Z3048 u121 121) 123)⟩,⟨⟨Z374,Z5362,Z374,Z374⟩,⟨(R u32 Z1216 32),(R Z6832 u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2048 48),Z3428⟩,⟨⟨Z551,Z5743,Z551,Z551⟩,⟨Z1407,(R (R Z7145 u101 101) u105 105),Z1407,Z1407⟩,Z2312,Z3654⟩,⟨⟨Z721,Z6060,Z721,Z721⟩,⟨(R u96 Z1608 96),(R (R Z7473 u105 105) u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2480 112),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z771,(R Z6152 u118 118),Z771,Z771⟩,⟨(R u96 Z1652 96),(R (R Z7548 u105 105) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2677 u114 114) u115 115)⟩,⟨⟨Z284,Z5070,Z284,Z284⟩,⟨Z1035,(R Z6581 u118 118),Z1035,Z1035⟩,Z1924,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z449 65),Z5499,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1292,(R Z6939 u105 105),Z1292,Z1292⟩,(R Z2162 u58 58),Z3496⟩,⟨⟨Z613,Z5806,Z613,Z613⟩,⟨Z1466,(R (R Z7273 u105 105) u118 118),Z1466,Z1466⟩,(R u112 Z2376 112),Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4904,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z904 u2 2) u17 17),Z6272,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1756,(R Z7690 u105 105),Z1756,Z1756⟩,(R (R Z2813 u51 51) u53 53)⟩,⟨⟨Z308,Z5164,Z308,Z308⟩,⟨(R Z1120 u21 21),(R (R Z6640 u105 105) u119 119),(R Z1120 u21 21),(R Z1120 u21 21)⟩,(R (R Z1974 u101 101) u118 118),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z500,Z5597,Z500,Z500⟩,⟨Z1341,(R Z7002 u105 105),Z1341,Z1341⟩,(R Z2237 u105 105),Z3564⟩,⟨⟨Z650,Z5852,Z650,Z650⟩,⟨(R u32 Z1534 32),(R Z7349 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2411 48),Z3821⟩⟩,⟨⟨⟨Z176,Z4928,Z176,Z176⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6381 u118 118),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7729 u119 119) u125 125),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R u122 Z2988 122)⟩,⟨⟨Z346,Z5280,Z346,Z346⟩,⟨(R u85 Z1177 85),(R Z6741 u105 105),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R (R Z2027 u101 101) u119 119),Z3341⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5713,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1389,(R Z7088 u105 105),Z1389,Z1389⟩,(R u112 Z2279 112),Z3632⟩,⟨⟨Z695,Z5960,Z695,Z695⟩,⟨(R u32 Z1578 32),(R Z7445 u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2465 48),Z3868⟩⟩,⟨⟨⟨Z192,Z5047,Z192,Z192⟩,⟨Z1014,Z6512,Z1014,Z1014⟩,⟨Z1848,(R (R (R Z7814 u101 101) u119 119) u125 125),Z1848,Z1848⟩,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨Z379,Z5381,Z379,Z379⟩,⟨(R u96 Z1229 96),(R Z6847 u125 125),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2064 112),Z3434⟩,⟨⟨Z559,Z5747,Z559,Z559⟩,⟨(R u32 Z1424 32),(R Z7162 u125 125),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R (R (R Z2342 u101 101) u105 105) u125 125),Z3665⟩,⟨⟨Z736,Z6080,Z736,Z736⟩,⟨(R u32 Z1630 32),(R Z7494 u105 105),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u112 Z2485 112),Z4742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4804,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z775,(R Z6168 u125 125),Z775,Z775⟩,⟨(R u96 Z1656 96),(R (R Z7563 u119 119) u125 125),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2749⟩,⟨⟨Z289,Z5087,Z289,Z289⟩,⟨Z1039,(R Z6600 u125 125),Z1039,Z1039⟩,Z1931,Z3182⟩,⟨⟨Z472,Z5508,Z472,Z472⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z6958 u125 125),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R Z2184 u105 105),Z3503⟩,⟨⟨Z618,Z5811,Z618,Z618⟩,⟨(R u85 Z1497 85),(R (R Z7289 u119 119) u125 125),(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u112 Z2387 112),Z3763⟩⟩,⟨⟨⟨Z141,Z4910,Z141,Z141⟩,⟨Z920,(R Z6292 u125 125),Z920,Z920⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7698 u105 105),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z2864⟩,⟨⟨(R u5 Z315 5),Z5184,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u85 Z1126 85),(R Z6660 u119 119),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z1988,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z504,Z5649,Z504,Z504⟩,⟨(R u122 Z1348 122),(R (R Z7015 u101 101) u125 125),(R u122 Z1348 122),(R u122 Z1348 122)⟩,(R u48 Z2248 48),Z3572⟩,⟨⟨Z660,Z5864,Z660,Z660⟩,⟨(R u96 Z1548 96),(R (R Z7376 u101 101) u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2431 112),Z3828⟩⟩,⟨⟨⟨Z180,Z4935,Z180,Z180⟩,⟨Z968,Z6408,Z968,Z968⟩,⟨Z1820,(R (R Z7753 u105 105) u125 125),Z1820,Z1820⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,⟨⟨(R Z350 u69 69),Z5305,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1188 85),(R Z6778 u125 125),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u48 Z2032 48),Z3359⟩,⟨⟨Z542,Z5724,Z542,Z542⟩,⟨(R u123 Z1399 123),Z7118,(R u123 Z1399 123),(R u123 Z1399 123)⟩,(R u112 Z2286 112),Z3639⟩,⟨⟨Z705,Z5996,Z705,Z705⟩,⟨(R u96 Z1600 96),(R Z7454 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2472 112),Z3876⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5055,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1018,Z6536,Z1018,Z1018⟩,⟨Z1854,(R (R (R Z7829 u105 105) u119 119) u125 125),Z1854,Z1854⟩,(R Z3078 u58 58)⟩,⟨⟨Z385,Z5408,Z385,Z385⟩,⟨(R u96 Z1238 96),(R (R Z6868 u105 105) u125 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2071 112),Z3454⟩,⟨⟨Z563,Z5752,Z563,Z563⟩,⟨(R u32 Z1431 32),(R Z7195 u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R (R (R Z2346 u101 101) u105 105) u125 125),Z3686⟩,⟨⟨Z741,(R Z6100 u125 125),Z741,Z741⟩,⟨(R u32 Z1637 32),(R Z7515 u105 105),(R u32 Z1637 32),(R u32 Z1637 32)⟩,Z2646,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z6232 u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,(R Z7598 u105 105),Z1723,Z1723⟩,(R (R Z2757 u50 50) u53 53)⟩,⟨⟨Z293,Z5133,Z293,Z293⟩,⟨(R u117 (R u85 Z1072 85) 117),(R (R Z6609 u101 101) u118 118),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,Z1946,Z3225⟩,⟨⟨Z489,Z5548,Z489,Z489⟩,⟨(R Z1330 u58 58),(R Z6984 u101 101),(R Z1330 u58 58),(R Z1330 u58 58)⟩,Z2204,Z3512⟩,⟨⟨(R u5 Z627 5),Z5815,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u85 Z1506 85),Z7301,(R u85 Z1506 85),(R u85 Z1506 85)⟩,Z2401,Z3795⟩⟩,⟨⟨⟨Z161,Z4915,Z161,Z161⟩,⟨(R Z930 u81 81),(R Z6322 u105 105),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7711 u101 101) u125 125),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z2888 u118 118) u119 119)⟩,⟨⟨Z332,Z5192,Z332,Z332⟩,⟨Z1138,(R (R Z6676 u118 118) u119 119),Z1138,Z1138⟩,Z1993,Z3322⟩,⟨⟨Z508,Z5671,Z508,Z508⟩,⟨(R u122 Z1353 122),(R (R Z7021 u105 105) u125 125),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u48 Z2255 48),Z3596⟩,⟨⟨(R Z669 u69 69),Z5870,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1558 96),(R Z7404 u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2435 112),Z3858⟩⟩,⟨⟨⟨Z184,Z4951,Z184,Z184⟩,⟨(R (R Z988 u81 81) u115 115),(R Z6432 u118 118),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1828,(R (R Z7778 u105 105) u119 119),Z1828,Z1828⟩,(R u123 Z3032 123)⟩,⟨⟨Z356,Z5318,Z356,Z356⟩,⟨(R u32 Z1209 32),(R Z6792 u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2041 48),Z3395⟩,⟨⟨Z546,Z5731,Z546,Z546⟩,⟨Z1403,(R Z7130 u105 105),Z1403,Z1403⟩,Z2306,Z3645⟩,⟨⟨Z717,(R Z6026 u125 125),Z717,Z717⟩,⟨(R u96 Z1604 96),(R (R Z7467 u101 101) u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2476 112),Z3880⟩⟩,⟨⟨⟨Z247,Z5059,Z247,Z247⟩,⟨Z1023,(R Z6549 u118 118),Z1023,Z1023⟩,Z1864,(R u122 Z3093 122)⟩,⟨⟨Z403,Z5417,Z403,Z403⟩,⟨(R u96 Z1245 96),Z6890,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2084,Z3462⟩,⟨⟨Z588,Z5783,Z588,Z588⟩,⟨(R u96 Z1445 96),(R Z7241 u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2352 48),Z3710⟩,⟨⟨Z746,Z6128,Z746,Z746⟩,⟨(R u96 Z1644 96),(R Z7530 u125 125),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2651 u50 50) u51 51),Z4767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z762,(R Z6143 u105 105),Z762,Z762⟩,⟨(R u96 Z1649 96),(R (R Z7545 u101 101) u125 125),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2674⟩,⟨⟨Z262,Z5066,Z262,Z262⟩,⟨Z1029,(R Z6572 u101 101),Z1029,Z1029⟩,Z1873,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z440 65),Z5478,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1281,(R Z6916 u125 125),Z1281,Z1281⟩,Z2145,Z3491⟩,⟨⟨Z605,Z5795,Z605,Z605⟩,⟨(R u96 Z1456 96),(R (R Z7265 u101 101) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2363 48),Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z6260,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,(R (R Z7613 u105 105) u118 118),Z1749,Z1749⟩,Z2807⟩,⟨⟨Z299,Z5152,Z299,Z299⟩,⟨Z1114,(R (R Z6628 u101 101) u125 125),Z1114,Z1114⟩,(R (R Z1971 u101 101) u118 118),Z3264⟩,⟨⟨Z497,Z5581,Z497,Z497⟩,⟨Z1338,(R Z6994 u105 105),Z1338,Z1338⟩,(R u123 Z2232 123),Z3536⟩,⟨⟨Z645,Z5834,Z645,Z645⟩,⟨(R u32 Z1530 32),(R Z7331 u125 125),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2408 48),Z3813⟩⟩,⟨⟨⟨Z173,Z4922,Z173,Z173⟩,⟨Z936,(R Z6346 u125 125),Z936,Z936⟩,⟨Z1800,(R Z7719 u119 119),Z1800,Z1800⟩,(R u57 (R u49 Z2913 49) 57)⟩,⟨⟨Z343,Z5264,Z343,Z343⟩,⟨Z1167,(R (R Z6700 u119 119) u125 125),Z1167,Z1167⟩,(R (R Z2024 u101 101) u119 119),Z3335⟩,⟨⟨Z518,Z5704,Z518,Z518⟩,⟨Z1381,(R Z7052 u125 125),Z1381,Z1381⟩,(R u112 Z2273 112),Z3618⟩,⟨⟨Z692,(R Z5934 u118 118),Z692,Z692⟩,⟨(R u32 Z1574 32),(R Z7436 u101 101),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2458 48),Z3863⟩⟩,⟨⟨⟨Z189,Z5008,Z189,Z189⟩,⟨Z999,(R Z6506 u105 105),Z999,Z999⟩,⟨Z1845,(R (R (R Z7802 u101 101) u105 105) u125 125),Z1845,Z1845⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩,⟨⟨Z375,Z5368,Z375,Z375⟩,⟨(R u32 Z1218 32),(R Z6835 u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2050 48),Z3430⟩,⟨⟨Z555,Z5744,Z555,Z555⟩,⟨(R u32 Z1414 32),(R (R Z7151 u101 101) u125 125),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2313,Z3656⟩,⟨⟨Z723,Z6062,Z723,Z723⟩,⟨(R u32 Z1627 32),(R Z7478 u125 125),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2481 112),Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4779,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z772,(R Z6156 u119 119),Z772,Z772⟩,⟨(R u96 Z1653 96),(R (R Z7551 u105 105) u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2678 u114 114) u115 115)⟩,⟨⟨Z285,Z5071,Z285,Z285⟩,⟨Z1036,(R Z6584 u118 118),Z1036,Z1036⟩,Z1925,Z3121⟩,⟨⟨(R Z455 u105 105),Z5501,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R (R Z1302 u81 81) u121 121),(R Z6945 u125 125),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u122 Z2176 122),Z3498⟩,⟨⟨Z614,Z5807,Z614,Z614⟩,⟨Z1485,(R (R Z7274 u105 105) u119 119),Z1485,Z1485⟩,(R u112 Z2378 112),Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4905,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6276 u118 118),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7692 u118 118),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2840⟩,⟨⟨Z309,Z5173,Z309,Z309⟩,⟨Z1121,(R (R Z6650 u105 105) u125 125),Z1121,Z1121⟩,(R (R Z1975 u101 101) u118 118),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z501,Z5603,Z501,Z501⟩,⟨(R u122 Z1342 122),(R Z7008 u125 125),(R u122 Z1342 122),(R u122 Z1342 122)⟩,Z2242,Z3566⟩,⟨⟨Z651,Z5859,Z651,Z651⟩,⟨(R u32 Z1535 32),(R Z7352 u125 125),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2428 112),Z3823⟩⟩,⟨⟨⟨Z177,Z4929,Z177,Z177⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6384 u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7741 u101 101) u105 105),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩,⟨⟨(R Z347 u69 69),Z5283,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1180,(R Z6747 u125 125),Z1180,Z1180⟩,(R Z2028 u119 119),Z3351⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5720,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u123 Z1390 123),(R Z7094 u125 125),(R u123 Z1390 123),(R u123 Z1390 123)⟩,(R u112 Z2280 112),Z3633⟩,⟨⟨Z697,Z5964,Z697,Z697⟩,⟨(R u32 Z1580 32),(R Z7446 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2467 48),Z3873⟩⟩,⟨⟨⟨Z193,Z5051,Z193,Z193⟩,⟨Z1015,(R Z6516 u118 118),Z1015,Z1015⟩,⟨Z1850,(R (R Z7818 u105 105) u118 118),Z1850,Z1850⟩,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z380,Z5389,Z380,Z380⟩,⟨(R u96 Z1232 96),(R (R Z6856 u101 101) u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2065 112),Z3437⟩,⟨⟨Z560,Z5748,Z560,Z560⟩,⟨(R u32 Z1425 32),Z7173,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R Z2343 u101 101) u105 105),Z3672⟩,⟨⟨Z737,(R Z6081 u118 118),Z737,Z737⟩,⟨(R u32 Z1633 32),(R Z7500 u125 125),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2487 112),Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4812,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z777,Z6212,Z777,Z777⟩,⟨(R u96 Z1657 96),(R Z7581 u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2750⟩,⟨⟨Z290,Z5097,Z290,Z290⟩,⟨Z1040,(R (R Z6602 u101 101) u105 105),Z1040,Z1040⟩,Z1934,(R Z3184 u58 58)⟩,⟨⟨Z475,Z5531,Z475,Z475⟩,⟨Z1307,Z6960,Z1307,Z1307⟩,Z2189,Z3505⟩,⟨⟨Z621,Z5812,Z621,Z621⟩,⟨(R u85 Z1500 85),Z7296,(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u112 Z2388 112),Z3764⟩⟩,⟨⟨⟨Z158,Z4911,Z158,Z158⟩,⟨Z921,Z6308,Z921,Z921⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7704 u125 125),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,Z2865⟩,⟨⟨(R u5 Z316 5),Z5185,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u85 Z1127 85),(R Z6670 u125 125),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z1989,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z505,Z5652,Z505,Z505⟩,⟨(R u122 Z1349 122),(R Z7016 u105 105),(R u122 Z1349 122),(R u122 Z1349 122)⟩,(R u48 Z2249 48),Z3577⟩,⟨⟨(R Z665 u69 69),Z5865,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1549 96),(R Z7377 u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2432 112),Z3830⟩⟩,⟨⟨⟨Z181,Z4936,Z181,Z181⟩,⟨(R (R Z984 u81 81) u115 115),Z6409,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1821,(R Z7758 u125 125),Z1821,Z1821⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩,⟨⟨(R Z352 u69 69),Z5306,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1191,Z6784,Z1191,Z1191⟩,(R u48 Z2035 48),Z3392⟩,⟨⟨Z543,Z5727,Z543,Z543⟩,⟨Z1400,(R Z7120 u101 101),Z1400,Z1400⟩,(R u112 Z2287 112),Z3641⟩,⟨⟨Z706,Z6008,Z706,Z706⟩,⟨(R u96 Z1601 96),Z7455,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2473 112),Z3877⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5056,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1019,(R Z6541 u105 105),Z1019,Z1019⟩,⟨Z1856,(R (R Z7836 u118 118) u125 125),Z1856,Z1856⟩,(R u123 (R u122 Z3080 122) 123)⟩,⟨⟨Z386,Z5412,Z386,Z386⟩,⟨(R u96 Z1241 96),(R Z6873 u125 125),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2073 112),Z3455⟩,⟨⟨Z564,Z5760,Z564,Z564⟩,⟨(R u32 Z1432 32),Z7196,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R (R (R Z2347 u101 101) u105 105) u125 125),Z3703⟩,⟨⟨Z742,Z6104,Z742,Z742⟩,⟨(R u32 Z1639 32),(R Z7518 u119 119),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2647,Z4750⟩⟩⟩,⟨⟨⟨⟨Z87,Z4855,Z87,Z87⟩,⟨(R u48 (R u32 Z797 32) 48),Z6236,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7604 u125 125),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R (R Z2759 u50 50) u53 53)⟩,⟨⟨(R Z294 u69 69),Z5137,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u117 (R u85 Z1077 85) 117),(R (R Z6612 u101 101) u118 118),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,Z1948,Z3226⟩,⟨⟨Z491,Z5554,Z491,Z491⟩,⟨(R Z1333 u58 58),(R Z6985 u105 105),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R Z2212 u59 59),Z3527⟩,⟨⟨Z628,Z5816,Z628,Z628⟩,⟨(R u85 Z1509 85),(R Z7306 u125 125),(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R u48 Z2402 48),Z3799⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4916,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z931 u81 81) u114 114),(R Z6324 u105 105),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7712 u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z2890 u118 118) u119 119)⟩,⟨⟨Z333,Z5198,Z333,Z333⟩,⟨(R Z1147 u118 118),(R (R Z6685 u118 118) u125 125),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z1996,Z3326⟩,⟨⟨Z509,Z5679,Z509,Z509⟩,⟨Z1354,(R Z7026 u125 125),Z1354,Z1354⟩,(R u48 Z2259 48),Z3613⟩,⟨⟨(R Z670 u69 69),Z5871,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1559 96),(R Z7410 u125 125),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2436 112),Z3859⟩⟩,⟨⟨⟨Z185,Z4957,Z185,Z185⟩,⟨Z989,(R Z6436 u119 119),Z989,Z989⟩,⟨Z1834,(R (R Z7781 u105 105) u125 125),Z1834,Z1834⟩,(R u123 Z3044 123)⟩,⟨⟨Z357,Z5330,Z357,Z357⟩,⟨(R u32 Z1210 32),(R Z6799 u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2044 48),Z3397⟩,⟨⟨Z547,Z5733,Z547,Z547⟩,⟨(R u123 Z1404 123),(R Z7136 u125 125),(R u123 Z1404 123),(R u123 Z1404 123)⟩,Z2307,Z3647⟩,⟨⟨Z718,(R Z6028 u125 125),Z718,Z718⟩,⟨(R u96 Z1605 96),(R Z7468 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2477 112),Z3881⟩⟩,⟨⟨⟨(R u5 Z250 5),Z5060,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨Z1024,(R Z6552 u118 118),Z1024,Z1024⟩,Z1865,(R u57 Z3106 57)⟩,⟨⟨Z404,Z5453,Z404,Z404⟩,⟨(R u96 Z1247 96),(R Z6893 u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u57 Z2086 57),Z3465⟩,⟨⟨Z590,Z5785,Z590,Z590⟩,⟨(R u96 Z1446 96),(R Z7244 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2359 48),Z3713⟩,⟨⟨Z747,Z6129,Z747,Z747⟩,⟨(R u96 Z1645 96),(R Z7532 u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2652 u50 50) u51 51),Z4768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4776,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z765,(R Z6144 u105 105),Z765,Z765⟩,⟨(R u96 Z1650 96),(R Z7546 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2675 u114 114) u115 115)⟩,⟨⟨Z263,Z5068,Z263,Z263⟩,⟨Z1030,(R Z6576 u105 105),Z1030,Z1030⟩,(R u5 Z1875 5),Z3115⟩,⟨⟨(R u65 Z443 65),Z5480,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1283,(R Z6931 u125 125),Z1283,Z1283⟩,(R Z2157 u58 58),Z3493⟩,⟨⟨Z607,Z5801,Z607,Z607⟩,⟨(R u96 Z1457 96),(R (R Z7271 u101 101) u125 125),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2364 48),Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4900,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z883,(R Z6264 u101 101),Z883,Z883⟩,⟨Z1751,(R (R Z7614 u105 105) u119 119),Z1751,Z1751⟩,(R (R Z2809 u51 51) u53 53)⟩,⟨⟨Z300,Z5156,Z300,Z300⟩,⟨(R Z1116 u21 21),(R Z6632 u105 105),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R Z1972 u101 101),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z498,Z5583,Z498,Z498⟩,⟨Z1339,(R Z6996 u118 118),Z1339,Z1339⟩,Z2233,Z3542⟩,⟨⟨Z647,Z5837,Z647,Z647⟩,⟨(R u32 Z1531 32),(R Z7345 u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2409 48),Z3816⟩⟩,⟨⟨⟨Z174,Z4923,Z174,Z174⟩,⟨Z941,(R Z6348 u125 125),Z941,Z941⟩,⟨Z1809,(R Z7722 u125 125),Z1809,Z1809⟩,(R u122 Z2984 122)⟩,⟨⟨Z344,Z5266,Z344,Z344⟩,⟨(R Z1172 u21 21),(R Z6724 u105 105),(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R Z2025 u101 101),Z3337⟩,⟨⟨Z519,Z5706,Z519,Z519⟩,⟨(R Z1383 u59 59),(R Z7075 u105 105),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R u112 Z2274 112),Z3619⟩,⟨⟨Z693,(R Z5951 u125 125),Z693,Z693⟩,⟨(R u32 Z1575 32),(R Z7437 u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2460 48),Z3864⟩⟩,⟨⟨⟨Z190,Z5020,Z190,Z190⟩,⟨Z1005,(R Z6507 u105 105),Z1005,Z1005⟩,⟨Z1846,(R (R Z7807 u101 101) u125 125),Z1846,Z1846⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩,⟨⟨Z377,Z5369,Z377,Z377⟩,⟨(R u32 Z1219 32),(R Z6838 u125 125),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2058 112),Z3432⟩,⟨⟨Z557,Z5745,Z557,Z557⟩,⟨(R u32 Z1419 32),(R Z7152 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2314,Z3658⟩,⟨⟨Z724,Z6064,Z724,Z724⟩,⟨(R u32 Z1628 32),(R (R Z7482 u118 118) u125 125),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2482 112),Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4781,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z773,(R Z6165 u125 125),Z773,Z773⟩,⟨(R u96 Z1654 96),(R Z7556 u125 125),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2680 u114 114)⟩,⟨⟨Z287,Z5072,Z287,Z287⟩,⟨Z1037,(R Z6588 u119 119),Z1037,Z1037⟩,Z1929,Z3158⟩,⟨⟨Z459,Z5505,Z459,Z459⟩,⟨(R (R Z1304 u81 81) u121 121),Z6948,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R u122 Z2179 122),Z3500⟩,⟨⟨Z616,Z5808,Z616,Z616⟩,⟨(R Z1487 u21 21),(R (R Z7277 u105 105) u125 125),(R Z1487 u21 21),(R Z1487 u21 21)⟩,(R u112 Z2385 112),Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4906,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6280 u119 119),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1760 u97 97),(R Z7693 u119 119),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2841⟩,⟨⟨Z310,Z5177,Z310,Z310⟩,⟨(R u85 Z1122 85),(R (R Z6652 u105 105) u125 125),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z1976 u118 118),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z502,Z5604,Z502,Z502⟩,⟨(R u122 Z1343 122),(R (R Z7009 u101 101) u105 105),(R u122 Z1343 122),(R u122 Z1343 122)⟩,(R u48 Z2243 48),Z3568⟩,⟨⟨Z656,Z5862,Z656,Z656⟩,⟨(R u96 Z1546 96),(R Z7363 u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2429 112),Z3826⟩⟩,⟨⟨⟨Z178,Z4932,Z178,Z178⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6385 u119 119),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7747 u101 101) u125 125),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩,⟨⟨(R Z348 u69 69),Z5284,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1185 85),(R Z6757 u105 105),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R (R Z2029 u101 101) u119 119),Z3352⟩,⟨⟨Z539,Z5721,Z539,Z539⟩,⟨(R u123 Z1395 123),(R Z7100 u105 105),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u112 Z2281 112),Z3635⟩,⟨⟨Z702,Z5968,Z702,Z702⟩,⟨(R u32 Z1582 32),(R Z7452 u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2469 48),Z3874⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5053,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1016,(R Z6530 u125 125),Z1016,Z1016⟩,⟨Z1852,(R (R Z7822 u105 105) u125 125),Z1852,Z1852⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z382,Z5393,Z382,Z382⟩,⟨(R u96 Z1235 96),(R (R Z6862 u101 101) u125 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2067 112),Z3439⟩,⟨⟨Z561,Z5749,Z561,Z561⟩,⟨(R u32 Z1426 32),Z7177,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R Z2344 u105 105) u125 125),Z3675⟩,⟨⟨Z738,(R Z6084 u118 118),Z738,Z738⟩,⟨(R u32 Z1634 32),Z7512,(R u32 Z1634 32),(R u32 Z1634 32)⟩,Z2628,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4821,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z6216 u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),(R Z7587 u125 125),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2754⟩,⟨⟨Z291,Z5101,Z291,Z291⟩,⟨Z1041,(R (R Z6604 u101 101) u105 105),Z1041,Z1041⟩,Z1943,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z486,Z5538,Z486,Z486⟩,⟨Z1315,(R Z6964 u105 105),Z1315,Z1315⟩,Z2193,Z3506⟩,⟨⟨Z622,Z5813,Z622,Z622⟩,⟨(R u85 Z1503 85),(R Z7299 u101 101),(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u112 Z2389 112),Z3793⟩⟩,⟨⟨⟨Z159,Z4912,Z159,Z159⟩,⟨Z923,(R Z6318 u101 101),Z923,Z923⟩,⟨Z1765,(R (R Z7705 u101 101) u105 105),Z1765,Z1765⟩,Z2866⟩,⟨⟨Z320,Z5186,Z320,Z320⟩,⟨(R u85 Z1129 85),(R Z6672 u125 125),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z1990,Z3318⟩,⟨⟨Z506,Z5658,Z506,Z506⟩,⟨(R u122 Z1351 122),(R (R Z7017 u105 105) u118 118),(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u48 Z2253 48),Z3579⟩,⟨⟨(R Z666 u69 69),Z5866,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1556 96),(R (R Z7382 u105 105) u125 125),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2433 112),Z3831⟩⟩,⟨⟨⟨Z182,Z4947,Z182,Z182⟩,⟨(R (R Z985 u81 81) u115 115),(R Z6424 u105 105),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1822,(R (R Z7769 u101 101) u105 105),Z1822,Z1822⟩,(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z353,Z5309,Z353,Z353⟩,⟨(R Z1199 u119 119),(R Z6786 u105 105),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u48 Z2038 48),Z3393⟩,⟨⟨Z544,Z5728,Z544,Z544⟩,⟨(R u123 Z1401 123),(R Z7121 u105 105),(R u123 Z1401 123),(R u123 Z1401 123)⟩,Z2295,Z3642⟩,⟨⟨Z714,(R Z6012 u118 118),Z714,Z714⟩,⟨(R u96 Z1602 96),(R Z7460 u125 125),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2474 112),Z3878⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5057,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1021,(R Z6544 u105 105),Z1021,Z1021⟩,Z1860,(R u123 (R u122 Z3081 122) 123)⟩,⟨⟨Z391,Z5414,Z391,Z391⟩,⟨(R u96 Z1242 96),(R (R Z6880 u119 119) u125 125),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2074 112),Z3456⟩,⟨⟨Z565,Z5764,Z565,Z565⟩,⟨(R u96 Z1440 96),(R Z7201 u125 125),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2350 48),Z3704⟩,⟨⟨Z743,Z6108,Z743,Z743⟩,⟨(R u32 Z1642 32),(R Z7521 u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2648,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4857,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z6240,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7605 u101 101) u105 105),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2795⟩,⟨⟨(R Z295 u69 69),Z5143,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u117 (R u85 Z1083 85) 117),(R (R Z6616 u101 101) u119 119),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,Z1950,(R Z3233 u59 59)⟩,⟨⟨Z492,Z5557,Z492,Z492⟩,⟨Z1335,(R Z6988 u119 119),Z1335,Z1335⟩,(R Z2214 u59 59),Z3528⟩,⟨⟨(R u5 Z633 5),Z5830,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R Z1515 u125 125),(R Z7313 u105 105),(R Z1515 u125 125),(R Z1515 u125 125)⟩,(R u48 Z2403 48),Z3800⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4917,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z932 u81 81) u114 114),Z6328,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7713 u105 105) u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2892 u118 118)⟩,⟨⟨Z334,Z5230,Z334,Z334⟩,⟨Z1148,(R (R Z6686 u118 118) u125 125),Z1148,Z1148⟩,Z2001,Z3328⟩,⟨⟨Z510,Z5686,Z510,Z510⟩,⟨Z1360,(R (R Z7030 u118 118) u125 125),Z1360,Z1360⟩,(R u48 Z2260 48),Z3615⟩,⟨⟨Z671,Z5872,Z671,Z671⟩,⟨(R u96 Z1560 96),(R Z7416 u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2437 112),Z3860⟩⟩,⟨⟨⟨Z186,Z4987,Z186,Z186⟩,⟨Z992,Z6500,Z992,Z992⟩,⟨Z1840,(R (R Z7797 u101 101) u105 105),Z1840,Z1840⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩,⟨⟨Z359,Z5336,Z359,Z359⟩,⟨(R u32 Z1212 32),(R Z6805 u125 125),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2045 48),Z3399⟩,⟨⟨Z548,Z5734,Z548,Z548⟩,⟨(R u123 Z1405 123),(R Z7138 u105 105),(R u123 Z1405 123),(R u123 Z1405 123)⟩,Z2308,Z3649⟩,⟨⟨Z719,Z6036,Z719,Z719⟩,⟨(R u96 Z1606 96),(R (R Z7469 u105 105) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2478 112),Z3882⟩⟩,⟨⟨⟨(R u5 Z251 5),Z5062,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨Z1025,(R Z6553 u119 119),Z1025,Z1025⟩,Z1866,Z3108⟩,⟨⟨Z405,Z5460,Z405,Z405⟩,⟨Z1254,(R Z6900 u125 125),Z1254,Z1254⟩,(R u57 Z2089 57),Z3467⟩,⟨⟨Z591,Z5787,Z591,Z591⟩,⟨(R u96 Z1450 96),(R Z7247 u125 125),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2360 48),Z3715⟩,⟨⟨Z748,Z6136,Z748,Z748⟩,⟨(R u96 Z1646 96),(R Z7538 u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2671,Z4769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25170 ok25170)
