import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s26582 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7822320299542938452008) (lf 90119) (lf 90119)) (node (lf 1378133375436881971) (lf 141303083483244) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134704738771141) (lf 7748398205363540017174) (lf 134704738771141) (lf 134704738771141)) (lf 1056881)) (node (node (lf 113261375897743) (lf 9298140897932261146678) (lf 113261375897743) (lf 113261375897743)) (node (lf 16711622837) (lf 9224110701968642834440) (lf 16711622837) (lf 16711622837)) (node (lf 16846119115) (lf 107763145932836) (lf 16846119115) (lf 16846119115)) (lf 3277107)) (node (node (lf 14698373277) (lf 765700456466169864) (lf 14698373277) (lf 14698373277)) (node (lf 1548465) (lf 891795199121080334) (lf 1548465) (lf 1548465)) (node (lf 15369543845) (lf 7748515309948968140842) (lf 15369543845) (lf 15369543845)) (lf 6198790635077291409424)) (node (node (lf 1342104577880981547) (lf 108862658322468) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 121509793849541) (lf 90169885884436) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104664461525) (lf 9002956971651933814852) (lf 139104664461525) (lf 139104664461525)) (lf 7379472332187444281368))) (node (node (node (lf 40134925950983) (lf 7822230229749414133804) (lf 40134925950983) (lf 40134925950983)) (node (lf 64324987412517) (lf 1062964971585765458) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415255) (lf 1107993270539550742) (lf 135804250415255) (lf 135804250415255)) (lf 3449251)) (node (node (lf 46732801187861) (lf 8855355999663247949896) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001528610995) (lf 93467615510536) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832738461) (lf 8707809048879858073636) (lf 14832738461) (lf 14832738461)) (lf 3244363)) (node (node (lf 86441664369572614550765582) (lf 1157562552315494408) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 11141234702) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846250155) (lf 115460130095146) (lf 16846250155) (lf 16846250155)) (lf 7600761199080276983824)) (node (node (lf 7315234859) (lf 2105510) (lf 7315234859) (lf 7315234859)) (node (lf 122609439662223) (lf 7453286327881157722132) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144050111280234678) (lf 1062964974068793426) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9371909843336049639448))) (node (node (node (lf 900812294652559497) (lf 8855392013067104190508) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 9002857885867424759972) (lf 141303754948724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385289) (lf 1108000967121059862) (lf 5973385289) (lf 5973385289)) (lf 3277077)) (node (node (lf 47830836387863) (lf 8855419052257054507084) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 9224254817156718952456) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 882803394640117810) (lf 17114587351) (lf 17114587351)) (lf 3375457)) (node (node (lf 160532187643941) (lf 1157559254183215118) (lf 160532187643941) (lf 160532187643941)) (node (lf 110514274869385) (lf 8707745986390446866446) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127393965) (lf 909835988325974066) (lf 139104127393965) (lf 139104127393965)) (lf 7822230214356251344912)) (node (node (lf 1360121175547961358) (lf 17248370730) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 16174948557) (lf 1126008768426885140) (lf 16174948557) (lf 16174948557)) (node (lf 140204578791611) (lf 1108015264262094922) (lf 140204578791611) (lf 140204578791611)) (lf 7527082315773431414812))) (node (node (node (lf 43431850270727) (lf 8855337974269622157364) (lf 43431850270727) (lf 43431850270727)) (node (lf 135802505322663) (lf 9002677715489687502856) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844770185290) (lf 891806195713916964) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3522847)) (node (node (lf 117659959279767) (lf 9372026971011221946454) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819325087) (lf 129751499767816) (lf 12819325087) (lf 12819325087)) (node (lf 1810593) (lf 14094221394) (lf 1810593) (lf 1810593)) (lf 3408249)) (node (node (lf 1384489) (lf 945844442366623764) (lf 1384489) (lf 1384489)) (node (lf 129207314784459) (lf 9002956941965119864846) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880275) (lf 129754318340146) (lf 16577880275) (lf 16577880275)) (lf 7822122132363240767512)) (node (node (lf 7583703087) (lf 909834887673495620) (lf 7583703087) (lf 7583703087)) (node (lf 133055538430163) (lf 7231862349700968775702) (lf 133055538430163) (lf 133055538430163)) (node (lf 139105067245757) (lf 16779231354) (lf 139105067245757) (lf 139105067245757)) (lf 7527046288075924013086)))) (node (node (node (node (lf 1613961) (lf 8855392010868080934952) (lf 1613961) (lf 1613961)) (node (lf 102816619602099) (lf 17248993478) (lf 102816619602099) (lf 102816619602099)) (node (lf 8117540287063797563540) (lf 7231925400095752077334) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2105585)) (node (node (lf 5435957257) (lf 8855337977568157040698) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 108862792335368) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 945864784405479460) (lf 6241869853) (lf 6241869853)) (lf 3359031)) (node (node (lf 14631256220) (lf 1157532865501102088) (lf 14631256220) (lf 14631256220)) (node (lf 1515681) (lf 82472901722126) (lf 1515681) (lf 1515681)) (node (lf 925737) (lf 1107993271881728042) (lf 925737) (lf 925737)) (lf 7379382255796850196496)) (node (node (lf 102816082665643) (lf 17248321572) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132676) (lf 945847191145693204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298276040563618513076) (lf 9003074065242245660740) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 9371720692151699734552))) (node (node (node (lf 9740205143287027277830) (lf 8043618180232095678508) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101716973740197) (lf 1157559258746617938) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 13288783894) (lf 118211661586583) (lf 118211661586583)) (lf 3383707)) (node (node (lf 10537345173) (lf 9150539933640156676168) (lf 10537345173) (lf 10537345173)) (node (lf 12550824107) (lf 7453286321284087955464) (lf 12550824107) (lf 12550824107)) (node (lf 8523604059) (lf 9224434976534976888868) (lf 8523604059) (lf 8523604059)) (lf 3162451)) (node (node (lf 8191210140627843072142) (lf 765700456868823054) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15369576645) (lf 7748398200965493506062) (lf 15369576645) (lf 15369576645)) (node (lf 68727060930637) (lf 1108015262114611242) (lf 68727060930637) (lf 68727060930637)) (lf 7526983229984559317008)) (node (node (lf 103915460059301) (lf 882798996258062378) (lf 103915460059301) (lf 103915460059301)) (node (lf 999913480378728590) (lf 9002812830075578630164) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153058410315055288) (lf 15839314028) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 7526983236581629083676))) (node (node (node (lf 2885804043) (lf 9371927868729675431980) (lf 2885804043) (lf 2885804043)) (node (lf 9002857885867424645268) (lf 6567680476157833232392) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 137449020801046) (lf 14564384969) (lf 14564384969)) (lf 3211543)) (node (node (lf 47832447049751) (lf 9372026965513663807564) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 13288669192) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 135251876954162) (lf 17114587295) (lf 17114587295)) (lf 3244397)) (node (node (lf 125905692598437) (lf 738678859507204116) (lf 125905692598437) (lf 125905692598437)) (node (lf 7969930299079227113608) (lf 909835985910054926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9298240007368015970476) (lf 1098987172675878962) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 9298077826646756917264)) (node (node (lf 105015105904807) (lf 882803394304573490) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948497) (lf 8707809040083765051412) (lf 16174948497) (lf 16174948497)) (node (lf 9372081034555501134042) (lf 1108019662308671562) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 7600977378459460927516))) (node (node (node (lf 43433863667727) (lf 9298077846437966217268) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925142) (lf 891795198718427144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853203) (lf 1107978977827700772) (lf 14832853203) (lf 14832853203)) (lf 3260709)) (node (node (lf 84628054252200188107210772) (lf 9298276025712291807322) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325175) (lf 137448081276936) (lf 17114325175) (lf 17114325175)) (node (lf 2105553) (lf 16375922804) (lf 2105553) (lf 2105553)) (lf 3277179)) (node (node (lf 97318121824421) (lf 1098966829697499156) (lf 97318121824421) (lf 97318121824421)) (node (lf 128656686547147) (lf 16509943822) (lf 128656686547147) (lf 128656686547147)) (node (lf 16309182643) (lf 909835989533933636) (lf 16309182643) (lf 16309182643)) (lf 9371648634557661675544)) (node (node (lf 11879702701) (lf 1062957275004371012) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 9002749780780306956310) (lf 46734814781461) (lf 46734814781461)) (lf 9445872513900345000124) (lf 9372026940224896368670)))) (node (node (node (node (lf 107763146588296) (lf 9371927866530652176424) (lf 107763146588296) (lf 107763146588296)) (node (lf 102266796671155) (lf 1062960573539254346) (lf 102266796671155) (lf 102266796671155)) (node (lf 9003002018649834291348) (lf 8707664925995200561174) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227907)) (node (node (lf 792721505079378056) (lf 9150503897146556252218) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 103916399648939) (lf 1098969577671262216) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853205) (lf 135253219115044) (lf 14832853205) (lf 14832853205)) (lf 3408193)) (node (node (lf 10478164998020239958036) (lf 945844441561317384) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 2105505) (lf 7453223274187839537166) (lf 2105505) (lf 2105505)) (node (lf 8121098313) (lf 1062958375119978538) (lf 8121098313) (lf 8121098313)) (lf 8043465042451602014224)) (node (node (lf 128654538801323) (lf 97867676262450) (lf 128654538801323) (lf 128654538801323)) (node (lf 1062970472097464516) (lf 135251071500308) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298276040562678857908) (lf 16510386244) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 7600977376260437671960))) (node (node (node (lf 13490069641) (lf 8855337969871575646252) (lf 13490069641) (lf 13490069641)) (node (lf 134702859460787) (lf 15839010924) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116066455) (lf 7748542320551616135190) (lf 135804116066455) (lf 135804116066455)) (lf 3178765)) (node (node (lf 12147990677) (lf 9372026963314640552008) (lf 12147990677) (lf 12147990677)) (node (lf 9224227824150620029098) (lf 9002812823478508863496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376054815) (lf 1108019659758534692) (lf 6376054815) (lf 6376054815)) (lf 3293523)) (node (node (lf 270361) (lf 1157532865903755278) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 7231925395697705566222) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441600868396) (lf 1108019660161187882) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 6641584550441164013584)) (node (node (lf 130304812884133) (lf 108863060713514) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448841) (lf 8707745989688981749780) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979451) (lf 16778838138) (lf 69827377979451) (lf 69827377979451)) (lf 6641602571436743295004))) (node (node (node (lf 3020136465) (lf 9298276000423524368428) (lf 3020136465) (lf 3020136465)) (node (lf 101717107957911) (lf 7748272096877392019464) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885013) (lf 882796797436133412) (lf 16711885013) (lf 16711885013)) (lf 3408153)) (node (node (lf 10256777044239291965446) (lf 8855419056655101018196) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341791) (lf 7748542312855034740744) (lf 4228341791) (lf 4228341791)) (node (lf 1827037) (lf 135253084913732) (lf 1827037) (lf 1827037)) (lf 3375473)) (node (node (lf 12148121765) (lf 765700457271476244) (lf 12148121765) (lf 12148121765)) (node (lf 972891882211803272) (lf 1098987170259959822) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 140753663525040) (lf 8707773027779420438578) (lf 140753663525040) (lf 140753663525040)) (lf 9371927853336512643088)) (node (node (lf 7010555477762724118670) (lf 945853789087875122) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 185823237144659) (lf 9003074038853966594068) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298289549712696230074) (lf 1108015264798965842) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 9298077833243826683932))) (node (node (node (lf 96217938927759) (lf 9298140896832749518900) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639541) (lf 6272631650169745866760) (lf 8120639541) (lf 8120639541)) (node (lf 122610245066955) (lf 7453286336677250744356) (lf 122610245066955) (lf 122610245066955)) (lf 3244331)) (node (node (lf 119307280507029) (lf 9372081028500401651824) (lf 119307280507029) (lf 119307280507029)) (node (lf 516153) (lf 891794099609436174) (lf 516153) (lf 516153)) (node (lf 1990885) (lf 891810594163146794) (lf 1990885) (lf 1990885)) (lf 3391869)) (node (node (lf 101716168335497) (lf 765700457405693974) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710789) (lf 6567716511551922028564) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867061) (lf 1126008771648110660) (lf 68727597867061) (lf 68727597867061)) (lf 7526983234382605828120)) (node (node (lf 11879686313) (lf 1098986072023400516) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400518164) (lf 945847191279910934) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1720445434923532350) (lf 7822230227550390878248)))) (node (node (node (node (lf 1122313) (lf 9298275998224501112872) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1157559258209747018) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 7748515298953851863062) (lf 119311441748167) (lf 119311441748167)) (lf 3318163)) (node (node (lf 1220629) (lf 9150666026733141884986) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 891806193834868744) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832804045) (lf 111061680865316) (lf 14832804045) (lf 14832804045)) (lf 3260741)) (node (node (lf 990895282853224596) (lf 17248092168) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1459212463857270853) (lf 9002749776382260445198) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16846266603) (lf 8707773023381373927466) (lf 16846266603) (lf 16846266603)) (lf 5829873768000938803216)) (node (node (lf 3288703019) (lf 111061815795786) (lf 3288703019) (lf 3288703019)) (node (lf 114912858300559) (lf 7453250299084138692628) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144050661371822294) (lf 1062960576022282314) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7896134288639582126104))) (node (node (node (lf 92919001391241) (lf 8855355984270085161004) (lf 92919001391241) (lf 92919001391241)) (node (lf 134702591025317) (lf 17248977012) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 9224281846451064619030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211535)) (node (node (lf 954862087519273109) (lf 7896161338824648720460) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8389107741) (lf 7453367386077380771848) (lf 8389107741) (lf 8389107741)) (node (lf 14967070927) (lf 909820594357878826) (lf 14967070927) (lf 14967070927)) (lf 3359063)) (node (node (lf 1319057) (lf 1062938032275816462) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 9224173755661961019406) (lf 1646665) (lf 1646665)) (node (lf 132507057823949) (lf 7748515314347014651954) (lf 132507057823949) (lf 132507057823949)) (lf 7600833256674315042832)) (node (node (lf 1062952877965025450) (lf 1157540564364312618) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14027448521) (lf 909835986312708116) (lf 14027448521) (lf 14027448521)) (node (lf 1702429936633724986) (lf 115462277578826) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 8855211860285916020764))) (node (node (node (lf 1206988891270283274) (lf 9371927869829187059758) (lf 1206988891270283274) (lf 1206988891270283274)) (node (lf 100617327796375) (lf 6567707497755597504520) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1098969579550310436) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 118209782210711) (lf 9372026969911710318676) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 9224281838754483224584) (lf 8523341871) (lf 8523341871)) (node (lf 1826977) (lf 945866983562952778) (lf 1826977) (lf 1826977)) (lf 3277173)) (node (node (lf 100067236446375) (lf 882794047583322132) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486237360156401674) (lf 111060204470286) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16846332147) (lf 8707809056576439468082) (lf 16846332147) (lf 16846332147)) (lf 6346382606463792283672)) (node (node (lf 855780697969049742) (lf 1098976176418750514) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 133605361361107) (lf 137448886583316) (lf 133605361361107) (lf 133605361361107)) (node (lf 114852675792889672658288700) (lf 134156257230956) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9372026939125384740892))) (node (node (node (lf 95668115996815) (lf 8043618185729653817398) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416639129) (lf 8707601867903835865096) (lf 12416639129) (lf 12416639129)) (node (lf 16846151899) (lf 9224173767756588924964) (lf 16846151899) (lf 16846151899)) (lf 3457327)) (node (node (lf 7969822190145161576584) (lf 725157614459142152) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564849) (lf 9002677718788222386190) (lf 1564849) (lf 1564849)) (node (lf 15906676933) (lf 97867943788586) (lf 15906676933) (lf 15906676933)) (lf 3383707)) (node (node (lf 828755251310133384) (lf 1157562553255018518) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6241755205) (lf 82473304375316) (lf 6241755205) (lf 6241755205)) (node (lf 1675407238955171892) (lf 9002920942854914785348) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 6715371531134182948888)) (node (node (lf 16174686377) (lf 111063962566689) (lf 16174686377) (lf 16174686377)) (node (lf 134705007206611) (lf 6567806584643981230102) (lf 134705007206611) (lf 134705007206611)) (lf 1153061708849987774) (lf 8855274917277769089064))))) (node (node (node (node (node (lf 17314168838) (lf 9371846801737359360040) (lf 17314168838) (lf 17314168838)) (node (lf 168228903354419) (lf 1622177) (lf 168228903354419) (lf 168228903354419)) (node (lf 134705007206597) (lf 93468555034646) (lf 134705007206597) (lf 134705007206597)) (lf 2105599)) (node (node (lf 1187857) (lf 9372026953419035902006) (lf 1187857) (lf 1187857)) (node (lf 12416524441) (lf 765703205245239304) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675210) (lf 1107993271479074852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309875)) (node (node (lf 12483543196) (lf 1157518571849728008) (lf 12483543196) (lf 12483543196)) (node (lf 1548449) (lf 7453160223793056235534) (lf 1548449) (lf 1548449)) (node (lf 1099008066820014244) (lf 8707746001783609655338) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 6346364587667236257808)) (node (node (lf 1342097980676988938) (lf 909817295487451172) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 130305886871749) (lf 9224110708565712601108) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664330421) (lf 1108000970208067652) (lf 139104664330421) (lf 139104664330421)) (lf 7527046284777389129752))) (node (node (node (lf 22541666230281) (lf 8855247897879028072492) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412501) (lf 1157554860700041298) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609976631495) (lf 9224254824853300346902) (lf 122609976631495) (lf 122609976631495)) (lf 3482023)) (node (node (lf 1243022086335823893) (lf 9298077857433082495048) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819325099) (lf 9224137723566407106568) (lf 12819325099) (lf 12819325099)) (node (lf 16980353181) (lf 115459727441956) (lf 16980353181) (lf 16980353181)) (lf 3260747)) (node (node (lf 10671546511) (lf 725160913396727822) (lf 10671546511) (lf 10671546511)) (node (lf 125907840344261) (lf 7231889366900686536718) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772246187) (lf 9002956957358282653738) (lf 15772246187) (lf 15772246187)) (lf 7822122127965194256400)) (node (node (lf 7315234853) (lf 16510140577) (lf 7315234853) (lf 7315234853)) (node (lf 999913480378728646) (lf 7748434233061047418900) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2039929) (lf 14094483538) (lf 2039929) (lf 2039929)) (lf 9372026936926361485336))) (node (node (node (lf 122891) (lf 9150539918246993887276) (lf 122891) (lf 122891)) (node (lf 9002857885867424759956) (lf 1157562559563251828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901717) (lf 9224317875248083648534) (lf 8120901717) (lf 8120901717)) (lf 3293461)) (node (node (lf 30238247673863) (lf 9150566957436944203852) (lf 30238247673863) (lf 30238247673863)) (node (lf 12685058221) (lf 909835985507401736) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 945853789423419442) (lf 14967038111) (lf 14967038111)) (lf 3408225)) (node (node (lf 160532187676709) (lf 135250735906830) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614601) (lf 107761669537806) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298240007368016167116) (lf 945864785345003570) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 7527172381168909221904)) (node (node (lf 97318524510375) (lf 1098971778372239402) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432081) (lf 111060607123476) (lf 14027432081) (lf 14027432081)) (node (lf 140204578660539) (lf 134153975529546) (lf 140204578660539) (lf 140204578660539)) (lf 7822230220953321111580))) (node (node (node (lf 25840603766799) (lf 9150485879449511854132) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968320663) (lf 1107966881320566792) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388745191374922) (lf 7453250307880231714852) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3178789)) (node (node (lf 1253401) (lf 9150666044325327929434) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 1108015259832909832) (lf 17114325179) (lf 17114325179)) (node (lf 1777873) (lf 1098993768940339282) (lf 1777873) (lf 1777873)) (lf 3424633)) (node (node (lf 26940786647049) (lf 1157540562887917588) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314800843) (lf 129751902421006) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 134152364916786) (lf 16577880243) (lf 16577880243)) (lf 7895909108658213191704)) (node (node (lf 3288702993) (lf 1157536168062566468) (lf 3288702993) (lf 3288702993)) (node (lf 133055538446547) (lf 7453223278585886048278) (lf 133055538446547) (lf 133055538446547)) (node (lf 139105067180253) (lf 1126035163148402804) (lf 139105067180253) (lf 139105067180253)) (lf 7527091324072197799966)))) (node (node (node (node (lf 1351829) (lf 9150539916047970631720) (lf 1351829) (lf 1351829)) (node (lf 133602945179827) (lf 141304023007354) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002018649834406036) (lf 891810592820969494) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162371)) (node (node (lf 82209907429036952849072136) (lf 9150485882748046737466) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638576115755) (lf 945847190340386824) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 1062958374717325348) (lf 8389369941) (lf 8389369941)) (lf 3359035)) (node (node (lf 14631256222) (lf 108862456791048) (lf 14631256222) (lf 14631256222)) (node (lf 2105529) (lf 1107967981234864142) (lf 2105529) (lf 2105529)) (node (lf 991305) (lf 9224254835848416624682) (lf 991305) (lf 991305)) (lf 7526956208386795044880)) (node (node (lf 129205167038635) (lf 1157559255659610148) (lf 129205167038635) (lf 129205167038635)) (node (lf 990906280989769924) (lf 1062940781457539092) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9298276040563618382004) (lf 1108015263859441732) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7527082313574408159256))) (node (node (node (lf 9740205152083120300038) (lf 8855274919476792344620) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 134702591025331) (lf 135254024396882) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164759) (lf 1098987170796830742) (lf 135804116164759) (lf 135804116164759)) (lf 3178761)) (node (node (lf 12147957909) (lf 9298140907827865796680) (lf 12147957909) (lf 12147957909)) (node (lf 138001260109995) (lf 7748434226463977652232) (lf 138001260109995) (lf 138001260109995)) (node (lf 6376087583) (lf 134151425392676) (lf 6376087583) (lf 6376087583)) (lf 3195219)) (node (node (lf 1318945) (lf 801729253887852558) (lf 1318945) (lf 1318945)) (node (lf 14295867589) (lf 8707628892800135020558) (lf 14295867589) (lf 14295867589)) (node (lf 68727060930605) (lf 134151828045866) (lf 68727060930605) (lf 68727060930605)) (lf 7895918111459421437968)) (node (node (lf 130303739125925) (lf 1157532867782803498) (lf 130303739125925) (lf 130303739125925)) (node (lf 999913480378695822) (lf 1107983374800535572) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1153058410180837560) (lf 1126029662503256172) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 7600770212876601507868))) (node (node (node (lf 5033287691) (lf 9150666019036560490540) (lf 5033287691) (lf 5033287691)) (node (lf 1499191) (lf 7231763262812585050120) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 1108019658819010582) (lf 16711885015) (lf 16711885015)) (lf 3277079)) (node (node (lf 10256632915856673923078) (lf 9298276018015710412876) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16980091053) (lf 1098987169857306632) (lf 16980091053) (lf 16980091053)) (node (lf 778329) (lf 945863685028069444) (lf 778329) (lf 778329)) (lf 3309933)) (node (node (lf 12148088997) (lf 1157515274120101908) (lf 12148088997) (lf 12148088997)) (node (lf 936859236700815496) (lf 945864782929084430) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298226494919463764140) (lf 135253219229746) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 9371864802941729341456)) (node (node (lf 96218744414351) (lf 108863597846578) (lf 96218744414351) (lf 96218744414351)) (node (lf 8855378520966094717072) (lf 115458653700116) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9372081034555501134010) (lf 1126035160329830474) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 7822338307344378200092))) (node (node (node (lf 81604190059559036492267526) (lf 7822347327737772490804) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9076653869361651826838) (lf 7453160220494521352200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 9224137738959569895460) (lf 138003542139083) (lf 138003542139083)) (lf 3309861)) (node (node (lf 84628054252200188107210760) (lf 9372063002007264231514) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226783) (lf 1108019657879486472) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 2015398) (lf 1712289) (lf 1712289)) (lf 3309947)) (node (node (lf 101716168335525) (lf 1157559254585868308) (lf 101716168335525) (lf 101716168335525)) (node (lf 128657491853515) (lf 137448483930126) (lf 128657491853515) (lf 128657491853515)) (node (lf 9224480056519836713138) (lf 1062958376864809028) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 6198817661073102192664)) (node (node (lf 11879702697) (lf 1157554859760517188) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158293) (lf 1107975678353244182) (lf 64327135158293) (lf 64327135158293)) (lf 9445872513899808129212) (lf 7527046293573482151976)))) (node (node (node (node (lf 1006706695) (lf 9150666016837537234984) (lf 1006706695) (lf 1006706695)) (node (lf 133053122248883) (lf 13557309514) (lf 133053122248883) (lf 133053122248883)) (node (lf 1761367) (lf 97866601611286) (lf 1761367) (lf 1761367)) (lf 3252619)) (node (node (lf 936836693155233928) (lf 8855419042361449857082) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12685107379) (lf 135251071401992) (lf 12685107379) (lf 12685107379)) (node (lf 14832853197) (lf 1126008769500626980) (lf 14832853197) (lf 14832853197)) (lf 3506497)) (node (node (lf 12684861589) (lf 1157540562082611208) (lf 12684861589) (lf 12684861589)) (node (lf 9445588753034933305504) (lf 7748371179367729233934) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8121098281) (lf 13288947754) (lf 8121098281) (lf 8121098281)) (lf 8855121781696298680336)) (node (node (lf 128655344107691) (lf 107763280912452) (lf 128655344107691) (lf 128655344107691)) (node (lf 1062970472298815684) (lf 1125991176240840724) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 136905775308983) (lf 137452107808836) (lf 136905775308983) (lf 136905775308983)) (lf 7822338305145354944536))) (node (node (node (lf 11342651529) (lf 9150485875051465343020) (lf 11342651529) (lf 11342651529)) (node (lf 99517816152213) (lf 17248911468) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 8707773012386257649686) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244301)) (node (node (lf 14295474325) (lf 9298276015816687157320) (lf 14295474325) (lf 14295474325)) (node (lf 4094074909) (lf 1107983373995229192) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 1126035157779693604) (lf 6375989279) (lf 6375989279)) (lf 3342675)) (node (node (lf 1319071) (lf 108862456840206) (lf 1319071) (lf 1319071)) (node (lf 13826064583) (lf 8707664921597154050062) (lf 13826064583) (lf 13826064583)) (node (lf 1639371844329504812) (lf 1126035158182346794) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 6420241635954756255760)) (node (node (lf 846773498580123812) (lf 909820594022334506) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436416017) (lf 107762072190996) (lf 5436416017) (lf 5436416017)) (node (lf 68727731871803) (lf 135256306401396) (lf 68727731871803) (lf 68727731871803)) (lf 7379472334386467536924))) (node (node (node (lf 5167620113) (lf 9372080991117006307372) (lf 5167620113) (lf 5167620113)) (node (lf 101717107859607) (lf 78074452492296) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 108862792564772) (lf 16711885001) (lf 16711885001)) (lf 3375389)) (node (node (lf 100615985504407) (lf 9150566961834990714964) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341883) (lf 8707773004689676255240) (lf 8523341883) (lf 8523341883)) (node (lf 1827033) (lf 1622182) (lf 1827033) (lf 1827033)) (lf 3457393)) (node (node (lf 15369347237) (lf 1157518572655034388) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 1126008768024231950) (lf 1663051) (lf 1663051)) (node (lf 140753663295664) (lf 111062620389426) (lf 140753663295664) (lf 140753663295664)) (lf 9372026932528314974224)) (node (node (lf 855780697969082534) (lf 1062947379399721010) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 185823505580115) (lf 9224434967738883866644) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372076526007534436538) (lf 134154512400466) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 9371864809538799108124))) (node (node (node (lf 113810124972175) (lf 9371927873127721943092) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639513) (lf 6567779555349635563528) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 7748434241857140441124) (lf 14967070931) (lf 14967070931)) (lf 3260715)) (node (node (lf 119309428007049) (lf 9372081032898448162936) (lf 119309428007049) (lf 119309428007049)) (node (lf 96718788214909369626001440) (lf 7453151216593801478158) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990891) (lf 7453286339975785627690) (lf 1990891) (lf 1990891)) (lf 3416479)) (node (node (lf 6789194545579406164104) (lf 1157532866440626198) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5167996997) (lf 7231799298206673846292) (lf 5167996997) (lf 5167996997)) (node (lf 66528305913909) (lf 7748542345840383574084) (lf 66528305913909) (lf 66528305913909)) (lf 7822131139562495524888)) (node (node (lf 11879686289) (lf 1157559257807093828) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 1062940781591756822) (lf 119311307530437) (lf 119311307530437)) (lf 1720445434923302974) (lf 7896026211044618059816)))) (node (node (node (node (lf 13745036271623) (lf 9372062974519473537064) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339638579237) (lf 135253487525962) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 8707745990788493377558) (lf 119311441748119) (lf 119311441748119)) (lf 3326211)) (node (node (lf 29139004497941) (lf 9298239979323086733370) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845873339) (lf 7453250292487068925960) (lf 16845873339) (lf 16845873339)) (node (lf 16980353237) (lf 9002920925262728740900) (lf 16980353237) (lf 16980353237)) (lf 3293509)) (node (node (lf 1302559) (lf 1157559253780561928) (lf 1302559) (lf 1302559)) (node (lf 178125984563269) (lf 801732002666921998) (lf 178125984563269) (lf 178125984563269)) (node (lf 15906726091) (lf 111062083518506) (lf 15906726091) (lf 15906726091)) (lf 6420169578360718196752)) (node (node (lf 3020251173) (lf 141300801519690) (lf 3020251173) (lf 3020251173)) (node (lf 114912858267791) (lf 93468420816916) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144050661371822262) (lf 13557612618) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 8855401009271242670104))) (node (node (node (lf 110511187435657) (lf 9150503889449974857772) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702859460773) (lf 2015393) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798001593970114710) (lf 8707809041183276679190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 1237015) (lf 8855392030659290234956) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 8707745983091911983112) (lf 12685107381) (lf 12685107381)) (node (lf 17114587355) (lf 945849391376908330) (lf 17114587355) (lf 17114587355)) (lf 3359067)) (node (node (lf 1351717) (lf 10805690382) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 891820487888896014) (lf 4899512329) (lf 4899512329)) (node (lf 139104127590605) (lf 8707746006181656166450) (lf 139104127590605) (lf 139104127590605)) (lf 7822194185559232315408)) (node (node (lf 1062952877763674276) (lf 1062942981353209898) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16174948559) (lf 1062958373643583508) (lf 16174948559) (lf 16174948559)) (node (lf 140204713140411) (lf 9002956974950468698186) (lf 140204713140411) (lf 140204713140411)) (lf 9297933718055750565916))) (node (node (node (lf 1207006484530069514) (lf 9150666020136072118318) (lf 1207006484530069514) (lf 1207006484530069514)) (node (lf 135801968418983) (lf 891794099206782984) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072694859) (lf 135251071631396) (lf 67626072694859) (lf 67626072694859)) (lf 3359007)) (node (node (lf 100066162573463) (lf 9298276022413756923988) (lf 100066162573463) (lf 100066162573463)) (node (lf 8523341855) (lf 115457848393736) (lf 8523341855) (lf 8523341855)) (node (lf 1810649) (lf 13557350474) (lf 1810649) (lf 1810649)) (lf 3309941)) (node (node (lf 11678318759) (lf 1157532866306408468) (lf 11678318759) (lf 11678318759)) (node (lf 1486237360290619402) (lf 9002920913168100835342) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16443662547) (lf 115460666966066) (lf 16443662547) (lf 16443662547)) (lf 6420169582758764707864)) (node (node (lf 855780147877691534) (lf 1157559256599134258) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 1126035156705951764) (lf 133605361377491) (lf 133605361377491)) (node (lf 114852675792886373586534460) (lf 16510713964) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 6346436652957855711262))) (node (node (node (lf 113260302041231) (lf 9297996782744185028662) (lf 113260302041231) (lf 113260302041231)) (node (lf 16711622839) (lf 90169080578056) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855819) (lf 7453367401470543560740) (lf 138003407855819) (lf 138003407855819)) (lf 3162419)) (node (node (lf 7969822190145161560200) (lf 725160912994074632) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564833) (lf 1107966881723219982) (lf 1564833) (lf 1564833)) (node (lf 15906676901) (lf 9224173771055123808298) (lf 15906676901) (lf 15906676901)) (lf 3473791)) (node (node (lf 828759099802173576) (lf 91270472278052) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7315497029) (lf 9002686729286012026900) (lf 7315497029) (lf 7315497029)) (node (lf 139104664576213) (lf 9224281871739832057924) (lf 139104664576213) (lf 139104664576213)) (lf 7895963151853741735960)) (node (node (lf 16174686353) (lf 111063963279434) (lf 16174686353) (lf 16174686353)) (node (lf 121510330785941) (lf 7231889371298733047830) (lf 121510330785941) (lf 121510330785941)) (lf 2105473) (lf 9150422822457658785832))))) (node (node (node (node (node (lf 1220745) (lf 9298077839840896450600) (lf 1220745) (lf 1220745)) (node (lf 168229171789875) (lf 2105542) (lf 168229171789875) (lf 168229171789875)) (node (lf 134704470204565) (lf 1107978976888176662) (lf 134704470204565) (lf 134704470204565)) (lf 2105597)) (node (node (lf 1140973577) (lf 9372062982216054931510) (lf 1140973577) (lf 1140973577)) (node (lf 16711622825) (lf 801732002264268808) (lf 16711622825) (lf 16711622825)) (node (lf 6241869901) (lf 9224254832549881741348) (lf 6241869901) (lf 6241869901)) (lf 3326259)) (node (node (lf 14631026844) (lf 801729253485199368) (lf 14631026844) (lf 14631026844)) (node (lf 2105533) (lf 7748308128972945932302) (lf 2105533) (lf 2105533)) (node (lf 991345) (lf 107763548586026) (lf 991345) (lf 991345)) (lf 6641512492847125954576)) (node (node (lf 1342104577746755594) (lf 945846092506480676) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 130306960629963) (lf 801732003069575188) (lf 130306960629963) (lf 130306960629963)) (node (lf 134705544077493) (lf 9224317900536851087428) (lf 134705544077493) (lf 134705544077493)) (lf 7822194189957278826520))) (node (node (node (lf 40133852274697) (lf 9297969755648862617644) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987297813) (lf 17248698450) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068499) (lf 909835986446925846) (lf 135804653068499) (lf 135804653068499)) (lf 3514795)) (node (node (lf 1243039680132481045) (lf 9371864833728054919240) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 138001528610987) (lf 7231925392399170682888) (lf 138001528610987) (lf 138001528610987)) (node (lf 6376087639) (lf 1108000968060583972) (lf 6376087639) (lf 6376087639)) (lf 3293515)) (node (node (lf 12819095695) (lf 738678859104550926) (lf 12819095695) (lf 12819095695)) (node (lf 13758963909) (lf 891806194237521934) (lf 13758963909) (lf 13758963909)) (node (lf 1126029664986939562) (lf 1108000968463237162) (lf 1126029664986939562) (lf 1126029664986939562)) (lf 6198817656675055681552)) (node (node (lf 97318390292645) (lf 17248993446) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 8707664924895688933396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13872528070710125068344) (lf 1098993771087822930) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 6198817663272125448220))) (node (node (node (lf 352267) (lf 9298113870836938735660) (lf 352267) (lf 352267)) (node (lf 9002839869819446395028) (lf 141304023400570) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901657) (lf 1108015260772433942) (lf 8120901657) (lf 8120901657)) (lf 3326229)) (node (node (lf 47832447000599) (lf 9150666036628746534988) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 945864782526431240) (lf 12685058205) (lf 12685058205)) (node (lf 17114587343) (lf 1062947379735265330) (lf 17114587343) (lf 17114587343)) (lf 3514795)) (node (node (lf 99517413531813) (lf 141303754113038) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125705) (lf 9002893891570336563214) (lf 119310502125705) (lf 119310502125705)) (node (lf 9298240007368016167084) (lf 1062958375656849458) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 7600977371862391160848)) (node (node (lf 97318524510351) (lf 1157559256062263338) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948553) (lf 9002920916466635718676) (lf 16174948553) (lf 16174948553)) (node (lf 138005018534075) (lf 16510435402) (lf 138005018534075) (lf 138005018534075)) (lf 8855247889082935050268))) (node (node (node (lf 43432789811215) (lf 7822338320538517733428) (lf 43432789811215) (lf 43432789811215)) (node (lf 7010591510958326464662) (lf 6051207670890045292552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 7748398213060121411620) (lf 121510733439179) (lf 121510733439179)) (lf 3195173)) (node (node (lf 13745439023113) (lf 9298239996915272777818) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 134149546344456) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 1126015366704611410) (lf 2105561) (lf 2105561)) (lf 3187075)) (node (node (lf 3288670245) (lf 10805739540) (lf 3288670245) (lf 3288670245)) (node (lf 1053962173398221003) (lf 1108015260235563022) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846315731) (lf 16510238770) (lf 16846315731) (lf 16846315731)) (lf 8043483061248158040088)) (node (node (lf 3288670225) (lf 945863684692525124) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 7748371183765775745046) (lf 1744981) (lf 1744981)) (lf 139105067180221) (lf 7600977379558972555294)))) (node (node (node (node (lf 1613973) (lf 9298113868637915480104) (lf 1613973) (lf 1613973)) (node (lf 133603213615283) (lf 945866983227408458) (lf 133603213615283) (lf 133603213615283)) (node (lf 9002984002601856041108) (lf 7453286328980669349910) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3187075)) (node (node (lf 114910844559503) (lf 9298059835337991585850) (lf 114910844559503) (lf 114910844559503)) (node (lf 67623924949035) (lf 1062940780652232712) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820701) (lf 13288898596) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 1286173) (lf 141300532838408) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 6272631653468280750094) (lf 1450145) (lf 1450145)) (node (lf 991273) (lf 909835987789103146) (lf 991273) (lf 991273)) (lf 7822104113566684741648)) (node (node (lf 129205167055019) (lf 1157562554194542628) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062963875027697860) (lf 11141283860) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9150688575524852891828) (lf 9224434994127162933316) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 7896017195049270280216))) (node (node (node (lf 9740205152083657170950) (lf 9371783753541599313964) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103915996995749) (lf 141303754670162) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653068487) (lf 135253219000342) (lf 135804653068487) (lf 135804653068487)) (lf 3211529)) (node (node (lf 14295441557) (lf 9371927884122838220872) (lf 14295441557) (lf 14295441557)) (node (lf 16845856947) (lf 8707664918298619166728) (lf 16845856947) (lf 16845856947)) (node (lf 6376054863) (lf 16510124068) (lf 6376054863) (lf 6376054863)) (lf 3227987)) (node (node (lf 270367) (lf 882794047180668942) (lf 270367) (lf 270367)) (node (lf 15369609413) (lf 93468018163726) (lf 15369609413) (lf 15369609413)) (node (lf 62129722466349) (lf 16510173226) (lf 62129722466349) (lf 62129722466349)) (lf 8043492064049366286352)) (node (node (lf 130304812884139) (lf 108863060000801) (lf 130304812884139) (lf 130304812884139)) (node (lf 999912930287337614) (lf 9224173758960495902740) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2056315) (lf 16376184948) (lf 2056315) (lf 2056315)) (lf 7895918118056491204636))) (node (node (node (lf 5033517067) (lf 9298239971626505338924) (lf 5033517067) (lf 5033517067)) (node (lf 1396149973103861782) (lf 891790800671850504) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 14564384921) (lf 1126035156840169494) (lf 14564384921) (lf 14564384921)) (lf 3326231)) (node (node (lf 10256777031044749778950) (lf 9372062994310682837068) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16980091037) (lf 135253218885640) (lf 16980091037) (lf 16980091037)) (node (lf 778321) (lf 13154697284) (lf 778321) (lf 778321)) (lf 3342701)) (node (node (lf 125906229469349) (lf 91270270844948) (lf 125906229469349) (lf 125906229469349)) (node (lf 972888033719779464) (lf 1062958373240930318) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9298240007367613317292) (lf 1126008770440151090) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 9150566924451595370512)) (node (node (lf 105015105904783) (lf 909824992068845618) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 1108000966986842132) (lf 1728595) (lf 1728595)) (node (lf 9372081034555501002938) (lf 129756465823826) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 8043699236229295472668))) (node (node (node (lf 81605370651179753903570950) (lf 8855392017465150701620) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3825655833) (lf 82472499068936) (lf 3825655833) (lf 3825655833)) (node (lf 14832853195) (lf 7231925407792333471780) (lf 14832853195) (lf 14832853195)) (lf 3326245)) (node (node (lf 84628054252200188107194376) (lf 9298276037806919712880) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325167) (lf 6051198666989325418510) (lf 17114325167) (lf 17114325167)) (node (lf 9445732885817342951584) (lf 16778575994) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342715)) (node (node (lf 92919941079177) (lf 135250735955988) (lf 92919941079177) (lf 92919941079177)) (node (lf 128657491869899) (lf 1108019658282139662) (lf 128657491869899) (lf 128657491869899)) (node (lf 2007157) (lf 13289160772) (lf 2007157) (lf 2007157)) (lf 6346391613663047041048)) (node (node (lf 11879702673) (lf 13154656324) (lf 11879702673) (lf 11879702673)) (node (lf 64327135043605) (lf 9224110709665224228886) (lf 64327135043605) (lf 64327135043605)) (lf 9445872510601273245884) (lf 9297933724652820332584)))) (node (node (node (node (lf 1543577607) (lf 9298239969427482083368) (lf 1543577607) (lf 1543577607)) (node (lf 133053390684339) (lf 17248632906) (lf 133053390684339) (lf 133053390684339)) (node (lf 48934106587159) (lf 9224173760060007530518) (lf 48934106587159) (lf 48934106587159)) (lf 3260675)) (node (node (lf 936845490254913678) (lf 9150566947541339553850) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 138001394393267) (lf 6567806576947399835656) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353243) (lf 7748542328248197529636) (lf 16980353243) (lf 16980353243)) (lf 3178821)) (node (node (lf 14832345237) (lf 1157554855733985288) (lf 14832345237) (lf 14832345237)) (node (lf 1613893) (lf 8707601871202370748430) (lf 1613893) (lf 1613893)) (node (lf 7583899689) (lf 135253219164202) (lf 7583899689) (lf 7583899689)) (lf 9297843639466133225488)) (node (node (lf 128655344124075) (lf 141300398866500) (lf 128655344124075) (lf 128655344124075)) (node (lf 1695823) (lf 6567806583544469602324) (lf 1695823) (lf 1695823)) (node (lf 135805995245751) (lf 1108019661906018372) (lf 135805995245751) (lf 135805995245751)) (lf 8855355973274968883224))) (node (node (node (lf 13490135177) (lf 7600977387255553949740) (lf 13490135177) (lf 13490135177)) (node (lf 134702322573477) (lf 141303754883180) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571222) (lf 111060741341206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293453)) (node (node (lf 117110136348821) (lf 9372062992111659581512) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107765) (lf 9224173752363426136072) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 882798996593606698) (lf 8523603999) (lf 8523603999)) (lf 3391829)) (node (node (lf 1319069) (lf 909815644944941070) (lf 1319069) (lf 1319069)) (node (lf 14362935495) (lf 97866064740366) (lf 14362935495) (lf 14362935495)) (node (lf 1639378441399271468) (lf 891820490304815154) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 7379472327789397770256)) (node (node (lf 8707709976289488486564) (lf 1157536166317735978) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7583965201) (lf 9002893894868871446548) (lf 7583965201) (lf 7583965201)) (node (lf 69827243499579) (lf 1126034060549767284) (lf 69827243499579) (lf 69827243499579)) (lf 7527046286976412385308))) (node (node (node (lf 5167751185) (lf 9150566940944269787182) (lf 5167751185) (lf 5167751185)) (node (lf 135802102669479) (lf 1107963582785634312) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564270233) (lf 945847192219435044) (lf 14564270233) (lf 14564270233)) (lf 3391773)) (node (node (lf 118208171548823) (lf 9150666041026793046100) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 111059801817096) (lf 4228309023) (lf 4228309023)) (node (lf 1827025) (lf 16510402726) (lf 1827025) (lf 1827025)) (lf 3482023)) (node (node (lf 1026919682631073957) (lf 801729254290505748) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1486237360290627659) (lf 7748542316153569624078) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1153054011597390000) (lf 1107996570953531442) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 5829873772398985314328)) (node (node (lf 792729753094504590) (lf 11946696754) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 185823505596499) (lf 134150351650836) (lf 185823505596499) (lf 185823505596499)) (node (lf 2072701) (lf 16510500946) (lf 2072701) (lf 2072701)) (lf 9298113862040845713436))) (node (node (node (lf 113811198713999) (lf 9298239976024551850036) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639157) (lf 7231862342004387381256) (lf 12416639157) (lf 12416639157)) (node (lf 138003676356811) (lf 8707664933691781955620) (lf 138003676356811) (lf 138003676356811)) (lf 3309867)) (node (node (lf 6789122479188201341064) (lf 88520216551438) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564861) (lf 7748299121773691174926) (lf 1564861) (lf 1564861)) (node (lf 16242262244) (lf 7748434245155675324458) (lf 16242262244) (lf 16242262244)) (lf 3506557)) (node (node (lf 828759099802173604) (lf 10805755926) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7315497035) (lf 891795199523733524) (lf 7315497035) (lf 7315497035)) (node (lf 68727329169461) (lf 8707773037675025088580) (lf 68727329169461) (lf 68727329169461)) (lf 7895918115857467949080)) (node (node (lf 16174686381) (lf 141303754555460) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771155) (lf 11141300246) (lf 134704738771155) (lf 134704738771155)) (lf 140204578889919) (lf 7379535391378320605224)))) (node (node (node (node (lf 22541129293831) (lf 7527055302971760164908) (lf 22541129293831) (lf 22541129293831)) (node (lf 33538661834789) (lf 141303754604618) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415303) (lf 107762206408726) (lf 135804250415303) (lf 135804250415303)) (lf 3350935)) (node (node (lf 46731190542357) (lf 9298276008120105762874) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 7748398197666958622728) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832803997) (lf 1107996570014007332) (lf 14832803997) (lf 14832803997)) (lf 3342661)) (node (node (lf 10551816850933027094542) (lf 135250735857672) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 178126521434181) (lf 882796795959738382) (lf 178126521434181) (lf 178126521434181)) (node (lf 15906726059) (lf 1107996570416660522) (lf 15906726059) (lf 15906726059)) (lf 6641530507245635469328)) (node (node (lf 59926403964965) (lf 115459862306898) (lf 59926403964965) (lf 59926403964965)) (node (lf 122609439695047) (lf 7231925398996240449556) (lf 122609439695047) (lf 122609439695047)) (node (lf 1117028513516011702) (lf 1098989373041311818) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 9150548914451132366872))) (node (node (node (lf 110512261177481) (lf 9298077842039919706156) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702322458773) (lf 2105590) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 115458787917846) (lf 5973401673) (lf 5973401673)) (lf 3375377)) (node (node (lf 17044108140551) (lf 9150539935839179931724) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685107373) (lf 107761266884616) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 11409866794) (lf 14967070879) (lf 14967070879)) (lf 3391835)) (node (node (lf 1315079681447624741) (lf 17248141326) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912455614661) (lf 7453367389375915655182) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590573) (lf 107764085456946) (lf 139104127590573) (lf 139104127590573)) (lf 7527055287578597376016)) (node (node (lf 1062952877965025444) (lf 1157554858015686698) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027448465) (lf 13288767508) (lf 14027448465) (lf 14027448465)) (node (lf 139105067163835) (lf 9224317903835385970762) (lf 139105067163835) (lf 139105067163835)) (lf 7527055294175667142684))) (node (node (node (lf 1207006484530167818) (lf 9372026949020989390894) (lf 1207006484530167818) (lf 1207006484530167818)) (node (lf 135801968418967) (lf 7453151213295266594824) (lf 135801968418967) (lf 135801968418967)) (node (lf 12765570287955625001034) (lf 6567806592340562624548) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3408159)) (node (node (lf 117658348617879) (lf 9372062998708729348180) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819325111) (lf 9002956938666584981512) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 135253487566922) (lf 1810641) (lf 1810641)) (lf 3342709)) (node (node (lf 12215189671) (lf 108862456889364) (lf 12215189671) (lf 12215189671)) (node (lf 120410416455883) (lf 8707809036785230168078) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662515) (lf 9002956961756329164850) (lf 16443662515) (lf 16443662515)) (lf 7379400274593406222360)) (node (node (lf 3288719405) (lf 1157562555134066738) (lf 3288719405) (lf 3288719405)) (node (lf 119861130461395) (lf 6272631657866327261206) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067245805) (lf 137454792163436) (lf 139105067245805) (lf 139105067245805)) (lf 6715371534432717832222))) (node (node (node (lf 113261375783055) (lf 7822338321638029361206) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416622761) (lf 9002749773083725561864) (lf 12416622761) (lf 12416622761)) (node (lf 14698569931) (lf 7748515306650433257508) (lf 14698569931) (lf 14698569931)) (lf 3195187)) (node (node (lf 12550660253) (lf 1157506477221642248) (lf 12550660253) (lf 12550660253)) (node (lf 2105535) (lf 6567716508253387145230) (lf 2105535) (lf 2105535)) (node (lf 16443547845) (lf 891820489767944234) (lf 16443547845) (lf 16443547845)) (lf 5756068777307456864272)) (node (node (lf 828759099802157192) (lf 801730904430362660) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7315628109) (lf 747687708029386772) (lf 7315628109) (lf 7315628109)) (node (lf 134706483601589) (lf 8707809066472044118084) (lf 134706483601589) (lf 134706483601589)) (lf 6420241640352802766872)) (node (node (lf 1466419) (lf 111063963017290) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 891806194774392854) (lf 134704470319301) (lf 134704470319301)) (lf 1056895) (lf 9297996775047603634216))))) (node (node (node (node (node (lf 1351817) (lf 9371864816135868874792) (lf 1351817) (lf 1351817)) (node (lf 168229171806259) (lf 16510402721) (lf 168229171806259) (lf 168229171806259)) (node (lf 9003002018649834406084) (lf 9224137731262988501014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105593)) (node (node (lf 5435957263) (lf 8043681238323460374586) (lf 5435957263) (lf 5435957263)) (node (lf 16711622809) (lf 882796795557085192) (lf 16711622809) (lf 16711622809)) (node (lf 8389369947) (lf 909835987386449956) (lf 8389369947) (lf 8389369947)) (lf 3424565)) (node (node (lf 119859250970780) (lf 882794046778015752) (lf 119859250970780) (lf 119859250970780)) (node (lf 1515697) (lf 8707538820807587446798) (lf 1515697) (lf 1515697)) (node (lf 925769) (lf 9002893906963499352106) (lf 925769) (lf 925769)) (lf 6715299469142098378768)) (node (node (lf 1342104577880973322) (lf 1157554857613033508) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 130306960629957) (lf 882796796362391572) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298276040563618513108) (lf 129755526299716) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 8043555118842196099096))) (node (node (node (lf 9740061028098951421958) (lf 7527109346167288709164) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 93091568025198314593222676) (lf 1098993768604794962) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164807) (lf 1062958373777801238) (lf 135804116164807) (lf 135804116164807)) (lf 3547567)) (node (node (lf 1243039680132513813) (lf 8855392028460266979400) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16845889723) (lf 891810591881445384) (lf 16845889723) (lf 16845889723)) (node (lf 6376087631) (lf 129753378816036) (lf 6376087631) (lf 6376087631)) (lf 3342667)) (node (node (lf 14966579343) (lf 91270270795790) (lf 14966579343) (lf 14966579343)) (node (lf 14295834821) (lf 7453250295785603809294) (lf 14295834821) (lf 14295834821)) (node (lf 1941613) (lf 129753781469226) (lf 1941613) (lf 1941613)) (lf 6346391609265000529936)) (node (node (lf 130304007577771) (lf 801734202965245994) (lf 130304007577771) (lf 130304007577771)) (node (lf 936862535504150670) (lf 97866467393556) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153058410315284664) (lf 1126015368852095058) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 6346391615862070296604))) (node (node (node (lf 614411) (lf 9298140892434703007788) (lf 614411) (lf 614411)) (node (lf 9002857884217955877012) (lf 6272532570977943535624) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384981) (lf 16510009366) (lf 14564384981) (lf 14564384981)) (lf 3162391)) (node (node (lf 30238650327047) (lf 9298239989218691383372) (lf 30238650327047) (lf 30238650327047)) (node (lf 16980091061) (lf 1062958372838277128) (lf 16980091061) (lf 16980091061)) (node (lf 14966972575) (lf 11946737714) (lf 14966972575) (lf 14966972575)) (lf 3539297)) (node (node (lf 11611218085) (lf 1125988427059118094) (lf 11611218085) (lf 11611218085)) (node (lf 972891882211819716) (lf 9224254820455253835790) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8855504637150434525356) (lf 13289013298) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 7822338300747308433424)) (node (node (lf 97318524477583) (lf 1157562554597195818) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399313) (lf 1107996568940265492) (lf 14027399313) (lf 14027399313)) (node (lf 138004481663163) (lf 137452510462026) (lf 138004481663163) (lf 138004481663163)) (lf 7527172387765978988572))) (node (node (node (lf 43433863553039) (lf 8855355988668131672116) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653869361651925158) (lf 6567716504954852261896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 93469494558756) (lf 138003542139091) (lf 138003542139091)) (lf 3227941)) (node (node (lf 31337759301653) (lf 9372026973210245202010) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292319) (lf 16509894664) (lf 12819292319) (lf 12819292319)) (node (lf 1777825) (lf 15839051884) (lf 1777825) (lf 1777825)) (lf 3219847)) (node (node (lf 2751766537) (lf 17248190484) (lf 2751766537) (lf 2751766537)) (node (lf 119860593524939) (lf 134149948997646) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846315699) (lf 137450899849266) (lf 16846315699) (lf 16846315699)) (lf 9297861658262689251352)) (node (node (lf 7583703057) (lf 1157540566109143108) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158341) (lf 90170020102166) (lf 64327135158341) (lf 64327135158341)) (lf 9445872513900345131196) (lf 7822338308443889827870)))) (node (node (node (node (lf 1613989) (lf 9298140890235679752232) (lf 1613989) (lf 1613989)) (node (lf 133603213631667) (lf 1157540566511796298) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 7748434234160559046678) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195139)) (node (node (lf 114910844559497) (lf 9371846811632964010042) (lf 114910844559497) (lf 114910844559497)) (node (lf 11585104751533025091634) (lf 11141185544) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8389369885) (lf 1098987171736354852) (lf 8389369885) (lf 8389369885)) (lf 3375425)) (node (node (lf 6241361941) (lf 909815644542287880) (lf 6241361941) (lf 6241361941)) (node (lf 2105521) (lf 7231862345302922264590) (lf 2105521) (lf 2105521)) (node (lf 598057) (lf 945864784808132650) (lf 598057) (lf 598057)) (lf 7895891089861657165840)) (node (node (lf 102266259734699) (lf 93469629751338) (lf 102266259734699) (lf 102266259734699)) (node (lf 1062970472298815690) (lf 1098969578476568596) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9298262528114529304756) (lf 134153572876356) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 7527091320773662916632))) (node (node (node (lf 11342585993) (lf 7527172396562072010796) (lf 11342585993) (lf 11342585993)) (node (lf 103915996995733) (lf 1157562557281550418) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976533143) (lf 1126008768561102870) (lf 122609976533143) (lf 122609976533143)) (lf 3326217)) (node (node (lf 117110136316053) (lf 9298239987019668127816) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845856939) (lf 97865662087176) (lf 16845856939) (lf 16845856939)) (node (lf 8523604055) (lf 137449960325156) (lf 8523604055) (lf 8523604055)) (lf 3277139)) (node (node (lf 270365) (lf 882783600947789838) (lf 270365) (lf 270365)) (node (lf 1026937276964864197) (lf 1107978976351305742) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 68726792233005) (lf 137450362978346) (lf 68726792233005) (lf 68726792233005)) (lf 6346436645261274316816)) (node (node (lf 130304007577765) (lf 108863060975658) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465225) (lf 891820488291549204) (lf 5436465225) (lf 5436465225)) (node (lf 69827377979483) (lf 2015430) (lf 69827377979483) (lf 69827377979483)) (lf 6346436651858344083484))) (node (node (node (lf 1946296331) (lf 9372026947921477763116) (lf 1946296331) (lf 1946296331)) (node (lf 101717107957927) (lf 7453124191697502322696) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 765703207124287524) (lf 14564368585) (lf 14564368585)) (lf 3375385)) (node (node (lf 10256777044238889312262) (lf 9372026966613175435342) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228341815) (lf 1126008767621578760) (lf 4228341815) (lf 4228341815)) (node (lf 106390194915959185433296928) (lf 1098986072358944836) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3285391)) (node (node (lf 15369314469) (lf 141298385453076) (lf 15369314469) (lf 15369314469)) (node (lf 972891882211819656) (lf 13288718350) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13577380161132188794928) (lf 7748542335944778924082) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 9298140877041540218896)) (node (node (lf 105015105872015) (lf 1157536166854606898) (lf 105015105872015) (lf 105015105872015)) (node (lf 1522266157846528083) (lf 129752305074196) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372081034554964132026) (lf 9003074072938827055186) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 8855355975473992138780))) (node (node (node (lf 81605370723237347941498886) (lf 9150566944242804670516) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8120639543) (lf 1107967980832210952) (lf 8120639543) (lf 8120639543)) (node (lf 16846135515) (lf 891810593760493604) (lf 16846135515) (lf 16846135515)) (lf 3162411)) (node (node (lf 84122774184073) (lf 9372063014101892137072) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325151) (lf 7231790287708884205582) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 7231925411090868355114) (lf 1925349) (lf 1925349)) (lf 3375485)) (node (node (lf 97318121824393) (lf 1157562553120800788) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 747680011447877652) (lf 1679437) (lf 1679437)) (node (lf 68727597867093) (lf 1098987173883838532) (lf 68727597867093) (lf 68727597867093)) (lf 6641539518842936737816)) (node (node (lf 16174686383) (lf 17248583748) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632900) (lf 108862792450070) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2089087) (lf 7379508369780556333096)))) (node (node (node (node (lf 1543626759) (lf 9372026945722454507560) (lf 1543626759) (lf 1543626759)) (node (lf 133053390700723) (lf 1098989370558283850) (lf 133053390700723) (lf 133053390700723)) (node (lf 1540282755513507862) (lf 7453367393773962166294) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3293443)) (node (node (lf 936845490254913672) (lf 9298140900131284402234) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12685107371) (lf 7231889363602151653384) (lf 12685107371) (lf 12685107371)) (node (lf 14832853149) (lf 8707773020082839044132) (lf 14832853149) (lf 14832853149)) (lf 3227973)) (node (node (lf 14832607389) (lf 10805641224) (lf 14832607389) (lf 14832607389)) (node (lf 46734412161093) (lf 90169483231246) (lf 46734412161093) (lf 46734412161093)) (node (lf 8120770601) (lf 7748542331546732412970) (lf 8120770601) (lf 8120770601)) (lf 9371630615761105649680)) (node (node (lf 1417261) (lf 13288915105) (lf 1417261) (lf 1417261)) (node (lf 114912858300615) (lf 891806194640175124) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204310192311) (lf 945866985710436426) (lf 140204310192311) (lf 140204310192311)) (lf 9298077831044803428376))) (node (node (node (lf 13490266249) (lf 7822338316140471222316) (lf 13490266249) (lf 13490266249)) (node (lf 134702322573461) (lf 1157562559026380908) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076770979996205891734) (lf 1107996569074483222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326221)) (node (node (lf 14295670933) (lf 9372081006510169096264) (lf 14295670933) (lf 14295670933)) (node (lf 8389107757) (lf 891820487486242824) (lf 8389107757) (lf 8389107757)) (node (lf 14967070935) (lf 108863061016618) (lf 14967070935) (lf 14967070935)) (lf 3424597)) (node (node (lf 1319065) (lf 945844441963970574) (lf 1319065) (lf 1319065)) (node (lf 14362984647) (lf 1107983374397882382) (lf 14362984647) (lf 14362984647)) (node (lf 139104127639757) (lf 7453367409167124955186) (lf 139104127639757) (lf 139104127639757)) (lf 7527046280379342618640)) (node (node (lf 1062946280693907620) (lf 945849391041364010) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448525) (lf 1107993270405333012) (lf 14027448525) (lf 14027448525)) (node (lf 1702428837122097210) (lf 8707809069770579001418) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7822194192156302082076))) (node (node (node (lf 5167751197) (lf 9298140893534214635566) (lf 5167751197) (lf 5167751197)) (node (lf 105015642841255) (lf 747678911130927112) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711884953) (lf 11141414948) (lf 16711884953) (lf 16711884953)) (lf 3440925)) (node (node (lf 118209782161559) (lf 9298239993616737894484) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 1107996568134959112) (lf 4228243487) (lf 4228243487)) (node (lf 2105567) (lf 137452242387066) (lf 2105567) (lf 2105567)) (lf 3178869)) (node (node (lf 100617059377319) (lf 1157522970701611028) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486230763086635018) (lf 8707773007988211138574) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16577896691) (lf 9224281861844227407922) (lf 16577896691) (lf 16577896691)) (lf 6198808653873847435288)) (node (node (lf 855780697969082510) (lf 17248436274) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 120410953392339) (lf 16509992980) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732084845) (lf 137453047332946) (lf 68727732084845) (lf 68727732084845)) (lf 9298239962830412316700))) (node (node (node (lf 113811198828687) (lf 9372026952319524274228) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639145) (lf 7453223270889304653832) (lf 12416639145) (lf 12416639145)) (node (lf 14967070923) (lf 97867541135396) (lf 14967070923) (lf 14967070923)) (lf 3326251)) (node (node (lf 7969822190145161576596) (lf 111061479989322) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564857) (lf 81373390077966) (lf 1564857) (lf 1564857)) (node (lf 16443613413) (lf 8707664936990316838954) (lf 16443613413) (lf 16443613413)) (lf 3359103)) (node (node (lf 792726454291169416) (lf 17248206870) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436448837) (lf 7748308132271480815636) (lf 5436448837) (lf 5436448837)) (node (lf 1675405039931916340) (lf 111063828348996) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 6346436649659320827928)) (node (node (lf 11879653521) (lf 1157562556342026308) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785989) (lf 135251071516694) (lf 121510330785989) (lf 121510330785989)) (lf 1153061709118423230) (lf 8043618178033072422952)))) (node (node (node (node (lf 40133852209159) (lf 7527082324569524437036) (lf 40133852209159) (lf 40133852209159)) (node (lf 29140480991253) (lf 1157562556744679498) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 9002893895968383074326) (lf 119311441649815) (lf 119311441649815)) (lf 3416479)) (node (node (lf 46732801155093) (lf 9372062984415078187066) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325107) (lf 8707628889501600137224) (lf 12819325107) (lf 12819325107)) (node (lf 16980353229) (lf 9224281854147646013476) (lf 16980353229) (lf 16980353229)) (lf 3162443)) (node (node (lf 10551960982613844549646) (lf 141303754063880) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 178126521466949) (lf 945847190743040014) (lf 178126521466949) (lf 178126521466949)) (node (lf 16846250187) (lf 9224281857446180896810) (lf 16846250187) (lf 16846250187)) (lf 7379400270195359711248)) (node (node (lf 4094009387) (lf 1360033) (lf 4094009387) (lf 4094009387)) (node (lf 113813078204559) (lf 891810592686751764) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144050661371592886) (lf 1126010970805583946) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9298122867041077215256))) (node (node (node (lf 110512261243017) (lf 9371864818334892130348) (lf 110512261243017) (lf 110512261243017)) (node (lf 6936804533563976614036) (lf 17249026170) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901719) (lf 9002956946363166375958) (lf 8120901719) (lf 8120901719)) (lf 3440913)) (node (node (lf 30238650343447) (lf 9298113888429124780108) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 1107993269600026632) (lf 12685107357) (lf 12685107357)) (node (lf 14967038159) (lf 135251340083242) (lf 14967038159) (lf 14967038159)) (lf 3318163)) (node (node (lf 160531650773029) (lf 1098966829294845966) (lf 160531650773029) (lf 160531650773029)) (node (lf 119310502125765) (lf 7748515294555805351950) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307497500845) (lf 9224254840246463135794) (lf 130307497500845) (lf 130307497500845)) (lf 7527082309176361648144)) (node (node (lf 1433647) (lf 11409825834) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1098987170662613012) (lf 14027432137) (lf 14027432137)) (node (lf 139105067032763) (lf 129755928952906) (lf 139105067032763) (lf 139105067032763)) (lf 7600842270470639566876))) (node (node (node (lf 1171471) (lf 9298276001523035996206) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 81372987424776) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844770185298) (lf 7231889378995314442276) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3490079)) (node (node (lf 117659959230615) (lf 9298140915524447191126) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819325103) (lf 9224317867551502254088) (lf 12819325103) (lf 12819325103)) (node (lf 2105565) (lf 1062964971921309778) (lf 2105565) (lf 2105565)) (lf 3252619)) (node (node (lf 12215238823) (lf 909815645347594260) (lf 12215238823) (lf 12215238823)) (node (lf 129206509478091) (lf 115458251046926) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846348531) (lf 1108000969000108082) (lf 16846348531) (lf 16846348531)) (lf 7526974227183351070744)) (node (node (lf 3288719377) (lf 141300533329988) (lf 3288719377) (lf 3288719377)) (node (lf 133055269994707) (lf 6567779563046216957974) (lf 133055269994707) (lf 133055269994707)) (node (lf 139105067245789) (lf 16510779508) (lf 139105067245789) (lf 139105067245789)) (lf 7895963155152276619294))) (node (node (node (lf 927837191354318991) (lf 8043744286519220420662) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622745) (lf 1107975677413720072) (lf 12416622745) (lf 12416622745)) (node (lf 16846119123) (lf 8707745998485074772004) (lf 16846119123) (lf 16846119123)) (lf 3227955)) (node (node (lf 14698143901) (lf 91270270746632) (lf 14698143901) (lf 14698143901)) (node (lf 1548473) (lf 7231799294908138962958) (lf 1548473) (lf 1548473)) (node (lf 16443547813) (lf 7453367404769078444074) (lf 16443547813) (lf 16443547813)) (lf 5829855753602429288464)) (node (node (lf 1400875) (lf 882795697723179044) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 891802896105242644) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905641205941) (lf 115461874925636) (lf 136905641205941) (lf 136905641205941)) (lf 6641602569237720039448)) (node (node (lf 32439284441139) (lf 115462009790546) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319253) (lf 7453250300183650320406) (lf 134704470319253) (lf 134704470319253)) (lf 1056893) (lf 9371783751342576058408))))))
set_option maxRecDepth 524288 in
private def p26582 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4bc2fd80d705e209bc44180d30fd212c426780870241035e37086030c12181c47780d511c210fc2fd80d7122a169206bc6030c12181c47784e506220c2c75b40d58c06182401d88770d22181447882b9025e181c47785fb09d20c4418780d501ae1fa4441826f05aa0bcc07480ef012e1d4c0f281e3102e395c42740e98c06182432e812f09d21394188830f061603ec0748753012a017c08e40e98c12180c0f28033102d00ee30186090c0e23bc32880e90f461394188830b1d66026475b4039807200ec4014eb38c06181c30488ef0ca203a43d184e506220c2c7598eb781f600d401988029d670c3c185830505fa3acc75ac0051cb13ace30186070c1223bc138860511e215c415c848f025e0c3c18580ef1d66200c0be813b044e1a1c310865702213ace2748eb189ca00341a840e984e204bc222809b01d13a7e303860304b63a7a736c6070c0639b24edc98b12d6087c4ed4eaf861e0bf40e94e9591b202d443b49df89d21394187830b02f60d3c75449158c0a180c30488f10c0e23bc2b7857111b202bc43b46898df21a22486c5711d2922de00686070c0613a42728349121a22dc45a490d921a277a45bc30f061622dc27284e90692200e30486031006144448a48038c12180c40188b09caf0c3c1858e568cb71be432d4e178c0e181430185570b32166c2c48413049608641e88e1704051016303860308093a9e27f8588880b10c42cc423d880a001411e490d86762432429c6090c0a180c753885311e13ab630386050aba08dc2c44e2f9c5e0c72738c4f30b0d188e04b8752847b1d2c11e8622922b145c40b4623861e0c2c31188b7801605f2311c4e909ca0d4430386050c063aa448a852911e6144445b423d8c12181418783050a9213dc3118e71047a06ca48ac4e909ca0d44303860313d6245419d8803116927d64fa83711439200e289880290a714b44294eab8c12181418783050a9213dc73881b29d4f18243018ea69d531824303860311de205c28b88b09d4f14a4297884e880b101474d48cd863e23267178140914b15c404d896a900f0c140de474b8e96180c30388cd0c122324187830b0a22144c4528807107f00dc0be47d38c0e181427284df0b12162c2ad84088e97181c30188cd0c1223242898807028e180c30388cd0c12232428888a50a26201c01e874b09be0c44182883f00a21f4c0058118807b13a4188830f007a025a752c31b0da738bc09f46238c12181c30284f70b1213cc2a1454d8c461b4a2a4c54d09de1522751c15103793a860be815c8b23181c301859a8b171644278858a9d3f158c2cd4e9d801e00240be4e9b8c0e1814185830509fa16442c3855d001a3a66007823e9d2f03b4328861f0caa044274ac2b50bb53a4e37086f30de13a462748311061e025a747c31f1d1b1a74745ce2d028538be335869b8d7e1a6a336c66d1c5e0c7a442c55b09e9220e3018607110a18242828882937b290c4e2828d13b5261e4de819b130d3a26304860509d2137c27d800f0a8a153428d838a9d0f0aa41084e85801606f2741c567055a085a701c4ff0aba380a740c28d1c311abe1ea80030d5e1b3c30a4e7f855a040a73ec123020939ee0728e79800600b4305862b8dca18aa73bc429066d39d611281429ce7116c1e94e718c12181428e85429cdf04d415f82dd0625252e26b84d90625155630485549293252c4a483129cd70ee473584ec9cdb155c2cd4e6b867e0e92734c28d040d399e0ab82649ccb1bcc35a4e6383e2395a37bc6f90ded192637386489cc3136c1a84e5f8a32152a150c2a104ae39762b382169cb714642a34e59826e03e427283129caf05140be4e558abe13d2729c14505860902728c2c303e20c4a727c4fb0a020e2207ac13701e9253e22783bf06420d424a6c94d129e0c4a726c49f0bd91dae09981370ed5392e367867292a725444a983129bff37fc0c24e4989f213d2723c56709e903e609b80f89c8b19c43564e438a4213d2720c52309e918ee36f863a9c7f148c1b64e3d8a4238f2345c6f90d1538f615581948be717f42f945318bfe18042984e3b89fe13d235cc56309e91ac637c86b88c330f4c35885790c321b6a325c6cf0c9538e627484df00120e4a71bc30f060a003c0de47fb89d20c4418780948feb182430387fb0fea14443fc4e158ac2385271ace0706b5184630880029c670134718c35b0cef37fc0c3461d8c3a19da717c61d0d391a8633a86178006186430b46398dce18e2338c6df0d41184e338813f0c26199a716c61d0cd9386e30486051c3538ae331866e9c5337ec3544e1d8c12181470e4df3800637cc0a14e278ae215bc712c2051c47385c1e94e218d7e1ac270fc6cf0d5d38760d585449c370e0c2a14e1987aa081c70bc6b10d7e1a0a520ca4107ce27d270ac6070c060c2c17e85990b3610ac1324e1389ca137c005800f0821384633d86638dca198a706c6070c0a0c2c18285891c1a08fa707c221040918c637286309c1b181c30283ff0b0d382e36786809c130d64703c0030d421b7c3084e05809a0d62701c6070c0a08d42c44e019bfa0c6a6ffc6750d4b1afc3524dfd8d3e37ee37286949bf3181c30184270b3137de0a08df5800637ce33186e50c1537c60ce89889bdf1b7c3384ded89e637ae21483e29bd30a241004de7861e0c2c0ab81749bcb13a42728331068d) (q (ReplayFast.packedGroup 6 0x182401c87d9023208f4043803b00e622c2043c30509be0c44301860900721f6408c860511e2181c477856f0ae23a52039c6030c1213a41878311012e1d4c26f830500721f6408c891b004a02a43d1403b8c0618242748311060a137c01c87d91d62046201cc6030c1213a4188830f0072025c3a9811d09d201cc26f803b071500e603986050c06182447882b9091e181c47785fb09d2137c00c808711b200e43d1844504e6022c2b680d30e9602bc1c740d38c061824187830500ae213c06980070379034e30186090c0a23c424782b90032021c46c80390f46181c477844504e6022c2b685fb015f149c06a85da81171814301860911e2123c15c8019010e236401c87a30c0e23bc22282730116026427284df00121042045c12f1d2d00e6039803901761814301860911e20ae4247812f0c0e23bc2fd84e909ca137c188830f06160c1407b8915015e026443b81110cae196431086250d0e1bd407485db0276149c0de8120810f180c303860911de110c30288f10ade01cc01c80bb0572123c09785fb09d2139426f83110616034c3d180f70132044432b86590c42189435b86f507e2176c18a838b06f61d2a039c03901761814301860911e20ae4247860711de1394188830b010e006403988d901a61e8c04580f681a7110c0978273013a3a5a045c005010d01ce04386090c0601cc473847d0c0a23c415c848f025e17ec27484e509be00242048407013215b411e81110726196429386250dea176a043c6090c06021c04588d8810f180c303860911de0c3c17e8305061600e405d8e590f4609cc22284e90622025c3a9860511e20ae4247812f09ca15bc04e80870222187c32b86510c4203b435b802507e222c418a835081170f943018609061e0bf4182830b007202ec72c87a309d20c4404b875300e6239c23e808b11620094489805307a61d2c354803b0c1a242434a831e811713a4272832706a101ce01c80bb0c06182427284d706220bf422c80d30996133425384ab094a233c3f488e10252017c0398077073e1d4c42e84330872077c2b083e103c63a7c4ef8039017604bc30186070c1223bc2fd84e509be0c441858019000a002404580f7082218fc3d1856d0c4209cc37185a483c7182430180d3094a238401c80bb09ca135c25388cf05fa0c4425587e902520e7c21983cd0c0a23c42478353099a017c039875300ee21740ef81e30c521aec23185ad0872158422c83e1021a042426f83050562148c0c8836b05e214fc0d583831c1a09bc20841e3807202ec30286030c1223c415c848f025e0c3c185830505fa18f4329808b022200640728e590f45034e22c810d0212116401c80bb021a1824301860509ca137c26b8311061e0c2c18282fd03ca089c15481050252034c07b81e30f46026c04e887711b208241068883018a238416a836b05e20e0c20885851c0606cc2a242d58c0e180c27484e509be135c28d859b08720e7c1b38333064e0e4a069c45903ca089c15483530c0a180c30488f10572123c09784e909be0c3c18280990222194c32c86290c4a1aec37a845d079a0b540dc884f001600341c980d285e313a426f836b00760e4a16ac6050c06182447882b9091e181c47785fb09ca137c293851b0bb60dac2b6856f0706101c46c4227807202ec08684d706220c1417e82b10a4638fc11381e3020a04a41cf826f800a22da0f1c0390176182430184e506220c2c07b81e30f45089e01c80bb0c12180c272831106160c1404c80f70f46026c04e887711b208fc12184ff0afa13d20f2c45906a600e405d86050c06182447882b9091e04bc27284d706220c2c17e85ad055a147c23085c90d76157c2b2862904d210d4329888311c20444062809901ee1e8a0f1c6030c0e18244778273088a181447882b9091e04bc2fd84e906220c3c08886550c3e194436180ed099e0064044862281ab3a4c2d2403b8c12180c0068009064a0cac45888d900760352069c305061e06cc30486050e961524429898680731814301860911e20ae4247812f0c0e23bc2fd830b060a00e430f86550de2034c0f28527121a176c43b856d03c609220f2c6030c120c1418780d3037a213c27481e5062201443a98e39012d079606986090c060c3c182874b03ca06f402b884e83cb034c01c861f0de21814301860911e20ae4247860711de17ec18583050a4e3aac48685db10ee15bc12480b711b1034e00380d283c702640884121871e214c3a540e98ae209c411340d38c12180c01c861f010e2364274830f0622025c3a9865509ca03a4069835106420476029874a81a7180c30483110616139404c80fb0f46026c43b84e9061e025c3a980d31d5103a630186090c0a23c415c848f01af04bc08840d58c061824274830f0622025c3a984e5061603ec47e80250f45021e301860909d20c3c18880970ea61bc435a860511e20ae4247860711de17ec26f856f0886176c293803b07e2014c18a83930e9500ee304860309ca0c441858099013a03ec3d140398c061824097860711de13a4188830f0ca200ec43b80390f46111413980eb0032025c3a98023102e021c069c14500a2213a043c30f061605f201cc4e506220c3c185830505fa00e475a80f68073180c303860911de13a4188830f010e1d4c01c8096810f180c303860911de0354470843f0d86197430288f1091e) (ReplayFast.packedGroup 6 0x3bf60df88789df70d4426a84349df30b941344ef786720cd231bc05d0c6e1a9a77ac0db089a03ea779cdef1d7d3bc61b8831f06b20f9422c83e09ddf092c0ae4eed8d420612775c23304293ba623f8e4a9dcf05ac127815c9dcb0b0c0f483129dc7004c7284ee18d42060a76fc3e70af13b3e1f38b8e8d5b3b3c34b867106ae0e5435683369dbb0eec1994edb8ce20d6276cc23504253b5e20983369dab24544454ed3821a0172768c3ed1d793b3e18c8339066a1ab620986ac9d9b068402d4ecb87a23b2619c841306693b1e1db83a89bf337e435346e98dd2057a762c31f1d870f941f04ec18d360c7a75fc0150c213af61b8831e9d7706fc0c34eb9802a39463088e390ce2394275bc2071d6b382c30a4eb385ca075a758c5d10b960ba41a64ea982ae1fd274dc6671bde061274bc34106693a5622c83e11d270f94733c915063d0fee1fd83e09caf19d4729c69b0d4a0c6c728c7ff06ad39361fe83de9c9715941f146ad87a21ab435486711bf60d5c3ff83189c770ce4199485390a60f5271cc915063538c600a86149c3b18d402e4e1b86b639141e94e1187d60f42706c31b00b618dc34e4df98c3a060a2e7c33d066517362e784f30b9937c632480d08cbf197c17949df9bfa0d5a48acdfb0005244e0ce8142921b05840ae490981ca005447ec0cf0c961852479c0130c2d23c630b8683040523be30786a706ad239e0af815b024a238613b8268854f0a6c15348d98446080a153c2a70625233e25182cd023122de1448184916b05a40ad48b185ce04a2457c08500b5227e0ce887a912708dc364488b86e20fa418f487b82ce04fa43cc24b02bd21de1ad885d88260e5419b48539c8a3812427c611000637bc3318847830a18060a182890c0120fe335881b802a185a40bce210cd5205610f86f89023092c3fac15f02ba06fc0b087f490071be40a1824b0cce057c6f781bf03051ffe19c839506651fd630981828d8f0fa436347e980260214308863300b51f6611086f984061bce70881428dcf09640af46e584b23a0a36fc61d0db304fc0c186d782c206fc0ad40d58ab2035236ac3e707a11b3e11a86c98ace0ab410a46c787a21b16714831e8d7f156471d468d86ea0d5a300c2190429078630081e081d313fc07445ff84fa39422f8c2771ccd04c62fe85f081d704c407545d98bfe176232fc6c50cbd183e346860e8d0b1a34342464d8d1a1932322c68d0c8918de34686368c5f1a3431746438d7e190a31ac6bf0c6919e636a86788d7b1bcc35e46bb8df21aea361c6cf0db1190636786408d831b7c36446338dbe18ca316c6e70c591a4e37286d6899f1b1c267461b8d86133a305c6c1099d0bce34982f28007182c001460f8c36000a096c60f0005047e096811e8d2b147c34a434d8c060d32255c60509550fc609b83f08f471814726475384fa394a04bc139012d024e09c8092812304e4048409582720252094c1330251154e30485528aa318242a840fb826e03ea07bc13701ed1cf628d8e1a8bdb18142f645ab8c0e16aa2fcc6030bf116a630385a88b4f181c2d345f78c0617da2f5c6050bd517a630285e88bcf18142f343ad840e0eb40c246f18baa1742347c68f05e51a061038187075b392c34043a7824601ea0edc3ad09aa0e9a0eac1d505f2076a374c24b040d0d3e1a38009069d194e29086528c2b185400146e38396057a370c5150fe91ade15783278c0a180c19346b5810a01ba34ac6050c0612042af85c88d2311641448e188ca7181430185670ca51a1e6f889c08cc311f41b646598d9e1ba232bc57113b5195624085c88c53181c31487f48ca70aac2e546518c0e180c01288eb0a2620422dac5b50b4a181444185b50b62220231fc6090c0a009447285b1112518f60c485448c53144c44546278812161a312c60d0c12181c2ed85b10fea226428b88888bb7182430386050bb518363038603004a200c30685151169188e09180e08c43048c085461f8b6216bc718460d8c0e180c401881a8bf7048c04045db91da205428b88ae8b6b181444188790b5e21ea2d2c5b50b66077a2c2c1a11465160641485b1108d15f61ba8a368af71cf43a280690e51153e4d0816d123113362bd858109e9132e05982c902310d3625d85f886970d2c271834c89570b342f544a7877e124c27641e183c2153a08cc1350231118e2b183e288bb112425f83b909d90c4618184e1062216fc2f54443844208945cf443f8ab60ffc1f043f1889a03da193c55f0b950bc60e5819485ab0d040be42738da60c72137c1b30716152211ec30f061620fa113c51d09f63872106c5611bf10796004834683c70c9c74d41df8c0e181430188f30a0a0092090c42901b9047637a81118d8a1962076c55709e903a60a8800f0fa5035627e84f481a7034c0c584f481a70c3c18284ff09ee06f2039c6050c0601ca057c6270cc1022e304860509ee1512043c0250c0e180c44f85130ffd00e61d48332804b182430184df06220c1401c87d90232001401240738a32173a012c0250c06182401c87d900770c1426f83110232181c30280b10166162a012c03b0c061824274830f0622025c3a9808709be0c1401c87d90232139448d8085128201cc3d18025116200341c583930692146c1cf836d01fe01ea039c6030c1200e43ec830509be0c44054811880770c1426f83110c06))) (q (ReplayFast.packedGroup 6 0x218c3f7851310c1222651e88e91416385c193808b09be135c241856109ea13e445546298c1218a44444e1783fa022c01e81bf0c0e1814301830505fa0a24158855f0b9216642cd845908fe104c1258e19141e26e46fcc04d0d01194601e86070c060c1417e86510562157c2cd8e911bcd282e51e803d061e0bf40e98e9f13ad23a651e808b007a181c30184df09ae0c3c18282fd09e614642cd81d302ae3a7c1588a3f010e120c1068a0b11d2275a505c4e909ca0d3a474c62513820a34314480f811600f430386050c060c3c18282fd09ee155c73685990b0e0f943fe851903a6055c74f82b1101e021c4ee8e17145e0834505480f89be135c1eb84828ffb155c06946519d3e194231fc04d1bf20d5a043c63f010d1946757803c810f021c2d286508fef022c304860509d2137c2a4854506460e2a3f6c6090c0a1fb4289884c8c7f182430386050c7e16942d7889b113a144c3fe463f8c0a18fc4748513101e16c43fb48e98c0e181447485b11129251618782fd02ba074a456c31b1bfa2202455c08b0c12181427484df07163c44137488f8c12181418783050a92221e00781b28e7b13e401e86090c0a1474443854503121cf2443c4f90b5a022c01e86090c0a137c26b851d09ea15140c4888709060f6c19a488d832e04fa39ec5a50c0a180c39e48878c0a180c44388ad0b6222aa39ec88f0b5e2232045c08b14091646350818681171cf404589ee876b3a3418d408b811615b439e86090c0e139426f83b5147a0834203850b0a0e28941f388d4876b022c28d86090c0e181430185910a9215141b784f109f6268451e8e9f041a16642cd8413049625140c98289141211642e48a2513ae0ed451f4a09934228f474f8a251c32275a4a2ca3d13423a7c4e0898913ae247e0cd87d88b23181c301859109e228f42cd824b0116268474f84fb032e26243ec89d68fd3157c51e45918a36065c01e873d09d2139426b830f060a0bf42c881d703a606cc1cf84f506660cdc1b6835107b605b43f4815d0b2a10d22c8c51b0c0a18242a1803d0116089c2c8863d839626822c8c36f061e0bf40ec8a3d13123a7c18d89d70d3a0884745408b9472281431e85910aae156c27284d706660cdc21a808b0fd313a4187812311d601ea045c5910aae157428d86050c1213dc2a1836f0116065c39e803d061e0bf40eb8945044e010c3f4891f06a918f628d86050c1213dc2a1836f0b22157404581970e7a18f45028227073e28241aa491f800a247a504c93d00861fa400289188c7b00f418782fd0c7a0e7c0eb463d8b22155c50445918a36034e27b84f480e700f430486050c06172403984f10c7900f6789803d09ee28e201ec0d30b221cf401e8a050c0e180c74b89ef138228f4787820d0b32289420983e707a21aa4331813f03363a5a789c5910a3600f427a4e97807a164428d8e969d3b0f9c1e740d38b22146c502803d09ea064429f836b08b2065c0ca80d3044e1cf44f7898914723c3c09f866b0d3638847118a2507ce0c7476483ce9c47083451e4591807a182430284e909be164428e822709ea13e427b838b0a92065c50a89ef131228e41b98f0f027e19ac34d831b063e0cec1f68919000a259a46fc3730d8d16462c888df007a18143018a15138228fc4f785190b96172414484591c463a5e4c48e9189f613d2711c04d1e1e388c0cb86138c260612711c6090c0e18142a4808b06de28e41ac869f0cc637ec0a0831f063615cc2ba850711d9187e026861e92c7083424148eb8062025a472c4830215237e01e84f909ea146451f8591947a237c4e08a15007a28142c886030c0e1664209824b041a289422d8e8113ad237e46f86070c0600f42cd8a3c91bf28f412d89a0915f116c1ea48838b2a3c4a440c04d06ad2166187830b1d39215e1ae848290ab1d4451483e912d51d461f383ed12c51d3e02188ae8e9b0cd437bc5951e2610a42b546d1855e06522f9c0430fd11536154819486ab0c2c182823f0fa507860a3815a807b281427886050c1213cc2a1803d142a1cf44f781e106aa275c1b78a3d041a157c2ab8a25147e28e41dac3e7063e1a7434c86851c3e081c2d283d286ab158c51e403d807a0786125815f134100f61a98a050a4e182430384df09ae28f4106855f0ac6155c5128a3f0906275c51c845b10aa00f41aa82d903c216c47138e1911c612bc1da854d0be5078616c86090c0a22044728595076a237c0f084af0da21bdc2f943558c0e180c0ef88eb0ae215bc7118202807b281451e820d144a157c51f845b09be0d4c26b84830c12181427884f30a86180c274803d0ea2215c441403d940a13c4302860909e6150c1a98a3d041a28942af8a3f08b61d3c2b189d70aae28e426f84d709060dbc30385b11c4e081c3a686830ff61a9401e839506a91d3e26f820d09ae157c241860509d21d3c44088579d22165474b838a90ab181c302860310b2215442b8e278b62389a789c4e509ae0c2c17e82690ad210d201eca05066626840ad803d00f9214e22d88528a9b07842a686fa9e2313ec2a1426f8c12181427484df061e0c141374f0f82c2056c4d04f0d808a060a785c045051a0eb239ec4f90e793c2628d83689e0f09ec2d44eeb8ace3baa782c1d503ae07ac0ae4931807e0a0c07d492d925a24c42764f038aca11fc1f04f01810201ec77fc1ed012d) (q (ReplayFast.packedGroup 6 0x183418c803914661824303860504e62144425852910760f3c191850710650f3e01c8a3304e6153c30683190c0e1824425860510a214a427886030b36092c16c84e509be27bc3638967079e210c1e884070d5213fc33189890a1204fa1e7c54f0c0e18141f283e7147213fc2c583cf131109ce2a78a050c1a0c6430482730a0213f44c48a390a1e0f44354866310f614142858919068220c2287c605061e0c2c182856f0ae61fb4412850f02e909ce2a784f10c0e180c2cd824b0c1a0c6416c860513de187c27f898904e60f941f4858b12ce0f3e10c82370df2275a139c9ef05b2153c30683190c3e13fc4c482730a1613bc4f7854f09e2180c30385990c1a0c6401c8a330c1220c418e8de50d2e1a643608e1f0a660f3c1b7845906c909ce288851304e5187e4f7860909ca137c2038a3907ce14144204319807228cc2a782d90c12181427284df033a262428084ff13de101c51c83e70c3e0f443548dfb0a0a142c46b852f0631187e30486070c0a236c29588d48c1b13c430386030be3104c2cc8a3c8aeb0124037454f85b22892287ce9f0481133e360853287b3009429481de862f13c427786050c06195216cce231409077623e836a838328f41068a248263182430288a10a56228a01eca05007a28fc09887e91c8504c650a826f0a1600f419c86090c0e180c27484d705fa26841998a3d0752157c202859b1d3e017c12581310be2141c287881282630ce44e0804d13420cd420980390c12181c187830502b60c5c283802505b204c437d86790382077442581b50016003c3a9854e862f1824303860510be216c294852b06660e5431f426f807228ca113c687130d060627484d703960ea2045ca1f06e227da01ec507007a142c01c86090c0e13a426f838f118900f601e808b0bae141c01285af0b6216b401c86090c0e14bc28588e31132212c71b84df09ae120c01c830f060a0bf411384f503160ac40da8e030301089e304860707b2156c46a831713e5022e28386090c0e181404540af815e133a0c0ca1906e227ca01ec5070c12181c302803d0117142c476403d8a0e00942d685af007901ce20983d4807b00e4304860709be135c2858a01146a258c47140398c12181427484df007a022c113833904de060428e8073143e15d42a1854503120e2c01c860d0bb618942d886e08aeb09bc0458073143e089c30386050c06139426f84f909ee278c50c8575141e101c1f3861f0c7a144446d85af11b918f63048605004a16bc46b461f84de022c27c89e309ee28642ba8a0f07ce137c272840700e6135c24182270c12181c469851111a115d6502808b04de083450e4073811609bc0c0851d00e60d1c50e4181811609bc113803d0c12181c301850b0a0e143c0c08a1d102615d44cd418189e6022c13789b5044e1824303850b0a0e143c51e88130ac6155c32889cf03022862137c61f138209bc27c803d140a187c31e84f50a32223c1b7873d09d2022c26b83a900ee0e540df84df009a2204353861d030e0a2451e820d11c918f6137861f09f21824302830f060a13cc44385448c3f187c502426f940a09bc30fc4e90e7a022c26b83a90c7a00f2137c08b0c3e09ba3a9c33b12e624244ad461f800e3a240a38753140a1cf41ca8227067200f40df860d0bb6187c4d5833b1205176e19c86070c0a176c28a851110311d4e4558519147d1cf671d82268b6b08940a04327833639d216ac31b1bf619ba113c08b007a182430386050c0613a426f8a3d064e281428e8227041a0d1c03985b505aa1cf41c5854309e216642cd84131bce021c50f8a2f13ee0f9c1b9831b1c520f4239ec2d50ada0c9c2da851d011628f41a38073140a089c30486070c0a180c27c854509ea065c2b18039010e287c4ee898d04421fbc023834102861be4490866b0496206c2cf843112f100e61138a05011600f427484d7061e0c2c0ba817d03960d0401c42d5864e16d428e808b147a0d1c0398a05044e13a426f830f06161d4c1c584f909ea155c521873d05aa021a3a9c03d0c12181c30286030a863aac2788a430b36379c043475190aa27cc35bc75113ce0fac4ad46298a26229a2dac6090c0a0c9c28e803d03121514045854909d2137c27c838a868f281410684df09ae1adc2414327947a022c27484e509be135c40788e91416385c19385b5143e26d450c828d0302021c3148483041a15847248346830307f4045803d0c0e180c0c08a0f0ac238542bac1570b350606193808b143e0a3401e81bf0c12181c30286030ea6166c2cf84f1082615140cb81810cea19cc7108e0b07a208142ba857311391d4e045803d02ae266a2daca3d11d2282c70b8327007a06fc18782fd111216d43a987f7010e214e0ab81d28fef092c6fc89c68ea7385c193880f0c12181c30286030b36167c2788561082615142a1836f147e07f404387530fee28a442989c48fef2894303860508b6218444a8571112d16d64448a3d11d2282c70b832703fa203c30486070c0a180c4de87f70b3613c42b08545147e0a342d285b5137207fc4308753010d218630386050c0621bc4388e2710e51fde50581fd147a23a470b8889007a0c3c17e87f702ae17c431081d08fef282c51e88e91c2e0c9c40781fd137a22241878305010e21843f781b30fed218600788aa8fdf07f4304860706160c14120898d0442) (ReplayFast.packedGroup 6 0x26c3e9896b082215cc45f40e982921814187830b060a0bf4074894902621b243e9886912ae08844b541318292181c30284e509be0c2c1828249047e1564369862681d3181427284df06160c1404d809d10d222fc11f86d30811029e0e08a14807b00ec50a80390c0a13a426f803d071207043e8403d8076182430287d704de00e43068e370fa214b43dd403b84de00e4304803d056a0adc15c80a7007618340748e370f6a14a43dc40e984e628540a48039061e0c1407483cf011604243da87c10ade05441aa82a9036903a60a486070c0a139426f830b060a15642c48587016e1024369823f01d207043da403d81760bf43708a050292181c30284e509be0c2c18281310c1a029c01d803d0ab2390c2c48587016e117c204820d0da609a411f814b02ba269222fc0390c1238dc42c800f044e1ebc28987b8807b15b41398a15029200e41e7845f03c615f401e87c688bf09bc139860909ca137c04589f70f9e1f3429584a9090e1ed42ec86ef0d76117c1e6856f12de10241f487ca8adf00e418783051d090f3e1398a0509be135c1e78482814f181430180a70ade03f407f85cc8adf029c306803906160c1434583e50ade3c0c374885513e638dc00782490df51ba61378a1500720c3c182800b001a07040de898b03461ed2345c26f142a00e4304830f060a1a2c374800d038206f43e7852b0f691ba650a868b06160c1437482490ae21b244ed46e984de2854304830b060a1a2c12487c50a521f02345c00f1c2607043e540a784e6281405383cf841a2912053c273148615c42b784d70072137c18783050906029c33a86830d16042437486f5001606f41e746f589be0c1408c46e989ca137c059840a8d1728541378273051208144ee82a9138e0134147c1a10309029e1378273142a190c34d80a71d7a25bc00689f6826302ec17e84e5061e0c2c18281311cb2001407b4131891e09bc1398a150072182427484df061e0c141c781310ade176437a811101ae027405083750f2a1e2c2958ea30f0504c6374803909d2137c1c78a15029213941478131001e1f4c0e0841110ca22943c942d38ae22192098c28f007213a426f838f02a209bc50a814909d213941ba800f000e0d4401e8130851f1ba401c84e909be0e3c24786e104de09cc50a830f06160c140de852f0bb21bbc37a868b0222035c1ba86fb043208fc0fe873f055a194c113882705a60a3a39fca1504de0dd4139898d0346050c3c1866b01ca1a6c490831f001227da37dc2730292181c30286fb0b121cf62ac8a3e8df72854137837504e6290c4c586c90346276c40f452f8c120c2c182856d0ae2092437d88230a5e219a37dc5290a56207a374c03909d2137c1c7848f04e6285418783050132002c06b81bd02221bd42ec856f0ae20f3c05b8005001a025c0e0873f00a2207a1e7c03909d2137c1c7826f142a182400681c1079e20da191c32310d91b8627484df007209bc1c783188da71814301847f055a17321ecc1bf0dd10c661ec874a84e7281471184df0b5a135c241803904e628cc01c84e909be0e3c50a86090c0e0dd418c4273807213a426f838f142a1824303860508b6288c1ba82730e951b4600a8e7a80e70d6c1ca8073066d19e61ba8a148cab1f743f980c10ef1194634d831c8c7f1484368463d89d20c3c475461f833a213a045c039011628da1e7c52b11750c8e29588208633230c28288c084e716bc4638505119508f6412852d10e907061ba823c829313a4272832302920704280835102da268211ec03906e627aa0e0c149047a0c8a0a6c25901b505261398a15007228cc0a484fd13de052427f84e904e6137c01c84fd07120dc43038605029a162c10c832302c218243038989028219ac34d831b0a0e142c462414d86460c3c185814909fe05d40b083e5079e187c4c489c1033a1b4c75e4149864607040a684e904e6137c72781490a0200e451c8a3313de0dc418c86250a2204c2312c6070c0a232c295883a863318243038605118e23142b8886683830c8c187830b02ea09cc01c860509be135c1828a3d1d3e09044c48a3314720c644eb8a05147e088410681c10bae116c24188708c3f09cc2778a05066606040c8460d807213a426f838e8be30f9c18e45db9c16080a2a7c04d0a1f37fc70243478c12181c30288c7100a144c4654323864628f418c8a3f0c0e180c278859b049616642098273142a13bc502834703820834043845b05122822191ca3d063228fc13984df09ae0c8c0438483041a2812191c30505fa0ac474f89a08633181c30184f10b36092c2cc841309de18142e485cb08b20a24502820d141104c6098882e862f1b540e0427384e60c8c18b8a3f007228cc2a782d909ca137c28084ff080e0c62139c273079f00e41878806864709cc01c830f060a05240de43198c12181c30289ef14720f9c2eb88d711b6144c4064273807228cc13989ef06f609cc5028039146613bc27484df061e0c6400580050726262448c809703460da439b839f010a24f218cc54f04e627bc27886070c06259c2f886c684e728f418c84fd1472140413989c109de064401c8a3309e2182430386050c06166c18b8de7147e175c47688510bb614b4459832311950c6627e8a390a02262413989c109de064401c8a3309e2181c3018a3d0b36379c18b8a3f0bae068c3f64273947a)))) (q (q (ReplayFast.packedGroup 6 0xffc07b42fd85860af417f82f5042a09a216cc42b0ac20f7a169c3831e110ad622b828701f50a9e153805300ae1cd2153c7b300aa1c7a139c44908aa037a137c431066d091e094826303b1091622b85aa847b124c24c83e0846709540ae4025804a3b92113c025054d083601284a683c7009422e41df804a17fa0e0c0251cdd069e0128e6a830300942764149804a0c4a098c24705fe0912080c1a7032100ee012819102b6057c0d382770625009601d80250d2a28f2065c915063900e60ce87f4804b0c1417e80cb004a28f42b182b10aae28fc01c86090c0e181451989c11472275c2eb828d03c5032e4d0802509e6032c182819102b600e418781470379032e502802509e600e427484e5061e0c140658101032638dc0de8007028e0d440ae833504b2220a080c2a90197009451e85610aae072c50287fb04de28fc303860509ca137c1858305026206041208101001a2164004840b02ba1bdc19a83250292175c0ef81c1119615cc06541c18c12181c30281c10ae623b4296885083bf1824302823d10d1052618583050482250448d898b13b602140b3873082030c2c0128a3d0aae0c14502826f007604c40c0824109e6064c2b08a3f0072182427484e509be101c1c9836b0202052419a8351000a1d4406581c10bae276c19141c18c121814422852d11ad052627484df00720e4c012855709ca1584203830b060a04c40c08241147e181418784130b2a05740be80050ea2052406585d7108a015c3ea4181804a15842ab8a3f0072182430284e909ca137c007800b000e384c1a883930ea20cd420981490bae211446b852d117d0526514896b13e60dec3634131804a00e427484e5061e0c1471b81bd000e051c1a8874d02b9021e02188f2804b00ec0a48e4104de28fc0a486070c0a021c27a89c1004a06042eb8a390b12380c10c81311312050c3338def008a06120c0c9c100720c3c18281b9007216140c041b5863e1a6c36d41818c12181c30288510a0a2132012c149010e13d44e08a3f00720c3c182802503720a2451f85a5007216140ef8215007628fc30284e509be160423e8a250302380c1198a390816259c1f588448303086418583051312060451c82490c320f9c00689ee8303052430386050b0e0f940a18145902e0f4a012c5a5007600e4301830f060a175c2d88a39004a0c647018180810f052427a8a3f060a0bf415881c1029200e430486070c0a0c3c4eb89c1051a08342eb8a390b12021c44c882b036a051428687f8810f00ec51f820d0bae28e44e089d7051a0c1417e82b10382180c2948087105a209c2d783611051021e30381490c0a162401d89c1147e0a3401c830f060a06d40a2808706c21414448420d938228fc4eb828d060a0bf415886090c0e18140f1c89b0a0a22720e0c0390b0a27020c0c1b50a560d8442441318076148c34340a791920c7201dc03b014d032e3038605117e22f432b8864807728f401d8a050abe10144bb408b83423c3201dc26f0cf200e427484df071e09bc01d86090c0e2314312830f060a00e4053808b037102de718864b0195022e05d8a050292139426b830b05fa194c1e78e430abe09a421a83370302269201dc03909d2137c01d808b1c6e003c42c838f016e04c4113865304de09cc0d1898c8263182441c85130fd502de50a837504dd022e01d826f142a28f474f808b06e22652045c03b147a022c2b189ef016e142c18d40b78c06181c2cc8413140a1a6470f83171471022e50281491d5a380c2ae87d3016e08340988486807702ec13982d90076022c39e80b78292181c30284e509be161c2c480b70811022e50281490c0e181427284d706160c14006800f03c608fc19a85890aae10d201dc2d9007602ec502814909d2139426b830b05fa022c0e0843504d212a42b58337066a216472183a90c7a251403c41c185b2022c01d81490abe13d40e082b5020a171c08141c1942a070416c808b0abe180c3038599082605245028e43142a0b4c51489f3138a1b1c026896b1ca2001400a891a85a7137c272840709d200e41c4808b0292157c721860506160c141a382430d6e0b4c45f4347807218141858305001615bc1208227107a15c440f408b84de09cc01c86090c0a13a427284df06160c145218a2f068e0e2420389f701160f9c45f88bb0ae214ac43288370ade090a1a3c26f04e6285401c84e909be003471b800f10b20e3c2be852f068d15ae16c803b0ad612a415a81030b8a0412254c2fd061602ec13482d9007609bc01c84e909be0e244fa84df09ca101c05d84d7086a28b452087e71172032443e448784e6291222fc7ad017e1d8a1e7c14906ab159472142b78abe390a0c0c18102bd00f623f810480771814301803b007a03f407f85cd04e6137c182860d056a022c15b8118856b137c182800d023100f601d8039007a029c71b8859001e0ad43f640a784e628fa01ec03d09d2137c01c8389007602ec13782730c0a139418580a7011627dc15b80f712de1e5c04e80e5063e248434b80070d8226340d18534856f09bc1398605001615bc4c681a31079029e27484df00720e2401d8a150c0a029c005856f038220f415ac22701d314841578192814f139418580bb01ee13a426f8039071200ec302830f014e1e5c0748007012e1d2415a886902a2014441e42b58292181427284df0432) (q (ReplayFast.packedGroup 6 0x147401d443b808e10ea3cbc2dd0f2d0c162268304848f0b94123477989f61de22b5c33d0ad514b6296815e91130114766418b857a062a3e2c3830f89220e0e4815a8a5f14bc0af487d838622d22ecc48f0bb120c628d8830903313fc40c41798ad20f8a0bbc179060e05da185c4b7061515c629085708647147c19148758552042a439c52306d5170e17185c2848b0a1c12248718a460652437c455126121b62b48216899715a410a44ab893a132a251c4a3095521a62ae8ed88ef314740d58155000e06443bc821290cf0cec18e46b782ba057c0b581690d6d218e1658861893617aa344c6430425193e131815e849b15742c640eb81d60934344864e8b87170c25d85f68317171c0c582b090bf10c419a485b826604dc06e45b18ba217342af85b090b3136427583a88afb15f41ac4855832e064a083c133026a041a231c563042e165c231485184ea09aa426c7510301212e050831e909307a40de484586660cdc421c33908261d22420c293042920f61a883c5077e152241dc291042920e60cd813e8dd320b437448338396056a201c52306d107ce0f9809688031004201818090630e0c1b547d5833a1f52416c33507720cda415c36b076e0db2414c5190ab217742e8450f808a06841ba850e904f0eec2a948259c3e1fda411c2a90a19206611a855d0b1d203e330847d09e60f8a0e2c1cd038a0522406c5870502163a402c21504ea085a3fdc21f028608140cb828903250e261db8565047a1594725838907c11fde1f483d28fa3109c19b47cf8c8219a23e2c2d309720daa0ddc133027206ec3e287d309ca1f3a3e2c7d1079a138426c81bb090604cc09a87d706c70abc08141d383a601e2194c1a3027d06ee3fb83630fa20f3427384d9026604d4275813708b22014403845f0fba14140dd8329000e002c3fd800f0f8a0f4c359868502060a2471282070446092c0ae80db029e0d4427a8335103210d2194c7d1100a201c3ee85050376117c1848133026a0c3409b845906521fec0818289001a001440680b907ca0f4c3598685040e092c750480d826a04cc08182890fba14140dd84e709d6086410286831c420f5420986e886532014403880d0fa21f7428281bb08be1fdc1b183cd061204cc09a830d05f604dc22c821f101e0fac3e2800902060a2410286831c420f54209833501ba0ca40be84f502ba09a440cc557008624fa3e2c0430f89204e09a81370efe02743d8480f87a6389435486b30512198c342850d0406065c125890d027920360218924900f04e409987eb09ca1fe2402c7f706ba0d8c50187350086249a3fdc04312451fde09c813300f61fda3fcc045135d1fde021893a8fe7104c06e47ef87d213a23f3c3e712d11f7602280431251013e09c8133026a04dc027445f808624ca0ddc0431255013e22f804f03751f463e887dd0fd61f9a3eec7d100861f723f6c139026601ea3f3c7e70fa10796273813909d604dc0f280408fd704e409987e9873e01ea3f3c47d13fd1f7623e89368faf1f5c026804b12511f5e4d9804912691f463e88047008624d23eac6f304091f463e887d3942601344df47d189da1f3e02389988f9b087c1024121826604dc09047c589ce136427584e1125a0fa449b47c1896a0b6c08f45d9857217623ddc133026a040a3dcc55d04251ed609981350f670a2408147af87ca086405c47ad826604d408245c18b8217da3ccc33b121501d61de807481e705c407980408c8709f413a815c803f190c34d8617014a007c18e479782920a4c1344795824618843c5c1030e57125c08c41bb8e5602fc38741b7836e0c040dd443b86e6383221bc43b09a610da3bcc27703d6055c0bd475380262a223a8c44f088e0cd23a6c4d109ba0ea23a5c1b1035e05223a4c3d11c520c7239fc2e90982165c2fc473d867e0cd239ac39f06d11cc63038edd0aa51c7e199833708920d420f7c1ef080a181c19946fb8a3e395237bc25f02bd1bd625c83aa8ddf09e40ae45d38bce17b426884950bf2174a374c35106691b8624a85ea8297052c0ad46d3877e39841c946bb832606540d481a50d6f07240a44695835613ec2a3409589fe03b203ac1ed00ea0252345c3e709d11a1e29182ed05c6065233cc52305ca0b740ca46578a460da471f820d86660cdc25b820c8ca70dcc18d463d835618be27d854a8baf175c2bc462788b6386a312c4a10231183619d831a8c1302140154607878a154a1c8c43101bd0e361c884dd071918162cd85a1089616aa301c4c50bed17fe317869c850b0a140be45b1898a17e22d7c28301b500b6072802c8b4b116c2c0450b8a160bc22c2c195057a0642106c449041916061ad857d9c8a0f522b9c51d09e915c60d68299032515be249838a8ad70e0419f81808a5f148c296c1950a17056c0c882dd04ee142a294c1950a16064206cc2e701b2144e26181288a1b148c0c9450b83e20af40a4414d826604dc0a64505826604d4154810289db04e409984e489d3135c18f44e5839601e226fc0490c1d135e71483d289530ac408144a7827204cc09b87990e1e01943ba44878ad20f7a22ec5450a8e0b1c205c49f0bd110161dd81ef0aa50f3e2a283c18782154a1c4c44706c312fc0c043478826038c12580de864711ec1b543198ace085218bc56704250c4e13d85aa861f112c2d4430b888e0f5c21a4305886a) (ReplayFast.packedGroup 6 0xdcc1ac4f2f84ea09ec2c446b58c761ad2796c3e71e393cae1cf89e29e5320ac25083929e4f010c5b14f2581621892191c51f064539362b088a6933714844cd47c58a361f12470c55b1c99142e08d810285e31b8c41982f11e3e0b74470402f805e26f2069c5590a32034a276c4ed0a153c8e2ee85c89e430cec0b386089e3f072c27689c71e3d271627689c490ab0a2442a8df29d470f9c2918ea28b470f9c110857707a2168c1014f1f9066072c78885289d4708847518f1d8d661a744474f1b873e0cca72fc5dd1cbd3c6622c87f6944b28943fb4f178baa065c2a54bd18a3e2f424f1c51f13c53c5630b86d89e27155c6da4f1184c2073c0af4f0f9e1e34442918d989e1f147428d8d0c89af116c26b8ebc9cc3382c32c82051cc216da0d6c51d035a0a5c0c9484587ce21121c2c51b07093c2600b8ef78096185a409c81310410bbe17785f8917f005c0258ed88d8b0f9c45f8a4286db0fa41b4836d06de11643624ef3873a0cda362c6c50fed033e00a80e5019d3bbe00b860e880f14743fe424189ce138420382409c370dcc72848459c362112772c3e714850e161cb839d03020e14236836a9dbb0dcc3564ed988b621de30786af0d4e21da766c3730336153a4b4c3e712d13b2e026828d1d6d3ae622d828d1c651ac61f68dba882f1ac420b4eaf88da21ca70dc45b072a386a756cf070b191f3e3e781409d5713042fb4e4387d20f4c721831e9d4738b43428143118b231410248cb843e20cc371816104961bc646586f09d430e7c19b40d181a2185270cc04d1c31192e2ea85b681a3192c0684e4388b2390a2f7c24b0bdd3a7e0238eb89d2f092c71d4e8d89be38a2745c52103291936326869c9d1318ec03748638b1a218c2c441c582920714151818e9d0b11b41b345d78446175a73dc3bf0e3d39e632180249cdf148435f4a398b3a166451c83369c270b8c2fc449f893e0e4a016c0150059161e00a8e128503163c2c38281061d39b61bd831e9cd70054072833b1cf139862ea82190b1d389677981849157081471288ab0d05323e1118c8e9cb3065c0744e4f87d21ab2721c36f10e5389e27884310b3937666ec8e911c4d376665384ff1bb138ee14482069c6f17dc2d04e2987d2290a713c4f71955388e19d80151c71386670186d89c2f338c27b8cde93e7066c1b98e530cd619d44f948bf9c5a1a1445f4e15802a0cec07281671cf1384e19d802c93bf277c18d4e0d82ce1bc2701c3711ca537fe30b89da9bf30e841cd81809bcf10b46f2c3a1066d373e40d81670cd61bc26c0ca4113b525ce4b9831e97a312041b548e583862392522c3e71489090609b8303026a0c2412080b891cb07244724b6186f6010c7334af986e21ab257ac371009a1ab239ac7eb0e692a261cf87eb0cad291626f8a438d661a744b44a4187d225aa51fc0a5018a0f42447c31f111e0f4a51ec01709bd28e61748602841b0d741064a37883a0cd2448c1a30be51cd639a839f112128d61b88a3387da399a517cc1b09ee307a516c811102927ae4f58d0294530a340c34a259c4222ea511c6350cd5287e63284ff1a452876022819b1be5286650c84f709f2360250ccd7d09fa373a50ac1a31d15283e1bd81a300b9282e0cd87f494130dec7334a058592064a3d1c4ff09f613c4277848101d20abc1b581a90f4528061f483e717a127de021860e93eb2e2c27b8b8e93e720e436b8f0c93df088445d49eb89ee341a4f3c0431c7101b631c806c93c712041b646f1843e050236cc19d0cd619d436c457988b21bc42bc49dd843e22724edc21f1175275e1128df29227087c48949cf82be09dc0ad49c784aa057a4e2c4ef0a17072c28586e29383072c32749bd82b6057c13b817c93730cec0b38ea4936b098c0ae47cf8f9e02924d5c22301492696072822507d6059c05287cf0b6926861f68dce93370aac0c9499589a213741d1498d899e1a5a3d1c7a30ba1262e00a89899bea227a4c3c3e707d22efa4bcc867002a2452455c69b115525de1b6836908b20dbc27449739db61a5a4a5c1491296139c219496f9ca619aa4b5c69b1c4225a6765831c92cf075c0af496388520cd24adc4f109de0a7410b82e50329029e19d8167014d255e22384109293096c0ac49458a6a1b04333494185ca009249eceb504090f2e0ed83ca9133057c470815a912f225c44c490385ba240a498c2f506020bfc1348ea0924313c4490492d89ba1d3438f491b8b7e246a490c4190ea20f7a48dc2c10bd124660af81eb02f90d861b6882b06c116be12985af02b9240e16f815e91cb23940a448ed89a2134c20848e989ba138c20848e584aa238e0b8815c91bb17a42a448db84f203da3b7c0c9018a1dba46bc2eb0251234e34e831e91a30504465c5db0cd1232617685f6918f075c0ad45ef8bde166a462c19705121432461c69d118338b434288b2917f088445946938cc637ec3498141063a145c2bb48bd8512383a45dc66b11731a0c459c14102c23bbc10148ab911e0c7a453c25b042511ee20f83348713124424c836a864711ec191838906d9228e34e88a2914b198c33d8e0e91473bdc18e440f85520852206c40f09b61032450c5790d8619a244ec28d0fa9168e209824b0b46167244dc36f063d226657a83ed16c1225e1f383e915f1223e22c888e912b0da4448c20d06d9223e1b7836a8077))) (q (q (ReplayFast.packedGroup 6 0x1dcc3c8c691027204cc00a8017000a23fc27288f88ee704d409b860f0c2e1acc34183d30f5e0812063c4e709c210244b280c38d2204cc09b87f707d21acc342860f040e030c06387728f1f3dfc7bc87ad037b1a444e88523037604e4099899d09ca24dc00b86170d060814515878f12c20014120800b1222101c04281bc8f1f088c10f8a27012a2612399c133026a1ccc0dd810480cb04dc09c870b02661dc427284d909d601941d487908e673dfc4f6878f049604e409983730fc613943488733002e3adc3f24733827204cc27281351256081c34186a50e660d623c7c1391efe04cc4f683730fc61eec34881350f1e207405f87290f5201443f987e0903b04e409a81370ebe1c2c02887830fe706240af47e58d221fcc4958eef0d4d1f8e090830905f609943f289908f1f1a4409981370fc61e3c05e86110ce21fce3f983588fcb1a4409981370fca1fcc1ac86a70c1e030c06387708fe704cc09a87328fcb1a440998137040e1f8c3c786830f8f02f430b46b58d6a18423decefd1cd11ede0cd81828f6313dc2b947498a3239223a1c55d0ae51cee09981350f620412397c47d0f590c9e193819b1d351c7609c8135026e1c1404e871c8d8f157c2ce468d8666171c26c84eb0d1a0ea2348c12112e91a361578481020d171e09c813309ca267a2a7c0470d1912a62b382ab042d00ae7c4802a83a70fa43a4412183a61414090448787ca121a0e9c69113a90536042872e82431eb409c8133061a0bec254814d03a612a40908133026e1fcc254814d0a9e00240038005061a0c0c0d984e109ce10241848139026a0bec4ce898f132625344bd83e903361b1c2bdc7b700a61cea2a7c4a9029a06ec22c899d124e3dd435741e1827204cc09a81e10af6153c40e80510f79153e03180670fc9143e0dd84591c0a0d6c1ca81e0824304cc7a58121140d12a63a186910f6212a44e4800f0f623e1c34884a9139227340c589a708b225f43dd82890b7e171c0cd850f0a9e274c1b787bf89f2152a3d8c4811efd1d0e3488121139518be27084eb062a0e2c4e6818b134e1164099813502061efc14485bf0b8e3b34287897d0c5e274a254c691134e11644e683731c0a1a8c70f84e109d60c541c5818b026604d442d810309521efc20982890b7e171c4e88e9d1d9a143c4ec897d13a613fc2a547398f621d6404f87b68d231a440908133026e1ce406d8263140d1ce634881fd061204cc17d81370e720372153c139026a0a9c3e3874300a220ba378c21f0de1171e18182fb0b8e0ac23d5ceb511b11ce606d842b04cd1c86357861708b21a0c71d81068d231c84099813701b60374209824b0d211cde4ac821f12fd1a46099813502061a44082473388b20412390c9ff1f0628aa0dec303061a26144f2813909d6138451081bd07260dec0d187368483002c120471b86ea23ba1d1ca1712be28cc4f041e1827204cc0f083a30e36015c39380690e651c6e09c8133026a1c6c0348718874704cc09a805500ca014c3d341e183c2014c3d541e1827204d439c80570e41062e7be899f0316136427583a30fda0c3417d81d703c1231e2af8f808317231c0c584271efa001c27389710dd13e0e0998137086203724b8c00f1ef9231e7be899f000e04e40998135118e3e0c3df807900f6040c082814d037e0e5414484590376286c719835b12e224043388ebe9f07062c7be8303061a15947c1418b9f1a062a7c8c14702b93e3e4e6895f0446285a7c6cf851f1704cc09a8e7e918f267c18682fb1f16231a4a9c30906060c3417d895f1c66254a7c5c1471ef9171648780e512bd062e3df8f7d026604d417d8103020a054c0c585c49f1318b409647bf89523e1a3d5c133026a1efc03187aa9f0f136418184e105f60ac42418106895304cc09a830305f600f42544f8589b204cc09a84e1090604127c1c1b91f0314647484f7f826604d418182fb09513df6181830d03653dee0098df510f53de626c8133026a13840828103055e120a336ce7507da19b27bbc16712f53dd600988fe9ee706144944f7189b204e409984eb074601ea7b7c04d1c0f381c44045c58b8a13d2039ce210d4a01ca7b6c16b02b93dae25f84349e8f3da40af82eb029117b611a84ff0499179e2b482e11e8d16a62f385ed08ce126c7a8430f8b520c3c22883de9ed305740f5815e9ecf05bc0e3815a869b179c3708f570bd505e62fc834d098205e27b2c27f1e853d8e2b188a69ec307dc04b434f87720cc41a74f5f888e126c0c04f5d85ca0b7c17b82f5049208fc2ae82168d7b0b1c2f4461b852a0c62230c61b0d7a11827adc15b04c902d61048f51016a04227acc2c502313d5e1fc8f3a9c7b0b5c08f499b808a04b245ac1c71169250613a899b128238f27aac55d0429213642683aa832b148c14e81c903293d4e29186ba9ea315a41f0436187120d8231ec51d0c793d3e29181909e9b08d427f81549e9710ac12e80e09e93136c241485190da21442654a05940a040a667cecf1996333c1f58b869d9f3d247678b889e930fb41f48ce2886f10dc21a844906653d1e17382169e8b06a4116819309e608527a1c56904253d060de851d03290f261e485529e7f158c10b4f3d8552063a79dc55b07c1029607280a49e73107c07d80da9e6f151c2a182cb1e6b126c2f44361888e0d82799c491088e12dc0c04f31808e) (ReplayFast.packedGroup 6 0x2ba05ec023026604ac09a84eb09c204dc3b487550ec21d7405e85fd096a1f0422083b3071e0cb432d860b09ea122c29b876682e704e40998023001e01e409b80090f760c2409a830d09ca06240b983a30eae1c04028877686ef1abc49b41e582721a440998017132e047c49984e5000e07944d7898100f2066c75440c586ee031434843a39eee23fa1bbc691026604dc32a40c586ee0324062876a86ef1a4409981370ef602fc3ef436d83ae26f21b1c1a310f50d763488901002a38d2120c3830a36150a0dec45b06b1047e34880151215030e0068023826604d40828023000a06f2011c4e109d6008c1c9811f004604cc09a80c3020a0d740dd83630e5e27b41b786910242139c26c830902720c0c03d81bd000e090419b8333086a0ce43fe85631c72092400b88a7124d09063488241002e24ca120c11f13da008c1b78e6712ba0fa43f141bd8046047c1ae8139026601ec0dd89ed06de139c275807f06a238e419987988187008c08f83630f5a0d740dd89ed06de1a440de80c31c460db4482800512a9030e08f873b048204cc09a811f06c6040c14487ad08b213842758023072606ec39789ed06de139c20480c312da1ff43f384e8837b04cc09a811f02060a2439d872f03790d8e08f802309d6138416bc51b07250906099813502060a2408281bb08b21dca0f0c4f70e85028e0728e310c82028a0cfc45b0fdd066634881390266005403f84e511fd01fe03f8690823f008c27584e1071501960cd85f2804701945e88022817b04e409a813703c21d6402a86fc804701947c580bd1392278403284e706120c0c270811f033225fc0118907000a256411f8737048227a40cf84111026066c07489a884830dd40d1881e804702f44f0811f033225fc02386911392005440d80030cd61a0c318824113d20dd40d1813f03c2008c02d4241817a019428c819f13e2383c1108289143a064c4d44199817a27240328691061204e41818137000e002c483895901ca07841ba89e9033e27c412182230efe0154382411f80ca0d8c0c540bd80ca2f440328133026a0b5c15386910316039c12081e1017a019408f8e931e05047e08f86910316039c12081e1017a0a9c30b8683017e01940998135026e066473383e50172086411b87bb020a37a431742418316047c0328133026a0dcc1bd8a11033e00f40ccc133026a39fc120411f854e01942d6869109ce04ac270811f06e60dec1bb837911ee257c508836303160664073819f0c1e104450b86b31e060fb450683d10fee12c420a846086c704cc09a82d7807a3de2153c1bb0f59047e0328691023e171c0c581e101ce02f406080bf0c1e1a9c2e38133026a00f473f82a70e4218bc08242a78fda0e544db88811419039e15380e683c304d409b84870ebd047e032811f06c60b5c4af8691002e062c4a887330d4e07821b1c69100ca047c00b8a330c1e1a9c1b1818b0966067c4e181e1074512ce0c58691002e18446f780030c6212cc4d98a110342060c444806301cd12ce0c58691002e183c35384b3137607864408e05072a11640f08107037e0a242c844b38d22005c307869d1d7a3b5438d8e3907ca0e5419c8f03066627fa1b1c06505af04cc09a8362823f04cc09a892305ae0d8c49a8691031624a408f801511f2001c2438925017a066c0734487827204dc3c180510e15047e3078a330d4e24fc702819f08b224e408381a10512047a16bc691026604d409b87a90ebe02f40018a330c6224fc02e819701d2067c49481a112710a9e09c8133026a0a9c3d480510e510a9e09c8133026a015c02a8718833f13dc72f41998272062c3488015026e26cc48780071306066c07380bd033101fe00a801711f1019603f80650a0a26fa0ccc7b30e05039e09c8133026a1f843d380530e4d01a6034859080ff27b43da8065027204cc0228791054e01fc49a8f8500f601e40df81870cea19bc34d86630332039c4874199827204dc003898310720584020833913f60c74198848681cf011440d869080ff05fc0c5804506e6047c03f88810e8a1a9c3f2861d1d7501fe1b98045027204cc1ca80e70f5a01fc22c81bf0cee031a073c19b008a1a440738925030e19d440d800711f1047e3488133026e06143c187e10f8e19d2073c8f50d2204e4099812b026e066c0cc819f124a002c491811f00a21c2c0738728823f1a44099812b026a04dc3d4875f01cf0b5c259811f01ce197a3a2c139026a1d1441a80510f911f9609c813300f22162153c79102fe062c02287b50d22005c3f981bf03c20e5415383731c0d0a9e0bf818b09ce13ac4cc815b02c2184c4c18007121e0d4419d82a68c2701140cd86128f6704d409b875900a61e0a3c8c0450f6a1a443d987e50f2224ea3f9c0450d221f9600b85908fc71cbc4ff47b380ca06fc4cf815f04b628ea3c8c7eb14051e3e0cb8eec8e6728f434840c786e63812032c133026a1ecc4f68f7f0e661eb40dd80c70e5e273403286910376136409a82fb026e0014487881b0d06081c1028a1b049608642b080b907ae38da032c691139a04e4099895f1332139449a80170c2e1a0c1028a1b1f1e087c20389831422001c1bd85c500c9031e7bf89ed0f5a06ec22c8691027204cc3c780c70f2225543fb86b30c1e005c4c884e512551e463c884e70d5e104c4e587af800a1ba2063c0c70ee7)) (q (ReplayFast.packedGroup 6 0xaa410b4309852e2812181c33502be057401b86e909a6114c36388c90b3d0bee07780dc82e305bc0b880c485b70b6c558822514b10b6e110821f14c10a9e10b821312060aec0624023804639e2138c0231ebd09960118360844f008c7a9420f80462502106c0231e65079e011884c83cb008c7a341e380460e120e2c0230389077e011820c83a3008c44a41bb804623920d3c0231bf1066601183228317008c200418180461ada0b9c0230f2d052601186ba8273008c3a54137804614a209ac0230ad504ce01186568257008c2974121804614b201dc023007500960118024823f008c113410f8046078a083c02303bd039e01181a68193008c0c040c580460522061c023070613e4197833f067a1f144188181092a150c2a581f50c0d030622d857c817b097479f40af824e3c02044c1230c4601fe06e827901f501a61a0896280c7288c3a7404f89fa03b201ec5191ca9008e3d68459054e00f40278063004604cc09a86111bde01fc4e58505135e040c1448185033601a203fc023001a00f402780630d2207f4011830902660c0c09b895d00fe23c474c876e80ff00f402780630046087c034c00f1301018e209869100c603040348691018201fc011813900120c24099813506060c34007817d074606cc39287a500a21f6a03fc0230012104c0908309061a0bec282807e80d3008c0048133026a0c3419a80690112003c1928103137a062407340898fd6008c004830d05f60c2a034c337066a008c09c84d9026613ac1d484e503160c94073406389b213ac034806307523b5a031c133026a040c144872f004604d409c80af00d204dc0048691026604ac18682fb03ae02f424085c301861da43aa86fd0eb617f425780630c1e23e449b89471c7a1acc3768089082a16dc32d83d30916182a061c73b00461a4409c8137018613e428d8383018a03240838707041e13d2083c02306060c3402888870f65031609c8133026e1bfc029877081870c341448133060604dc18881b9018a030c028876c818b13ac1868555027204dc38987030e2a14ac51840c386060c340dc82fb03ae04dc028877d0c22018c6f78f72817b008c09a813906060c3409b88310e221d940dc81e6815f008c00480af0f760a24186850500460024184800f02fa05741258eb713a902be282841300460484184830d05f601fe132817b018a003c1d14069827204cc03d83950fd6183c353835b1425013e0118691027204cc00a804f0012066403f89010fd601ec03c890f072a06fc3da8e32809f008c004811e807b013c03487f903ca00f403487e3009e1fe43574069809e00f439780230d2200243f5807f0fba02f403480e503a101a639787eb0046002403f87dd06ee021401187eb0fba002403f86af0e5e1eec1448135026e04e437e80230fd61f74004807f136e1e3c38181a100ae28841c1870a809f00f439780230d2201a400482a7017a013c06180e5015d030e47e8690809f092c01e872f009e1fac03482a706ee008c00480bd0d221abc4ce808502ba058406180e51f12009a061c03d054e1cbc01180af801a043a027c03d00d21414397869102420c24181830d05f6252c138804f0376117c403826510fd01a60118009033100f601180690b8e00f4004807e807b01a40618133015e04d401e82af020e06ec0878691004604b4138862d00121a3405e8339121200b41258161001e05747bb4069815e04e4099813500d21f4c01e81730c1e1a9c03d83950d5e0d6c50642718d5e27fa0b9c0230d2204e4099801500f60e5400489110b02243a087c0230d2205cc004801511f501a60578069021e1f5c011800900fe074606181738d5e2582087c023001a3ba44ae842712d901a60578a030fae008c004807f00d21abc49b8943084e3ba2034c9bf0046002403f87d7031601a4144810e80d3183c3538099027204cc0b9847f03a201a41ad859100ce1cb20e8c6910b8a09c20b9c691025a192405e80e5019a01a43578a0c80d3183c353806906b5043e3eb86910046002403f812d0c5a183c353818b061a0bec083847f017a0394484824b0d5e2834287808503a2243401340bd8d5e2442057c0af1406008c7c2800d021e1eb40dd89650f760a24282800900fe185c34180bd139a081450d8f8f084e238205ec0230f5a06ec00480bd0ce2008c00481bb06b60e540b987d1123905ce0dd869101ca242412581731346249c21384a6821f043c011800d00120c3417d82db0617003c1b642db86120c0c18682fb129909c609c8135026e1d9438881e780a21e1a087c6910fae043c484824b133e05ce011800906120c340ae800f02f9043e0118009122d02be011800d0d2204e409987ad0f7606ec14480af0012171403d8079072a06fc1ad8e330ce20d7405ec1990c2102be7b88f850f761eb402f8023001a139c1848139026604ac09a830309c204dc03d80790b8602bc47087630eea1c3c3d085e90b5610142fe82db0f821e7c3ce800f0f36196c15c824903ce1e34138868e815f04e40998079037e01ec1ca87ad0f76170c144805f00460034090842706160f6c19881730316254c0578023001e00341e68315061204e40998135060604dc38687170e121bfc37e848d0882028438e87c1049219742b68e6507dd02be099812b026e02f408780510eda1e243c287810bfa12d43e084410766) (ReplayFast.packedGroup 6 0xf1c04b454b89ee163c2a583e51135018e1bd81a300c60ca23bac8a50e4d09fe0b8815a84f313c413c827f04251dce27f88848ee30cec304476f84da1b5c41c468984b60a9e7b484f10d120a9a3b6c61b062e1dae12780c48ed3104c7504767867e106419a4765850603d23b1c3eb009602922dac5b5102e3842377c33f146d0a0e14186ee8ec3057c4e789bd05f209a23afc0130ead15e627884ef0af20f4a3aec0131bfd1d6e17b817c8bb7087c48980390cd2092c2ed475980e61a0a3abc0030c2e198c45c4755990213ec6c3475189ee361a3a7c83f06d91d2e1b688f30cd51d161f580a48e8721e4734473b8392031239cc0170092137c30a88f10d66190451f47378276066c0988820814b38c432080a48d0f08c40c045f78d0e17da399c4ff1b1d1cbe0268a288e5b1194064472986f6279a393c22106d911462c4858f08a23c1a337c66f042d1c9679c80e08e43098c070471d808e0dcc711436d82ce050204ec4d5013909b6022836c81d709b4075465580263c822aac0150ca912b62b684ac874704ec1d1424384ee090a114c27504510c9e02385548137026c39c41d585be0752057c4d5015d0ae6022832681af0ae406b414587d605120bdc2f702f51c6e02387b684fb09f473143c98792114a061c51b0185090627c82408d2b147434a45bf85223d122cfc2c10b7d114e249859e889f113c22944c9892a246a177c4c905dd1c660268e348203070c08041ef83de056a32ac0e50ca91c5e0228a088e2b0dd4023845b1c111c4e0be817704ee057a387c19b0e1d1c460cd81a31655123e111848e8c1711241e380c88bb3107406444ad8e020fac1f68d388887105c6a4844318dd123e10f8caa875f12b41d740d78bb2123c06b4417882e087c1108bbe882f323c5bf43af887a0ebc20b860a8de72d8c1bd8b428cc30bb416f85ca8983130470942678a5a3ac416e82668973295c0b38b7c8717136c271838a88d712e423583970191160e0d0874e8a871bcc70744b38d1a11ce23980c888c715a4353861d0d3e198c0ce884685c7393412d866082270aa42a684b3032502f612e8563017a0b8c27a40ab84b2048c2d780db022602ac14f80c50a86071c0fb8078815702ac108411382260a4c081423184c20954062422b845608c406242e988fe3c0c36482ad1d06160c2e682e908c605e2387c1a1162918662b083e28923186478b8145828a39d20f3ca890a361a4441887c505a6030c24881e6854b0a94062470b855214ba384c1eb05ca214a383c47d03ba0d9c279839d072e0f841f18529088e1274064451385d6144a382c70516f6307c1f48c3e8e0b1c145bb83ed18311c161f583e716e50f2626984db10ad07ee0fd83c88e070b9c06243a387462a3a1aec15500160d72380cba317520f9c5ce45bf8b7e1b8237fc2c51e491bf62b482590cc2084a219c4d509c610ca1bfc37f019102b6131859d01be02b415a46ed8ab2146479145c38ac2170a35dcf430cc319bc43642d788e21354268866105ae0d9a35bc3fd1e751a461cb85ce8d1f0e741cb81e68bdb21a478385ec8cdf0aec4818f690cdd08be117861a8d1b0f8c1f0867988460fdc064461987d6089430c467787020dfc1ce8135146e0322337c6430189197e12d8e828cbb13bc279858c87730ee41e3807a8aff13c42ce857f0425196e19a8f6b0665195e263807711ad03be07780da8cab3e24014462f9cfa188415f81188c0f037c15a859c8c07183c77245fd846e1ee22e3c1cf0ded05660b5825502b1171606d842101f5090e1358169018905ee17c825702f508a613482f504850096114802480db010c009808500da04b22e1c4270b830f8c2dbc3df098b0cdc41684b909221d4406442e389e60cdc2d084c505c61702080c51d0201167e25c83b70191160610f88b28afb147c06a456b867200b22aac37313bd150e0e381588a5f085429782168a6f042c08282bf0c4914be13a88710a1a19e4012452d8412082c75842fb801a1eba078c33505f60374078835084e709cc374440180f21004040452b8dee097c17580da8a53041417081088a1f11644b9450588b23b12255cf0308fe03a415784ab021113ae218826301be09142ce43b586f6068c1da44d989e211f426c83e289cf11a41fd44e187fe3c0a26cc4f109de11f413283e0896b085c10884f3020e064a259c215100a0092107c5671d06083c20744b185ea0c040eb44af89720ea2253c3f7091a0f7419883e109e60dac4ca448d865e13c41f0448b88920322243c2c1018911e6424863f036d0d262ad83ff07bd0b3616682c1021102866b8828d19f902766f283488137026c3bf809d1041026e050809b0f09117e180809688af13bc7384287850e115c07c42e185c204a20eac603055e0752229c499077e0322220c4410336068c68844419916068463044158ac210941f1441185760b7c06244058a46278c24082af0b610a8e43e80c50546089a200c3bd1ec10fbe4158429073e0e741ee838903cd0f6e6748221198d0ece21683368747059c62b438594f62abc1108ae486ef11e42e8436d83363b8208ece2f0285035e08e80d685e72ec45008bc883eb07d42a9411185e6044406b4361851204221aec301060e090a05ac47f1d0602d4364434189720cda191c12301b90c460cd8142861b041415f82b08607098c21883028617))))) (q (q (q (ReplayFast.packedGroup 6 0xd9420c85690b9e0f1625984690d1909f612b874306a213741df83c50f3a085435e883d004609f40ad46fd86ca108c20c86fd068603242348f51093a14a23cec24f052605cc2f4854903e207a40ad47438a061fba190c1bf1c161d0a073c42900d21d9c190800d0f3a131c073485d97ce005c58b485b94de004c585446183361182253c4691ead039e0738469094d216642c8a49002e299a42cc013002a2bf21f8c43110be0c8c416803508aa0fc442bc00d011121561cd85ce90a70394013470183da10da2e5c2190d910c9e42f826f048b0ce41ca8326817b02f412242ef85de172a256c701095a0fa46ae443d887a356a426c19b06e63a3a2a1c047090913060238e1a83db048c0f643d387a6050a252c5c909821742242c60f0d4e0dcc74a8f30823b0ce408e44618442150a21ec3e9174d0f4e33583b18d36388418f831d07a20f4c2528485087a0ec4230483f800618c430786cd06ea068c29a8df300ba088406b48298f16042a330c8811bfa0c7a2eec5dd0ab21464157863f06ee172c33085f88ddb20a426086ec8cc314642ac85dd0cc120d6774847f05d21b2474182ad016a0a5413a82490bca16a2417c37311a5209e1258604904b13e419748218abe1d222a0c6550bfe183223dc1a306f63a92202c00d0c5d0eae1c984d107550bb62408bd1055e18fc0748541080a0bb42e6437f86fe04d423d473d8e7a032240fc3e9043e3a3a201c0d5082d0be617c837f080520761f4857f1e39205e0df807c9027185c341822110aa383a39ec41f0e79152e2ee854a8ff719ac34187fa88eb177412442f9873a11d471f42f18336213a13bc8330dc609dc17c8268826f20cc17886e30396094c12f8136900f05844a447f98cd6244a37bc28d0ded1fce00a88768fdf149427a47ed88b638d22c2c6a71e6100ee28e81cb0dc6161417c803a8fd7004c02588768ebf08843af47e787d2219a3dfcef711751bde00a86f68f130a3437bc04d1d963bf42c8467f8cfe0bc2017c4e5039620cc0fb802e8cff14740e586f70b0a00ea1fdc04d0db108be12783650542159411780c5011a119c1fd4201846e0ffc3c4408d8846106406487bf038e023403e4141851a1f9c12582010cf619fc3318def02821b5c39747e782ba057c0b081bf028238ac397457f9c5a1a143fd402d8c5600b226bc3e909ad09760d18945027d02f6218825d0afe02f2213c42711c11f961b98463808e394a02bc19d009a0dc4231805706b20f9422c8f508f9f1f3c19a42a7854e391a3f1c0131d191f8677381391e991f7e28e81928c370a8430d46898d121ae23eec56304b6084a3edc8f30db10916218824501791f5e33583288fa7245443347d18442029a213c4270846106427e83fd0f42176406447cf8f7e0cca2dbc569048710a42db8dea82f708d427f855d10d211440bd825904860b0410a471988ce3d5a24fc36b1056127a357c04d0e32217435745a1843e1f3a25dc4bb0b411f2e2cd8eab0b391f2610f893c891712dc24547c79cc21852186c30d02151f16022819b1dd91f0602685a48f7f10640d347bb83363c2a3dcc23f0b191e6e25f80c8874b12fc3cd83a48f6f209430a444f889e0cca132c56107c2099430c47b59c8a39ca2ccc34301910c4e2cc83130b411e76214807e8e0f146c3df449985822182239c3bb05a5043e27e83fd11c2043c197447189f20cf628d8f3681c30cf407043f7904e0b4c2a843f388fa07741b38ded0e0d0d962b485c0867b0fcc19f8921065d0386070869106ca11c41ce879c81c3123427983df07e60fdc19a833d1de6032203fc07f01c10c8624983bf06420cfc23983dc8927124c24c83dc8cf30f8c1ee855b11d912363da842308320dfc1cb83310cf211c424647b58b9e108c20c837f08e20d9a1b2c69108e20d923d9c1a1033632823d7cb5f010a2b6a3d6c47101921ea611e83668e0f0e7c38347a7832a03123d2c78701711e8627e855b0502125435b45d9867a0cbc1db85ce88d710b42ec4381836e2124745437f87020dfa201c40308d621ca07bc8db1eca03da3cfc0c30d220834418479d894e03220f6c5fb00f607b4475479b883e0322287c2d908560f9428786188cdf1a9c33747999656004c54f479786f60c6a3c8c017002a291a396ca8702ce314216ac37b05a91c461bd898d063511c6238872c85e70bcc3888d7d07d63622388c3e913410b6e0b382da85ab0b54045470f8e1e1c44586478f809a262217cc2e505ba0be417a8f41031d1dbe0b4816b01891d1e022876e8dbf066c0228e2d0dbd1c8e28e84ec80af0c7c7478697043237bc45b84ca80ab08dc7aa405180a21c8c02a87ca80a3014402b87468f1b15a4153815f042e063427a43f1806a11541a84341885e0d0213cc34306660ef40208279000a0fc2122c25d07220914713478989e20f8427b82150b3e09ea3c3c21911a1186e115876c852b159c10b873f0b9905e617a829502f217322d4c5a9058e186a37fc2ad0d922f4424086ff02111e1646781088f0719ac33a88390dae1c6a3c0c373009a1df472981610cea056c0df871a8eff0f8422c8f308efb01341b9896f10711dbe00186630edd162e27884ef12b6044a13dc56907be3d0c2c5827b0b260c3a3bdc4f109de3762338c6110c1e19c4337c69d1de1084e3378212890f0b7c24345418596150442447778062) (q (ReplayFast.packedGroup 6 0x15a40b942938526010214ac04519710a4e1cf880f08461064070856900820e7c1de87ad08fa23a47a840578ad208d43bc805682e73b9c10988b502e6095c14a424f916a0312058c5690552214440285e7016108ae02081cb106626f40f88f3c822f15a4020878d1066113c12b817108d20a4c08b8108811b03842b480410426095c1278365094e02340b9822b04290fce02083650e32023430d423d81c215a402083650d763d9c398844f0846095c26e823c82f315a40208179089e0e7c23287a884f706840d18c4e82f315a402083650d763d9c227824f04ae137424a80c504f61d0c233817884f708ac1fc827a81c3010407080e719d50f160238c7a81cf09dc0e588330dc6001c4e7826905ce100206cc0d9043e039a059cee908fe3c0c08480b3093a255a070c0e119d50ef6253855b008211f41f9844f0f9e253c79d4141894e113a070cd65188e050469684270012010442a876701c20f142b2800f077a371c64c848d808a05ba1decae7002a12ba0a0c26b1aca34b46e28c471b2201341de8ddf091a0f941f68f0317ae37840058005028232b2246c04d12f22b9c002800717ae32b4247884c877b36442ad84a70b820ef457380150cf219c406985728283050437b822115d509ae020873509e609aa227c3bd0b810fbe28d873487bb1d9c42a83c4877b108c20c80410b321f3a121c24314fd0eee00a8e1a872f0dcc7008f308487386457140418082090c020847d07e60e5c40784930d1e0f721cbc04107e611f420c84230a5212840648397077e0cca1afc28301f10d0e774847f0dd90c16146881b05fb164434187bc808301042e18dc485233b9c1488773000e14940bd87e081e303c419b40e1891a038409ac335066e0e7409a429f80861d7a13cc5690e15090e12184f308fa0fba135c4d907e611f42e084f507c2108c1af844e849b09b467742378ac213d2104c47d087d05be0cd87f504963c2a07bcf6902ba1d6c78240f1905a03c2073c22318b103665be8221171d023e1ca83391159015e2b48869046a13fc26582dd04d60bfc1a68f2e8083039c2b485a90b860d94109841904ae3c1c17e80410ee608d42f6800709963a9c0bd85bd0fc21262020c5a901ce170c2db82fd00ae03641b28419040203dc11b83650846106430d871902de03241a1808f008103661b284190b8615a41098f0709ee0d942b4821301b2108c20c85b70b86129c37e80c906660ef4104824c846f015c2d482fd01ce15a41a982370a4a13d42b48213049e0d9421184190b6e170c25380c904f205bc14f42378b52039c2e183650ad2084c06c824f0161015e07385c30b6e311c17e85a900ae039c2b487b10b860804109824b06ca104c1dd85690426092c1b284130b860c1202bc0e7046e16a417e842701ce170c1b285690426036412785b706a602c429284b30f3a30845f58057188912ce07385a906ca15a410980d90b86093c05882fd0402092c209830507771a340268b2e860b012c1dd42a1849e095c15080c5058e14b217ec2fd046e039a17ec3050b52039c2b4821304960d9420985b70b860d4c17e800b000e311c02383bb95ce24245eb42fd86ca15a410980d9049e108c2db85c301620bf400486fd06660ea4763874d0776173a17ec3650ad2084c06c85c3049e02c412b842308320bf419984b30bd10bf61d48ec70e9a0eec17e429190fa0314116829109950c1607385b70b86311c2d480e70b6e0d9420985690426092c3c480d90f160d4c29284f50a02001c00585c3008e1e845b2830516da2bec2fe8a348f43005c3d08ddf1b2228d45eb47a1890a362a3c5c2a9001621d42df878a8f13039c02387890b8616dc62347898b52039c2b4835306ca084c06c85c3049e02c43a1800d09660e54004824b08261a342e180170c1e1a9c2a78dda8bfb005c00a8a54852b03141168214846f15a441a8ee91f020a52100c3ff069210642b482010bfa08dc756476d8a9e0dd40458067111119e66c886711bb5039e2e180e716d112be02687890c2e1e82122c55b0f61039e3b6824501cd03c637484d30751039e1a987ef1cee10a441683a9095e131c07380f10cf11fbe00b8c210012216a122c76d002e311c4b182451ced1db66b287570b521db40078d908edb3bdc3b684271b2115ce2b987891bc115ce2ad8ddb09ee15cc69647a1996627bc6f1476d995a27bc6ef47578096386a2d4c5c319d50a56367847f055a16a414a473386e617ca383c5010e6503c641680f08cff005442944ad862a12b2238c38308e1128e1fe87a0813b134c04e43ef87de39da24ac4d10929124628e867e85430a843b6434f88920d3a1ebc3830e0d099e1f58490825f09d41334111825e0442073c429066e039c19a4281802e1d5a089c30b02260b942a640b18ad20aa4207858b10ea040c2b983d709460b14058828104911e7627a858b18050a7e3ce886d1e860a7c115479d81b205cc12642fd85fa12c40eb81e911b90bf60ad8713060207c446e423d85fa08f424a85488bd317a43a142fd85fa06cc0f4827e892b12541388f508bd30d4426e879d02b61c4c0f883010bd11e761a884dd0962075c0f485e98bd220f2346ca5512122bea182caff15de2424525424d8ad2085402a8f590205082612b824f04120a4c1268171060a01022e7c2570e861e7410a86bd0a92008c083815a8967) (ReplayFast.packedGroup 6 0x1343fa824b145a0eb43ec828d0e8e0fcc1fd83750c6a016c02e801d01ae09721f9c00d1791037614883f301ba0fcc3c0804d006a066c0b7822f1b06361450c803c87e700d470c8d7e81bb00d406e8d7c87bb010415943bd806a310c0698c3e86c300d456e80d315bd0c9e193803506c22d7c02388331c0605843eb43659066072c091840086c300d46e6435b852e063a193c2b30647004c3ab42ef806a2d7a159c03515b50a4601a8d208243066c02286df0db20dec34e86cd0c6a14d402e831f07d2035a017c291005e354a047c08f04dd00be0048007000a00bc02682b305220c9c1488121052234f2090c78118ed00be1598291024233e40238005005e0c9c4e28833056e00dc19a833308260e542d28d66805f0014193802f0246039a090c2b305220bbc191804702422c6c59881650a42030459c4121800a0c9c01f812102ca14841ad800501823b741f48bac86b7302469d8d3f002e1c52193ccc100c22e12191c2911ac90bbe1488cf8856700d46ad8291800e0506004814100820a4466d42938a0e14ca148cc99000a35dc6c08bc2828301040a0422f9022247a020c009008108ae35288ba80c30fa476e404180c20104117829119d60a4c1b9804d0d5a0fa41154293806a0a4c672828d006a0dcc0268e57030a066c0038c54852700d41b9804d0abe13d428c8cdf000a2e240038c551ca61fe2148c22f008201841488293197a0adc002804706e603047278b92852700d465d804706e600145c4800718aa394c10f866b0d06050c102819703460a243ef8cde85230104675405788b6015a13ec2af0c7e03a429085dd10920c242f082ee845f0104666408d83360612020c06100820234117827d0f020134003800506e60c8a13ec27d000e0a44002829282cb13b40b2429386e6011c06086ad07d22e0a148c2b718cd09f60028d8104fa0a2e02380c117b109f615b8279800a2e6a11ec047018108be0028047045d030622d8373072e3b24060408d808201846c8808d0515049e0cd8a2c811b02340268005047a049c6c9845b00e508f6026803d1766176c6c3408d800e3204002808d1b26116c09386a51c4222bc2098337072a011c1ad41278cd61a0c2c08bb2811b0adc682404180d2010401a800719461e0401a81271ece3c44046837308c619ac69081cb10660a5c0b0888d031d049e01a803f06e6011c7288b5f002e30f2090c1ad0a3a06ec0904061824e08f4030829306ea09f413c8005000e2df40238e4e84f30a440268278852313bc148427d86ea09f4002804703462e1c10f81430cd619a431a86a51c1601741ac8205021a11641b04293800a011c1938ccc852332f4148822b800a2e32030c061138a08ac1498371056600140038c67009a0c8a159c371138a386400281a3103e2e6a149c28b138a011c0028d05033a1fd41258815176508ae02389c5056608ac14942b38eaa011c4e280050ea234140cd87f50496247c40a8bb480c301841598365000e00fc023837110ba39421b2c06105250ace030828b800e3202030c4ef02ca011c030822b06e209e2115c6c509de27cc69587fd1a4d059609083030455018609d804706ca149c281856d1a0a06741ba878302de1d1c01c86350d4a092c02d805d0a9e0d6437c83ad102a122415980d700c2086c145825d125e05940884365808e13bc1b2819b0e8e1fd41258263123e28bc00b8b410ffa2d121b2c4f109de2c8c68189eb0ffa088427588bb1e122fea193c3730d5a0f9c1f489f486471ab41f48b808527011c1b986ad07ce1dea148c57f1c5109f60038c5084f3380c33586cb04d7068c19485090a6508f60938005008e3644117c3730d5a0fa45eb4201808e36444f98d2c824f13bc01a8041024e0014003820119962e2462a8373008e087c729866b0d06050c0cb819b034632ec70b88bd032508064e28007006a328c02380351afe27cc6904127800e00d40238127162631f462a83731ca2005c5f2803f807e217a093c035008e049c6658b1f06e6394400b832717e1049e2778201007e049c090822b83760c2446b8657076500fe4da8263007e0e42100c4ef0666217c09381210376195c1844127806a011c093837313e6394459480171801049e59f8d0118323c243c1407b806a0e9c19b807b024e10da0bcc035194505ce3368bca828300d46dc41178f061a942a740e19d8219d206ec0351946373470c8d20816300d46ad4069806a35fa02bc37309d101066ea80358b8601a467583150162015c2148335066e010401b803502b601dc06e406980d202c4020805708521d9c42b40b180ae10a402083350dd21154191406980ae01a42e18d9080af170c02b408d846205c40ae405781c2010402b856907b9015e04680e100ae09e405883f9047902c61158cea811b038402b8365041e001c08b405780ae002c149805700820384046856902e608f2046c00700af09ac046801119d603840588365083215a40208213011a015c273827d0f9d02c62b48041045e084a046c17919d5015e0708141011a083c1b28057045602c202bc0e1011a083c1de820100ad02360a083bd01c20234100823d99a233745fb871d1525080611a84cb10d20b741f98290811b038410083bd0282023465f8cd119ba316c5c88bf71526013470a4117822e02c20a0c0e10ad205020bcc0e1047a05e21fcc04101c2))) (q (q (ReplayFast.packedGroup 6 0x10c41cf8333095e0ce420985e906da17be0e98d3c86db0fbc6c0821f13ba0a3460d8205000219ec55d866306d917a6750839f066612bc19c84130bd2074c69f45e99b02364a207c40f0fba32b22b9c01517cd103e2e18b81195e319c207802f193229ec026845b10ee00545f385731959103e1cf8ea10666104c19c8031095e074c6404031873e0ccc03d8031086e00de1cf83331d4200dc20745e7843e28922eec66b10710ac609182b10c410236022808c8baf206c36c45c38b86173e3ee8dae8b8b00543a345c3991a351c6d88d13177a0a342e0c21f0b7b081433d8663062116e66c9848d1a09149629285728b6f2f2c6ad8d211b9a27746eb45a98ec224c40e780770329169678889c702be3d6c4de81f700f9166609280771131142e1608784887713ec09c85468563041415f843a8383042c0e08104832b0ac44144023896a04ac2918195104604cc0e180230cae3a1c184876a896b0aa412c86e702ba072425a44e9821a142a202c4db09a61012257c691064a3a142354437866e02bc21b4475895e096409184e902b9084612c86e71e0a240c7ae8210886b096407b86e686ff1f7439a8ea1073e13cc199807b042611240188259015e10d20fcc2c708e9041e0e5810709e615320f7c1ef03f21cc209ac9e309022f441ce81350cee14dc1bf85130ec1029611180a48b03071c08f45738246098c39085af0b890d161f589aa860b005418240f380d2325203ac1ad0a4604ac0e88101039201d40f180c5068a03ca262c0150e29107e22d87f285070a0c20f825301bd02b600980ac82f305e4085449782660e74348837f10e611b439e448b892e120a217c79f1062131406140378d220cdc199841f085e0c9474280c880030a341cf833708260ccc01880370fd201f40ae811b037e092c73486810cfa00046f8440f824602a41dc846d091509ae13585fa805b0584016410783960c2c2078f3d04ae041c419456989fa3902132c47d04c901fe26984bf098e01fa1d5c8731c7e20ac1d545418a4604da24dc49b1e3e32b224dc5210a3a32bc38a8ca6888f327c2a78ca8885713cc34186eb040e17bc2dc438184c63da42908e5509f226d40be80e9055e0bfc1c0440589061012056c0430d6900ce2158263136a00cc05643e38a32159472583e10dda129424d89568153048c3108e7d057e0ac400882dd0152036a16bc47d07c20f8c2238439097e0b5a019c03301bd02b62b0842b015a0b6229ac9e300ee139a295c2d518e91496131864f136a14947b480330a56048c0eb452d8a361ff2292c263136a13a601980da89cf2f44240853689cb157c3a48ca6899710ac30c44b38ac2098c2158606895f02ac12c81230c4616bc77a449d84c6188a24ac67506430a340c383210c290a3e022828e81170114045449388fa1ada244c3eb0bad022e350808a88d316ac30284d3119109ae77f83a68083011c2448069084609ac23480410dde119c1c884950926005424e8c03024e2de224ec8cb16f11256248849390ee116c30b8dff0cd621ec0cb8bd9104203a45e7889f1735124600a8013161112262348423008209ac37784670722122452f88cb024e2a82244c45f14be294c10f87be8723098c1c84469801a09aa233c35f0506098c48c89b488bf294c00b8a6c84d7011c060826b0846117c70d8465802a004c231cb2107e22fd222fcccd0183011c060445596862ecc4658d0481831154020842304e609ac70d801500d20dcc06087811372312472c8c0288ab0104211827304d6115400a8c1c88ab01a443b845b1b2609ac30b866b10f6065c07487471a0909ae023826a84e7217c218826304e509ae135804100d2118c11e8ae884d701040348455150e0dcc3f28edd0cd61b2c1f38a9101a609ac546445588461154020846306a61194529878108be2a82232c05f002e03c42188a6c88c7010455e445f8a423c7a22ac0411c362af2211cceb040207f4020842308be1154026800d024e2f5a22fc1fd0082039c5b4445588aa2cba211c4230402012c3ae800d17ad11560738d2c889f0a443fd443b92060ac2214c0130e8d109e1368efd11e1108e0208ae688330f9c76e43f9808e030469943f388b61faa1eec04b1dc50e6e1ba8890864f066c11741858c42048c1a0818485df341c0698d02840333ac10081fd0082039c6c88b6906462b9a100c20119d505e614b8119020901a603481788523004c77b41858906125c0814069806a01a4670416f8a4213b2034c047003a00d40b7806905de232c0c2406982de0bbc00e81fd00821244193806882df0f740b780350eba06160068bca82df0f7401a83231afd039e06b80e681bb0dcc2a040d79066072c4de81f702461392047c08f10bd0086200815a803b00d4651801d01ba035c01a802103360104545804d02de004c00a8b1f17e2048c0068b89043e050c3338def0e3606140df82890bf601e43ca839b08bd05be0cd86111be637bc110818519c60a340698ce48043066c01a80411516013466f837511222c7c010801517e200340918b89043e244c3ea866b051218d47698102804300d466f80410f1e2a2a00ec0dd01ae05bc026803519960dcc0cd877d1ca2008400e843a84bb034c667416f808200d454540dd806a32ec06bc3dd0522037406b804d006a066c0b7822f0e8e1fd400a83bd04c6375206bc0350f66) (ReplayFast.packedGroup 6 0x1dc1af815b02be02e40b0824b0f0d07c628f848117a220ac1c984db0712045423380b8824b00447b3851f0902139c29a81f1024a273c13f855f023e142c2e841f189ce14d409188e681ff000428f80ff1caa0cb45e840ff81fe00020c2c3d703ea090207fc009001a14d406b40fd88463592073c8cb177902ae0228126806333d40348d1680430a3404640018042041c3ee8031015600046518d2506fe1e046dc40018156008400087dd001a360a055c0210fba000400280ab006210dc1ca810706fe039c07e80ff07f2347207fc0ff0f021d1c00a8ad681ff1e0461b40fd81ce041c3ee8c690fba02ac0028be7193a29fc00a83731edd039e083800d000a02ac3ee8c8301ce307419f80050fba00342e28abe81cf00346c9403180620004073802081f3183454c40e7800a02ac3ee8107185a34543a38015159900c601087dd1921008601080310396039c0958037841a356a018c0210002003401b803101e603e467a8d4f0f0234e207cc0691a2e12346de40f381e631ca018c001001a00dc002802107de0e7c750803106660ecc19c82b108da182c03e81bf01f2356c690848d1bad03e66328c7d05aa328201bc0211a8600846448da7091a3482010c001001a039c002803706ca2a240108d3d1aa608f460a871d156902665ef8c6d14e61c74638402181ce0004002803706ca09dc0e589cf09da13cc07c8021106626f40f8818f01fa0a242d283950e460584371824b1512026410386830d4a25ac07f83e50f4903e607c8287089a28e207fc447047a326204cc00101ce00dc002836515121c8c006809901fe06140f6c0c11aed061663d8be114ea0f1420f40ff9af6308c6428ac11b1a011c00a883e806f000400680e7000a00dc07f8185040209340f6823d19e507b612681ed057e1e042e28aa883db2f7c53981ed18e1093663c8cfb0f02355a100ccef1a7e302455281ed1a6d061607380ff006e0004002818504020934246823d1a3509361268c071a3e2a8c1a0c3731d3d09363c0874715b2005461c4201800a0614100824d14e22f746318373008e3afc22d8eda849b011411e8be3060a29da100c005030a327c5f68c6b150201341dd4185801a0614100824d17f60cfe54b8cff0643011c20f424d801a0a340208c17032a2ae2100c201030b31ec6428be114ea1bdc62f40ff806e000400680e7000a0fbc1cf8ea100620ccc1d9841306720ac422c846d08d6182c1dc807d01fe06fc0c2824d06420f5435986df19f10c862958c5c849b31b46048aa5002a09320c2cea1083a0d7c1cf83330672104c006818506420f5435486b30cc637ec34288b3043202e41f2831d0b710ac600682b08643319c7508413073e0ccc39a83ef051a0ac422c83d51d023884125842b02ba3da414242b18da60d9a0c2c39f06660ce41f781851a5e0e7c1998ea108260fbc369836708b20f5436f86b28403308c68585c5158106165f68c85195231ac540801506f6011471c40378002003407380050606048c1588021006e11641a081bf030a120c14484dd04d60e541008d531c6633e2100c3210402372c2468d1c86430c8464e8eb918d10c866358e33193d0afe60a8c0d057e116c2c242bf8dbe2fe2073cd470002003415f800506ca039c78f852318522b246b6871d1b35039e15f8001000a039a06bc0d70246008215fcd13191a074e2468db081af057c44c82e7004102263088def0641000606b8001020e02240e5812b005e1c8c0e98d531ace2abc6b08d5b098a304a0e9c0010396041c044812b03a608360348db883a700040e58107011204ac06b820d0082074c5e1420d820e072c095802f19322f9c53d80150935074e465800081af00040838089039604ac01780d681132ef40008c8d1196351a000c0890002026a05bc01501ca02da04dc7dd1ba902262e18001011201a46ad40898002170c6dc8ca307de16da000c00101121f7469640898002170c207809b03a61f74044804d08b621dc00a820d0f023642106c00915cd074e23a87dd188d026e3ee8de081131f741bf8dc48003170c000802f0112149404d81d3172a2e845d68a5916e207b6026841e83a7026c2e18001081e01045e14195808a066c712409b813633e404d85c30002103c04ec0411a35026e2e180890a4a0004207809b005e0274026819508b61abc6098015155d065655a8c15033602a640d866b10f502760178aa90b8a303204dc5c300020224292802f081e123410f804115b230e40228015084d02260448bab0b860004044840f08462f1a044c5c30002103c0448cf90846346a044c5c3000200bc20781d3013606546b381ed066e02741ca80891aaa013422d862710ee0fa45528015181102260548f49011107b619c84130bdd065619a833308260e546b387c11aa5026e2e1802f10aa07b42e1802f066616a419a8855005e048c2e38185080a06542d782bb057e0af407d83010e4a0704106819b0135074e2e18001081e36042118d77081e087c2e18423000200bc42a8dcb13ba0a3410286831c42074c0f6c33f03da0cc404485a883db07b421b41d3866a0ccc20983d507a211641f28dc1104a0e1c29b862f0b3100062e1839f06660ce47508413081e00c425780011736017c0e9845519dd00061b68ba70bd20db4750839f066612bc2fd8001002117ee750843116f117a65ec836d9d42)) (q (ReplayFast.packedGroup 6 0x2ee20b8cbbf1ade36746d283731cb2207a0b7ca150cdd049e2b6813105da049c5788b3b16920dcc72c866c824f12ac2b6840d0442049c6cb8d691772076c4c3886b13fa27e40218221118237fc359869d002e1b542f8831f06f20eba093c22111821a9c31f80e9055e07240cb87d9049605740b882c9021211647988d6c824b010454d4121808605ba031c00d00c503061b883dc815703a431f852101a611e407885130611018e0558063018200140908b23152e010c3af88f305de19ac1b14121824234ac0698b2d024a0dec4488aa0824b010c54f8799024904863628b29053e2a72060cd1300c702ac0608063000a04841768b3d1572010c479875f0cd635e406983631ae90486176812716aa293c3628b5b01a604845ab418b834626e2093c04315aa004c092406380c6001406b812702df0bb45a4412780861844319863b05da010c56180850c7e03a415781bf032e01ac274805880c714840318b3b0086001455b801311e6204c3358d6f0ab2059c19487b11ad504967c4865480c7018c5a58b491d462d4400285590f6229345a681218676059c23d40639b5e148400282ed00c5045e0098ac480c7157c0218c25158626d400988f30ebe0584001866b1b3a018c6fb813f1bf6366410c81970a9503060608b4f1ada0dcc07481970be6001456440ab815603f601a84ab03323432055c0370156159401a800d095633f45928373006a143c242801717f9035e00b8015149902ae01a804b09562c92054c56101721b7c1f286a70efd022e23e8ec28073000401bc0351b5d00c60918102800300040188519007200dc3448dd4806f00040558f2b006e00e600080310a3202ac069816f0072159c34482a70e920a840e3815b02c207dc03e83950116364405480d701fa0f9c2e588cc81fb1e0469540d799620f9c3308c668153000401880390a321a242b3874901160dcc6c8408b8156000401c80310a321a240454039800200c405580d302de3cac01c80a901ae03f467c8f2b01a61e0406b40fd862a030206bcd530d8a370a054c039000202ac01880a901ae20840608d3c81af02ac01c80fd015300040558f2b006202a44108d76807300040558f2b0062034c0b78039193232b40d38c671e5600bc02683731dba39441f38126807300040188cad10423202018c00101ae197c08b800101563cac0188db700d23562018c0ab00023cac01c81170242035c651802f02de00c40d38e1915a207d461841219ae601a469c41178242045c06b800101563cac0b787dd024a33dc0208d18824b049405580011e56035c3ee8121022e069c3c0802f15a617146194125807202ac0008f2b01ae1f7409081171aea010469d4121822e02ac06b81a700023cac0b787dd005e04940908e1906e2062c5fc8e9f152904860b78f2b1a363cac3ee802f034e04845548c0d03eb01142eb41218d8a16b40904125824a07d406b80ab000205bc08b80390fba010467741f5824a00e405580011e56035c3ee802f022e069c02683fb03162a9440d8c08831702ac0208116824b00e405580011e5635da08bcca70156035c0d380011e5605bc3ee8117005e04941b8818b14e23a7c5ee41a7886212720c5c117024a0dc402680390156000479580d70fba00bc72883030ae629ea093ca7d002a2fa2092c0391901045e05580011e56326206bc0d7000205bc69480ab015232b401c80d70f02361a06bc00102de34b40558cad007202a470c8d9081530004055808b9e56371201cc001015605bc795808b0152035c03481170cbe00bc0188d591556013401c83fb04c6206c60741178116375206bc08b000202ac7958db88153022c00080ab1e5603cc32f8ca481170004055816f0116215479580d7024e197c6f386ef005e0324233839119f200040558f2b02de00bc092819b009a282c08b8c1101522ab208bc0ab07f618d412a804d00023cac0178375022e01741ca846f021a16942c08108824b33cc6a88aa9024a3032093c00101563cac0b7808b0012035c6b286e5024e34b43728567009a311c573801505e1049e68e8dc115ae049461b40d7800202ac0b7808b1e56050406b86ef0082119c1c88ad51b7e30d468d8125808a262a06bc00101563cac2118dc48117022c0008cad0cbe31da045c0d7037e00040558f2b028200346538c6714f6022c65680150a4a2f9a06bc0ab00023cac0fe814101ae02ac0ad80011e5607f40a087130602057c42a8f6100fa0e844e786ef0c9e069c092800d170232646558c6714f62f9c247804d0e890496377855f09fa03540c585df08ae163c2c982fb047d02ae000816f0b9e02ac6d140b98dbe20ba055cd47015600046d7855f191a034c05c8dad04420f9c46086930d661b7433d85a28173157c3a48d6c815702e400085ad024a02ac68985ad009a32340938d6d1b5201340ce822f0241049e00684410886200a055cc871a1a27f44fc8d991b3a067411080ab1ad20f9c1e941259b36344c2b685ad009a32340928d6d024236a2092c00d088228b45de40ab801a02ac5dc41158536047c11888e2817302e46d140ff827e0b6c0a140b9991a03fc0008d470a3e049c08a80b901a636b205cc0b90249049e67e8045024e034c1938d6e824f011409380b9175d045611088c11e5904162308d8e8173001428f848113c62f44415839309b60e2408a81051cfa) (ReplayFast.packedGroup 6 0x3414550809d80260cec0b3802b808600aa03ac059006a027406e8d7f000a2f2c10f88c10d9a058c03a8dcc82c70dec0d182930769037629180dd1b0200140b28bd681bb010c06e8005176503766ff8d91002e0c0c60e409d813a0444159409d8222027455e8ae11d462b942968ae6813b010c55e81a306f62b9c139845f0e52184428384ce80b301640b1809d0082050406e80430ebe36fc6e184071b89058e02c80ab026b010c0d18f7a8157050406e4059803a016400481ef00c602ac0098d271e4e04ac09980850c2206fc1ca8e88822304ac09981bf072a02b2055c1ef15c2018e28d84f90706030c12084cd0679016600480430346018c009875d010a224447986111be60df433586830d9618cc31d821b043a04fc298805902c2058c0ae815b049606fc103806b05a20442031c0631542148c0278ae680c7068c55083851be6125c22f401d80c6007463b406380c600746a34063803a2cd4055801d026a018c0698d611aca05c401f81a78092304c00b8f1482e3012413988591e2904d6031817f001202ac04c80d3003a35941318d610092304c4c58aae8157007403180ab026a05c43c08b3082e30d4c0178a49009a2cdc41086ef1666119c44f83910cc621640014135815600740318171026a1bbc0558353005e018c00e8467072221644108353005e066c77b866b07f604fc0b38aac82e71d341d2417188520d4c0178781154904d6055801d00c60d4c0178429156502ae00e80b1003a2cd400e80ab1aa6018c024801d1aca157c2758135033604866b18c13002e275c090413580c600742178d3d155e358c0098a44824300145d340ab803a354c09086fb0156140a090cd65003b048400e8c8c824300740908b4e824b00f41a14121803a018c3a38017033601243fa8c2904c636ba080c0130fa503fe0098a1c8057021401540fd87062f42079c16711e6177200ec01d01e62c5c07bc04116b103ce00e803516be007458b801d015603cc07f806c81e7007403180ab00da034c2ac817f0132092c38786f90432147c2408bd10022127c36981f1094a0cd2036cb430d8a2d9a00ec03500c605fc02480f700da0504080801d01e62b4400980fd01a63c546db40fd806a05fc00e814115a203cc02480fc8203018c07b806d0282040409080d3024a04d400980490522000c30786750c621a9c70d876d18fd04d60928013009231ec64b80030c62049e1bd8582824b012453a8a7714f20dc41218e5104e6005c532412180da012409080130092183c0928e1b1901049663d8ee5193504860a08a7514ee106453e410180c603dc036814108522af43c08ad480db00d40368ca300da00d40808d7f0336048407f8dd282432f44002836f02e5040602480350202034c56d87db1b990406024803515b61d7c6e9406d80da040407f8c8119560f9c5218105947a2f9c01f8cac820301246408a7b0676004c71c836f17a101b6036810101ff034c2ac851f0902278c5e880ff000a127c1ce853712061724170803f0bf10406036817f02021b1448f810504960a240af88e3096212040f2810a8203363c6c0800517a903fe28f848117a23ca4084406d81fe05fc04c824b009223cc3418207051212044f1810b072a046c03640ff8a3e05fc04c824b123e2b94069855909022f4424f86d30b921cfc19a40fd8ebe36ea07bc063001202ac07b8a7b0026012464c860f0c2e184435386750c661db42728cac81ef10a406ec04115a902ae00480fc813303dc0af406380c6351c03180dd19f22cd4176802f013203fc13980aa81ff02642ac827c81e3004c557409985da00bc6b282b704e6140c42c8101008602646fa80f1085a10740f7855f0a4215c4118815d02c20a1409f859b032e064c2dd8549107a3b1c19940dd80c6037467c40fd801a04d206ecc77166a0374017852101aa35941c08859001a03a40cb80430c2e19ac07f40dd85f21bbc6b2406380c6319c64680dd01fa0484576800505da2c4402381250ab202ac139827c824b2c3c01a8b1308322c62090c0dd05da050417680e9032e29ec64c8733190103f658b80dd006a0bb407981411902326453d804b0026183c76a86b30d3a329c4b480d31955037606e800d1701037658b803505da03cc0a08cad05da148406a8381193232ac2478a7b0ec62f9a031c0dd00c603f4689812100822e62090c141024a049c0208b2681fb0374031812102e20d4c07e8b9719fa087c4d889ad06a616b468783e9076222ea0b8c0dd00c604845928043172e087c3a580091531048601a8121173605c45948d81164505c60b881a7007e010c10f82811805069e090801082e3048401a8d091b023752090c0090269037617680dd006a14840318141024203540b8804115e62d6c5aa8a4f07d626940b385a1160616d41a386f082e3148406a804102e2297414f8bc482e32b54093c013008637fa090c0dd00c6050400840dd80c603740048b4f0a42100c29080d500861484090881300262b22090c74b1595045e3a58ac881bb0bb403181270a4203745d78b3b1ad2113c55b40dd80c6049c06e84ab022e2d2456181210eb9045e10f804706e603a40cb881f1be6045c5a540dd97722bc406e8a5a824f0bb4255812702e235b42ac85210c7e03a415781c3032e09f40dd83090bc217441bb8459048e05740b0813f0cd61a947988d970bce)))) (q (q (ReplayFast.packedGroup 6 0x74e33a866b0336180404640fb81f60ad4210859c82a3054443141cd87ce06ea0e1c523055e278c240863f093e0eac0e685b08377011c76e41a79a8a35247688d34831707ac0ec418586e6345a0bfc51f0d7d05ee116883a82e317d43024165846a3d5443484ff0aba114424c85eb09b617b2012c1650a9a069417588d7018a00941288e8682df134425e8119028105961548192804f16fc291878b104615340d282eb018a00947438251116211dc013416385520c2c402870282830aa408441338a363a42092c3e700ad0486116884081bb0dcc1f487b501b9045e13583c3074d044e01a8d46822315441e5410588ba154c1e084dd0d7a18f207bc33b017e17fc32940f3837e0b52063c69b0d4a0dcc28280c681df01140238043164d037622d8e0481b70a3414740c382da05ea05fc0130ee102c601a865a814b011c14a409b8276108a01dc03b00d502660008c54803b04ec00e4039807201aa011c13b00450006000806a810f0fac052407580d6315a031c0c308e20fdc03183011e6901b601a8c8c80d700743ee8cad0047007401182e3006d008e00e87dd1baa00743ee8b69003a1f7400e85cf003a01ac011809b00da01d40bf801d010e15741098259188d021e0258087108a026462640878132312a03ac04b002e01d46d788bf1bc101b600e87dd003a01ac011809b01ba159c02580170c3e021c12d806c810f36bc51e869d0d6625a406d40238046007404d8049010e1f7461b82591415026e0358023003a1f7404d8d15017e03ba04dc01d00d6008c04d87dd1b5e005c3ee820f0eae005c6e58043016103be04c8c04817f005c3ee8d1d009622fc30a80031a66394470f8dfb06e225a469480d31a61026e3ee84b5188d01b672e806d062d008e011809b003901d62b1825b017d009e291854d10ea195c71f4023803a1f745b48daf003a01ac0138075003a008c25a80988047008c602407582fe007403a8c46804f021c00b80ef1a2a148c089855d004e36ca077c0231a5903763728c4681b7376c0698dde817f3d8c10b806d84320a24036406b80d60074055c7dd16d1027625e812880db16446fb81bf100d01ae04e8daf003a1f74036806b0156375404c80be81573754055806d00d602fe0218c47002e3784058ced91b8902ae25a801c80db01b46c8809d8fba007204cc01d00eb10d4373825911c612c410881e501dd01b6036801d0fba05fc03a8087188d01d603a801c810f005c3a3406d803a1f740368d2c80eb002421a406d80460072035c06b003a197c6c8406b80d60074372865f188e159c024801705e101ae03580d50a42007432f8d2c80d700742b387490cbe34b42b382ab0a4212a475882570ba60b1c18c4063848211cc0c2405983461c4201fc4f70249009e4fb8f2c803b009c646802718ee00fc002801c807f00d4013801d005e2c5c6518b81007e319c0048c81020a38a201fc52300120594656401d804e007401f8069195e2c5c1f98a7a807f009c00e8caf19322c5c53d80130222010c30b849518cd009e01f8d47007e2d3c01f802700c601ac0368059091a344a036c0051b3601d4110806d177a0fb41b988c3063d01d602580091ada2ef46d6821f0ab605bc1228da880df026455b406b80c600fc037806b1592012c009875f001a35b46d6855b090901ae564804b0eba2ef2031c059091a018c01f8d1280c701ac03a803f00c501d600e803f00d636c40378da30096116c56480130c1e2ef43538f31001a35b2037c027007e366a035c027007e01640358d9b1b46116c4ed8e210fee01b60048d6c80d70164013803f00d614743fd8087159101ae0358d97158a0e6c6d0406b843e01ac00980870cd6050c03687151b5101b60d18d9880d7087c5618ac70096116c1ba822b06b1016600e803f1b6101065e082091b4d009e00e803f03a600fc6898041007e009c01f80630086087c03680171b4630a4019c0331b5d009e02c8075043e02640218013025a18e431688f30d0602140b381351ef6009c0cb80e30a1a3d3c14481bf040e01bc035824b072a046c05f82d301b6309a04cc00d14b501d6021811680db185c6f986831189010601f804100b2344c2918d6d103a018e0028bbc80b32b2404e8d6c808300fc0048ac900861d740068bbc807f010459a803f00820164020803f085201240cd87f5155e35941318121034e14b46b040598092016402480f280b300bc0cd87f51566098c42c8746807f00fc0208b34807f00fc02080b0807f010402c803f0082018c1f98d5280c700bc557403f816201b40318cf9000a148c01a8043087a3c743078017182600fc6b2406d80c6002469e4063955e044467c4059803a359c020c059091a010400e8b6a8083016400e806300da0a340248041002623cc17e40418082018c0a08ad480db0504024804101e62b62031c059003a018c24680350092375c6c08bd903363dec0028ae880c70124031807500da002404c852d064e363a04cc28d1b0e067440883ac80eb05fc04c824b0f75018e0f780491b26018c6ee85db001a2f62036c0091b21016602c80f7006a01d45968b5f1b022bdc0028a53006a2d7c291831500da2da43fe8b630de6062a03acb2d16861a44099839d16d21bbc33b8eaf0191016603a805903da0274055402b802600aa03ac03500ea348402c807501ba34146c0827881bb) (q (ReplayFast.packedGroup 6 0x1bfc149406780a202d41568eeb0002224c674820f0dfe029466d86c90432146404c800118a232d4188819b0cd6199c31a86a51bde016c440871b01060e5403381bf00fa2c7204cc001041e1bfc0528cdb0d9208642b382ad01de11642e8810f0baa04340898099022632ec0cd8e1d03a5044e1f381b51dbd03be00083590d3e198c0778311000202643458c5081df32ec3458cb480a31b247418275022e13ec28c84f704920b0c16280ef00021034089853903f6097402841138a3203bc08b84fb0002044c3648e8304ea13dc124830102ea07e4161840d0dfe15242b7838b077e16ac000825d050d045e74185190ace1b2413a811703f203bc000812f0a321ae208bc5671f01044e28c8567055a17442f185e50232043e156810881df159c15682e908fe07c42e840d5801e0354077811281ab03bc24988e10826035414c83fd001a00d401c8b9f1a8231bc67882d9009a302c0cd87f50012092c4848aa681df002400780d502fa03bc01a8cb681df05f4087849311c2035414a855b09fa0ff401a828d032a106c35b845308b2045c07787c70ea62c820cac17d062a003414a828d006a0654629417d852a124c06a83fd001a00d418a803905b205f4146806d032b00d40ca85c100dd06562e0819516e905f65cb8c6117fa34341508a98821f238406a8299052a156c27e83fd006a1adc007832f0012116425b810f007201ac16c84a7069e182c03e81bf191a05f46898045051a061c730867282fb302c5538cf1002a09b2087c3fd001e1adc08782950926238427e832f069e12dc22480350872128c30583a700ea03540778009001a2c8465b875302260a343e48b9082270a64663410f91c20ff427e832f0d6e12dc22c80090926035414c82950ab600d416c84a7021e182c6638cdb014a32dc1468e610f8e19cc0898251102e1cba06ac17d053200d4007803901a905f612283fd09fa0034007855b0012129c16c8299053e20342c7823f1eb20bd418082bb02fa027441981fe853f0ff414a85ad001a07b416c88cf069a167c17a82cb013a063c0e581fe853300d42e781fe852b003414a829f0926002414c800f007200d41718bc11926367c6178d4d159e0a860238dce853f0a641fe82d9001e00e214cc295006a335a14ac3fd1e050a4e1b98cda852300d45fe8a9919fa1c7468641ff806a334a085c3e9037502de144864a81470a24084810b021a046c05181ff016d0a3e00e80a481970fa40654287850e202c404851110010a1e14388d50a2a22a2143c5170c510276084809d0205035606a8c5284e7005c590427184e22d7c055806b09fe2d9c772868504e509e65838af9160509ce03584ef029e054c59a815d1d2e064a138c06b0a022d0a12fc6e91df602c2109cb4f006a084a121c92d0e3e0ea4269879b0dd1084e5af827116d601ac0058af704aa01ac0078271169e084c1398b6716d20c0c296825f047a38a45818243149d084e0f7806b0a3a084c13c869484ff13ec13f42858fba21a406182570fc10a0628d821284e715b403584fb169e00d413881ef04e6146c10981d10502151c2a283c9059a102a140c06b035e051c0ad8eb302b909ce03584fb04e609fe43e827d835614740c9819104220934243427380d6002c1398b4f04e215b401a800701de2da4181825f112e2d7c76e8b5883af075c0ae427984d63b1c25f84d30dd109de0f2872484e7003c03542718a3201ac27d8e5516d1075e03584fb02b60b940eb81af06b9097e01a825f167d09ae73d833284bf2d1c5258b3d06422bfa12dce210d360f9c4474255800e01aa128c0d7160109360b5864302a9091e0b0867e84870054077860e83170b7c0c5424187d21ac2115c035043b003c00041eb84a607aa10dc0131691039e1c980e6842f21f42df8ee70f4d02fe0b080be842721f40d584fb1e9e1434108848702d6055411c8104842313ec0d583cf0c7908360358f1f0071082600e8c8c83ef052414c82a483e315940f888e907c107c62b283e11c9623b4138405180a215ec41b41eb84be04e20f3c035026b001c0004113802e2fba073c36b0dea0da200ec1eb01aa04ec0008113003a20cc0b086e3049604ec00089c5006a072c073800d001204d44e780010ac20ff447089bd0b260c043dc40e7803a039c09d8001006a00ec41981610dc6092c78f8523138a0d542b081cb138200440f388d1044236746158d6f159600542a141e780020ffc1a4843f0b2626f422b83010dc1039e002813b000200d40734135882e234206accc7014f07ac669803501aa101c67083db19d204d466d802f151e029c666882119da011c2328ed8814f101c674803519c20f9c0534135806a33840f38ea3199903560f58cd3006a3384673813519b600bc54781f1171a087c1048ced0a420adc0fb8ccd01aa33a41f587270eea19ac33482891c421b0c2bc4209951e00d467083a31c1a1994335862d1c420a444578b2107e2104c5fa856b066907c66698135005e2a3c6738cdb03e207dc100c00d199907de1b88e59137107c60068a8f199a0cec666803519c2336c676845b072d04d66738cd3006a33840f5813b0a4604d45c687fb0d3638847218ccd03ee33a40f882ed19d904d66698a891642339c0028135151d07de2ab856883eb00d40348cd883e312242bf86dc83db15841f041eb827600e467541db8fca) (ReplayFast.packedGroup 6 0x3a60128067028e20ca033c09d008e010c5ac4025804a315c00e809d19b6083c1548ced00ce33341b9809d19b6030422d819f0d1633a402a8b8c80cf162c1078cd303fe02740068067064a0cac19985d90792050431284a1035a0e3a033c009001a083c67680c1004a027466d8047023203a40de869f0cc6019c5c584b90651019e060809d19b6083c676804719a6003408c845b0552019c0d18ce681d3334c004800d013a336c060820f19da116c0ff804706ea046454688770fd600545908bf3017a03a208cc09d19b603041078ced08b6162c28e81e10d7233a41338b9081d30aa4057862100620e84245402599a604ec01280c183fe338204ec09d018203a467041138ab60fd42c6844b07bd03a604e81ff018303a429180c10076368c074c0c10a4604ac10640c18a46083406084d905fe02c46ea409d813a044a073c1470352220c062409d81ce027408c8d6c81cf0f3410e409d879a0004060809d023e13ec3d18131062a046429183ab08ee11b42fb80e709c60f3400084ff09e210cc1898dae813b04c41e6800101820bfc17b83150232148c00580e905020eac3958149025e02740c4824c825f0f34097800082930f340008119018205646d74131879a000410b8540812f0e6404b412b801604ac29181d101820bfc08f824d0cae06244144119879a000408c812f8182047e17f8253030104661e680010256148c0e88657025606fc29181d1072a1cd4003830901622b9c0568b688227044c15481130a5e045e2b18cea8227044c6634025801e0092089c1130276003c0128cd2822707f400e8c5681f703ec07a40ef8a3a0842074c0110385035e0a4820c81330bdc04c407588d2169a030c331095d012e2ae8ce8805f18dc1ac4025999a009462b800b1512336c0dd802787d22e32012c075004e002c01781a9034a1e2c0b7816309e60092017cb21032e06ac017800b000e2c845478013008617cc307836f06f61acc4398f19171500be66d802f00960dcc00585f300c2295a013c0751642035c0138cdb0096004c30786a701d20dcc0de8cec804f009c06b8f4f0a1a062c14485231642004c08984ff012a03bc0aa83e9043222ac66441139e9e143416f81d9060e062c144852319d20d741f384f1198e096c4bb868303aa33ac413820681df13fc0058155170a0864021893c81af001c54740c185460a5c11340b9806a344a05ac87d0a4207da058c87d0d0d029e26384c3066d021e0d4835a810700d4614403d807a0942034cc0f006a302a033c14519d23d5410c814300e619aa01fc1fd009a0d4c0fe806700d20dc4147803e80d307f40538cb4807f026c0608e51007e2c82033c35303fa00bc0538a8280a300d40348cc2809b331c1a9802f009a026c028866b151e23cc40d846280a30e8c41c403f87e202d201ec05f01ae004c534403b846e36ba008c05100760044663403b8076066400088c717a2021c02880111a9500ee0418051007a13ec000803b006a3c0c00883e518de33c469a80b91a8100f6033803d007e01446b2401181061464008803f01de231c3fe8ce90226001408b8cdb03ea011c05881cd18a20884023811916420fc43a78bf481632a1c1f380b08233011c3a541178022044c00280ef0a32157c27a803f118e1ff4674848117a20fbc176853b164201d402185d104420a242de893d00262a0a089c01101de14642af84f5006a00fc46387fd0106014412e840d026203640898bd107de0bb429f80750e6e32f2089ccdb005e07d402381771dba1cb43f840af806a01ec0578333066e0f1c38040ef802200fc67540b5802a2fd2058cedd150d00fe01f8087806a000427d8519010e0c040d885e5079d021e04180350002231c04381e704d609fc06980510c4a02c424083ef03c60e7408481d70a520a0c0b4811e816309ac1db838b0ade0d4405886e91cfa05ca043c03500a7002c000403f806a00040058035000213ec01f81ef1cb500fe01f80350002034c46381e70106014c05a80471b062afc5db8d95010e308205ac0350002231c0f380d3010616b401f825f09c61c7c05a83950496044c07782030d061a94023837306ad044e089871d14c5044e01a870503762dda07eca610e3a2dea077c0350446042c1b0871d187d014e5e880350002231c0698bc700a6088c6e44053806a00044638bd1178e2f440418d77006a00040d880d300a2020c2068bd1118e079c120803f04be136c271811903e602d411487c310ca014c3a040b5806a3e44000403f806a00040d881e703d605740b582768023334c00880b50106002c00081991e0600fc0028c871ad2367456183e50fa102d606980ef022602d40d881af01f9045667e871d17f903f66d7823102ba05ac07e876e8227146427884fb0a7a00ec000803908fe3ba42e885c90536165c7b481b281df0d4c04180e901de004408984fb000200e423f84cb000a0a440548c8c822702d4005801081fb157c1308170802314640088e551b5d004604184f709f6000401c806b002202cc7b3811481df35b4041c0fd09f2020c05a882119b603bc089809b19a9044e02884f9010602d44108cc881df13e40418c57016b00f401c40838106231c67540838456020a052c0130c11026617a82e703c9020e27c8067807a36ba028c5670e92014405a82ad1dd60004666806700a202d41568eeb0002))) (q (q (ReplayFast.packedGroup 6 0x57c0df80ad0ffe00aa002c01d197a0804669800d006a002c002802f164200c401f836f17a233b46638045004219d44798a8e807f334c0068201006a002c002802f1642066c2f98a8e806300346698201006a002c002802f1642336c1b98031150a026c047803e80630dcc032402f8336011402a8cdb06e6395c0468289007e00c4310810d08b200ba01fc13b19b601445fa84c1047a00546768a85002200fc5464055808a0e7c78d83ef1e5602bc19c8ced04de2fd402a86750042331a02ac69b10361e5c546400b8016315a01ac201018200d466d80390016334c0ed8c568073159c2ae8ced024a33a201ac00b18ae045c01a8005151d00d610081d30d36030401a85f119d2015414481670c2500d666981d3008a0ce478d88f31641008e0118b2080670a6401a8cd3006a351c01a8033007200d46468067000e01ac0418199006a15946cd8543002a2b22036c1c7039e0312035c035007201b40078d6c80cf00d400e806700d6343401c8c6100de2a64007811480df00d4033801d0072001c630406b807200d400e806718c2020c0358015000e2a62035c353007200d400e806718c207fc04181fd00d633f40378043164a11f4003800b15322e5c0728d1504ca07b430c8f111e1e0f94209830d06f6046c18f864d019901be00e8067006a01ac67e803918c2000c6fd800700de0b5c27981dd06de03e2037c47d06a600d413281ed1e1e0f94504406b806a00740338039001e3182033c0351b6207fc01a8083007232340038ac900830114182403983fe007401a83cd027600e42b0806700d601d410f822100de0a24146807f014236d405480411b3d01fe01a8199016600442708bbb1772021c1fd406f80ea087c0ff813b00d6019c01c808300fe06642b080350f8a023400a8675010e001456180a900dd021e01a8baf018e2ee203fc075043e07fc0338083006a1f1400a807f000a12345e0407f806a1234567407580ce16f40ff813b007201d4043852d00fe01ac033801d006a0a3405080a91b3d021e03f81ff027601ac03380390ac2007401a85bd091a0c440508dab0cd6031c1bd869b1b3e022c18f407f83fe019c03a8045033616f43fa828909c23ba423f873f0212233c2e6407580d6019c0ff8035008a066c2de848d0fea0a2412587d9016636d2035c06703fe020c01a80d500d605840ad815d037e092c004826d123e0054565406b81aa07f409d803500d60034221406b83fe019c06a8083006a0024022819b027a19ac40d822f1595019e00e80b8807b0044676403b973233fc5ff8e6b153500de30a8e0b07b21642012c0350255007608380e9004a019c04e800f000e0074035809100fe00dc41981550576035c27980351b5e12cc01e8d9b0a8635b201bc07f05ea00dc033802500d602d400e8035010e055c01d80d709e601d43e58dae8077021c00e8035020e063401d408780ce021c03fc09100d60094033887d018a07240c782dd030100de048807f006d0246035802500ce21f4073407f80d60094033887d029608ec39d4037803a156c033802500d600dc18780b1010e019c012801d0ab601ac01b830f020e044c0aa807f006a001c007887d013a072c0ab809101da129c06440ed882a109425d403780d6019c083801d004a01fc07681550ab602d432e8ea7069a126417a818f02ae1f2c01b40ed803a156c033802500d602d403f810710fa035c076830f02a2064424384111d4d01ae012801d006a019c17f806a80ff00740128067001e041c074887d0a3a06ac07781910326121c160816b0162055411c84c907c603f200ec07f004a019c083887d04fa007207ec06703561474012810710fa041203fc02500ce21f477385bf018a072414e8883028e063a00ec07f01fa00740128067000e003c074809d1ada3644496824301620c0c26a82f5026103f600e802500ce003c0e58d91010e02c200ec067000e0074573801d01fa019c0038107013a0adc56a8ae115b6135c574401d803a01fe0128107056e019c05a85211b5e04dc08f812e803b0094033801d0396056c0a38118803b03f400e81110c1e01fc34e87e71b4501fe03f802500ce04bc05882f500ce001c00780e9013a24b412184d5026304a42418178825f019c003800f013a04ae12184e304bd01fe00e811101fa00940338007001e03a404e807f1b460c0c6ea407f8c1e1a7435987b707d20f44209807f025604bc5b08d98825f116c4458daa82572d4c5a68715169101fe19b882d00fe0ea2088c0fd003a02740098015022204ac033800f004a0c0c5b4412b960a0fa413c411180262d2c10d8b5309ae2d3207ec0e9013a2f0c5de8067001e03a45d980e917962f3c033800701d200741b886ad07ce044407e8e6f051504460128067001e03a408f8303016a08f45ed4107804a271412a81070222019c280809d02562b9c6c883231b8904ae012806709de054c0c982970161041e0128067029e220c083815d049613bc0a981930512271412a84fb09fe1404074801d013a2ef46d789b5007a18540018e0b1bf6081c0d38d40822300d401289c504e1041e278802500ce21f4773817b018903a6005806681230e34048834b022101ae0588dae80cf00940358107000200d4104401d804a0274033800100d600d4083801d008e321a033c02501d2019c08cc87d138a072c043824d0389) (ReplayFast.packedGroup 6 0xcc0008c56805b007465e802d1a5a1f7467c402d805a34b2011c0a7013204a200cc01309bd00260048066801b00fc6624009808200d400480c10032008c022819b0032336c0608005001a2e32011ccdb08b600f200cc0090a36006439a80228033066c022805f000a2e34675804b017a09cc5fa400999ce01640048ccc801b05140398ce90aba0192004c06719d6010406085630012336c01a8045033a019431a807306ea017422c845b021a043c676400980a604ec293801d036e011c6748009164201043488035033a0064049813b003205dc0b3814c8013010401a8045001a00241cf8f2b19da2a3c060806104de33aa030c03500c2018c5b74061931600d2023c041006a33ac03580470092336c0118f1b00c23a82035c04119d602f45fa8009006a06742ae806510362a3a033c03f198d01963358675108d0166019837b0276007413d8005007e00d402280590cce1a5c0a1831f04323b3c03286cb0d9a18d430e8a0f011a212c1448f5517090196333813f06f61a5c18d85150a6501661bd86c10a66141c1bd80590a123a92031c19b057208940a283eb1cea16cc450404b9be6213c112804a808708d47aa855d10d2003c27f87dd050a030c7a68451057a167c0b2851f093d010666985cf005e351a01bcf1b10863a82015c033007e00bc005802d00ce00140318037187a2b6c022802b1afe1c747118db906f60fbc6e640378066019c01f8001006e010c017800b00ce00dc016804d1c520fa430e81bb15aa0fbc7958ae101b62ba201bc02d0082011401b40418066002c002803f005e018c0008041001e3072020c02f009a1f9c1f486990376387c61a876907a100de019803f005e0004016804d002a0394718860f0c8238a41a2802b1b1e00dc02080950146364c28f84590d5e35da015c0330439002e019802d00ce001401f802f00c60134022800b00562d7c3078e2904562d0a005c067000a00fc0178063005600cc033800b005201340168045007e00bc000860f1c52010e0078abc805300cc56d400b809a00b40228005007e00bc0318013010a002c4cd86150c1e092c31686391c3e1a7447880310076104c0148339066608ac1ca8575037e056c05f8c1c805300cc0428013000200a404f800f063a0f4460c403b810a004c19a833706720e5405286d70ae900c607289091d9200a2016c067000a00fc0178063009a0074032802d00621e440358085008604b401d862d048e056a035c01d165900ee019803f003a00b42588001005e003c02680670062001403180650f2204ec40d812d0d0618b401d824b0e1208c448488f111b207a42098219066a055419c8a1f01961c1a01dc01d02ba002c0b08587164500b6019803f000200b40038031803a2a82016c033007e00740178001000a018c032804d003200540728031008e003c01d83ef073e3a8439a871f0826107427784dd1e361b4c1b383b90812116419c811b00d603340ae802d0c8d01ae0198413049616542c980cf0c9219f435588d9040608642c683d51a4500ee00e8d1a806300cc0328015009a00fc00e802f0002183c34e803b02c20574007824b1212104c19a8ea1067200c4682403b8066019400a804d007e0074017860f0d4e38c470f8019000a1b4419c8333066a08ac78d8395082600ec69087ed0a9e384446f82ef1a15019600e8c0280c7217c4da886f072100be00e8d13008a36bc019803f000201ac4da816d1592018c02680650fce00cc01f806b0c9e06fc00089b502da05ac1318063009a01941f4802f000a1a5c34e86991bde191470f818707a20a3420980df01c60ad407d89ab0d8e3c4a035c06b1852018c026806507d225e2035cac900cf00cc09a803e80cb00cc6d140639ada00cc10e803e80630c6c18e83e900610136019803f00020134003800514bd0136019803f0002003c026404f806600145e5404d800a2ef4026804f00ca01140314065800a004c57b4063809e013400280030c62018c5d98bcf024e2bda031c04f007e084c009804d0092004401f804d000a02245ec404f807e013c00a8055800a2de41818bd680a300145ea404f800a0134022804f00a213045e14051800a2eca027c0330c2e19d401f8001116a01340028f2b1e360fbc1cf877700fa06fc044818303422f4a026c01d000a2e6a01fc03f199a00d40198ce1009e0fa402a805119da334c06e8cdb07de2c840268ce90a5a33aa02ac035009e014467680c119ce036c1bd83e901c10146669805119b6030402a81bb007e333202ac0c1007e00140138ccc80a3030401f8ccd000a00d40138cd31e562c8401f8ccd00a2315c027804d043e33a439c80d317ea33ac673885f033a0472028ccd31e562c8401f8ccd000a05fc6748b8d009b012411186030e72004c5208e290d061b6c32288d9040a15dc1a282cf088a03aa01fccd3007e003c62b8cdb003a07f40268cbc807f00fc028805380122a3a01fc005007e003c06c8c57003a33b40318cbd113a339a028c005007e003c06c8c57003a3cac59080ff1979013e0028b8c807f00145c681fd006a00fc676857d19b6334c007804d18ad00fe6698ceb006a0a34027803f0a36336c02380c1001e116c62b87590f9900fe01a8ce713ba003c62b4035803a32f2018c033030900be00e8d128057124422f40058066014c00240218066356a005c15d02c2)) (q (ReplayFast.packedGroup 5 0xcec065804d09822e8200bc04b07d206ec5698a6b002e2d8200ec02d0092007c009833b003a032c0b0804d02b603cc5d2401f80960fa40dd8ad6803b00b402480130676032c02680f71741006e0068035002a3db400e801b02ba05a44b3401b800a0bd40af81e505be20a200cc00b155d0056006803500220104016801502be06fc00280190676006c16a802d008a007c5eb8ddb07d20fbc023401f80661f74181802b004e10f44bc401b80320054016803302ba0584022804f1baa39ac1818c3c8033001c57380070fba014a00ac037002a006411d806d0295006600a80370032095c116824e803300140038019155e00b401984ad008a35941318979004d006600a8007049608640198019009a0fa40158dd4803300b4022804d005e080c341896b003e00a200ac01504c602ec01c8007024600f4277803e802b00e400c82e7003605543b780150fba048427980070041005600c82e70072006c08d824b006e09a400a80278056304a00ac15502c2001400a80268097013452c4027800e014a00ac027002a39ac068841300823a8438e8bc2804f0114016401b80320b9c01b8005000e03d427784fb09fe009c00d8268803300e4003803d09de13ec27f8019004f1f74010c0271b5d006645a8037000a001c07a801b1df2012c00c8dae803700cc0168045081a010439a838d00a600ac01084ad037635440d0801a80a700ac557403d82aa055c2004039806e001c01c813903d63c4401e404b8102025c03c40478376371201fc03300821cd46ea80550216371200dc02d0e2e39b41bd86970f2618cc00d805a807300fc15e82c90206048c01c82f5006e011c03b804a808f00fc15e82c90206048c01c82f5006e011c0df804b828e3d6a023c03f057a0b240818123006e0bd401c8269000a0b2c0cb8041066e0ccc0a985950b260ce42c4802d00663c3416a867505e6194201cc03f057a0b2408181230fba051c01c815a807f007445a81b8806f3db4129816b046600dc003803d9b5e0fbc00c40398cae01c403d8dae806f007418382ff037205ac003804102ba093412984ef004f1cd400ccdc515ce0d046234011801a004469e802b1b2100463ee8d90801b333401a802719da03040068cdb02fe01046748f2b00823b940038018801b009c6768011006a009c01b80c1000a00b4006803f00822e141f48af4806f030467686cf19d2073402040278182001401a80270072336c01b8041000e00f41e88413114600660168019164100f6016800716421acc00cc019151d00de01b804080730304016845b000a037409280571e6201345c28ce907ca1a8c01c82351032196405b8214806b) (ReplayFast.packedGroup 4 0x10012000a000c00500660002002c13b0007000c00780348007010401a800d0022005400d802d0066005c0058007000a0114014800316ba2f24042833b0aaa30ec1318dd0800700cc00180050016004c3ee8bcc802700cc0268ba2800700b40198005000e002c0148213010a004c022824b000615b41f6840d0f56006401987dd04b21d9412f84e301261c340728c40800700b40198007001600a41098085008a000c12c8285187e0cec2aa4003805a001c00580290426000c0428045003300cc19d855500d2098c6af4003805a021400984fb008a092c04488f1000608643158031077a07ac05f8154802f00cc016800b000e005c00c81a106f617cc56d401980660cec52840178016001c0168033008a06841bd831b0d2e18cc3d7805a8017005c0558b6900162cd200bc00700321f7412c8025002e006412b825900463b9c09c84fb0a3604cc0f7820b087605540ef8169038100660168049000e00741f48019020200ac5734019803a001c00c401d800a01345d3401981e23a340164017802e0014003801d003e2b9c3ee8018803f1f8c016401d805a00cc0248a5f0026183c00186110c061acc315863b009a00ec209805107a2010c21e4017800a001c00b87dd04b2009200bc02d0092007413180170026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26582 : (runProg 6 (evenMask 217) (s26582,get4 s26582 0) p26582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h52 h57 h66 h67 h70 h77 h116 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u13 := (R u77 Z618 77)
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
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have good : Claims4 f s26582 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5375,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6584 u35 35),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2176,Z7336,Z2176,Z2176⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5700,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),Z6805,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u77 Z2341 77),(R (R Z7527 u55 55) u119 119),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3559⟩,⟨⟨(R u77 Z654 77),Z5982,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1649 96),(R Z7059 u35 35),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2558 113),Z7645,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4735⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6366 u35 35),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1955,(R (R Z7211 u55 55) u119 119),Z1955,Z1955⟩,⟨Z2989,Z7751,Z2989,Z2989⟩,Z4956⟩⟩,⟨⟨⟨Z151,Z5436,Z151,Z151⟩,⟨Z1316,Z6634,Z1316,Z1316⟩,⟨Z2225,(R Z7360 u59 59),Z2225,Z2225⟩,Z3333⟩,⟨⟨Z478,Z5757,Z478,Z478⟩,⟨Z1505,(R (R Z6825 u55 55) u119 119),Z1505,Z1505⟩,⟨(R u112 Z2389 112),Z7547,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3665⟩,⟨⟨Z749,Z6028,Z749,Z749⟩,⟨Z1749,(R (R (R Z7103 u19 19) u55 55) u119 119),Z1749,Z1749⟩,⟨(R u113 Z2725 113),(R (R Z7669 u55 55) u119 119),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4760⟩,⟨⟨(R u6 Z1105 6),(R (R (R Z6436 u19 19) u55 55) u119 119),(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨Z2021,Z7240,Z2021,Z2021⟩,⟨(R Z3051 u115 115),(R Z7777 u35 35),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5046⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5490,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1355,(R Z6704 u59 59),Z1355,Z1355⟩,⟨(R u48 Z2253 48),(R Z7381 u59 59),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3417⟩,⟨⟨Z519,Z5807,Z519,Z519⟩,⟨(R u96 Z1549 96),Z6847,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2433 112),(R Z7578 u19 19),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3758⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6160,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1848,Z7132,Z1848,Z1848⟩,⟨Z2780,(R Z7697 u35 35),Z2780,Z2780⟩,Z4831⟩,⟨⟨(R (R Z1173 u19 19) u55 55),(R (R Z6480 u55 55) u119 119),(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R u112 Z2070 112),(R Z7264 u35 35),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3146,(R Z7810 u59 59),Z3146,Z3146⟩,Z5118⟩⟩,⟨⟨⟨Z307,Z5613,Z307,Z307⟩,⟨Z1404,Z6761,Z1404,Z1404⟩,⟨(R Z2319 u13 13),(R Z7503 u35 35),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3467⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5859,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1601 96),(R (R Z6874 u55 55) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7614 u19 19) u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3859⟩,⟨⟨Z989,Z6206,Z989,Z989⟩,⟨Z1905,Z7155,Z1905,Z1905⟩,⟨(R u113 Z2933 113),(R (R Z7723 u55 55) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4914⟩,⟨⟨(R u32 Z1210 32),Z6538,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7310,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3191,(R (R (R Z7851 u55 55) u59 59) u119 119),Z3191,Z3191⟩,Z5213⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5399,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1281,(R (R Z6596 u35 35) u59 59),Z1281,Z1281⟩,⟨Z2184,Z7343,Z2184,Z2184⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u6 Z366 6),Z5713,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨Z1466,(R (R Z6809 u19 19) u35 35),Z1466,Z1466⟩,⟨(R u48 Z2352 48),(R Z7532 u35 35),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3572⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z5992,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u96 Z1653 96),(R (R Z7064 u55 55) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u52 (R u51 Z2635 51) 52),(R Z7650 u59 59),(R u52 (R u51 Z2635 51) 52),(R u52 (R u51 Z2635 51) 52)⟩,Z4741⟩,⟨⟨Z1070,(R (R Z6388 u55 55) u119 119),Z1070,Z1070⟩,⟨Z1971,(R Z7220 u19 19),Z1971,Z1971⟩,⟨Z2994,Z7760,Z2994,Z2994⟩,Z4965⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5459,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1335,Z6644,Z1335,Z1335⟩,⟨Z2230,(R (R (R Z7366 u35 35) u55 55) u119 119),Z2230,Z2230⟩,Z3341⟩,⟨⟨(R u66 Z496 66),Z5771,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨(R u77 Z1509 77),Z6831,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u48 Z2404 48),Z7560,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3697⟩,⟨⟨Z775,Z6122,Z775,Z775⟩,⟨(R u66 Z1754 66),Z7111,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨Z2748,(R Z7680 u59 59),Z2748,Z2748⟩,Z4775⟩,⟨⟨Z1126,Z6454,Z1126,Z1126⟩,⟨(R Z2027 u119 119),Z7245,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3103 u116 116),(R (R (R Z7787 u35 35) u55 55) u119 119),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z5064⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5502,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1359,Z6737,Z1359,Z1359⟩,⟨(R u112 Z2273 112),(R (R Z7394 u55 55) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3424⟩,⟨⟨Z531,Z5813,Z531,Z531⟩,⟨(R u96 Z1559 96),(R (R (R Z6852 u35 35) u55 55) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2437 112),(R (R Z7586 u19 19) u59 59),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3813⟩,⟨⟨Z922,Z6178,Z922,Z922⟩,⟨Z1866,(R Z7137 u35 35),Z1866,Z1866⟩,⟨Z2784,(R Z7702 u35 35),Z2784,Z2784⟩,Z4874⟩,⟨⟨Z1185,Z6494,Z1185,Z1185⟩,⟨(R u112 Z2076 112),Z7273,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3152,(R Z7815 u59 59),Z3152,Z3152⟩,Z5157⟩⟩,⟨⟨⟨Z320,Z5623,Z320,Z320⟩,⟨Z1409,(R Z6770 u35 35),Z1409,Z1409⟩,⟨(R u77 Z2328 77),(R Z7510 u59 59),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3493⟩,⟨⟨Z588,Z5866,Z588,Z588⟩,⟨(R u96 Z1605 96),(R (R Z6880 u55 55) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2484 112),(R (R (R Z7627 u19 19) u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3870⟩,⟨⟨Z1016,Z6222,Z1016,Z1016⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z7168 u55 55) u59 59) u119 119),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2939 113),(R Z7733 u35 35),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4920⟩,⟨⟨(R u96 Z1229 96),Z6550,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2145,Z7317,Z2145,Z2145⟩,Z3207,Z5309⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u70 70),Z5411,(R (R u66 Z87 66) u70 70),(R (R u66 Z87 66) u70 70)⟩,⟨(R (R Z1301 u73 73) u81 81),Z6610,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2188,Z7348,Z2188,Z2188⟩,Z3321⟩,⟨⟨(R Z400 u70 70),Z5722,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1497,(R Z6815 u19 19),Z1497,Z1497⟩,⟨(R u112 Z2375 112),(R (R Z7537 u35 35) u59 59),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3615⟩,⟨⟨(R Z694 u13 13),Z6002,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1657 96),Z7087,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u52 Z2645 52),(R Z7655 u35 35),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z4746⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6406 u19 19),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R Z1975 u70 70),(R (R Z7225 u19 19) u59 59),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2998,(R (R (R Z7764 u55 55) u59 59) u119 119),Z2998,Z2998⟩,Z5021⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5469,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1340,(R (R Z6674 u55 55) u119 119),Z1340,Z1340⟩,⟨Z2235,Z7370,Z2235,Z2235⟩,Z3372⟩,⟨⟨(R u66 Z502 66),Z5785,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1514,Z6836,Z1514,Z1514⟩,⟨(R u48 Z2408 48),(R Z7564 u59 59),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3704⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6132,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z7118,Z1796,Z1796⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7685 u59 59),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z4786⟩,⟨⟨Z1139,(R Z6459 u35 35),Z1139,Z1139⟩,⟨(R u48 Z2041 48),Z7252,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3109,(R (R (R Z7793 u35 35) u55 55) u119 119),Z3109,Z3109⟩,Z5089⟩⟩,⟨⟨⟨(R u6 Z261 6),Z5506,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1389,Z6741,Z1389,Z1389⟩,⟨(R u112 Z2280 112),(R Z7491 u19 19),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3433⟩,⟨⟨(R Z538 u9 9),Z5843,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1575 32),Z6856,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2472 112),(R (R Z7595 u19 19) u59 59),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3826⟩,⟨⟨(R u66 Z926 66),Z6186,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R Z1870 u116 116),(R Z7142 u35 35),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2888 u116 116) u119 119),Z7707,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,Z4897⟩,⟨⟨Z1195,Z6506,Z1195,Z1195⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7284,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3156,(R Z7825 u59 59),Z3156,Z3156⟩,Z5163⟩⟩,⟨⟨⟨Z334,Z5645,Z334,Z334⟩,⟨(R u32 Z1426 32),Z6794,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2332,Z7514,Z2332,Z2332⟩,Z3521⟩,⟨⟨Z595,Z5871,Z595,Z595⟩,⟨(R u32 Z1628 32),(R Z7044 u35 35),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2508 113),(R Z7634 u35 35),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3874⟩,⟨⟨Z1023,Z6246,Z1023,Z1023⟩,⟨Z1930,Z7177,Z1930,Z1930⟩,⟨Z2959,(R Z7740 u35 35),Z2959,Z2959⟩,Z4928⟩,⟨⟨(R u96 Z1238 96),Z6558,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2162,(R Z7325 u19 19),Z2162,Z2162⟩,(R (R Z3233 u55 55) u59 59),Z5345⟩⟩⟩,⟨⟨⟨⟨Z141,Z5415,Z141,Z141⟩,⟨Z1307,Z6620,Z1307,Z1307⟩,⟨Z2217,Z7355,Z2217,Z2217⟩,Z3326⟩,⟨⟨Z459,Z5747,Z459,Z459⟩,⟨Z1501,(R Z6820 u35 35),Z1501,Z1501⟩,⟨(R u112 Z2385 112),(R (R Z7542 u55 55) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3637⟩,⟨⟨(R Z723 u70 70),(R (R Z6016 u55 55) u119 119),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1733 u33 33) u50 50),Z7092,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2712 113),Z7662,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4751⟩,⟨⟨(R u6 Z1098 6),(R Z6418 u19 19),(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨Z2007,Z7230,Z2007,Z2007⟩,⟨(R Z3046 u115 115),(R Z7771 u35 35),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5030⟩⟩,⟨⟨⟨Z184,Z5477,Z184,Z184⟩,⟨Z1348,(R (R Z6692 u55 55) u119 119),Z1348,Z1348⟩,⟨Z2240,Z7376,Z2240,Z2240⟩,Z3384⟩,⟨⟨(R Z508 u73 73),Z5796,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1535 32),Z6840,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2429 112),(R Z7570 u19 19),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3716⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6150,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z7127,Z1818,Z1818⟩,⟨Z2772,Z7690,Z2772,Z2772⟩,Z4805⟩,⟨⟨(R Z1145 u70 70),Z6468,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u112 Z2061 112),(R Z7257 u35 35),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7799 u55 55) u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5098⟩⟩,⟨⟨⟨(R u6 (R Z268 u2 2) 6),Z5580,(R u6 (R Z268 u2 2) 6),(R u6 (R Z268 u2 2) 6)⟩,⟨Z1400,Z6753,Z1400,Z1400⟩,⟨Z2295,(R Z7498 u19 19),Z2295,Z2295⟩,Z3456⟩,⟨⟨Z557,Z5849,Z557,Z557⟩,⟨(R u32 Z1581 32),Z6862,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2476 112),(R Z7605 u19 19),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3847⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6194,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7148 u55 55) u119 119),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2924 113),Z7713,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4906⟩,⟨⟨(R Z1199 u119 119),Z6522,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2115,(R (R Z7289 u55 55) u119 119),Z2115,Z2115⟩,⟨Z3181,(R (R Z7843 u55 55) u119 119),Z3181,Z3181⟩,Z5189⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5658,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1445 96),Z6801,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u77 Z2337 77),Z7521,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3540⟩,⟨⟨Z616,Z5958,Z616,Z616⟩,⟨(R u96 Z1645 96),Z7050,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2554 113),(R (R Z7639 u55 55) u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3881⟩,⟨⟨(R Z1039 u116 116),Z6292,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u6 Z1942 6),(R (R Z7184 u55 55) u119 119),(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7745,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4940⟩,⟨⟨(R u96 Z1245 96),(R Z6569 u35 35),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2168,Z7332,Z2168,Z2168⟩,(R Z3262 u119 119),Z5369⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z5381,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z6586 u35 35) u55 55) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2179,(R (R Z7339 u55 55) u119 119),Z2179,Z2179⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z353,Z5704,Z353,Z353⟩,⟨(R u96 Z1456 96),(R Z6806 u19 19),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2342,(R Z7529 u59 59),Z2342,Z2342⟩,Z3560⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z5984,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u96 Z1650 96),Z7060,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2574 u116 116),Z7647,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z4736⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z6370,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1956,Z7214,Z1956,Z1956⟩,⟨Z2991,(R Z7752 u59 59),Z2991,Z2991⟩,Z4957⟩⟩,⟨⟨⟨Z158,Z5439,Z158,Z158⟩,⟨Z1317,Z6636,Z1317,Z1317⟩,⟨Z2226,Z7361,Z2226,Z2226⟩,Z3335⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5759,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u77 Z1506 77),Z6828,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2390 112),(R (R Z7548 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3666⟩,⟨⟨(R u77 Z761 77),Z6102,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1750,Z7108,Z1750,Z1750⟩,⟨(R u113 Z2726 113),Z7670,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4761⟩,⟨⟨(R u6 Z1114 6),(R (R Z6442 u19 19) u59 59),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R Z2024 u119 119),Z7241,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3052,(R (R (R Z7778 u35 35) u55 55) u119 119),Z3052,Z3052⟩,Z5053⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z5491,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨Z1356,Z6708,Z1356,Z1356⟩,⟨(R u48 Z2254 48),Z7382,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3418⟩,⟨⟨Z520,Z5808,Z520,Z520⟩,⟨(R u96 Z1556 96),(R Z6848 u35 35),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2434 112),(R Z7581 u19 19),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3759⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6162 u59 59),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1851,(R (R Z7133 u55 55) u119 119),Z1851,Z1851⟩,⟨Z2781,(R Z7698 u35 35),Z2781,Z2781⟩,Z4859⟩,⟨⟨Z1175,Z6482,Z1175,Z1175⟩,⟨(R u112 Z2071 112),(R (R Z7268 u55 55) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3147,(R (R Z7812 u55 55) u119 119),Z3147,Z3147⟩,Z5120⟩⟩,⟨⟨⟨Z308,Z5614,Z308,Z308⟩,⟨Z1406,(R Z6762 u59 59),Z1406,Z1406⟩,⟨(R Z2320 u13 13),Z7504,(R Z2320 u13 13),(R Z2320 u13 13)⟩,Z3488⟩,⟨⟨Z565,Z5863,Z565,Z565⟩,⟨(R u96 Z1602 96),(R Z6876 u59 59),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2481 112),(R Z7615 u19 19),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3860⟩,⟨⟨Z1001,Z6208,Z1001,Z1001⟩,⟨Z1911,(R (R Z7163 u55 55) u119 119),Z1911,Z1911⟩,⟨(R u113 Z2934 113),(R (R Z7727 u55 55) u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4915⟩,⟨⟨(R u32 Z1215 32),Z6540,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7312,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3192,(R Z7852 u59 59),Z3192,Z3192⟩,Z5249⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5400,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1284,(R Z6600 u35 35),Z1284,Z1284⟩,⟨Z2185,(R Z7344 u35 35),Z2185,Z2185⟩,Z3317⟩,⟨⟨Z378,Z5714,Z378,Z378⟩,⟨Z1477,(R Z6811 u19 19),Z1477,Z1477⟩,⟨(R u48 Z2360 48),(R Z7534 u35 35),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3589⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R Z5994 u35 35),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u96 Z1654 96),(R Z7066 u59 59),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u52 (R u51 Z2636 51) 52),Z7651,(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩,Z4742⟩,⟨⟨Z1077,Z6392,Z1077,Z1077⟩,⟨(R Z1972 u70 70),(R Z7222 u19 19),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2995,(R Z7761 u59 59),Z2995,Z2995⟩,Z4982⟩⟩,⟨⟨⟨(R Z164 u2 2),Z5460,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1337,(R Z6646 u59 59),Z1337,Z1337⟩,⟨Z2231,(R Z7367 u35 35),Z2231,Z2231⟩,Z3351⟩,⟨⟨(R u66 Z499 66),Z5781,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1510,Z6832,Z1510,Z1510⟩,⟨(R u48 Z2405 48),(R (R Z7561 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3699⟩,⟨⟨Z777,Z6126,Z777,Z777⟩,⟨(R u66 Z1756 66),Z7113,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2749,(R (R Z7682 u55 55) u119 119),Z2749,Z2749⟩,Z4778⟩,⟨⟨Z1128,Z6456,Z1128,Z1128⟩,⟨(R Z2028 u119 119),(R Z7246 u59 59),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z3104 u116 116),(R Z7790 u35 35),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z5065⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5503,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1360,Z6738,Z1360,Z1360⟩,⟨(R u112 Z2274 112),(R Z7395 u59 59),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3427⟩,⟨⟨(R Z533 u9 9),Z5814,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1560 96),(R Z6853 u35 35),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2457 48),(R Z7590 u19 19),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3816⟩,⟨⟨(R u66 Z923 66),Z6180,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R Z1867 u116 116),(R Z7138 u35 35),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2785,(R (R Z7703 u35 35) u59 59),Z2785,Z2785⟩,Z4875⟩,⟨⟨Z1186,(R Z6498 u35 35),Z1186,Z1186⟩,⟨Z2079,(R (R Z7274 u55 55) u119 119),Z2079,Z2079⟩,⟨Z3153,(R Z7817 u59 59),Z3153,Z3153⟩,Z5158⟩⟩,⟨⟨⟨Z321,Z5625,Z321,Z321⟩,⟨Z1411,Z6771,Z1411,Z1411⟩,⟨Z2329,Z7511,Z2329,Z2329⟩,Z3495⟩,⟨⟨Z590,Z5867,Z590,Z590⟩,⟨(R u96 Z1606 96),(R Z6881 u59 59),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),(R (R (R (R Z7628 u19 19) u55 55) u59 59) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3871⟩,⟨⟨Z1017,Z6224,Z1017,Z1017⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7169 u55 55) u119 119),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2942,(R Z7736 u35 35),Z2942,Z2942⟩,Z4921⟩,⟨⟨(R u96 Z1232 96),Z6552,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2146,(R Z7318 u59 59),Z2146,Z2146⟩,Z3208,Z5318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5412,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1304 u73 73) u81 81),(R (R Z6614 u55 55) u119 119),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2189,(R (R Z7349 u55 55) u119 119),Z2189,Z2189⟩,Z3322⟩,⟨⟨(R Z401 u70 70),Z5743,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u77 Z1498 77),(R (R Z6816 u19 19) u59 59),(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2376 112),(R Z7538 u35 35),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3618⟩,⟨⟨(R u77 Z703 77),Z6004,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1658 96),Z7088,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u52 Z2646 52),(R (R (R Z7656 u35 35) u55 55) u119 119),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z4747⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6410 u19 19),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z1976 u70 70),(R Z7226 u19 19),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z3035,(R (R Z7765 u55 55) u119 119),Z3035,Z3035⟩,Z5022⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5470,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1341,(R (R Z6676 u55 55) u119 119),Z1341,Z1341⟩,⟨Z2237,Z7372,Z2237,Z2237⟩,Z3375⟩,⟨⟨(R u66 Z503 66),Z5786,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u32 Z1531 32),(R Z6837 u59 59),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2410 48),(R Z7566 u59 59),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3706⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6134 u35 35),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7123,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7687 u59 59),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4799⟩,⟨⟨(R Z1142 u70 70),Z6462,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u48 Z2048 48),(R (R Z7253 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3115,(R (R Z7794 u35 35) u59 59),Z3115,Z3115⟩,Z5092⟩⟩,⟨⟨⟨(R u6 Z262 6),Z5508,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1394,(R (R Z6744 u55 55) u119 119),Z1394,Z1394⟩,⟨(R u112 Z2285 112),(R (R Z7492 u19 19) u35 35),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3451⟩,⟨⟨Z544,Z5844,Z544,Z544⟩,⟨(R u32 Z1576 32),Z6858,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2473 112),(R (R (R (R Z7601 u19 19) u35 35) u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3829⟩,⟨⟨(R u66 Z928 66),Z6188,(R u66 Z928 66),(R u66 Z928 66)⟩,⟨Z1871,(R Z7144 u35 35),Z1871,Z1871⟩,⟨(R (R Z2891 u116 116) u119 119),(R (R Z7708 u55 55) u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,Z4900⟩,⟨⟨(R Z1196 u119 119),Z6514,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7286,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3157,(R (R Z7827 u55 55) u119 119),Z3157,Z3157⟩,Z5164⟩⟩,⟨⟨⟨Z335,Z5646,Z335,Z335⟩,⟨(R u32 Z1432 32),Z6795,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u77 Z2334 77),Z7515,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3522⟩,⟨⟨Z611,Z5872,Z611,Z611⟩,⟨(R u32 Z1642 32),Z7045,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2515 113),Z7635,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3875⟩,⟨⟨Z1036,Z6256,Z1036,Z1036⟩,⟨(R u6 Z1931 6),Z7178,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨Z2962,Z7741,Z2962,Z2962⟩,Z4930⟩,⟨⟨(R u96 Z1241 96),Z6560,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2164,(R Z7327 u19 19),Z2164,Z2164⟩,(R (R Z3236 u55 55) u59 59),Z5357⟩⟩⟩,⟨⟨⟨⟨Z146,Z5416,Z146,Z146⟩,⟨Z1309,(R Z6622 u59 59),Z1309,Z1309⟩,⟨Z2219,Z7357,Z2219,Z2219⟩,Z3327⟩,⟨⟨Z471,Z5748,Z471,Z471⟩,⟨(R u77 Z1502 77),Z6821,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2386 112),Z7543,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3639⟩,⟨⟨Z724,Z6020,Z724,Z724⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7096 u19 19),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2713 113),(R (R Z7663 u55 55) u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4754⟩,⟨⟨(R u6 Z1101 6),(R Z6420 u19 19),(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z2010,(R (R Z7234 u55 55) u119 119),Z2010,Z2010⟩,⟨(R Z3047 u115 115),(R (R (R Z7772 u35 35) u55 55) u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5043⟩⟩,⟨⟨⟨Z185,Z5478,Z185,Z185⟩,⟨Z1351,(R (R (R Z6694 u55 55) u59 59) u119 119),Z1351,Z1351⟩,⟨Z2241,Z7378,Z2241,Z2241⟩,Z3385⟩,⟨⟨Z512,Z5798,Z512,Z512⟩,⟨(R u96 Z1546 96),Z6843,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2430 112),(R Z7571 u19 19),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3733⟩,⟨⟨Z883,(R (R Z6154 u55 55) u119 119),Z883,Z883⟩,⟨(R u52 Z1834 52),(R Z7128 u35 35),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2777,Z7692,Z2777,Z2777⟩,Z4806⟩,⟨⟨(R Z1146 u70 70),Z6474,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u112 Z2064 112),(R Z7260 u35 35),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3135,Z7800,Z3135,Z3135⟩,Z5100⟩⟩,⟨⟨⟨(R u6 (R Z270 u2 2) 6),Z5581,(R u6 (R Z270 u2 2) 6),(R u6 (R Z270 u2 2) 6)⟩,⟨Z1401,(R Z6755 u35 35),Z1401,Z1401⟩,⟨Z2312,(R (R Z7499 u19 19) u59 59),Z2312,Z2312⟩,Z3460⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5850,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1582 32),(R (R Z6865 u55 55) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2477 112),(R (R (R Z7608 u19 19) u55 55) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3848⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6196,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1897 u33 33) u53 53),Z7149,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2927 113),(R (R Z7714 u55 55) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4907⟩,⟨⟨(R Z1200 u119 119),Z6524,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2121,(R Z7292 u59 59),Z2121,Z2121⟩,⟨Z3184,(R (R (R Z7844 u55 55) u59 59) u119 119),Z3184,Z3184⟩,Z5193⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5661,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1446 96),(R (R Z6802 u55 55) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2338,Z7523,Z2338,Z2338⟩,Z3553⟩,⟨⟨Z617,Z5962,Z617,Z617⟩,⟨(R u96 Z1646 96),(R Z7051 u59 59),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2555 113),Z7642,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3884⟩,⟨⟨(R Z1040 u116 116),(R Z6350 u19 19),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u6 Z1943 6),Z7185,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2978,Z7747,Z2978,Z2978⟩,Z4946⟩,⟨⟨(R u96 Z1247 96),(R Z6570 u35 35),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2169,Z7333,Z2169,Z2169⟩,Z3264,Z5370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5388,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z6588 u35 35) u55 55) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2182,(R Z7341 u59 59),Z2182,Z2182⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u6 Z354 6),Z5706,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u96 Z1457 96),(R Z6807 u19 19),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2350 48),Z7530,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3561⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z5986,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u96 Z1651 96),Z7061,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u52 (R u51 Z2633 51) 52),(R (R Z7648 u55 55) u119 119),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩,Z4738⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z6374,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1958,(R Z7216 u19 19),Z1958,Z1958⟩,⟨Z2992,Z7753,Z2992,Z2992⟩,Z4959⟩⟩,⟨⟨⟨Z159,Z5441,Z159,Z159⟩,⟨Z1327,(R (R Z6640 u55 55) u119 119),Z1327,Z1327⟩,⟨Z2227,(R Z7362 u35 35),Z2227,Z2227⟩,Z3337⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5760,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1507,Z6829,Z1507,Z1507⟩,⟨(R u48 Z2402 48),(R Z7550 u59 59),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3668⟩,⟨⟨(R u77 Z764 77),Z6114,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u66 Z1751 66),(R Z7109 u35 35),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R Z2731 u119 119),(R Z7671 u59 59),(R Z2731 u119 119),(R Z2731 u119 119)⟩,Z4768⟩,⟨⟨Z1122,(R (R Z6444 u19 19) u59 59),Z1122,Z1122⟩,⟨Z2025,Z7243,Z2025,Z2025⟩,⟨(R Z3075 u59 59),(R Z7779 u35 35),(R Z3075 u59 59),(R Z3075 u59 59)⟩,Z5057⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z5492,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨Z1357,(R Z6712 u59 59),Z1357,Z1357⟩,⟨(R u48 Z2261 48),(R Z7390 u59 59),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3420⟩,⟨⟨Z522,Z5811,Z522,Z522⟩,⟨(R u96 Z1557 96),(R Z6849 u35 35),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2435 112),(R Z7583 u19 19),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3763⟩,⟨⟨Z920,(R Z6164 u59 59),Z920,Z920⟩,⟨Z1853,Z7134,Z1853,Z1853⟩,⟨Z2782,(R Z7700 u35 35),Z2782,Z2782⟩,Z4868⟩,⟨⟨Z1177,Z6484,Z1177,Z1177⟩,⟨(R u112 Z2073 112),Z7269,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3150,(R (R (R Z7813 u55 55) u59 59) u119 119),Z3150,Z3150⟩,Z5123⟩⟩,⟨⟨⟨Z309,Z5618,Z309,Z309⟩,⟨Z1407,Z6765,Z1407,Z1407⟩,⟨Z2326,Z7505,Z2326,Z2326⟩,Z3489⟩,⟨⟨Z567,Z5864,Z567,Z567⟩,⟨(R u96 Z1603 96),(R (R Z6878 u55 55) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),(R Z7617 u19 19),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3866⟩,⟨⟨(R u52 Z1002 52),(R (R Z6218 u55 55) u119 119),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1918 u97 97),(R Z7165 u59 59),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2936 113),(R (R (R Z7728 u55 55) u59 59) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4916⟩,⟨⟨(R u32 Z1218 32),Z6542,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,Z7313,Z2136,Z2136⟩,Z3193,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5401,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1287,Z6602,Z1287,Z1287⟩,⟨Z2186,Z7345,Z2186,Z2186⟩,Z3318⟩,⟨⟨Z389,Z5715,Z389,Z389⟩,⟨Z1484,(R Z6813 u19 19),Z1484,Z1484⟩,⟨(R u48 Z2361 48),(R (R (R Z7535 u35 35) u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3613⟩,⟨⟨Z671,(R Z5996 u35 35),Z671,Z671⟩,⟨(R u96 Z1655 96),Z7083,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u52 (R u51 Z2637 51) 52),(R Z7652 u35 35),(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩,Z4744⟩,⟨⟨Z1083,Z6400,Z1083,Z1083⟩,⟨(R Z1973 u70 70),(R (R (R Z7223 u19 19) u55 55) u119 119),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2996,Z7762,Z2996,Z2996⟩,Z4985⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5463,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1338,(R Z6648 u59 59),Z1338,Z1338⟩,⟨Z2232,(R (R Z7368 u35 35) u59 59),Z2232,Z2232⟩,Z3352⟩,⟨⟨(R u66 Z500 66),Z5782,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u77 Z1511 77),Z6834,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2406 48),(R (R (R Z7562 u55 55) u59 59) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3701⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6130,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u66 Z1757 66),(R (R Z7114 u55 55) u119 119),(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨Z2750,(R (R (R Z7683 u55 55) u59 59) u119 119),Z2750,Z2750⟩,Z4779⟩,⟨⟨Z1130,(R Z6457 u35 35),Z1130,Z1130⟩,⟨(R Z2029 u119 119),Z7247,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3105,(R (R (R Z7791 u35 35) u55 55) u119 119),Z3105,Z3105⟩,Z5067⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5504,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1385 u19 19) u59 59),(R Z6739 u35 35),(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨(R u112 Z2275 112),(R Z7397 u59 59),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3430⟩,⟨⟨(R Z534 u9 9),Z5815,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z6854 u35 35) u59 59),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z7593 u19 19) u55 55) u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3817⟩,⟨⟨Z924,(R Z6182 u19 19),Z924,Z924⟩,⟨(R Z1868 u116 116),(R Z7140 u35 35),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2786,(R Z7704 u35 35),Z2786,Z2786⟩,Z4895⟩,⟨⟨Z1188,Z6502,Z1188,Z1188⟩,⟨Z2083,(R Z7276 u59 59),Z2083,Z2083⟩,⟨Z3154,(R (R Z7823 u55 55) u119 119),Z3154,Z3154⟩,Z5160⟩⟩,⟨⟨⟨Z322,Z5634,Z322,Z322⟩,⟨(R u32 Z1419 32),(R (R Z6775 u55 55) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u77 Z2330 77),Z7512,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3496⟩,⟨⟨Z591,Z5869,Z591,Z591⟩,⟨(R u96 Z1607 96),Z7039,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z7629 u19 19) u55 55) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3872⟩,⟨⟨Z1018,(R Z6226 u59 59),Z1018,Z1018⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7170 u59 59),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2946,(R (R (R Z7737 u35 35) u55 55) u119 119),Z2946,Z2946⟩,Z4922⟩,⟨⟨(R u96 Z1235 96),(R (R Z6554 u55 55) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2156,Z7319,Z2156,Z2156⟩,Z3210,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5413,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1305 u73 73) u81 81),(R (R Z6616 u55 55) u119 119),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2193,Z7352,Z2193,Z2193⟩,Z3323⟩,⟨⟨(R Z403 u70 70),Z5744,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1499,Z6818,Z1499,Z1499⟩,⟨(R u112 Z2377 112),Z7539,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3632⟩,⟨⟨(R u77 Z704 77),Z6012,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1712,Z7090,Z1712,Z1712⟩,⟨(R u52 Z2647 52),(R (R Z7658 u35 35) u59 59),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z4749⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6412 u19 19),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1977,Z7227,Z1977,Z1977⟩,⟨Z3041,(R Z7766 u59 59),Z3041,Z3041⟩,Z5025⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5473,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1342,(R Z6684 u59 59),Z1342,Z1342⟩,⟨Z2238,(R (R Z7373 u55 55) u119 119),Z2238,Z2238⟩,Z3378⟩,⟨⟨Z504,Z5787,Z504,Z504⟩,⟨(R u32 Z1532 32),Z6838,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2411 48),(R Z7568 u19 19),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3708⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6138,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7124 u55 55) u119 119),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7688 u35 35),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4803⟩,⟨⟨Z1143,Z6464,Z1143,Z1143⟩,⟨(R u48 Z2050 48),Z7254,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3121,(R Z7795 u35 35),Z3121,Z3121⟩,Z5093⟩⟩,⟨⟨⟨(R u6 Z263 6),Z5578,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1395,(R Z6746 u59 59),Z1395,Z1395⟩,⟨(R u112 Z2286 112),(R Z7494 u19 19),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3452⟩,⟨⟨Z545,Z5847,Z545,Z545⟩,⟨(R u32 Z1578 32),(R (R Z6859 u55 55) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z7603 u19 19) u35 35) u59 59),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3830⟩,⟨⟨(R Z931 u81 81),Z6190,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7145,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2892 u116 116),(R Z7710 u59 59),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4904⟩,⟨⟨(R Z1197 u119 119),(R (R Z6518 u55 55) u119 119),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7287 u55 55) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3158,(R (R (R Z7828 u55 55) u59 59) u119 119),Z3158,Z3158⟩,Z5176⟩⟩,⟨⟨⟨Z336,Z5648,Z336,Z336⟩,⟨(R u96 Z1440 96),Z6796,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2335,Z7517,Z2335,Z2335⟩,Z3524⟩,⟨⟨Z612,Z5883,Z612,Z612⟩,⟨(R u96 Z1643 96),Z7046,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7636,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3878⟩,⟨⟨(R Z1037 u116 116),(R (R Z6278 u55 55) u119 119),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u6 Z1934 6),(R Z7179 u35 35),(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z2965,Z7743,Z2965,Z2965⟩,Z4931⟩,⟨⟨(R u96 Z1242 96),(R Z6564 u59 59),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2165,(R (R (R Z7328 u19 19) u55 55) u119 119),Z2165,Z2165⟩,Z3250,Z5363⟩⟩⟩,⟨⟨⟨⟨Z147,Z5422,Z147,Z147⟩,⟨Z1312,(R Z6624 u59 59),Z1312,Z1312⟩,⟨Z2223,(R (R Z7358 u55 55) u119 119),Z2223,Z2223⟩,Z3328⟩,⟨⟨Z472,Z5750,Z472,Z472⟩,⟨Z1503,Z6822,Z1503,Z1503⟩,⟨(R u112 Z2387 112),(R Z7544 u59 59),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3641⟩,⟨⟨(R Z745 u13 13),(R Z6022 u59 59),(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7097 u19 19),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2714 113),(R Z7665 u59 59),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4755⟩,⟨⟨Z1102,(R Z6422 u19 19),Z1102,Z1102⟩,⟨Z2014,Z7238,Z2014,Z2014⟩,⟨(R Z3049 u115 115),(R Z7773 u35 35),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5044⟩⟩,⟨⟨⟨Z186,Z5479,Z186,Z186⟩,⟨Z1353,(R (R (R Z6696 u55 55) u59 59) u119 119),Z1353,Z1353⟩,⟨(R u48 Z2247 48),(R (R Z7379 u55 55) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3392⟩,⟨⟨Z517,Z5799,Z517,Z517⟩,⟨(R u96 Z1547 96),(R (R Z6844 u55 55) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7574 u19 19) u55 55) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3735⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R Z6156 u55 55) u119 119),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1845,Z7129,Z1845,Z1845⟩,⟨Z2778,(R (R Z7693 u55 55) u119 119),Z2778,Z2778⟩,Z4817⟩,⟨⟨(R Z1147 u70 70),Z6476,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u112 Z2065 112),(R (R (R Z7261 u35 35) u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3140,Z7802,Z3140,Z3140⟩,Z5106⟩⟩,⟨⟨⟨(R u6 (R Z272 u2 2) 6),Z5583,(R u6 (R Z272 u2 2) 6),(R u6 (R Z272 u2 2) 6)⟩,⟨Z1402,Z6756,Z1402,Z1402⟩,⟨(R Z2317 u13 13),Z7501,(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3462⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5851,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),Z6866,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),(R (R Z7610 u19 19) u59 59),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3849⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6198 u35 35),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1899,Z7153,Z1899,Z1899⟩,⟨(R u113 Z2928 113),Z7715,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4911⟩,⟨⟨(R u32 Z1203 32),Z6532,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7308,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3189,(R (R Z7845 u55 55) u119 119),Z3189,Z3189⟩,Z5196⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5673,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),Z6803,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u77 Z2339 77),Z7524,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3555⟩,⟨⟨(R u77 Z647 77),Z5964,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1647 96),Z7057,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2556 113),(R Z7643 u35 35),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4733⟩,⟨⟨(R Z1041 u116 116),Z6358,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u6 Z1944 6),(R Z7202 u19 19),(R u6 Z1944 6),(R u6 Z1944 6)⟩,⟨Z2982,Z7749,Z2982,Z2982⟩,Z4952⟩,⟨⟨Z1254,(R Z6571 u35 35),Z1254,Z1254⟩,⟨Z2170,(R Z7334 u35 35),Z2170,Z2170⟩,(R u48 (R u32 Z3274 32) 48),Z5371⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5389,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6594 u35 35) u59 59),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2183,Z7342,Z2183,Z2183⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u6 Z357 6),Z5712,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u96 Z1458 96),(R Z6808 u19 19),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2351 48),(R Z7531 u35 35),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3566⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5990,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1652 96),Z7063,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u52 (R u51 Z2634 51) 52),Z7649,(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩,Z4739⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z6384,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1967,(R Z7217 u19 19),Z1967,Z1967⟩,⟨Z2993,(R (R Z7759 u55 55) u119 119),Z2993,Z2993⟩,Z4961⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5455,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1333,Z6642,Z1333,Z1333⟩,⟨Z2229,(R Z7365 u35 35),Z2229,Z2229⟩,Z3339⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5770,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u77 Z1508 77),(R Z6830 u35 35),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2403 48),(R (R Z7557 u55 55) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3670⟩,⟨⟨(R u77 Z765 77),(R Z6118 u19 19),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u66 Z1753 66),Z7110,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨Z2734,(R (R Z7678 u55 55) u119 119),Z2734,Z2734⟩,Z4769⟩,⟨⟨Z1125,Z6450,Z1125,Z1125⟩,⟨(R Z2026 u119 119),(R (R Z7244 u55 55) u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z3100 u116 116),(R Z7781 u35 35),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z5058⟩⟩,⟨⟨⟨(R u6 (R u1 Z201 1) 6),Z5501,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨Z1358,Z6736,Z1358,Z1358⟩,⟨(R u112 Z2269 112),(R (R (R Z7393 u55 55) u59 59) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3422⟩,⟨⟨Z529,Z5812,Z529,Z529⟩,⟨(R u96 Z1558 96),(R Z6851 u35 35),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7584 u19 19) u55 55) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3764⟩,⟨⟨(R u66 Z921 66),Z6166,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R Z1865 u116 116),Z7136,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2783,(R (R (R Z7701 u35 35) u55 55) u119 119),Z2783,Z2783⟩,Z4869⟩,⟨⟨Z1180,Z6492,Z1180,Z1180⟩,⟨(R u112 Z2074 112),(R Z7270 u59 59),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3151,(R (R Z7814 u55 55) u119 119),Z3151,Z3151⟩,Z5148⟩⟩,⟨⟨⟨Z310,Z5621,Z310,Z310⟩,⟨Z1408,Z6768,Z1408,Z1408⟩,⟨Z2327,(R (R Z7508 u55 55) u119 119),Z2327,Z2327⟩,Z3491⟩,⟨⟨Z568,Z5865,Z568,Z568⟩,⟨(R u96 Z1604 96),(R (R (R Z6879 u55 55) u59 59) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z7623 u19 19) u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3868⟩,⟨⟨(R u52 Z1005 52),(R (R Z6220 u55 55) u119 119),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7167 u55 55) u119 119),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2937 113),(R (R Z7729 u55 55) u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4919⟩,⟨⟨(R u32 Z1221 32),Z6544,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2144,(R (R Z7316 u55 55) u119 119),Z2144,Z2144⟩,Z3206,Z5278⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5410,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1293,Z6604,Z1293,Z1293⟩,⟨Z2187,Z7346,Z2187,Z2187⟩,Z3319⟩,⟨⟨Z398,Z5716,Z398,Z398⟩,⟨(R Z1489 u13 13),(R (R (R Z6814 u19 19) u55 55) u119 119),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2364 48),(R Z7536 u35 35),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3614⟩,⟨⟨(R u6 Z689 6),Z5998,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u96 Z1656 96),Z7085,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u52 (R u51 Z2638 51) 52),(R Z7653 u35 35),(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩,Z4745⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z6402 u19 19),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1974 u70 70),(R Z7224 u19 19),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2997,(R (R Z7763 u55 55) u119 119),Z2997,Z2997⟩,Z4993⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5464,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1339,Z6652,Z1339,Z1339⟩,⟨Z2233,(R Z7369 u35 35),Z2233,Z2233⟩,Z3359⟩,⟨⟨Z501,Z5784,Z501,Z501⟩,⟨(R u77 Z1512 77),(R (R Z6835 u55 55) u119 119),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2407 48),(R (R Z7563 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3703⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6131,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u97 97),(R Z7116 u59 59),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2754,(R (R Z7684 u55 55) u119 119),Z2754,Z2754⟩,Z4784⟩,⟨⟨Z1134,(R Z6458 u35 35),Z1134,Z1134⟩,⟨(R u48 Z2035 48),(R Z7248 u35 35),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3108,(R (R (R (R Z7792 u35 35) u55 55) u59 59) u119 119),Z3108,Z3108⟩,Z5073⟩⟩,⟨⟨⟨(R u6 Z249 6),Z5505,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨Z1388,Z6740,Z1388,Z1388⟩,⟨(R u112 Z2279 112),(R Z7489 u19 19),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3432⟩,⟨⟨(R Z536 u9 9),Z5834,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1573 32),(R Z6855 u35 35),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2471 48),(R Z7594 u19 19),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3823⟩,⟨⟨(R u66 Z925 66),(R Z6184 u19 19),(R u66 Z925 66),(R u66 Z925 66)⟩,⟨(R Z1869 u116 116),(R (R (R Z7141 u35 35) u55 55) u119 119),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2864 u55 55),Z7705,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4896⟩,⟨⟨Z1191,Z6504,Z1191,Z1191⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7283 u55 55) u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3155,Z7824,Z3155,Z3155⟩,Z5161⟩⟩,⟨⟨⟨Z323,Z5644,Z323,Z323⟩,⟨(R u32 Z1420 32),(R Z6777 u59 59),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u77 Z2331 77),(R Z7513 u35 35),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3517⟩,⟨⟨Z593,Z5870,Z593,Z593⟩,⟨(R u96 Z1608 96),Z7043,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2507 113),Z7633,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3873⟩,⟨⟨Z1021,Z6232,Z1021,Z1021⟩,⟨Z1924,(R Z7175 u19 19),Z1924,Z1924⟩,⟨Z2958,(R Z7738 u35 35),Z2958,Z2958⟩,Z4924⟩,⟨⟨(R u96 Z1236 96),(R (R Z6556 u55 55) u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2157,(R (R Z7323 u19 19) u35 35),Z2157,Z2157⟩,Z3211,Z5342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5414,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1306 u73 73) u81 81),Z6618,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2214 u35 35) u59 59),Z7354,(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,Z3325⟩,⟨⟨(R Z405 u70 70),Z5745,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u77 Z1500 77),Z6819,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2378 112),Z7541,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3635⟩,⟨⟨(R u77 Z707 77),(R (R Z6014 u55 55) u119 119),(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1723,(R (R Z7091 u55 55) u119 119),Z1723,Z1723⟩,⟨(R u52 Z2648 52),Z7660,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z4750⟩,⟨⟨Z1095,(R (R Z6414 u19 19) u35 35),Z1095,Z1095⟩,⟨Z2004,(R Z7229 u35 35),Z2004,Z2004⟩,⟨Z3044,(R Z7769 u35 35),Z3044,Z3044⟩,Z5027⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5474,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1343,Z6688,Z1343,Z1343⟩,⟨Z2239,(R Z7375 u59 59),Z2239,Z2239⟩,Z3380⟩,⟨⟨(R u66 Z505 66),Z5788,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u32 Z1534 32),(R Z6839 u35 35),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2428 112),(R (R Z7569 u19 19) u35 35),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3710⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6142,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7126 u59 59),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2768,Z7689,Z2768,Z2768⟩,Z4804⟩,⟨⟨(R Z1144 u70 70),Z6466,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u112 Z2058 112),(R Z7255 u59 59),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7798,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z5095⟩⟩,⟨⟨⟨(R u6 Z267 6),Z5579,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1397,(R Z6751 u19 19),Z1397,Z1397⟩,⟨(R u112 Z2287 112),(R (R (R Z7497 u19 19) u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3454⟩,⟨⟨Z548,Z5848,Z548,Z548⟩,⟨(R u32 Z1580 32),(R Z6861 u59 59),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2475 112),(R (R Z7604 u19 19) u35 35),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3842⟩,⟨⟨Z967,Z6192,Z967,Z967⟩,⟨(R (R Z1894 u33 33) u53 53),Z7147,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2921 113),Z7711,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4905⟩,⟨⟨(R Z1198 u119 119),(R (R Z6520 u55 55) u119 119),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2110,(R (R (R Z7288 u55 55) u59 59) u119 119),Z2110,Z2110⟩,⟨Z3163,(R (R Z7829 u55 55) u119 119),Z3163,Z3163⟩,Z5188⟩⟩,⟨⟨⟨Z346,Z5649,Z346,Z346⟩,⟨(R u96 Z1444 96),Z6798,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u77 Z2336 77),(R (R Z7518 u55 55) u119 119),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3525⟩,⟨⟨Z614,Z5923,Z614,Z614⟩,⟨(R u96 Z1644 96),(R (R Z7049 u55 55) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2553 113),Z7638,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3880⟩,⟨⟨(R Z1038 u116 116),(R (R Z6280 u55 55) u119 119),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u6 Z1937 6),Z7181,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7744 u55 55) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4937⟩,⟨⟨(R u96 Z1244 96),Z6568,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2167,(R (R Z7330 u19 19) u59 59),Z2167,Z2167⟩,(R Z3261 u119 119),Z5368⟩⟩⟩,⟨⟨⟨⟨Z150,Z5434,Z150,Z150⟩,⟨Z1315,Z6628,Z1315,Z1315⟩,⟨Z2224,Z7359,Z2224,Z2224⟩,Z3331⟩,⟨⟨Z475,Z5751,Z475,Z475⟩,⟨(R u77 Z1504 77),Z6824,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2388 112),Z7545,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3661⟩,⟨⟨(R Z748 u13 13),(R Z6024 u59 59),(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7100 u19 19),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2724 113),Z7666,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4758⟩,⟨⟨(R u6 Z1103 6),(R (R (R Z6434 u19 19) u55 55) u119 119),(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨Z2016,(R Z7239 u35 35),Z2016,Z2016⟩,⟨(R Z3050 u115 115),(R Z7775 u35 35),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5045⟩⟩,⟨⟨⟨Z187,Z5480,Z187,Z187⟩,⟨Z1354,(R (R Z6700 u55 55) u119 119),Z1354,Z1354⟩,⟨(R u48 Z2248 48),Z7380,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3394⟩,⟨⟨Z518,Z5800,Z518,Z518⟩,⟨(R u96 Z1548 96),(R Z6846 u59 59),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2432 112),(R (R Z7576 u19 19) u59 59),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3756⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6158,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1846,Z7130,Z1846,Z1846⟩,⟨Z2779,Z7696,Z2779,Z2779⟩,Z4829⟩,⟨⟨Z1148,(R (R Z6478 u55 55) u119 119),Z1148,Z1148⟩,⟨(R u112 Z2067 112),(R Z7262 u35 35),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3141,(R (R Z7808 u55 55) u119 119),Z3141,Z3141⟩,Z5107⟩⟩,⟨⟨⟨Z300,Z5584,Z300,Z300⟩,⟨Z1403,(R (R Z6760 u55 55) u119 119),Z1403,Z1403⟩,⟨(R Z2318 u13 13),Z7502,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3465⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5855,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1600 96),Z6868,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2479 112),(R Z7613 u19 19),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3854⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6202,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1900,(R (R Z7154 u55 55) u119 119),Z1900,Z1900⟩,⟨(R u113 Z2930 113),(R Z7716 u59 59),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4912⟩,⟨⟨(R u32 Z1209 32),(R Z6536 u35 35),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7309,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3190,(R (R (R Z7849 u55 55) u59 59) u119 119),Z3190,Z3190⟩,Z5202⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5693,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1451 96),(R Z6804 u59 59),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u77 Z2340 77),Z7526,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3557⟩,⟨⟨(R u77 Z648 77),(R Z5978 u19 19),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1648 96),Z7058,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2557 113),Z7644,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4734⟩,⟨⟨Z1042,Z6362,Z1042,Z1042⟩,⟨Z1951,(R Z7206 u35 35),Z1951,Z1951⟩,⟨Z2987,(R (R Z7750 u55 55) u119 119),Z2987,Z2987⟩,Z4953⟩,⟨⟨Z1255,(R Z6574 u35 35),Z1255,Z1255⟩,⟨Z2172,Z7335,Z2172,Z2172⟩,(R u48 (R u32 Z3280 32) 48),Z5372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26582 ok26582)
