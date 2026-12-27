import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s18270 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9371846809433940754486) (lf 90117) (lf 90117)) (node (lf 67623924949035) (lf 945866977925742600) (lf 67623924949035) (lf 67623924949035)) (node (lf 892965) (lf 135247849947240) (lf 892965) (lf 892965)) (lf 3359103)) (node (node (lf 46731190542357) (lf 10804641800) (lf 46731190542357) (lf 46731190542357)) (node (lf 2105521) (lf 1125976880844734476) (lf 2105521) (lf 2105521)) (lf 136905641320629) (lf 9297915701458217795608)) (node (node (lf 270361) (lf 909817295487451172) (lf 270361) (lf 270361)) (node (lf 50033618231379) (lf 81370840186900) (lf 50033618231379) (lf 50033618231379)) (lf 9445881521099733975230) (lf 7600833263271384809500)) (node (node (lf 16040452267) (lf 130852689133672) (lf 16040452267) (lf 16040452267)) (node (lf 14967070931) (lf 93465468256298) (lf 14967070931) (lf 14967070931)) (lf 3391797) (lf 7822320299542938452008))) (node (node (node (lf 9740205143287027277828) (lf 9298086856935755857978) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 4094074925) (lf 666609712007069708) (lf 4094074925) (lf 4094074925)) (lf 16846250187) (lf 7895981161854204739600)) (node (node (lf 954862087519273109) (lf 725160913262510092) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 14497218761) (lf 90167201529870) (lf 14497218761) (lf 14497218761)) (lf 1684415537855774774) (lf 9371729699350954491928)) (node (node (lf 15503646889) (lf 1157562554597195818) (lf 15503646889) (lf 15503646889)) (node (lf 14295916693) (lf 81371109064724) (lf 14295916693) (lf 14295916693)) (lf 3260675) (lf 7379454321087469649950)) (node (node (lf 16174686377) (lf 1157562559697469558) (lf 16174686377) (lf 16174686377)) (node (lf 14832853205) (lf 111057654333490) (lf 14832853205) (lf 14832853205)) (lf 3457353) (lf 7600842279266732589100))) (node (node (node (lf 81000834017446539126980612) (lf 8855401035659521736776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564735) (lf 6272631652368769122316) (lf 1564735) (lf 1564735)) (lf 69826572574767) (lf 7526974227183351070744)) (node (node (lf 972878685320454292) (lf 93469293232142) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 14832738507) (lf 137447141326862) (lf 14832738507) (lf 14832738507)) (lf 69827377979451) (lf 7896044216647034552344)) (node (node (lf 1342104577746755594) (lf 115459526115398) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 7986667591) (lf 90167201644580) (lf 7986667591) (lf 7986667591)) (lf 3211535) (lf 7896134291938117009438)) (node (node (lf 134702591025301) (lf 6979436552) (lf 134702591025301) (lf 134702591025301)) (node (lf 17114587355) (lf 1126015363751493702) (lf 17114587355) (lf 17114587355)) (lf 3391829) (lf 7896026214343152943150))) (node (node (node (lf 9346855575561) (lf 9372062995410194464846) (lf 9346855575561) (lf 9346855575561)) (node (lf 9371806279240076607646) (lf 945832893065248780) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1153054011731607728) (lf 9150296712871999160344)) (node (node (lf 10478164998020239958028) (lf 141303619682318) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 130856783577295) (lf 135247849947150) (lf 130856783577295) (lf 130856783577295)) (lf 68727732084845) (lf 9298086838244058185752)) (node (node (lf 90673421238059478307602444) (lf 141300801044554) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16711885015) (lf 9224317882944665042980) (lf 16711885015) (lf 16711885015)) (lf 3359007) (lf 9371756729744811786280)) (node (node (lf 1515577) (lf 90166933094408) (lf 1515577) (lf 1515577)) (node (lf 2105565) (lf 1071967769371443274) (lf 2105565) (lf 2105565)) (lf 3482023) (lf 9150548926545760272430)))) (node (node (node (node (lf 872488965) (lf 8855401025763917086774) (lf 872488965) (lf 872488965)) (node (lf 138001394393259) (lf 115455700910088) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023655) (lf 1126034055449444456) (lf 2023655) (lf 2023655)) (lf 7526956208386795044880)) (node (node (lf 46732801187861) (lf 10804936712) (lf 46732801187861) (lf 46732801187861)) (node (lf 14228750536) (lf 9224470992137856385036) (lf 14228750536) (lf 14228750536)) (lf 136905641074869) (lf 7527046284777389129752)) (node (node (lf 1319065) (lf 141298653085738) (lf 1319065) (lf 1319065)) (node (lf 119861130461395) (lf 81371108786196) (lf 119861130461395) (lf 119861130461395)) (lf 1056893) (lf 9371765730346996776988)) (node (node (lf 3288719377) (lf 141303753916520) (lf 3288719377) (lf 3288719377)) (node (lf 14698569931) (lf 945849387216158762) (lf 14698569931) (lf 14698569931)) (lf 3350935) (lf 9298059825442386935848))) (node (node (node (lf 2885787659) (lf 9150548933142830039098) (lf 2885787659) (lf 2885787659)) (node (lf 8389107757) (lf 909804095508955148) (lf 8389107757) (lf 8389107757)) (lf 8389533805) (lf 9371765723749927010320)) (node (node (lf 5838725145) (lf 765700456734605324) (lf 5838725145) (lf 5838725145)) (node (lf 1486237360290619402) (lf 93465468026894) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 9150697582724241866934) (lf 7896017195049270280216)) (node (node (lf 1892527) (lf 115459526115378) (lf 1892527) (lf 1892527)) (node (lf 134704738771093) (lf 9224443974938138624020) (lf 134704738771093) (lf 134704738771093)) (lf 3350935) (lf 8043537107742221467678)) (node (node (lf 1378133375436873746) (lf 945832893064773640) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 14832804045) (lf 1071972167417741362) (lf 14832804045) (lf 14832804045)) (lf 3293515) (lf 7379535393577343860780))) (node (node (node (lf 112160656195725) (lf 9372081006510169096264) (lf 112160656195725) (lf 112160656195725)) (node (lf 4228309039) (lf 738667311682322444) (lf 4228309039) (lf 4228309039)) (lf 1648386740299874350) (lf 6346391613663047041048)) (node (node (lf 14698143901) (lf 17247551502) (lf 14698143901) (lf 14698143901)) (node (lf 990906280989769868) (lf 1071967769371164686) (lf 990906280989769868) (lf 990906280989769868)) (lf 1702428837122097210) (lf 7896107267041817853976)) (node (node (lf 129205167038635) (lf 17247862854) (lf 129205167038635) (lf 129205167038635)) (node (lf 135254427492562) (lf 90166933372964) (lf 135254427492562) (lf 135254427492562)) (lf 3178773) (lf 6715398561528040243240)) (node (node (lf 846777897163456660) (lf 738671705165299720) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14967038111) (lf 135247849914438) (lf 14967038111) (lf 14967038111)) (lf 3318163) (lf 8855274920576303972398))) (node (node (node (lf 82209907429036952849055752) (lf 9150666042126304673878) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564857) (lf 1107962482066505740) (lf 1564857) (lf 1564857)) (lf 16846332147) (lf 6420223625954293252120)) (node (node (lf 12684861581) (lf 738678859507204116) (lf 12684861581) (lf 12684861581)) (node (lf 5436416017) (lf 7748371182666264117268) (lf 5436416017) (lf 5436416017)) (lf 1153060609606779068) (lf 9150548914451132366872)) (node (node (lf 97318390243469) (lf 1157560357721391178) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368537) (lf 1107975676206317604) (lf 14564368537) (lf 14564368537)) (lf 3195179) (lf 7896026211044618059816)) (node (node (lf 8120639513) (lf 93465468026888) (lf 8120639513) (lf 8120639513)) (node (lf 1777825) (lf 115455969525842) (lf 1777825) (lf 1777825)) (lf 3408249) (lf 9372026949020989390894)))) (node (node (node (node (lf 2483134469) (lf 7822320309438543102010) (lf 2483134469) (lf 2483134469)) (node (lf 16845889723) (lf 134148204068872) (lf 16845889723) (lf 16845889723)) (node (lf 8121032777) (lf 1108019656671527020) (lf 8121032777) (lf 8121032777)) (lf 7600761199080276983824)) (node (node (lf 99516339658901) (lf 115459526115336) (lf 99516339658901) (lf 99516339658901)) (node (lf 1468220762757857351) (lf 909808493555515406) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1135041812513849524) (lf 6862972505321892069400)) (node (node (lf 99517413531813) (lf 1157540564364312618) (lf 99517413531813) (lf 99517413531813)) (node (lf 1744981) (lf 7748542319452104507412) (lf 1744981) (lf 1744981)) (lf 2105597) (lf 7600977378459460927516)) (node (node (lf 7583703057) (lf 135250735710316) (lf 7583703057) (lf 7583703057)) (node (lf 6241869909) (lf 1098971775352274986) (lf 6241869909) (lf 6241869909)) (lf 3506497) (lf 9150512894450206359592))) (node (node (node (lf 5033517067) (lf 9150666026733141884986) (lf 5033517067) (lf 5033517067)) (node (lf 12685107357) (lf 6051198665889813790732) (lf 12685107357) (lf 12685107357)) (lf 68727060930605) (lf 7896134284241535614992)) (node (node (lf 1252047977422454802) (lf 1157540562351046668) (lf 1252047977422454802) (lf 1252047977422454802)) (node (lf 119860593524939) (lf 115454224252942) (lf 119860593524939) (lf 119860593524939)) (lf 113643749955258445950812216) (lf 7822239225953552613400)) (node (node (lf 57727112224777) (lf 17247862834) (lf 57727112224777) (lf 57727112224777)) (node (lf 9003002018649834406036) (lf 7748398213060121411620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3514795) (lf 8043555122140730982430)) (node (node (lf 64324987412517) (lf 1107962482066030600) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832738461) (lf 134148204068914) (lf 14832738461) (lf 14832738461)) (lf 3457357) (lf 9150485875051465343020))) (node (node (node (lf 25840603766799) (lf 8043744299713359953998) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325103) (lf 9224110704167666089996) (lf 12819325103) (lf 12819325103)) (lf 9372026984762366017742) (lf 6862900447727854010392)) (node (node (lf 14631026844) (lf 141301337702414) (lf 14631026844) (lf 14631026844)) (node (lf 61028197556239) (lf 1108000964973576206) (lf 61028197556239) (lf 61028197556239)) (lf 140204578857147) (lf 9298059816646293913624)) (node (node (lf 128655344124075) (lf 135250735710278) (lf 128655344124075) (lf 128655344124075)) (node (lf 5973401685) (lf 909817291930681380) (lf 5973401685) (lf 5973401685)) (lf 3277079) (lf 8855220874082240544808)) (node (node (lf 1499191) (lf 81370839941128) (lf 1499191) (lf 1499191)) (node (lf 1056861) (lf 135247849947206) (lf 1056861) (lf 1056861)) (lf 3473761) (lf 7600959373956556062766))) (node (node (node (lf 172051) (lf 9372026973210245202010) (lf 172051) (lf 172051)) (node (lf 1548473) (lf 9002920912068589207564) (lf 1548473) (lf 1548473)) (lf 16846315731) (lf 7379454317788934766616)) (node (node (lf 4228112399) (lf 88520618557460) (lf 4228112399) (lf 4228112399)) (node (lf 16174948559) (lf 9224110708565712601108) (lf 16174948559) (lf 16174948559)) (lf 69826975227999) (lf 9372080980121890029592)) (node (node (lf 846773498580123788) (lf 141301337915474) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1794139) (lf 1107975676206350372) (lf 1794139) (lf 1794139)) (lf 3326251) (lf 7379535391378320605224)) (node (node (lf 16711622839) (lf 6979731464) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 1126015363751673938) (lf 1925351) (lf 1925351)) (lf 3219847) (lf 7822320306140008218676)))) (node (node (node (node (lf 40133315338245) (lf 8855355991966666555450) (lf 40133315338245) (lf 40133315338245)) (node (lf 4094124085) (lf 135247849947144) (lf 4094124085) (lf 4094124085)) (lf 66527500509225) (lf 7526983229984559317008)) (node (node (lf 98966516727957) (lf 130852689133576) (lf 98966516727957) (lf 98966516727957)) (node (lf 179226167328839) (lf 90163309215758) (lf 179226167328839) (lf 179226167328839)) (lf 69827109511223) (lf 7822203197156533583896)) (node (node (lf 12282355881) (lf 1157555957527330858) (lf 12282355881) (lf 12282355881)) (node (lf 14564368595) (lf 9224281845351552991252) (lf 14564368595) (lf 14564368595)) (lf 3195139) (lf 6420223629252828135454)) (node (node (lf 11879686313) (lf 1157560360137310318) (lf 11879686313) (lf 11879686313)) (node (lf 8389369941) (lf 7248330802) (lf 8389369941) (lf 8389369941)) (lf 3260743) (lf 9150548923247225389096))) (node (node (node (lf 42334217707533) (lf 9371864833728054919240) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980091061) (lf 666609717644263436) (lf 16980091061) (lf 16980091061)) (lf 7315497005) (lf 6198808653873847435288)) (node (node (lf 3825410069) (lf 1098966829160628236) (lf 3825410069) (lf 3825410069)) (node (lf 1679437) (lf 134148203626510) (lf 1679437) (lf 1679437)) (lf 1153058410315055288) (lf 9297978751853001097240)) (node (node (lf 101166882300068) (lf 141303753916466) (lf 101166882300068) (lf 101166882300068)) (node (lf 65426781003847) (lf 9076563786369625047076) (lf 65426781003847) (lf 65426781003847)) (lf 3326217) (lf 7896017198347805163550)) (node (node (lf 93091568025196665124454420) (lf 3355557896) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6376087583) (lf 111057654333510) (lf 6376087583) (lf 6376087583)) (lf 3227987) (lf 9371873825534146887724))) (node (node (node (lf 9961593097067841052682) (lf 9371909873022863589454) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12819292319) (lf 765688909715030028) (lf 12819292319) (lf 12819292319)) (lf 9372026984762097385646) (lf 7822131139562495524888)) (node (node (lf 1286173) (lf 17247862798) (lf 1286173) (lf 1286173)) (node (lf 1071978771065200842) (lf 135247849914382) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 9372081034555501002938) (lf 7896134288639582126104)) (node (node (lf 33538124898317) (lf 945866983227408458) (lf 33538124898317) (lf 33538124898317)) (node (lf 8120901705) (lf 945846088681275428) (lf 8120901705) (lf 8120901705)) (lf 3391773) (lf 7600869298665473605672)) (node (node (lf 7986470967) (lf 1125981278890524680) (lf 7986470967) (lf 7986470967)) (node (lf 1827025) (lf 111057923014730) (lf 1827025) (lf 1827025)) (lf 3309935) (lf 9298059828740921819182))) (node (node (node (lf 679955) (lf 9372081032898448162936) (lf 679955) (lf 679955)) (node (lf 1515697) (lf 76973062553612) (lf 1515697) (lf 1515697)) (lf 68727597867061) (lf 7895963151853741735960)) (node (node (lf 122058542678175) (lf 945844442366623764) (lf 122058542678175) (lf 122058542678175)) (node (lf 14027432081) (lf 765693307761541140) (lf 14027432081) (lf 14027432081)) (lf 140204578889967) (lf 7600770212876601507868)) (node (node (lf 34637770743823) (lf 1108000967859552338) (lf 34637770743823) (lf 34637770743823)) (node (lf 67626072694859) (lf 9224480012531250675748) (lf 67626072694859) (lf 67626072694859)) (lf 3195187) (lf 8043618178033072422952)) (node (node (lf 12416524441) (lf 7248330760) (lf 12416524441) (lf 12416524441)) (node (lf 893033) (lf 9076870056433054236754) (lf 893033) (lf 893033)) (lf 3342715) (lf 7896044233139708969014))))) (node (node (node (node (node (lf 155653) (lf 9371864823832450269238) (lf 155653) (lf 155653)) (node (lf 11585104751533025091634) (lf 111057654333448) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 958501) (lf 137447141638248) (lf 958501) (lf 958501)) (lf 3383707)) (node (node (lf 29138736029701) (lf 88520618311688) (lf 29138736029701) (lf 29138736029701)) (node (lf 2105505) (lf 9003083041655174840332) (lf 2105505) (lf 2105505)) (lf 134706483601589) (lf 9371702677753190219800)) (node (node (lf 270353) (lf 141298250874916) (lf 270353) (lf 270353)) (node (lf 1522263958689046546) (lf 81371108622356) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 9445881518900173848766) (lf 7895981168451274506268)) (node (node (lf 16040583343) (lf 141303216980072) (lf 16040583343) (lf 16040583343)) (node (lf 14967070923) (lf 93465736691754) (lf 14967070923) (lf 14967070923)) (lf 3424565) (lf 7896107275837910876200))) (node (node (node (lf 9740205152083120300036) (lf 9371873833230728282170) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4094074909) (lf 765688905285615628) (lf 4094074909) (lf 4094074909)) (lf 16846250155) (lf 7379481334988652527632)) (node (node (lf 2080579603) (lf 1157506477490077708) (lf 2080579603) (lf 2080579603)) (node (lf 1663051) (lf 1107975676205760526) (lf 1663051) (lf 1663051)) (lf 9372063017957968363734) (lf 6715425574329711493144)) (node (node (lf 1892521) (lf 10805100594) (lf 1892521) (lf 1892521)) (node (lf 134704470319253) (lf 1098959680724336660) (lf 134704470319253) (lf 134704470319253)) (lf 3293443) (lf 7600815249972386922526)) (node (node (lf 32439284441139) (lf 76966753566728) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832853197) (lf 111057922768946) (lf 14832853197) (lf 14832853197)) (lf 3539273) (lf 8855220876281263800364))) (node (node (node (lf 112711552868493) (lf 9150548940839411433544) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341815) (lf 738667308058443788) (lf 4228341815) (lf 4228341815)) (lf 62129856700463) (lf 7600761203478323494936)) (node (node (lf 118759605141657) (lf 10804936718) (lf 118759605141657) (lf 118759605141657)) (node (lf 13758980237) (lf 945866977925742606) (lf 13758980237) (lf 13758980237)) (lf 68727731871803) (lf 7527172385566955733016)) (node (node (lf 1342104577880973322) (lf 141301337702470) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 135804653068499) (lf 1098968476816916516) (lf 135804653068499) (lf 135804653068499)) (lf 3244303) (lf 8043744273325080887326)) (node (node (lf 103915996881045) (lf 7247872008) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070879) (lf 7248609350) (lf 14967070879) (lf 14967070879)) (lf 3424597) (lf 9150404811357684154414))) (node (node (node (lf 26939175854089) (lf 9372026969911710318676) (lf 26939175854089) (lf 26939175854089)) (node (lf 499769) (lf 76973062275084) (lf 499769) (lf 499769)) (lf 1153054011731607728) (lf 9297870665461944008728)) (node (node (lf 85837127663781805736230924) (lf 135250735710222) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 130856783569098) (lf 137447141638158) (lf 130856783569098) (lf 130856783569098)) (lf 114852675792889672658288700) (lf 9371873814539030609944)) (node (node (lf 97318390292645) (lf 1071967772794011722) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564384921) (lf 90167202086948) (lf 14564384921) (lf 14564384921)) (lf 3490079) (lf 7379517376979811090472)) (node (node (lf 3825655861) (lf 90167201529864) (lf 3825655861) (lf 3825655861)) (node (lf 1810593) (lf 1098989367538319434) (lf 1810593) (lf 1810593)) (lf 3252619) (lf 9371909855430677545006)))) (node (node (node (node (lf 1409359877) (lf 9372026953419035902006) (lf 1409359877) (lf 1409359877)) (node (lf 16845873339) (lf 115455969345544) (lf 16845873339) (lf 16845873339)) (node (lf 8121098345) (lf 1099009158747635820) (lf 8121098345) (lf 8121098345)) (lf 7600743184681767469072)) (node (node (lf 46732801122309) (lf 17247551496) (lf 46732801122309) (lf 46732801122309)) (node (lf 1671368) (lf 738671705165299726) (lf 1671368) (lf 1671368)) (lf 1135043461982863572) (lf 7600833261072361553944)) (node (node (lf 1319057) (lf 93469293461546) (lf 1319057) (lf 1319057)) (node (lf 133055269994707) (lf 1071938082557181972) (lf 133055269994707) (lf 133055269994707)) (lf 1056889) (lf 7379535384781250838556)) (node (node (lf 3288702993) (lf 141304022384744) (lf 3288702993) (lf 3288702993)) (node (lf 16846119123) (lf 945849387484594218) (lf 16846119123) (lf 16846119123)) (lf 3375425) (lf 7822347321140702724136))) (node (node (node (lf 5033271307) (lf 9298122885732774887482) (lf 5033271307) (lf 5033271307)) (node (lf 8389107741) (lf 945832893064790028) (lf 8389107741) (lf 8389107741)) (lf 7584194637) (lf 7600959357463881646096)) (node (node (lf 5838921753) (lf 88520081850380) (lf 5838921753) (lf 5838921753)) (node (lf 120410416455883) (lf 93465736462350) (lf 120410416455883) (lf 120410416455883)) (lf 9372063017957162926262) (lf 7379517368183718068248)) (node (node (lf 1892535) (lf 141301337702450) (lf 1892535) (lf 1892535)) (node (lf 16443482325) (lf 9224480003735157653524) (lf 16443482325) (lf 16443482325)) (lf 3416479) (lf 9150341752166807830558)) (node (node (lf 1482805) (lf 76972793364488) (lf 1482805) (lf 1482805)) (node (lf 16980353237) (lf 1098993765584617522) (lf 16980353237) (lf 16980353237)) (lf 3342667) (lf 8855274919476792344620))) (node (node (node (lf 112161729937549) (lf 9372026965513663807564) (lf 112161729937549) (lf 112161729937549)) (node (lf 8523341879) (lf 738667311950757900) (lf 8523341879) (lf 8523341879)) (lf 132507191861423) (lf 6420178589958019465240)) (node (node (lf 14698373277) (lf 111061479538702) (lf 14698373277) (lf 14698373277)) (node (lf 1695823) (lf 115455700910094) (lf 1695823) (lf 1695823)) (lf 1702429936633724986) (lf 8043681219631762702360)) (node (node (lf 102266259734699) (lf 130852689133638) (lf 102266259734699) (lf 102266259734699)) (node (lf 135254830153943) (lf 90167201808420) (lf 135254830153943) (lf 135254830153943)) (lf 3277077) (lf 7379481348182792060968)) (node (node (lf 1098981675520925860) (lf 765693303332175880) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 17114587343) (lf 137447141605446) (lf 17114587343) (lf 17114587343)) (lf 3375457) (lf 9150422825756193669166))) (node (node (node (lf 936845490254913676) (lf 9372026971011221946454) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1564849) (lf 1125976880844423180) (lf 1564849) (lf 1564849)) (lf 16443662547) (lf 6641584554839210524696)) (node (node (lf 14832345229) (lf 1157515274120101908) (lf 14832345229) (lf 14832345229)) (node (lf 7583965201) (lf 738671709728833556) (lf 7583965201) (lf 7583965201)) (lf 1153060609204125884) (lf 9371909843336049639448)) (node (node (lf 103915460010125) (lf 1157562556744679498) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711885001) (lf 1125990074984235044) (lf 16711885001) (lf 16711885001)) (lf 3244331) (lf 8043600163634562908200)) (node (node (lf 12416639157) (lf 93465736462344) (lf 12416639157) (lf 12416639157)) (node (lf 2105553) (lf 1071972167417921618) (lf 2105553) (lf 2105553)) (lf 3424633) (lf 9372062977818008420398)))) (node (node (node (node (lf 2483200005) (lf 7896107285733515526202) (lf 2483200005) (lf 2483200005)) (node (lf 16845856939) (lf 135247849914376) (lf 16845856939) (lf 16845856939)) (node (lf 66528037642313) (lf 1126034055449444460) (lf 66528037642313) (lf 66528037642313)) (lf 7895909104260166680592)) (node (node (lf 117108525703317) (lf 115457378631688) (lf 117108525703317) (lf 117108525703317)) (node (lf 1468220762757857351) (lf 945837291111350286) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1135043461982617780) (lf 7379481339386699038744)) (node (node (lf 11544101029) (lf 93469293740074) (lf 11544101029) (lf 11544101029)) (node (lf 64327135158293) (lf 909808495569223700) (lf 64327135158293) (lf 64327135158293)) (lf 2105593) (lf 8043744272225569259548)) (node (node (lf 11879702701) (lf 141303753916524) (lf 11879702701) (lf 11879702701)) (node (lf 6241869901) (lf 1107978974741233706) (lf 6241869901) (lf 6241869901)) (lf 3162439) (lf 7896161319033439420456))) (node (node (node (lf 1155085) (lf 9298239979323086733370) (lf 1155085) (lf 1155085)) (node (lf 16980091067) (lf 6272559594774731063308) (lf 16980091067) (lf 16980091067)) (lf 62129722466349) (lf 9372026932528314974224)) (node (node (lf 1252047979033067538) (lf 88520082128908) (lf 1252047979033067538) (lf 1252047979033067538)) (node (lf 128656686547147) (lf 6979731470) (lf 128656686547147) (lf 128656686547147)) (lf 113643749955258445145505848) (lf 7896026202248525037592)) (node (node (lf 89464347826477860678565896) (lf 141303216980018) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1761367) (lf 765702103586127908) (lf 1761367) (lf 1761367)) (lf 3547567) (lf 7379481342685233922078)) (node (node (lf 64324987412501) (lf 1125976880843948040) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826911) (lf 135247849914418) (lf 1826911) (lf 1826911)) (lf 3490125) (lf 7600977387255553949740))) (node (node (node (lf 43432789811215) (lf 8855401038958056620110) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325087) (lf 7453250294686092181516) (lf 12819325087) (lf 12819325087)) (lf 9372026984762366017710) (lf 7379409281792660979736)) (node (node (lf 119859250970780) (lf 10805379086) (lf 119859250970780) (lf 119859250970780)) (node (lf 61029271330887) (lf 7248609294) (lf 61029271330887) (lf 61029271330887)) (lf 140204578660539) (lf 9371846792941266337816)) (node (node (lf 1417261) (lf 141303753916486) (lf 1417261) (lf 1417261)) (node (lf 5973401673) (lf 9002920925262728740900) (lf 5973401673) (lf 5973401673)) (lf 3293463) (lf 9150368779262130241576)) (node (node (lf 3825655859) (lf 81371108376584) (lf 3825655859) (lf 3825655859)) (node (lf 106390194915959185433296928) (lf 137447141638214) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3514795) (lf 7822320302841473335342))) (node (node (node (lf 3422724115) (lf 9298276037806919712880) (lf 3422724115) (lf 3422724115)) (node (lf 1548465) (lf 945832894810177548) (lf 1548465) (lf 1548465)) (lf 1126035163149394130) (lf 7527028270378879615000)) (node (node (lf 6375596047) (lf 88520618721300) (lf 6375596047) (lf 6375596047)) (node (lf 14027448465) (lf 765693303869227028) (lf 14027448465) (lf 14027448465)) (lf 115457138711704186634616894) (lf 6198817663272125448220)) (node (node (lf 846773498580074636) (lf 1157555960211685458) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 67626206978131) (lf 1125990074984267812) (lf 67626206978131) (lf 67626206978131)) (lf 3391789) (lf 7600896320263237877800)) (node (node (lf 12416622761) (lf 7248166920) (lf 12416622761) (lf 12416622761)) (node (lf 1990887) (lf 1071972167417954386) (lf 1990887) (lf 1990887)) (lf 3244411) (lf 7896107282434980642868)))) (node (node (node (node (lf 22541666230281) (lf 9298077849736501100602) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094124077) (lf 137447141638152) (lf 4094124077) (lf 4094124077)) (lf 16846282987) (lf 7600770206279531741200)) (node (node (lf 116558702772373) (lf 141303619682312) (lf 116558702772373) (lf 116558702772373)) (node (lf 1646665) (lf 909817289648668686) (lf 1646665) (lf 1646665)) (lf 66528440148023) (lf 7895990173451506008088)) (node (node (lf 1433769) (lf 1157559256062263338) (lf 1433769) (lf 1433769)) (node (lf 14832804051) (lf 945837292588253204) (lf 14832804051) (lf 14832804051)) (lf 3219847) (lf 6641584558137745408030)) (node (node (lf 11879686289) (lf 1157562559160598638) (lf 11879686289) (lf 11879686289)) (node (lf 6241820701) (lf 135247849635890) (lf 6241820701) (lf 6241820701)) (lf 3293511) (lf 9371909852132142661672))) (node (node (node (lf 42334217805837) (lf 8855365006862502707272) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992669) (lf 8781316788803793485836) (lf 12684992669) (lf 12684992669)) (lf 68726792233005) (lf 6346382606463792283672)) (node (node (lf 5972893717) (lf 1157559254048997388) (lf 5972893717) (lf 5972893717)) (node (lf 59928551710733) (lf 115454224416782) (lf 59928551710733) (lf 59928551710733)) (lf 1153058410180837560) (lf 9371765728147973521432)) (node (node (lf 1400875) (lf 141304022384690) (lf 1400875) (lf 1400875)) (node (lf 5839151175) (lf 909817289648783396) (lf 5839151175) (lf 5839151175)) (lf 3178765) (lf 7896026205547059920926)) (node (node (lf 93091568025198314593222676) (lf 4697735176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8523604047) (lf 111057922768966) (lf 8523604047) (lf 8523604047)) (lf 3277139) (lf 9372026947921477763116))) (node (node (node (lf 9961593105863934074890) (lf 9150666037728258162766) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12819226783) (lf 9002776796880513089548) (lf 12819226783) (lf 12819226783)) (lf 9372022478413690945710) (lf 7895918115857467949080)) (node (node (lf 10478020867438799912972) (lf 130852689133582) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 122059751022794) (lf 137447141605390) (lf 122059751022794) (lf 122059751022794)) (lf 9372081034554964132026) (lf 8043708241229526974488)) (node (node (lf 59926403964941) (lf 111061479784522) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120901657) (lf 945846088949710884) (lf 8120901657) (lf 8120901657)) (lf 3440925) (lf 7822230227550390878248)) (node (node (lf 16577405111) (lf 90163309215752) (lf 16577405111) (lf 16577405111)) (node (lf 2105567) (lf 1071967769371410506) (lf 2105567) (lf 2105567)) (lf 3342703) (lf 7896134300734210031662))) (node (node (node (lf 5570453523) (lf 88520082333708) (lf 5570453523) (lf 5570453523)) (node (lf 1515681) (lf 1098955282677825548) (lf 1515681) (lf 1515681)) (lf 8121131061) (lf 8043537104443686584344)) (node (node (lf 1318945) (lf 141297177133076) (lf 1318945) (lf 1318945)) (node (lf 16174948553) (lf 9076563777573532024852) (lf 16174948553) (lf 16174948553)) (lf 140204578889919) (lf 7379454319987958022172)) (node (node (lf 61026049810447) (lf 1157560358258262098) (lf 61026049810447) (lf 61026049810447)) (node (lf 12765696389844770185298) (lf 945849385739501610) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3277107) (lf 9371783751342576058408)) (node (node (lf 16711622825) (lf 130849266253832) (lf 16711622825) (lf 16711622825)) (node (lf 958569) (lf 9224444009022999085138) (lf 958569) (lf 958569)) (lf 3375485) (lf 7822320307239519846454))))) (node (node (node (node (node (lf 155659) (lf 7896134305132256542774) (lf 155659) (lf 155659)) (node (lf 11585104751533025091626) (lf 111057922768904) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16577847527) (lf 1099009158747635816) (lf 16577847527) (lf 16577847527)) (lf 5756068777307456864272)) (node (node (lf 46730922074117) (lf 90170758299656) (lf 46730922074117) (lf 46730922074117)) (node (lf 9445588753034933305504) (lf 9076870017950147264524) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139104933028053) (lf 6420241640352802766872)) (node (node (lf 1319071) (lf 90168611405860) (lf 1319071) (lf 1319071)) (node (lf 1522266157712302098) (lf 945837291111759892) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 2105473) (lf 7379481341585722294300)) (node (node (lf 1071961176731410602) (lf 141303619682408) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 16846151899) (lf 909820590197129258) (lf 16846151899) (lf 16846151899)) (lf 3359035) (lf 8043681228427855724584))) (node (node (node (lf 9740205152083657170948) (lf 8043744288718243676218) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8389107765) (lf 76969169502220) (lf 8389107765) (lf 8389107765)) (lf 15772246187) (lf 7895990169053459496976)) (node (node (lf 5838675987) (lf 738667307118895116) (lf 5838675987) (lf 5838675987)) (node (lf 1486230763086635018) (lf 1125990074983677966) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 9372063017957968363702) (lf 7379508360984463310872)) (node (node (lf 1499311) (lf 17247551538) (lf 1499311) (lf 1499311)) (node (lf 16443449557) (lf 1098959680724369428) (lf 16443449557) (lf 16443449557)) (lf 3318163) (lf 7822176178857304195102)) (node (node (lf 1378131176279400466) (lf 765688905285599240) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 16980353243) (lf 115455700910130) (lf 16980353243) (lf 16980353243)) (lf 3195211) (lf 9371729710346070769708))) (node (node (node (lf 112711552966797) (lf 9372026963314640552008) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341791) (lf 7453223273088327909388) (lf 4228341791) (lf 4228341791)) (lf 69826438094895) (lf 8043483061248158040088)) (node (node (lf 972878685320454292) (lf 17247387662) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 14027432077) (lf 111057654333454) (lf 14027432077) (lf 14027432077)) (lf 69827243499579) (lf 7600959361861928157208)) (node (node (lf 102816082665643) (lf 17247830086) (lf 102816082665643) (lf 102816082665643)) (node (lf 1108007568621101266) (lf 1107975676205875236) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3408145) (lf 7379472340983537303592)) (node (node (lf 134702859460773) (lf 130849265795080) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038159) (lf 130849266532422) (lf 14967038159) (lf 14967038159)) (lf 3359067) (lf 7600896323561772761134))) (node (node (node (lf 44531361898505) (lf 9298140915524447191126) (lf 44531361898505) (lf 44531361898505)) (node (lf 96718788214909369626001440) (lf 1071933684510670860) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 140753663295664) (lf 9371657641756916432920)) (node (node (lf 10537312397) (lf 141303753916430) (lf 10537312397) (lf 10537312397)) (node (lf 5436448841) (lf 738671706104954900) (lf 5436448841) (lf 5436448841)) (lf 114852675792886373586534460) (lf 7896161310237346398232)) (node (node (lf 103915460059301) (lf 1157555959674814538) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564368585) (lf 1071946878650482724) (lf 14564368585) (lf 14564368585)) (lf 3457321) (lf 7600878305864728363048)) (node (node (lf 8120639543) (lf 1107975676205760520) (lf 8120639543) (lf 8120639543)) (node (lf 1777873) (lf 1126010965705195594) (lf 1777873) (lf 1777873)) (lf 3277175) (lf 9150666020136072118318)))) (node (node (node (node (lf 2483101701) (lf 9372062982216054931510) (lf 2483101701) (lf 2483101701)) (node (lf 12819325099) (lf 1071972167417741320) (lf 12819325099) (lf 12819325099)) (node (lf 7584161865) (lf 1108016358136594540) (lf 7584161865) (lf 7584161865)) (lf 7895891089861657165840)) (node (node (lf 83417800140907063963435012) (lf 111061479538696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1736904) (lf 81367216062478) (lf 1736904) (lf 1736904)) (lf 1135043461982863540) (lf 6641611576436974796824)) (node (node (lf 1351717) (lf 141298653249578) (lf 1351717) (lf 1351717)) (node (lf 133055538430163) (lf 1107966880113016852) (lf 133055538430163) (lf 133055538430163)) (lf 1056881) (lf 9150485866255372320796)) (node (node (lf 7583703085) (lf 141303216980076) (lf 7583703085) (lf 7583703085)) (node (lf 16846119115) (lf 93465736970282) (lf 16846119115) (lf 16846119115)) (lf 3408193) (lf 7896134297435675148328))) (node (node (node (lf 2885804043) (lf 9371909862027747311674) (lf 2885804043) (lf 2885804043)) (node (lf 12685107381) (lf 76972793380876) (lf 12685107381) (lf 12685107381)) (lf 7584194605) (lf 7600977371862391160848)) (node (node (lf 5838921759) (lf 909815644810723340) (lf 5838921759) (lf 5838921759)) (node (lf 129206509478091) (lf 4698030094) (lf 129206509478091) (lf 129206509478091)) (lf 9372058511608756486326) (lf 7527091320773662916632)) (node (node (lf 126456052433064) (lf 10805379122) (lf 126456052433064) (lf 126456052433064)) (node (lf 14832803989) (lf 765702099962249252) (lf 14832803989) (lf 14832803989)) (lf 3449251) (lf 7527046288075924013086)) (node (node (lf 64325524299827) (lf 76973061799944) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832803997) (lf 1108000964973576242) (lf 14832803997) (lf 14832803997)) (lf 3375437) (lf 7822320301741961707564))) (node (node (node (lf 112161730035853) (lf 9372062994310682837068) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228243487) (lf 9002749775282748817420) (lf 4228243487) (lf 4228243487)) (lf 140203773485231) (lf 6641539518842936737816)) (node (node (lf 14698373279) (lf 141300800765966) (lf 14698373279) (lf 14698373279)) (node (lf 61028197556295) (lf 115455969345550) (lf 61028197556295) (lf 61028197556295)) (lf 140204713140467) (lf 8855337958876459368472)) (node (node (lf 128654538801323) (lf 141303216980038) (lf 128654538801323) (lf 128654538801323)) (node (lf 135254830145746) (lf 7748542328248197529636) (lf 135254830145746) (lf 135254830145746)) (lf 3211543) (lf 7600842277067709333544)) (node (node (lf 1098981675520925844) (lf 81367216062472) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14966972575) (lf 130849266565190) (lf 14966972575) (lf 14966972575)) (lf 3408225) (lf 9297996778346138517550))) (node (node (node (lf 114361021759633) (lf 9372062999808240975958) (lf 114361021759633) (lf 114361021759633)) (node (lf 1564833) (lf 909804097522712588) (lf 1564833) (lf 1564833)) (lf 16846348531) (lf 6715371531134182948888)) (node (node (lf 8117414157133615890572) (lf 765700457271476244) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14027448525) (lf 738671709997269012) (lf 14027448525) (lf 14027448525)) (lf 2089087) (lf 9372026936926361485336)) (node (node (lf 6936768500368374268044) (lf 115459526295634) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270233) (lf 1071946878650515492) (lf 14564270233) (lf 14564270233)) (lf 3260715) (lf 9150404808059149271080)) (node (node (lf 12416639145) (lf 4698030088) (lf 12416639145) (lf 12416639145)) (node (lf 1712289) (lf 1098993765584797778) (lf 1712289) (lf 1712289)) (lf 3473785) (lf 7896026217641687826484)))) (node (node (node (node (lf 13745036271621) (lf 8043681238323460374586) (lf 13745036271621) (lf 13745036271621)) (node (lf 1126004373065261226) (lf 137447141605384) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 66528037642281) (lf 1126035154961088620) (lf 66528037642281) (lf 66528037642281)) (lf 6346391609265000529936)) (node (node (lf 117110136316053) (lf 141301337702408) (lf 117110136316053) (lf 117110136316053)) (node (lf 179225630408775) (lf 81370839941134) (lf 179225630408775) (lf 179225630408775)) (lf 2023543) (lf 7527055291976643887128)) (node (node (lf 12080971941) (lf 141298653528106) (lf 12080971941) (lf 12080971941)) (node (lf 12544200349672429731860) (lf 8781559987581718446100) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2105585) (lf 9372026939125384740892)) (node (node (lf 11879702697) (lf 141304022384748) (lf 11879702697) (lf 11879702697)) (node (lf 6241869853) (lf 115454224416818) (lf 6241869853) (lf 6241869853)) (lf 3211591) (lf 8043744278822639026216))) (node (node (node (lf 24740957921293) (lf 9298276008120105762874) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685058221) (lf 666609714020384780) (lf 12685058221) (lf 12685058221)) (lf 8389501005) (lf 9372080975723843518480)) (node (node (lf 1252047979033116690) (lf 88520082161676) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 128657491853515) (lf 7248166926) (lf 128657491853515) (lf 128657491853515)) (lf 113643749955257345633878072) (lf 8043600154838469885976)) (node (node (lf 11879653541) (lf 141303619682354) (lf 11879653541) (lf 11879653541)) (node (lf 5973401683) (lf 765702103854563364) (lf 5973401683) (lf 5973401683)) (lf 3383707) (lf 7895990176750040891422)) (node (node (lf 64324987297813) (lf 81365202747400) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376087639) (lf 134148204101682) (lf 6376087639) (lf 6376087639)) (lf 3162451) (lf 7896134299634698403884))) (node (node (node (lf 43433863553039) (lf 9150548944137946316878) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325179) (lf 7748398199865981878284) (lf 17114325179) (lf 17114325179)) (lf 8855513644349823500462) (lf 7526983234382605828120)) (node (node (lf 14631256220) (lf 17247830030) (lf 14631256220) (lf 14631256220)) (node (lf 61028197523471) (lf 130849266532366) (lf 61028197523471) (lf 61028197523471)) (lf 9372081034555501134042) (lf 7600977376260437671960)) (node (node (lf 24741897609229) (lf 137449758998598) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901719) (lf 9076707901557701165092) (lf 8120901719) (lf 8120901719)) (lf 3326231) (lf 6715425583125804515368)) (node (node (lf 4228309043) (lf 1071938082556772360) (lf 4228309043) (lf 4228309043)) (node (lf 1827037) (lf 945866979402203210) (lf 1827037) (lf 1827037)) (lf 3211631) (lf 8855337970971087274030))) (node (node (node (lf 5570207763) (lf 9372063014101892137072) (lf 5570207763) (lf 5570207763)) (node (lf 1548449) (lf 8781596011980690964492) (lf 1548449) (lf 1548449)) (lf 2007157) (lf 7600815246673852039192)) (node (node (lf 10551960982613844549646) (lf 909815645347594260) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14027432137) (lf 7748398204264028389396) (lf 14027432137) (lf 14027432137)) (lf 115457138711704186097745982) (lf 6346391615862070296604)) (node (node (lf 1433647) (lf 1098993768604794962) (lf 1433647) (lf 1433647)) (node (lf 52232909905995) (lf 9076897052742051069988) (lf 52232909905995) (lf 52232909905995)) (lf 3457325) (lf 7822257249148155150376)) (node (node (lf 12416622745) (lf 115454224416776) (lf 12416622745) (lf 12416622745)) (node (lf 1990891) (lf 1098993765584830546) (lf 1990891) (lf 1990891)) (lf 3277179) (lf 8043681235024925491252)))) (node (node (node (node (lf 40133852274697) (lf 7896134307331279798330) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094124061) (lf 1108016358136594440) (lf 4094124061) (lf 4094124061)) (lf 16040943819) (lf 7895918111459421437968)) (node (node (lf 116560313385109) (lf 135250735710216) (lf 116560313385109) (lf 116560313385109)) (node (lf 57729259986953) (lf 945846087204503566) (lf 57729259986953) (lf 57729259986953)) (lf 69826975031351) (lf 8043564126041450856472)) (node (node (lf 15503581353) (lf 1107978977626996778) (lf 15503581353) (lf 15503581353)) (node (lf 121510330785941) (lf 945837292856688660) (lf 121510330785941) (lf 121510330785941)) (lf 3227907) (lf 6715371534432717832222)) (node (node (lf 16174686381) (lf 1157560360539963508) (lf 16174686381) (lf 16174686381)) (node (lf 8389369933) (lf 137447141326898) (lf 8389369933) (lf 8389369933)) (lf 3342663) (lf 9372026945722454507560))) (node (node (node (lf 80999653353768227677749252) (lf 9150512912042392404040) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16980091053) (lf 9076464693983683182604) (lf 16980091053) (lf 16980091053)) (lf 1957999) (lf 6420169582758764707864)) (node (node (lf 101165808427156) (lf 88520618311694) (lf 101165808427156) (lf 101165808427156)) (node (lf 12249124504285802504204) (lf 6979895310) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 2056315) (lf 7379535382582227583000)) (node (node (lf 32438747504683) (lf 111061479538758) (lf 32438747504683) (lf 32438747504683)) (node (lf 7986667603) (lf 945846087204618276) (lf 7986667603) (lf 7986667603)) (lf 3244301) (lf 7600959365160463040542)) (node (node (lf 101716973625493) (lf 111055640576008) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070935) (lf 115455700910150) (lf 14967070935) (lf 14967070935)) (lf 3293523) (lf 9372080991117006307372))) (node (node (node (lf 9961593105864873598986) (lf 9298239990318203011150) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 17114325167) (lf 9076563773175485513740) (lf 17114325167) (lf 17114325167)) (lf 62129856946281) (lf 8043492068447412797464)) (node (node (lf 10478164982626875768844) (lf 141303216979982) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 130855844045002) (lf 130849266565134) (lf 130855844045002) (lf 130855844045002)) (lf 9298289549712696230074) (lf 8855364980474223640600)) (node (node (lf 59926403915789) (lf 141300801011786) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564384981) (lf 9002956954059747770404) (lf 14564384981) (lf 14564384981)) (lf 3473693) (lf 7896017203845363302440)) (node (node (lf 16577454263) (lf 909817289648668680) (lf 16577454263) (lf 16577454263)) (node (lf 1826977) (lf 1098989367538286666) (lf 1826977) (lf 1826977)) (lf 3408241) (lf 8855364992568851546158))) (node (node (node (lf 1220629) (lf 10805583886) (lf 1220629) (lf 1220629)) (node (lf 2105529) (lf 1125976880844701708) (lf 2105529) (lf 2105529)) (lf 66528305913909) (lf 8855193843688383250456)) (node (node (lf 270367) (lf 141297177165844) (lf 270367) (lf 270367)) (node (lf 14027399313) (lf 81368558485524) (lf 14027399313) (lf 14027399313)) (lf 140204310388927) (lf 7600815248872875294748)) (node (node (lf 16040468655) (lf 1157562557281550418) (lf 16040468655) (lf 16040468655)) (node (lf 14832853203) (lf 93465468092458) (lf 14832853203) (lf 14832853203)) (lf 3309875) (lf 7527172394363048755240)) (node (node (lf 16711622809) (lf 134148203790344) (lf 16711622809) (lf 16711622809)) (node (lf 860197) (lf 130849266565224) (lf 860197) (lf 860197)) (lf 3391869) (lf 7896107283534492270646))))) (node (node (node (node (node (lf 141838208024580) (lf 9150512902146787754038) (lf 141838208024580) (lf 141838208024580)) (node (lf 12685107371) (lf 1071967769371164680) (lf 12685107371) (lf 12685107371)) (node (lf 1958119) (lf 1108019656671527016) (lf 1958119) (lf 1958119)) (lf 6346364587667236257808)) (node (node (lf 46732801155093) (lf 93469293232136) (lf 46732801155093) (lf 46732801155093)) (node (lf 14295867593) (lf 9076897039547911536652) (lf 14295867593) (lf 14295867593)) (lf 139104933028021) (lf 7379472332187444281368)) (node (node (lf 1319069) (lf 93469293297706) (lf 1319069) (lf 1319069)) (node (lf 1522266157846519826) (lf 81370840350740) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 1056895) (lf 7379517370382741323804)) (node (node (lf 3288719405) (lf 135250735710312) (lf 3288719405) (lf 3288719405)) (node (lf 138003407855819) (lf 909820590465564714) (lf 138003407855819) (lf 138003407855819)) (lf 3506491) (lf 9150485872852442087464))) (node (node (node (lf 1006739467) (lf 8855401027962940342330) (lf 1006739467) (lf 1006739467)) (node (lf 4094009373) (lf 76970511679500) (lf 4094009373) (lf 4094009373)) (lf 1126030764498567338) (lf 7896026197850478526480)) (node (node (lf 3691241497) (lf 738667313360044044) (lf 3691241497) (lf 3691241497)) (node (lf 1486237360156401674) (lf 909820588183601166) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 9372063017957968232630) (lf 7600869289869380583448)) (node (node (lf 15503646895) (lf 111061479538738) (lf 15503646895) (lf 15503646895)) (node (lf 14564368533) (lf 9076870022348193775636) (lf 14564368533) (lf 14564368533)) (lf 3326211) (lf 7895963155152276619294)) (node (node (lf 1378133375302656018) (lf 76969169485832) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 14832853149) (lf 115455969345586) (lf 14832853149) (lf 14832853149)) (lf 3244363) (lf 9371765739143089799212))) (node (node (node (lf 94568470151309) (lf 9372062992111659581512) (lf 94568470151309) (lf 94568470151309)) (node (lf 8523341883) (lf 7748371178268217606156) (lf 8523341883) (lf 8523341883)) (lf 1648379043718479918) (lf 6198817661073102192664)) (node (node (lf 12550660253) (lf 10805100558) (lf 12550660253) (lf 12550660253)) (node (lf 14832738445) (lf 111057922768910) (lf 14832738445) (lf 14832738445)) (lf 1702429936701104186) (lf 7822320290746845429784)) (node (node (lf 129204361732267) (lf 10805411910) (lf 129204361732267) (lf 129204361732267)) (node (lf 122060287959250) (lf 1125990074983792676) (lf 122060287959250) (lf 122060287959250)) (lf 3457297) (lf 7600833269868454576168)) (node (node (lf 134702322458773) (lf 135247849177096) (lf 134702322458773) (lf 134702322458773)) (node (lf 17114587351) (lf 134148204068934) (lf 17114587351) (lf 17114587351)) (lf 3473755) (lf 7896044228741662457902))) (node (node (node (lf 82209907429036952849072140) (lf 9371927891819419615318) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564861) (lf 1098955282677547020) (lf 1564861) (lf 1564861)) (lf 16577896691) (lf 6346436649659320827928)) (node (node (lf 14832345237) (lf 141304022384654) (lf 14832345237) (lf 14832345237)) (node (lf 7583965257) (lf 7453223277486374420500) (lf 7583965257) (lf 7583965257)) (lf 9445872513900345000124) (lf 8043744270026546003992)) (node (node (lf 95119232770189) (lf 1098989370558283850) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711885013) (lf 1098968476817358884) (lf 16711885013) (lf 16711885013)) (lf 3522857) (lf 7822239234749645635624)) (node (node (lf 8120639541) (lf 1125990074983677960) (lf 8120639541) (lf 8120639541)) (node (lf 2105561) (lf 9076870052035007725642) (lf 2105561) (lf 2105561)) (lf 3375481) (lf 9298239972726016966702)))) (node (node (node (node (lf 1409392645) (lf 9372080996614564446262) (lf 1409392645) (lf 1409392645)) (node (lf 138001528610987) (lf 7248609288) (lf 138001528610987) (lf 138001528610987)) (node (lf 7584161833) (lf 1126030756914511980) (lf 7584161833) (lf 7584161833)) (lf 5829873768000938803216)) (node (node (lf 83418980840614172431630340) (lf 115454224113672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1736908) (lf 81368558239758) (lf 1736908) (lf 1736908)) (lf 1117027414004367540) (lf 6715398552731947221016)) (node (node (lf 3557138469) (lf 909820594022334506) (lf 3557138469) (lf 3557138469)) (node (lf 133055538446547) (lf 1125981278890934292) (lf 133055538446547) (lf 133055538446547)) (lf 2105599) (lf 9371846795140289593372)) (node (node (lf 7583703081) (lf 141303619682412) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956933029675210) (lf 1098971775352242218) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440961) (lf 8855364989270316662824))) (node (node (node (lf 5033287691) (lf 9371927876426256826426) (lf 5033287691) (lf 5033287691)) (node (lf 12685107373) (lf 76973061816332) (lf 12685107373) (lf 12685107373)) (lf 68727060930637) (lf 7896125277042280857616)) (node (node (lf 1252030385236410386) (lf 945844441829752844) (lf 1252030385236410386) (lf 1252030385236410386)) (node (lf 129207314784459) (lf 111055640870926) (lf 129207314784459) (lf 129207314784459)) (lf 66528440393833) (lf 7600878297068635340824)) (node (node (lf 1384489) (lf 17247830066) (lf 1384489) (lf 1384489)) (node (lf 16443416725) (lf 7453250307880231714852) (lf 16443416725) (lf 16443416725)) (lf 3482023) (lf 7600833264370896437278)) (node (node (lf 29140480991253) (lf 1071933684510195720) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353229) (lf 7248609330) (lf 16980353229) (lf 16980353229)) (lf 3391821) (lf 7896107278036934131756))) (node (node (node (lf 918828892453732493) (lf 9372081008709192351820) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819325111) (lf 9076536751577721241612) (lf 12819325111) (lf 12819325111)) (lf 140203773255855) (lf 6715326495137909162008)) (node (node (lf 12483543196) (lf 115459526115342) (lf 12483543196) (lf 12483543196)) (node (lf 43435743043599) (lf 1071972167417741326) (lf 43435743043599) (lf 43435743043599)) (lf 140204578857179) (lf 9150485864056349065240)) (node (node (lf 128655344107691) (lf 134151224066118) (lf 128655344107691) (lf 128655344107691)) (node (lf 1777753) (lf 909817291662245924) (lf 1777753) (lf 1777753)) (lf 3227927) (lf 7895990182247599030312)) (node (node (lf 9002857885867424645268) (lf 945837291111350280) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17114587295) (lf 134148204101702) (lf 17114587295) (lf 17114587295)) (lf 3440993) (lf 9371783754641110941742))) (node (node (node (lf 936845490254913676) (lf 9150666044325327929434) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 2105535) (lf 909804097791148044) (lf 2105535) (lf 2105535)) (lf 16577880275) (lf 6862945483724127797272)) (node (node (lf 1302559) (lf 1157518572655034388) (lf 1302559) (lf 1302559)) (node (lf 14027448521) (lf 9076536755975767752724) (lf 14027448521) (lf 14027448521)) (lf 69827243729007) (lf 9372062965723380514840)) (node (node (lf 846773498580123812) (lf 141301337882706) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16711884953) (lf 1098968476817391652) (lf 16711884953) (lf 16711884953)) (lf 3309867) (lf 9371765736944066543656)) (node (node (lf 12416639129) (lf 115454224252936) (lf 12416639129) (lf 12416639129)) (node (lf 9445732885817342951584) (lf 1108000964973756498) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3187075) (lf 9371765743541136310324)))) (node (node (node (node (lf 22541129293829) (lf 9150485882748046737466) (lf 22541129293829) (lf 22541129293829)) (node (lf 1548349) (lf 134148204101640) (lf 1548349) (lf 1548349)) (node (lf 62129453998121) (lf 9224480053213180903534) (lf 62129453998121) (lf 62129453998121)) (lf 7379409277394614468624)) (node (node (lf 117110136348821) (lf 17247830024) (lf 117110136348821) (lf 117110136348821)) (node (lf 179226167279687) (lf 1071938082556772366) (lf 179226167279687) (lf 179226167279687)) (lf 69827109511255) (lf 7600842268271616311320)) (node (node (lf 12081004709) (lf 141298653560874) (lf 12081004709) (lf 12081004709)) (node (lf 12544308438262711230484) (lf 9076707892761608142868) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3162371) (lf 6346436652957855711262)) (node (node (lf 16174686383) (lf 1157559260625666158) (lf 16174686383) (lf 16174686383)) (node (lf 6241820749) (lf 6979895346) (lf 6241820749) (lf 6241820749)) (lf 3227975) (lf 8855401018067335692328))) (node (node (node (lf 42333143965709) (lf 9372062984415078187066) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685058205) (lf 7748299120674179547148) (lf 12685058205) (lf 12685058205)) (lf 8389500973) (lf 5829873772398985314328)) (node (node (lf 1677893641) (lf 141296640294924) (lf 1677893641) (lf 1677893641)) (node (lf 128657491869899) (lf 130849266089998) (lf 128657491869899) (lf 128657491869899)) (lf 1153058410315284696) (lf 9150404799263056248856)) (node (node (lf 12416524453) (lf 135250735710258) (lf 12416524453) (lf 12416524453)) (node (lf 6376054867) (lf 9002776810074652622884) (lf 6376054867) (lf 6376054867)) (lf 3211529) (lf 6715425577628246376478)) (node (node (lf 93089501971846011145191444) (lf 90162369511432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8523604059) (lf 135247849947186) (lf 8523604059) (lf 8523604059)) (lf 3195219) (lf 8855364991469339918380))) (node (node (node (lf 43433863667727) (lf 9298122896727891165262) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292335) (lf 765688909446594572) (lf 12819292335) (lf 12819292335)) (lf 9372026984762365821102) (lf 7600770210677578252312)) (node (node (lf 14631256222) (lf 10805411854) (lf 14631256222) (lf 14631256222)) (node (lf 131406606491851) (lf 134148204068878) (lf 131406606491851) (lf 131406606491851)) (lf 9372081034555501134010) (lf 7822347312344609701912)) (node (node (lf 59926403964965) (lf 141304022384710) (lf 59926403964965) (lf 59926403964965)) (node (lf 8120901717) (lf 9224281854147646013476) (lf 8120901717) (lf 8120901717)) (lf 3375389) (lf 7379508369780556333096)) (node (node (lf 7986405427) (lf 1107966880112607240) (lf 7986405427) (lf 7986405427)) (node (lf 1827033) (lf 8781596046065551425610) (lf 1827033) (lf 1827033)) (lf 3285391) (lf 9150485876150976970798))) (node (node (node (lf 417811) (lf 9372081028500401651824) (lf 417811) (lf 417811)) (node (lf 2105533) (lf 9076743917160580661260) (lf 2105533) (lf 2105533)) (lf 68727597867093) (lf 7822176175558769311768)) (node (node (lf 14966841503) (lf 1157536164841340948) (lf 14966841503) (lf 14966841503)) (node (lf 16174948557) (lf 765693307493105684) (lf 16174948557) (lf 16174948557)) (lf 115457138711701987074490430) (lf 7526983236581629083676)) (node (node (lf 26941189349391) (lf 1157559258746617938) (lf 26941189349391) (lf 26941189349391)) (node (lf 67626341195859) (lf 9224471005331995918372) (lf 67626341195859) (lf 67626341195859)) (lf 3506477) (lf 7896044225443127574568)) (node (node (lf 16711622837) (lf 6979895304) (lf 16711622837) (lf 16711622837)) (node (lf 16242262246) (lf 1108000964973789266) (lf 16242262246) (lf 16242262246)) (lf 3309947) (lf 9372026952319524274228)))) (node (node (node (node (lf 40134926082057) (lf 8855364999165921312826) (lf 40134926082057) (lf 40134926082057)) (node (lf 8389107771) (lf 1126030756914511880) (lf 8389107771) (lf 8389107771)) (lf 16040943787) (lf 7600833256674315042832)) (node (node (lf 116560313417877) (lf 88520081391628) (lf 116560313417877) (lf 116560313417877)) (node (lf 12101532535098593320968) (lf 90166933094414) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1684412239320891446) (lf 9150368770466037219352)) (node (node (lf 1499305) (lf 1157560355573907498) (lf 1499305) (lf 1499305)) (node (lf 16443416787) (lf 8781596016378737475604) (lf 16443416787) (lf 16443416787)) (lf 3252619) (lf 6862945487022662680606)) (node (node (lf 11879653521) (lf 1157562559563251828) (lf 11879653521) (lf 11879653521)) (node (lf 8389369885) (lf 945866977925742642) (lf 8389369885) (lf 8389369885)) (lf 3424585) (lf 9372062974519473537064))) (node (node (node (lf 81000833945388945089052676) (lf 9150539933640156676168) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16980091037) (lf 9224038646573628030988) (lf 16980091037) (lf 16980091037)) (lf 69826572574799) (lf 7379400274593406222360)) (node (node (lf 118757994471572) (lf 90170758299662) (lf 118757994471572) (lf 118757994471572)) (node (lf 14027432139) (lf 7248330766) (lf 14027432139) (lf 14027432139)) (lf 69827377979483) (lf 7600896311467144855576)) (node (node (lf 1342097980676988938) (lf 141300800766022) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 7986733143) (lf 90166933209124) (lf 7986733143) (lf 7986733143)) (lf 3293453) (lf 7600977379558972555294)) (node (node (lf 134702591025317) (lf 115454223958024) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070927) (lf 115455969345606) (lf 14967070927) (lf 14967070927)) (lf 3342675) (lf 7600878309163263246382))) (node (node (node (lf 1187857) (lf 9372026966613175435342) (lf 1187857) (lf 1187857)) (node (lf 17114325151) (lf 909804095509413900) (lf 17114325151) (lf 17114325151)) (lf 111225898279994892218925104) (lf 8855148807692109463576)) (node (node (lf 10478164998020239958036) (lf 134151224066062) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1071978771065200842) (lf 134148204101646) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 9372076526007534436538) (lf 9150512885654113337368)) (node (node (lf 90671650296583557193433100) (lf 111061479817290) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564384969) (lf 9076743930354720194596) (lf 14564384969) (lf 14564384969)) (lf 3490077) (lf 8043591156435308150824)) (node (node (lf 135252682408119) (lf 945846087204503560) (lf 135252682408119) (lf 135252682408119)) (node (lf 1810649) (lf 1126010965705162826) (lf 1810649) (lf 1810649)) (lf 3441009) (lf 9298086850338686091310))) (node (node (node (lf 29139004497941) (lf 141296639508488) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450145) (lf 1098955282677858316) (lf 1450145) (lf 1450145)) (lf 68727329169461) (lf 9150341748868272947224)) (node (node (lf 270365) (lf 90170758578212) (lf 270365) (lf 270365)) (node (lf 1728595) (lf 945837291111596052) (lf 1728595) (lf 1728595)) (lf 140204310257855) (lf 7379472334386467536924)) (node (node (lf 12819226795) (lf 17247862888) (lf 12819226795) (lf 12819226795)) (node (lf 14832853195) (lf 93465736527914) (lf 14832853195) (lf 14832853195)) (lf 3326259) (lf 7600959370658021179432)) (node (node (lf 1531963) (lf 137447141326856) (lf 1531963) (lf 1531963)) (node (lf 958573) (lf 134148204101736) (lf 958573) (lf 958573)) (lf 3416479) (lf 8043681236124437119030))))))
set_option maxRecDepth 524288 in
private def p18270 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9940f2875f02720444023836b0976071c51a475f8dbe015434f46ff8956097c12d825904a6057c00c801500c6040c0058009001a1bfc382875b879a1d6a382c7050da51d6e64e836505de035416d870d85560a3a385c2db05c2107422946ff820632343488c891916170e0f18c748957057c0828019002a005c03180650206017c005800d01f20f541eb83d907b60f0c1e483cd079e170c06386ff046e0a1425586710d0619ec33c86750a0e0c5402a86770cd2025c0c9868b8aee03b2255c2370d15129e25383f309551bfe08186ff0cd61a0c33a866f0a0e015412186690e0f049433646ff8e16040c15086c502321bfa2e1c10501f20f3c1e483c307b60f541d9815f002a005c0328103001600242e187070c721a0c33d86790a0e0e5418a80dd0cee155c2ac85350a5617142e683d3066a0d541bd867f097a131425f84890cde1a0411684e68e17141c15086d28e0f005400c815f0b861c1c082870b01f114c608186a11912323406d824b03a614c2383c10501f20f341ed83d907ae08b4345c285032a0a8436246858d0a015434545c3820a03e41e783c907860ecc0af8015002e0194081800b0012003438386ef0b8619ac31c867f0cf619e4111870c8ddf141c28586ee8e1f08040d4470d872a036c1aa83008b870034004800b00be057c08280f907b6170c385c3c301a91c1e08280f9079e0f241e183db07aa0ecc08187070cd618e4341867b0cf2088c06d8507072a155c2ac83150a6a14ac33b85c50b9a0cd41bd84bd098a12fc33786810466121624284e68e0f041407c83c307b6017c2e180d48e0b141c37fc6ab0d4a090c35e45c3820a15d40cc822f050915d60238c8082bf04140778019002e018c032810300160024006815f03c209a40fa81f903de07f407c83d707b20f0c1e483cf017e170c2ba80c701261bfc38282430ed61da418a87668e0b1ddc3bc83150ee91bfe3af875b062a1d722bac0170b86006400a80630206002c00480d503fe0a843ab86fb044615d406d45c38a0e142c3cf45758016003400185590ab614ac296858d0b0609942ba81b703aa02bc0d4854d987215322bac76104961d522aec0dd06030f4c2ac85ff0b99057e08280bd18c20d3c1eb83df07ce0da41b6836f06c603e4120825304b2096c12f815f019202442ae85750602141c28588468603170c1c883010fe632143fe45c38fea32143ff4575907e1fc43fd850b1909157640b850b1022204c40a831587220c020afc24102be1dc43c387630df6087428581e504c714c406d415f813e09ac12082630e0a1c1c387870d0e16141c0f2813902221bfc10d813d04ca057c2c685ff0ae5098e135826704c6036c2ac855b0aba14ac296852f0b9a170c2ba81390222071c3d4839b062a0c5c3e987ad02be04f427587d708ee1f623d6c7af0f5a1ec23e9c813102e1eb628583348f531eb440887d3027a057a131c26704c6087411388111026205c3d4839b067e044423a81ca86030ed41804577850e012a121c2431909076628581bb0b0214ac2c685e904ca076425843518aee1952180c35106020f4c18a85c18b9a17fc2e04ca184a21944120825704ba193c3328c9f8a0e321264ec2ef054115de1cb84330aed326e1eb82da993308ec08b81388b670e7421d857782c20af42bb85d30b65325e1328c5b192b162c649c6030c01324611281e7190f11e464346c58d2601543624c8f893212743744c858432078c0d18265190a06da350c6a100aa1b8a646c68f00aa1aba645c68d00aa1a9a644c63d00aa190a643c1bb04ca32162c085ff0b190cfe28583170b8214ac2e685e907a60cfc2584c8385f61192640c099022e28c263ac22318e931fe0848c6107ce0a1263ec111027131ee23683f698f3108c1fb4c77822208d40e54c758346090c071c0e3036d31ce11a8199050931c608480bc8d231afc02a86908e3f1c7c0fc86508a63157c13285310b2124263408c630f11241e4848907050931be0de8c6d826e0452477c09911de027a635c73318c6192a2dbc5b70a9915b62eb856c98d30ae415348ef86d23182476c8ed11de0a12615c001054a30ac0a04c678836101c1fb4c65880e04b2631c10906da030a630c10901851506000805d054a15042f885a498bf169c2dc4c5d884a0fda19bc5e30a850cd619b833507a5146e20283f689ef165428d85a505490eee28383bb09ed316e28384f698b30c8418645f38b72178c2f94c5782ce011a1e8c1c7022d038e2c085830a5614b42c6855b04ca0f4407145518bae1542035c3eb05060a04021806a8b3717242cd4c5585420a32434c3ff130915c628a851310d114a629485708a4b15bc291c0070a4a148a611cc230529314e2f8854098a3165428d85a50551313e1838c4d98960a62434c417083221a2625c5950b6f17c42db45a78bc6169a624c4af130517be161828e8a9317bc2a44c4787f6260a622c47908ee310e0d38c3b060916f62e485bc9883175c2dd4c3f87f2261261ec307035230ee2de85c90af930e62f88578986f0fe446a453b8bde14ea61ac5d70af530ce00385a70bc614723f5c49d0fd530c601882a6985f126c4304c2d87f6263a615c56f0b5317242d44c2987fe246a613c2a9184b0a64611cc1f0b4930862b78142983f17c42ca456b8bc615aa60ec3470945306e28a850f0302114a60cc4090949) (ReplayFast.packedGroup 6 0x18e402880f100a619a433a81b704c6087411182270cde19ac33381eb03ee05143368185015a113c33c835f078a139c1a541b785de09f413c85070a1a1a0c33e844f08c5036e13e827b03c2040c0fa81ef03fa036c07880530aae1d643c8839b0df9036e379871b0e561c74111850b01b615642ad852b0a5a16342c1826503aa06da0dcc0dd03c2031c00a80630016002400681f303da07e40fd81b904920edc09b8a30876f07e40f681f304fa09ec081805f008e15740a283b701a5157613c8271026e05ba124c1030272157402882490c6e19341cd86608abb192c31e868d0d3e12c6078839b8446142c131437f80aa014c32541b981ba07e40f9809881bb031c00c8015002e0194081800b001203740dc86710e421bec63080f3069e0da41b787810f0e0e6c285855c837303740638015002e017c0058009001a318c323805100a619a433a81b90962228c51888a1022a044c1bf82350326034c2d6c251050912c663186470cea0bbc02484b104da09bc128825701a619b41df83a3015a0fbc1af86788b0b11a41fb44b1808e064c02484b1019d06e663181b88aeb064c0b841b981360d9432380d1024a0efc3368321015a0d1c33c40dd818e006400a80dd037212ae329805102361a4a0dcc0c7037209b413784ab0aaf0dfc06844ab818e06e406e8019002a12ac10145418b2a0a5a27ac3bf07dd06e600a8019018e03740dc811b0407080c1204485833213d20dcc4850372031c02f800b001200342a08199008e04d4518454189ea011c45188a1050a08b41bf80d289eb044411a83b2890b06e406e80c70032005402f809b090a13d40678195001208b41978541050a22dc1ff88ba8a8322d41ff88b88a63145464144f58406090404d84d385de0d941504485850e0122144c3bf05de0aac14443b789a60edc02984f505de121227ac6430d4e1afc2e186ae89a718dc32786510b861932232c51508c912161df848482bf0aac0af4485890a057a258c2b902a6002c00681ff045e0ecc62b88ed185612c414282c311ed12c616188f4840701540298c6a83730374063801500c6002c00481b9040612ae12880ce840709bc13680d1019e0954101837f85de0efc16d837f090b1c341b283ee8407080c28386a083730374063801500c6002c004800d023606e21dbc3a107460a3a0dcc09900be03440678575045e06641d981b91146228414243b391d623a414241b980be012419a822f18ae06e219ac2f5077e0aac16d41b982063224645822301b6156c29685830372085426986a10a0e047c29841b9836e06e40f384750ebe144c1b584ba8483195c0288696840709040818c891916080c11180db06d615643af852b03ce1634132428983060b7a123c0ad0d5d080e137824102063224645822301b61564295858d04ca078c0f38c8d0ebe077425c415f85de0b6a09cc64f00a21a3a071c36d05190376630836d06d20a32064c0c900aa014c39940c98e7a01443e840c78032005400b806300ca040c0058009001a04140af80c903c209a407c83b307860f241e683cf01ba031c07186710d0619ec33c866f0a0e091c262813903e207ac33f866b092e0864279813d992a099209cc6830a0e19e418a8677098a091c336849d048613cc335860103ee14d433f85cb06aa0a1c1e983930ce5038e0f981ed03f61bbc08d810319163234121869081bb041413480f9079e0f241e183d5076609f4138810301c618e4341867b0cf2141c1ca831501ba19dc2ab85590a6a14ac2e285cd07a60cd41aa837b0cfe12f425f84850d01038e082826901f20f3c1e681e103e607b40fd86ef0236040c3508c8919163234111824b0a62038a064c15f0032005400b84ab04b2096c06486710cd2015433a83cd05de319417040c9827212ac12f825b04b2094c137826b0482057c0828019002a018c032810300160024006813d079a032410186d30d7a1a4c35587050d96141c26283b7051213d41f7834f0a821b3c24c81e509e6180429a858b0bce0994258821b08ea31dc343454186ce0d8436383150d9113d61db850705e20bb436686c308820e4c27a86010a6a16b415e843318fa1a1a144c3ad07620a22101c2ef05b60b8420e812308ca114a09ec4ab01ee00540af84ab04b60034005810300c6094c3488259191a097c35085070486322c00c86c5027209bc077805f00120324101835f06d60d9464784a709020ae42c280e5008a1a140a585ef15f62c3458b813d059e15022c2c36506be1a445278111061229a4342814b14ee297419d813d0d35080e3508c8d00be080c150875f09ce0bd424c848089cf129c20484a508de0d1a240c48115de28f4088804a8903025c1474203897612e42448481081212b41868346827312ac12f825b04b2094c137824102be041400c8015002e018c081800b001204e433886390d0619bc33686690a0e087402a80db0cea155c2ac83cd05de14d429585850b1a09940f281d30cfe080c1b584c509820fbc33d83a50d0104e6255825f04b2094c13782670482057c00c801500c6040c00580090dfe139c3ad825f04b60964129826f04d6090409c44e78c7e1b4c35e86ab0a0e087406d85570ab214d429585850b1a09940f281d30d9e080c25e84c509821b2c3688487074a139a09cc10300be323436286a10d223224283821d01b614c42ac852b0b1a)) (q (ReplayFast.packedGroup 6 0x19ca05ec2ef04fa041c1d6836507de0f140f240b1823607b4048837f027209040588051015a1a4c34d835f193902c6048837f048207b409c81fb03e609f408186530c9a198428582430e3e02c432c80bd06be196c18a80cb0cb902f6177821d04c6196c18a865c81630dfc2698240812309f413c827103c2041c08181f503f207bc0fe8091017a03cc02980dd0eae1d8c3c380ad0a161e0c12183630ee202fc049878106ae11f40ec822101621d1206ec1fd03de07e40fa827d03c2041c1b680bf01260374177826301e205f43ae87990f261e54285835708fa0e4418b40f1815a1dac3aa87670eda0e441ab847d067d037613c827103c21e443ac87650f16142c1ab847d048607643b9822101621d1a05ec1fd03de07e40fa827904e2078408387210e361c74395836d0a1602fc12180930e3e1c941ab847d03b2088438b80b1828a039408a816c8123024439080510e950246048810702060db405f8093016201443a480ad02fa1d3a058c2ef04c61cac392872902fa142c18a87268123024402880530e99024638c80550e45017e06d80c70032005400b806300ca040c02f800b0012003405880910c8e19c402880f101e6014c3348675017a037428285110a26242433f813d043e19da09ec5150cfa025c1438673085e23f206ec13d01ba07241af81e58cf202b438340dd846e0bbc08383ad06ca025c1f780ed078a19e4056866d04ae0a140c98576817b19ac05e85050a22144c4848c910cfd02f6335867105de041c09e80bd0cee07241a783d706be0dac33c867f015a0c540f3847d0cda19ec19f825707320e5c34080dd0ce5072633b82ef04c605f433d83150cf102f63388365017905f61778107078a092a09ec2ef0a0e1434341867d089e065c23140bd8cd619c41778107075a0fbc1e583c50d0619e428380ad0cda095c05e82850326065c333867d044204f433f81e7092e0d54124413d875a041c345832f097502f63388217047608fc33389090b660a1c3394091820e040c05e8c6118c60244049834f07ae0f941f3836f06c61c843ab87810f0e1e0c028805308fa142c0f380ad062a1d2c3bf833f0ec61e141cc839704ae1e243be80dd847e0aac142817d05bd02c606d80c70032005406e84ab001a0024005806500c6005400c80c701b60374083810300be02c411b821b01e203cc029813d069e0f9c1af836b06ca07240ca8247050a09741288257094e079410186b30dd61b0464782230dce0a24240420384ba095c25386ef015a0d4435d86b70512125c24041c980a21a6c056811f027104f602980f301e2040c02f8203027a141428885130392327436f86e10dae087e1ab833483cb1ac405686e4839309bc04b839b114504f60ca8237020e0a1412e825104ae087c37783b7193a1b8c35f86af0dbe12640f281c90dae0d5c11186db074e0ef41f782f505f61b5436e839707a6172c2e685cf0a6a14ac29686010b5e17ac62d813d05790ede11b8107032a0a1412e825104ae087c377824705de098c0e483510d661ba437586c10dca1b9c1ab8c8f04450d4605686b1062a1ad210fc4bb091212e423a8487193a125437086e30d7e1b5c284821e84073274101433588ee0e6418bc3d30b820c5a10dc11b0435088e2838391098a0f4c19a84f2843f087c260839904450cd664985ca8437040c02f8203193a0f5c1f3835f06d60d9432d86610cb2142c18a865d0436047c330865b0c9e126c1db83ba8437196411b8107050a31cc0d086490cbe032c328833504360d421ddc0cb04c10ede1778335090213f417041c9846e041c1d6809701da07240888576873712142bb4263820e12c2125c28f07620fba058c00d0016019403180150032031c06d80dd020602c407880530736092c1a783e706be0dac1b283b7048e04640ca810704c61acc37486e503c6142c23e824303b21b0410b85ac84c7065408380ad0d6e1ac428581e704c611f418a8285067e1ad41cb82890d59091e36c8119048d092e1dd8c9d049512c61d384f484c7079c2858217047e099435c858d08f214ac0ddc5810375092e0ca810702321abc0f184b104c61b7c28582430d7e08c4142851104961b82258c25d04a21b8c64f86be8777327435343b78d5202b408c86a28737014408182030d1a32741a783d706be0dac1b2869b0d3e1a6428581e708fa0c5419f869d072e057c34a424b844a321a124c2650b1616342c785350a5614b430085730bd6316c0b0813d88ba12ca058c00d0016019403180150032031c06d80dd020619341248175032a328408c864f0162098c33040b181b6041c063801500c6040c005800d0006000428581e7048604f4328805d0462150c142851f0a22153c33180b1044a11e41aa81d8827b079c28581070486194411882850a1e144428a86650cc6197c1258499044a10fc09e83ba84c7041c2898c99050909263268103040632741a7835f06d60d9432d86610cb2142c0f3847d062a0cfc32e8397066a1952111c4f309c6180430185fa843b0bbc08383c507de0eb41d8828e83730cbc04e40dd820e02f463180930519036e0638019002a005c03181030016002406e81e101b606e433887210df607d40fe80f10eae0e6c3c341b983c207cc0fc81fb0d4a194c31f84b10d9d036e06e827904d207840638015002e018c081800b001200340dc80db0c8e) (ReplayFast.packedGroup 6 0x264a174c3db07ce0d2c28a850f133626844ab80c706820b9e42c844110a507960f282e70932125c3e042e78a1e144c0f2804309361f8a169c34110b10aae2f885d4853f239c46e88e509de006c144c8d508ba2362131c3f307ce0f6c1a5830e84af2674019897a84972194260886684930ce44954247898a130c09e42438a26143c00d840f08161e7a120c3fb07f200cc4c7423f931a0b344a4422b931608a61fc8994844b102c4bf4223931a08861fc8982843f1e8c21f87a0843b311c4cb421b87d60f6c20382d8842f1114221801a84070fe44b041fd819218aa0fdc5150a1e101c22841ef888e0a942d485d883cb1f0c3f587e083c30bd41d183ee81db041c07641d9828a15d20dbc3d507b20b220c4c35f078a0bbc1f7417d8586012209ec01b0a22143c289887903922124209828307d60f9c140827d00da18d4061817d0de104e623384a2812f0cec4b7406f82ae240a033c5d30abd007e23383f6803b006c289850f106e10543bd401b8272007c00d801d1175006e00f850f0a2a006c38a827707c20a0c07685110a26019c28a850f04ee007c1f0828300361c54076809703c10076287851507d60a04141801f00de18cc09c801d113504e613b801f07c20a0c287851500361c54076851110ee144c43a847708f207ba00ec06111c1006e00f85110a1e145443b851310ea0fac141828104fa09dc137806f18fe18cc376801d012600dc43f80b70036228c3ce8133117611e43fb8139027a22da09cc28104ee06da00ec3eb003e00741f082c8803b1454287813910e20e240e4850f0a2a0a04137827704fa31fc37683eb0506007c037863307ce0f6c422801d112a0d1c0f2888a82730dc406c83db050609bc07c80d0820309f4137840903bd037e07f80de80cf0cbc24940338a26144409c401f803e0fac141828100d9006628a850f07d60064078401f803e143c28a863307d6072442282e90236048c00c801f0a1e1454319851310ea0764376835b020200cc28888770a0a217c08d87e901e201540c488dd1192019c16982cd0a8e233429782c30ba2024c1ce83d2803f07640e4801e83df218c04b87f683d3039404d41e781fe0ee418080e083cb0cec43541d987ce09f463041cf8c0615820ddc07b0a261444287846709461294246833303a206ac0c8c303187606920c7c93104fa09bc0ef8993031b075c0214161929225c419c8992827b1454288850f027a058443b417d803a225a0b0c4330f7904f628a850f0279007e28a85130a1e21d4376879d108a106400f889682bf0854067413d885e10ec3dd4133865e0a3a081c27d04de077a049c5130a1e213428a884b07d60f9c0498413054220e206ec41f1835030610984d68127143c28a884b0a22213c214897e80d30a6c14640438a2a144c288850f0a0a203c405880d0392200417383590826010c3d3818d0862117c2ef852d0b3e0a7c03480330a1e024c35d81c910020fac1418281003a01bc31440698a1e145440581c910020b9c289880d0826144440780430f4e10c4282818d08be177429585730ab203044c784790fde08a404986bb0202078413e827702c204340e7809702fa1c22021c50f0a2a202c289880d039220042098511101e057c28780930d76040428a880b01ba040c019804500861c24314819100d21514295855902f9040e06e850f0a262034288880f020611e43f780930d7607a428a880b03922004209835905ce0a0413b8173021a044414f876f0b46063c09985330acd040e2878513101a024c35d81e90182145440581c91002104c1ac82e70a22203c282898f096a10bc2f688030a5e168414f80dd8a1e024c35d81c91002007403586288127078428785151016144c40681c91002104c1ac8511101e14141408277027a076406e807d012a024c3f78709044a079c25a81030bd205cc295810d037507660f0850f0a262034288880f08f21fbc04a80dc827b143c28a880b0a2620340e48801082614440ec880e820700cc28785151016144c40681c91002104c1ac8511101e141409e8103085e18a402188028183143c28a880b0a22203c289880d03922004209897f085e200c21887a708ea07841ac83e7050609f419781e50066010c02286290e12040c0f480c083cb143c28a880b0a2620340e48801082623ec288880f12fe10c43d383e707c20a0c140827d04ee05cc076870903ca030606086ba83cb043428785151016144c40681c91002104c1ac850503d201fc25a87ef0bda0444297876f0aca063c00f813283c3072414641d98f4e10c44bf416d882a25fa081c5110a1e203c115839f0206144c4068505096a05b42f441c987d60f9c15041b7822205ca0bec5110a1e203c1cf822b01c105b6295855901c101a601980430c52040c034415f900610bc4bf406985d601a209ec22b073e12d427285e90bfe17f209cc46b063e122a079c99f1236080449a40f188b20fc422b40dd87ce0a0c13e80c081b700bc15240c792ae0b344cd40bf80f630f205ec3070163001c2dd85d70a410246100893080cb1444287838b09a9018e1bc830480bf066463e401987b6143c38540178032005400b806300ca040c005800d018e036c02f81e104fa024405886470ce2014402986690cea06dc05e867703920d3c1eb835f06d619e433f80ad062a19b433d81eb0cd611f419f839702be))) (q (q (ReplayFast.packedGroup 6 0x143c1cc897300f623740c78c4f06e20472066c47107ed010e02185130a1e0332124c24906fe0f6c1f3834b01ba0a0c1f583db05b2105c125827d04de077c1a88431008625a401782e7055210cc1cb424b8a1e2164277896911ca00bc125443388ba0d044c944318682239220cc5110a1e215c40e84c110b10dfe21280dd07d60f6c170824285cf145428985a50be2165414a84110513103442d424b86fe0a641b88c50849312f41f383e107b60d141418249084a1062124c2e7050610c41f383db068a03741f5824904960dc417084330a1e006c42c82d5051109261f383db068a03741f581ff05c20adc1b88249086713bc49c897b11ca01ec16a8c4e8493143c42c82d5118a234403d824888630a0c1f383db068a12f41f08419871e0b9c1f580dd07b60b641bf8417831e0b3446644138a42001a174c4e113090a0e06e822284c713bc00d405b80c2016a06ec01d01b9072660f8578824f119c093418d84c6049e1fd83f9131d047610984da82030d0414c401d82460072035c73b00a6189a021c5130a1e0194617804280cb125c24e8806803b00741f583db050209dc1378101080e0b840c28065042a01ac0e4811d122a0a0c174898a80d7101c080801d024e24540bd898280cb01ac1f983f100c904060948407024e10244c483f102a2084c4c581010319103e28e800685f70b0c159412787d60f9c150801d07e201ac1ed83eb080e0b8417d812686ab0fe44a441278a2a049c1aa8419082a20ea1aac5150a26216c20b883c85f7063c121c389056d079614c849f0b3204862eb85e48183175c2fa406b88120b9c140840704de0074035818507ce0f6c204834507d60b841f983f10a22143c060818f056e0dc417d84d7048604841aa821705aa07944a943558a26143c4cc89731232266c4998201017e20b424c882884870f6c1f5801d080e0b841f38409068a0a04137806b030a030414182a104850bee00e840707b60fac17083e708120d14140826f00d60614060840f031d030620484070a2a144c287885310b2215410d89991306126420a880502421e32035c3f307e2144428780c100d50a0e4a282d5130501ae1f8806b02520542066c35510b101ae20482e7025207fc1f383db08120d141f5801d080e0b841f8814d05f6063c15982b700d60334141805500ae187217dc5130a22143c42c885510ae086c4cc893312e6266c24c82fa823b144c08e41278a2a144c09343b7876e247a207c3f307e21444287827704de08541ddc38d09a90e6e4ab839b13410e7628a851110a6215c21887b4853f25144c4833912dd0a0e14183eb05021f6c39a805300da18920c7c39d053e253208ec11d031e1d4c209874a8773145428887dd08621f7a1dbc911067224321cfcc1f0ad10e7616882d5127d0e6e19c897c8733253419c8972853f0b3c4b2401d87e60fc4288850f003a03042048407053d0e5e28a8511003612fc42e439185720a2a131c86912fd090e289824304c50dfe288850f10ae216425f885084971444287824b048e20b425f882a86b730cc154435989de04f41abc4290035090e205840f0485092e288850f049620921a7c3ff12ed047628a851302390bee25f80be85cf0b9c1a7895285cf0d0417d421b8a2a143c17387da818f05540a0401d8436143c1f983f10a22007426a851307ce0f6c1c58101018d0d56402849910a90d3e19e894284c71454131421b880e143c1f983f10a22007426a837109ae07fc1c6838b04350cfe19d830084370f9c1ed834507d60b64289850f11ca237446488c5119a2344166833910aa216424c80be803b101c00e84091232086c49042fb867625ea131c7970ae22102124c4cb0be60c1a0c7c415082e1f5a08ec7e50ea210643ea40c7868e129a00ec26f04fa10240ef80c7080e09dc1378215067e10241f383db05f6063c131834506a20d3c08e835709de00741aa8201049224921abc3e707b60d1428a851312a624e44bd8201067620a43bb8415104d0d3e1f383db068a07941a7895312f60cec3e3418f818e101c13b826f042a0cfc17d84090a2a0f9c1ed8263068a0d440c784ef0882254c49c897b04020cec413418f8812006c22e818e86a306344c442fb88120bea19fc40904fa09bc4cd893b03be10244c5833f06a10d56289850f003621b420a879a86a326844ab851507ce0f6c1a5834103ae20221a7c5150a2208041a884c1069e1f9a1a8c01b069f117449842638712098a17dc99907ce0f6c1a582fa867f11744ca4335842e1454287881f0882208a180c29905d7001c2ca85f10a310b4e2f88540848710343c340c7818e248420389190812086e48a891f09de006c22e8916818f101c063896b12ca102410d895d12d213bc16982eb023a090a175c969127e143c1f383db06960d043f142d392d224fc28783e707b6085c1a582d2818f102406342e9925e08043e241278f1e1e44209877e818f101c10d82e905d60c04093811d018d0c5e2778448818f143c1f383db04ee09bc10a834b018e063417d84ef003a080449282cd05a5031e063893b12ae0f9c1ed834b062b0d040eb880486030f9c1ed827d04de0d2c0ef81e58a26143c0f242e987ce0f6c1a582e905d6144c287827704de085408082fb042e13bc02188610936216217dc94d12660d0410081d70ff106364c1892f09de0632175c98907f2) (ReplayFast.packedGroup 6 0xd66115891f02c224521a2c22b06b22672131cc3f07ce0f6c0198346815f13d42a880ae845311b463c421787160342101c4230426053a0c7c45d12e5024e1a2809282c311741314125840224ba00cc0190086058448a406f86420a3a00cc13b00de054c10183eb07ce05844a282a111aa0b3c00c8175072212e200cc161128a080c46a82cf12fe0fac1f382a10032260c114828a80df0fac1ed812502c20b6c0378113023623544bf8019031e260c0bd83b880df05840378125840600c409d801d0a26143c1f583db02c20b6c10b801903f605d409283f5027e12942b488d5128a262460f82cf0201085e0b0821713050b7e21185448407080c4ae421787d60f6c140826f05be061410b440b81ca0132037c06f12fd0f86072809e868b006c217813c85d3006c09e845d05d10cd61c482b4847f0cd422b422987f20fac140826f030a0f6c16f823f04520ee2144c29b01b508fe15c822909722452114c17b122905861fc816081b70b3c61180da83771174166883a82c330b4101804307f2252448b8033037604e4114893082730074289850f066604e40b04229806625c403d85130a2212ec15c82870932122c1bc8469132906ee1fc803312e208a428a851307ce0f6c49881bb068a0584420840b108508a600e85150a1e0fac1ed8229047e106c16d8450847f10441f583db05b2080c14483f9047d0a2628a8513051108a61f082288a9f059c08941bb803a0fec4c781bb05191536277899687c3103428a85130a220f84208887287c3103400d84bd097e145428983e107b60904208838f10dd092603b82488a9701ec62144b9806212e415245418a8224620ddc3110375151e01882a48a8b084c0a844578f8a145428784570f9d01060138040890f009c243454392f613bc4be4541924213bc48f4457887e1f22227c98b09de262210fc4570b39085e28a850f042e087c3d24217842e145428787b708821ee21cbc44f072d14fe11d81708a7b065c1ce453988e20e2c186453785d60a5229ac2d103df05ec0f745338a4a0502298c33307161402297c1d700ee06a2296c19902e114ae45888af050914a6292813e8a4f0ffc1fc8bc689b70fe45cb41a189b60684145852185ee119228fc3ff07f229ea10ec115022606ac0a981a5043a04fa28ec073146d14661ff83f917d9145e18883048a1b0ffc1fc8ad689b714c40d0819d022510e619e84388973136c2d5443983ae12e20f7c03103de10ac21c8447027e14a42ed450b88e2319a26acc35082512e603884b88467137c26a82330735142611c839a88f30b3c23c4507828208740d3447988f20a52282c3ff16b9126e038849a8a070c7c147450188e20c3a24cc499060d13d6005841289e70b3408044eb8552317c18244e983be04b2075c0d1020e03ac1f744e781620c0a0f7c03103dd10b61fc8b4883df0a940f785ab085a136e294813e89b3136c1fa84d889cb05ec09f4291859a0a42271c37105511186230858689a70a34145835d07520fba262c29b06220a32261c2cf184a0a9225dc28b051e0a6c18882971896025a25cc0b7001602cc2a88412896f148c2be81a4896b0c4404b44b3880e12c620d8584837f06fc63644ab87fe2ec224fc2f900d90dbe1b7809c893b070c08b42c7858e0a3a24dc00b0a45010603080408933317c6184443888615ba24bc23d0735121e0308009081e10640204485845e05c2240c141034e11f60a981ab022d11e6152847785360e42169c2d301f9022e07280d4810b022c0428475834a1534059446385760a921cac2cf0531079e1ca81e6876f010c1db40c383f2030a070c0ff01c111862e98562882b162420a445f8b1215fa22cc5890aa9115e2c48538888b17242a944438b9214fa21dc5e10b6110ce30185c48863175c2a544198bc614f220bc5f10a6d0f4e2e583d284cb164413240078a2e001a20ac527000d03f628c800681eb03f407a41d9845e076200cc01d003101b6085806c81f3041407c439d8a2a1182062c10901890e6e28884ea8733144c25d43978a1e140a1bfc51309710d5628984b686a3143c28042e78a2213a2171c04312190b760d4821d02810a0e1fe840117b1049e0938b4e8497162c13242498352050c10ec56d0af5086e1fd8b6e82db0fe45ad412787fa0fe45a841198552317c183400586720de408c8005189d046619c8379184d040e17183d905b9037623583f6812f01ec181404380860d544a2404381ba0074289850f0086025c23784a5094607441998103084610941418417053216542f885790b4a09044c5892f11aa257401780770552091c0d44103803a010c04b846f07ed025e021801d0a26143c1f383db012e11b460e409787ce0f6c1a3828307b60fac06e82e10086144c28784a70206262c04b88d505aa046420c41038206010a08ec4670439040e00e85130a1e049c251404382060dfc02141038086109412480dd023a0adc1c68103133504761ed80dd07d60b82081c8e705aa092a021c249003a010c11584230199010e08e824907d603741ed82d90a22143c1f38345082e092c211821309b60dc40818043131225a4472802f05ce0aa208cc5150a26215410d8853023205143c6839d02d9092e1f383db068a145428989a113160e6c02188550436214c20a81190f19047612480dd003a266c21180cd01ba266421189330a22)) (q (ReplayFast.packedGroup 6 0x24020413d883604f225fc32f0519063e210818e84df060413740c38212030a25cc425056910a61b38428879f097c1e743a384be0e8a0c4c3af031112be2128150875708f41d582e685df0bbc145449986820a5a24acabd15aa0b345624461857e0a2c17782b288af145c04d445188120fda13ec4dd09b211b413e444f820a041c069444b880a007a220c27f04da101c0c2443f89de128221bc073077110d603b852286d30b440bd84b885230b34146828f05360ae427b82908327064c0b9409583ea0254062c369018910be0bd844688571094159442983ee12241cc432b864a0cac00e441180f602f21f7c2b505da0ada1f5c2d106b50f3e1e7835087b7090c1c482b187ea0c3a119c2c3056107b621082328337093c08b81ed022904961768471024a11c4280819b0619091620e82b6840b0914102846101e90ede1db810b020e0f6c469802702fa22ca1edc3db0216041c0be802707cf0fe445a43db87f2235a1e5c8ab004e231a1e2c27b04ea09fc13683890a550ede1db83bb877600c401788c08777243c01688ca876f042c08383bb1196009c4568c57076d0eee015802f113e042c0838c57117e100446b415f842e057a1dcc1af034d0ede480840112bd0ec603b88f08753033c1d380ec869b0b3c1804349869a0f5c1a443a3879e03e21cbc2c3051505a60b4816b00350e462048c7a85e30cec18142e9829e05440b2816302fe006a09cc1670271088e1788223029a058c2324139829a053c09c82e886d710941b2c25d04aa05421aec36b06ce0a3218bc425055a045c089814f045a0c5a0cbc45108b6065c232435980660f14146835d00390d5e14782b505160d941df83a105de0072021c3bd00850ba60b3854f053e0ba408b434f86f213aa174c22d05d10d1620f814c863b084c06a4317884a09040a6825105d3065400d42e3876203b201fc2b9007d0ab608b81f302250a7e0b3854f03e6045a142c113046a0452140c4a5095a0d841cc427d87960e5a012c0b7004909de1bc8118845f0544117814c84df107c203845a80870d7c021426385a20aa211fc423030215120f6c1ed047d095e0a8823f0299091e20f8181080e091c110824984a603e2110c41f0441091e1e683cf08b50906212814e847f0664117801a845700b420a4225821618c4082861d044a029c035827b04da077a112c10b020a042436c860d00a6196a111c2f1089614f2110c18102a107ee05a829903c311642ce419b86ba0f1400e418f870e0ad20c6c36106fd062611e82e6827b11b428d4139829a09440a7412587460ea418640f3809a01240cd806c81d70c74049c09f013607d463040198032134a048c01901d5010e00c81e0806700640c4401d80320fba00dc2850033006c00c84690319006600c801b0842144428783ba80370a0413e827704de08ac04983f50086006c0fd82cb003a091c04882e30066247c2378907122201ec62780430122024c019891f08de244419d82e28067006c04983f503f6010c04882e30456007412382cb092a00cc48883b7189e01ec079403381260244021803308d630a2048c01d0456080412b8033845600740218091122d007609283f9006600744a240338086245200ec125186e049404983f50a2a143c00e801b08a605d40fd82cb005a050c2b48c1f05320ffc1fc898508ce00cc14f412581260fd428a850f003a006c229817503f60b2c02189171292236401681430ad2307c14c897f04820fec09c898e81e7010c140827d04ee09bc483401b84ee09bc021821501e604f400d822b0a26143c214891712620804110411d86e20b2c15b40f38456010c28a85130a2209dc137821501e6245c4988201023a20cc1128834823b010c07989170456024c0c789310402049403d8467131e047413b826f042a14542898281097e31144188441030a1f2a079c04304ee09bc10a822b044603cc26080190a2a0a0413b8437086a1eac40c82c302e1088e21480f38126063c021822308ce0ffc0794223823a09dc1378043042a14542888281106611040c287cc823b024c08e818f844608ac27782ad13250496049822b031e08fc235846f049204944c684ef132509262a6899c824b063c0218093047e11bc2a0822b0492080413b826f042a1454289851109c220d4419812518922662124c249126508fe0c7809312e2098c11f418f812608ac09e818f08ce11bc4bb84e112e1063e049822b031e25fc4c1896f08d60ba20c7c27704de010c10a801b012608ac289850f031e11ac18b89171262263c4c98201095e20da18bc13d003611742708996831f063c4b842ad87f2113a131c467069d095e1fc892e849313bc49c423f8a8625ca049c019003a317400c801d0126058620e83f681270584049898d122e08ac140827704de24c410a8201030a08fa110c225106d0586049898d122e24c40b0817b11b1058604989170596058401688d882c3024c48b822b04020074289850f028615a41558317132612940e88248812700741fb8093003210741104093803a0fdc115809302c212fc1ab4161827a08ac049824700321454288827704de0854419843f10420ab4215881a824b1174227409387fe09dc13782150456007428985110a1e098c25183450916123418881ab06b2024c49c82010a96095a049c16109de024c00c801d0a1e0fdc1578125105d) (ReplayFast.packedGroup 6 0x1c41d8407f87d20f741a3807e814f0ecc467808180f202f203fc3dd07c60e3c22781ff020a041c13a826d02121b9c3a18713014e08542ee80bf016e01fc04085d4817f23e405f88f087670ecc2eb85db020e042c0be85dc8bb7041c08585d704fe176c13a816f008d177611285ae8767176c1d988850026220a1d9c5db04f609d413f826d001a002c1d945db8bae041c085817d18ae0e722ebc3e70bae176a1f3c3e71165176e00780091105175e08481070132026c18881ab044a00240828297019e0dc40ff85d59122152c44445d3862208ea27bc1b309ed02362608431011917460aa8486807700ec30345cf8216041c08480350c7600e430245cb8b9e172a01ac1070212190408581090d1200d430445cf8216041408385cf0dee00d430c45cf82160414083803b0072183a2e6c33b0179172e0858105020e1cb437a80370c29172608581070c5a1ecc01a87108b8b041c084863b006e1a222e0c369128114f62918c2089c706cc00f897489ab0a9c231c105020e11061b880d08777041408380ce80b7016c207434583020d121b4c105020e0da21cec015008d0da61c480d0862b00ac23140238b82008a16ec37101790b663098621007618ba14bc105020e0342112c10702120c8404d41bb859a0a920afc4d5034d015e08581070c3e00ec308401580ae0054066c13d02bd015e13f826d07da06140a983e9054203340dd828b057208941b48056844b22342e4893c80af252c44c8057130106ee13f826d030a221c4858057122503361f6827f073a0fa415083dd05b2232c44088d311b6235c463829d037501ae49388f50366259a00bc33b068225e200ac26d04f6077c0af815307d20f741f6827f05b60d2c2718175030a110420d80cd05ba0eec00a89271112230c49b8929059e0d0403c8225002e0c0200ac3bb02a6005444e891d11c625e409f833b044a15bc00b8434802b01dc08581050212075c1a08315052e1acc313806b01fa005444042dd87d20f741a5826d04f6077c1dd810b020a248c4638951121624f44a0807703ae0cf403582dc89c70f741f682db02be09fc2e284e3080e106c29e45c587d20fb415083dd069609b413d81df0b8a220446188e311a6075c1a0829d0ff917162e282cf111a172602b895a8b8b0f741f682db07d20d2c2e2826d04f6077c02b892d062a261a2e2c26d04f6077c44483151139138e1ee83ed05b609b413d81df1246231c4a8890b129616c40eb817b0f7d0a5e60f84e311020a5c14e88d289c70e5414b888d053a256a02bc3e907ba0fb414e82db0542015a16ec2dd027e07fc2b7844f0b52138a2e1c00b0b83105c07e45b18b8224f42d8894a8b830b3c16a89628b6702a4180415f82be16ca2ddc50307f6237a2dbc97507f625b22d9c3dd04ea0f8c1368215071e113a0afc105020e09d4136815e8b630b3416888c68b5f0f74082810707c603440678213071d07f619d841080af042c08280568193113c13a826d0429015e06481fd0c46015c30b41fd821604140fe4327864e0cb400e454180e615021b3c35d06fd07860f08296831b0dfc0c68367061514fe09683f102a10eb607682e3075a0a3a287c1990a7d0bc617884c50a35140611b80ec81eb093407a41eb83d6143a087c10f034d13de27b85008b5b108c26f45a588120d222d1c42505d11686212814c829f053c067446588ca03c22cfc13502c6044a2cac46b061912660d28579183e1262179c04905e603ca047c0b70016023a2c8c46b063e0c2a2c7c29d0a6d16362c6828c86df0dbc24742b7842a094c068404380860b0401982b68b1b0a3c021830c80b70cdc02d458b838e04522c4c0e50099063e2ce85bf031d156e017855a816301ec058402580160092092c4210249158e0398562845f107c117458781ca033a2c1c1f50395116e1b880d688a7116c111c22308a516060cc823d02e115fe16585448ac310842b0454d8842153208ec415060216fc08e4229881208a22bdc115022e04dc0b4451386f20b34289444b883a112a228c46708a101b60cf806c8323075c19e81908aef1234637801a816702dc0594573805228a22b3c51103990fae1bc802f07d512761b88566891b059424e43ab891e0eac2464571841a052a2b6c165038a045a2b3c2b90971159611681cc8ac706cc0d24561871a0ad22afc38d17a515760bd8528887f075c21f41f183e20e622adc2cf184d15661eb80f885d70bac28d42a598460a922abc15b028107b616081ec836b06d45da423b8a36312c178414f8476053a2aac31305e1016662980588aa70d040eb81fa8a9b0e3415b4545989a0c0a2a1c339052d15060d9808e804302dc010453d88ca1152295c33b189a0bc2058c0b105e1146e19d829685330ce414c449f87aa0f7c1a3404d808e127c0264517846a05ba0fbc1f707310d8e0fa836318c1144611b82350a2209cc11b823500da011a28ac0790a270cec6274511809a0be4023450f849e006a280c7ed0e6e02a435144f789ee1ce405386a889ef02b4055864c89eb096c07c44ef82ea04b21c3c1d1025908be0c0822e860f16dc05942f180f20bc20c7c299023b04741834125870e063c09282b689d716ac15344dd89da132a269c37109870ae415a4479805e11e21a6c02f06990216039808486af0d5c15944c180e213d2177c02f09850bb617682ee8083)))) (q (q (q (ReplayFast.packedGroup 6 0x139416a839f052906d60ed81dd00ad06c608b82ad032a041a0d7cc6f091a02420cdc0d1049203520c5c53116ad061e1398279039505e61c6831c82d30e342b084f903d905661908538829f04041a08599024210fa09cc079067d049612e8350823b0f041c7410b8a8e00c4619410988de0d0c1874107845a094400d40c180f630d462080c1034e0c1423f84c881370d8c04d4105884a153416f838d042609f2048c59f0036083404840fb883a03d6161803481c70c6407140e185fa0a2a06fc2f50591033606681af0369033658181b11649032603d81a680cf099403380de817f09cc13c81cc817707d463840b986420052056c207029d02a62f782fb062215fa053c46b063e0052052c07b005e0b3c13b4015802a0c2a051c28f051a0ae41444015802a1632050c015064d024600a85a2811300540f54043802a010a043c0150af5020600a857680ff005409c406b802a049202ec0150655015e00a816880a700541744051802a066a01dc01504ad00e600a8358806f005418b4035802a0d5a00cc015003100ce00a8032803b005400e401b802a006a00bc02f059e14da00ac3ed020e041408583dd07d20ecc1db801700920ae401b809106e210542d582a7002e042c0838049057205f40238015020a0ecc01b83b7082a16ac01a85230afa033c0ff85dd02ce23d41dc8900802f005c01bc0bf044a028201ac3b7006d005e1f1803507da0b240828107002e07fc067401786d200e41db83b30a4615f402884250076114400b89290a5e25e200bc369002e10941d983b7023900ee1b48105020e16dc220803a80a30ecc01c83b7082a1674291856f07ce0eec1db827504da08542a6842105960e44080891d0aae264201cc105020e014201bc4d5124d00d601b8463010e0a5c01a836900760f1201ac035006e22b42d78039113d00de01b803480770cec1db83b30822014a01bc037007600dc15185ae80770edc1d9803b042615842278959124e0dc40fe808680770414083803b00a31104043403b81420edc1d98523082a15f42df803b06e212e44ac8927051e0cec25a403b87ba0fb401d842b084a0b2c170805100a70edc494833b010101461d980a1076e0c040838109002e0cec20280510356138c04c88f880a302840d381ff044100ee4ac833b00fd00de1db83b3020a041c1b48225052e033c1b881ff017e148c20a857d0b5600dc01d8039034e140c0354039852e0dc404383b70766089405f84150b5600e201dc087076e249c01cc2cf055100de14b8371044a0da41db83b31186232c45e8073082a16ac15382bb11ad00d601d889f006a16ec4694035918e0edc1d983e907ba233c1a38079067610542d58035015a0dc405340359182041c00a88cb014a00d46188039006e1c0a01dc3b3007622ac02e8051115e01e419d8053069a22b2028c8ab115221ec1db83b307ba042c082810707da04241b4822505b622b445082cf00e20ec4291841506e215bc2d580d30a8e07fc29e814100a2182c30880570176089c17281e680bb00ec45588a910f60edc1d983dd0216041407d810707da04240448369044a005416d88ad11420b3c038873f0e5e0ec430d86f9081e062c1138393066e038402e865700ce05e405c8264811300ec45583e907ba04141f688af068e0cec02982db115a0b3c3a0405391560cec03c83b707660b74056403b87d20f7413a827f00760da4056834706e205c40294057876e0ecc05180a9082a16741494053810e0edc1d985cb006a014c04480a30b6500ee1f483dd07da005416d85cb00ae16c40298035019a0d2a01ac5cb006a02a4085810705b100d60858109006a00ec2e740ad8ac20322052c3b7076601e4291857d0ade21f44608105020e0dc406981ff01f6232c00a83750b9614f40a08187049a03d40ac88c3039e092c0d381e30351028603c80771251022601a80390b89015e08385c900ae00e401b8700810f0edc043807900e217544a0408792460ecc20a82170b7e02844798089127a16ac19980a5010e02b44a08313079502b6479827b020a09d4136810906161644237894f039a077c27b4087842e028447983b3082610c404383330a820c144a785911281029605088f30766104c218808706221504182894f063e2502050c1070212089422b89408113041c08485c1060a0c4404d8311042e170419e8951010e0ecc082810911e60c4c4a78089096e02b432e8451055e0a3a044c2170b820cf44a88313129e119c1888087020e04240d58089035e124432288ff071a045c0c4828e810f085c1d98107021202940558923073a170420a84b70b7e06ac1828311010e0284479439d842e02941ce892301560ecc49e85dd082a148c47985bf0b5615f42b183cb929e31a4147850306220c144a0439d8216041c1e5817d07390f2e10b890b015202941d9827504fe22ac1e5840f0ad605c4082894702b60504398838d12aa080449143cb842e02a405283b3002a24f42e58415057213aa1d8c3b318660aa445642178762085a040c3b3010224a21d8c369020e042c0be83cb0bad085e08283b1020e085c1db85d78766250420889228bab089447944cb8afa14ba1d8c3b307ba042c08383ed00fe089449e82db118e23cc0178071082a16ac2fc82a9054e16c415c83b1002a013c45582bb128d0ec64aa83bb03fe132c276826e817f) (ReplayFast.packedGroup 6 0xeea2bfcb6f07f62d8a2bdc3110bdd15de16a80270271158e00483ba8533158c5b24273871209ca0bec2d5053103ce16180e502fa0384079442f85aa10ba2b3c56b068d15961cb85ef0536174a2b1c3f916d910fe21f8b3e85a70a74169455d80c60de42a3c3110a8d156e1fe84011801151e634828e8a0b14145ad4207840e052a2a0cb8907f22e2a1a5c34b02d9027e0e3809e8437086c5b183ff16cd14e60a981e68a632ff41fd8c0a899727c41fc89f2842f085c2658b8c842f0fe410b452195b20fe45704513958a0fe456345118a220fec1ff8bd88a232f741fc8be284370fe410d44b5896a2d3a1cfc201073d1436286800b001e26ba287c50f0016003c4d3450f939a002451a44c9899227340068ae48993004c264450d947600244ea450387f6296a27cc4f91346002c51044f9801e00244da44f789ee26dc00989b489ef00340058a8a89eb13d44d8800f13ad13d6004800b147913ae4f2800b15dd139e59b83fb166513962868adf07f62b4a271cab507f22aca04fc405013d137603884ab96060fe45804405822a143c08b43af875e0fe425543af875e2eba19ec33d080a2cfa26bc4d709b32dd41fd8b6889af0ff4200840317fd1356015802f0062288a265c3ff171d12061ff8ad2875f0fec5da433d87f60ff45a1430787fe3022160c167053e159c08b42b18afa15bc1008480812f0f7c04b408380f2020a0abc13b02ad02d603c80b481d71024075425b80f21732083c269020d06261d7818883bf0e240ef41f387120ac207fc2c1051d019e07f806681d709a412d409781ce03aa042c13d1689020e19e808503e6025c04183068993002c4ed429185220c4429544b587f62d4a0e0c1c118c512a61fc8ba289470cec24cc07b0775125603c833b0775087e10f851a88b703bc22d43a98752035a16fc21305be022c2c3838509e9123e1fe8404890b10042018b9088ff2acc1fd8ab8874b165c2b583028737135c1d2839a88c70fec53643e98802100c5f1438d88060e321f3c40307d10e361fe8bec840700242c7416d82da2d620bcc56102f20114101425d87fa0f9a11ec38d04260b7c101823d020b041412e84d8873f00b41cf445d93c6115e1fc89e0885b10b45a54455953e0fe4550444f8012293a220c13d167110fe1fc8b4088230284147434b87fa0d2a202c401175d0fb61fc8adc87d30ff456b43e788022b4a1f1c3fd08022f0a1eec32f097e0a3c14d82b905490f6e166854506220a421e7c37906b50f2e0ff84dc83e30f040f8421f843e0092002c2cd00090f260e384bf18c606e218fc5b50a92023a17dc40909520bec00cc27f063e00621e3c4fd09490f160d68c968777139c26282d2877309c447743b783ae01dc24c40b380e202ca0ddc28d05720a6c0dd43b3892a0ecc5ed82cf17890ece16a82d117710ec6100815e87470ff44e0439f82f614f20f8c4a303e212b21cec1cd009f08dc02742b185620cd2198c3d507ae0cc211cc3f307ea11520c4c18905ce08e408b436f86de29d21cac0bf046b08d40b84391822e0ab42b241df8586010c0ef415782ae29cc0aa8b5a82af056c0ab8a4686eb0664242403380660e5a1b7cacf00c228320dbc1b7051d0da600e836586360b1a1b1c3a309b10d865fb8bf908ba2fba08cc07b02310b8e1d182e2832f11bc05c415d804e295a0abc15d02ae2952092c197024a0d4422a826b0a410a261e0828886bf056c0aa8b6e86b304d409b801a86af04d409b8087038a006a1a5c40117d10d1e2cb85b905e10946089811502a606ac128434386720e5219fc02d0a450cde0178522865701e413b432980f60c9e19c818e84af1644139833304ad08f611e8192863f0d7c1a3411d879e033c06b83a702390c762108584862f00c40168aae861b0b0c2b040b5867a075c05a40bb898210c40474095812a02ec0de830b98c60a3204dc09b013d07ce04b8c3b03e5064603d819082d311b40b4410784d6041a184c32906dd0c16016855c80b3002402c419582ca0652175c07905d5073e01681ce811f01c404741f380f6069202fc1f300bd010e1c48042860700b427240818b3e020217dc4a9078e129217ac03106b50ba617e806c85c712b4252849f04fe0f241b0801c85bb109417d42d987fe2d4a157c2d5059e2f82154cb6d16a20b345a542a797360cec5d642a382b601020edc1dd03b6006a04dc09b06150a5e107801a85130f6420e8288811b002c05b807101190a560048522808f0394023429381b2034a144c2d7032d0a1e52583f9149107b614381ed17190a1e20083f9166509fe1ec83e5068d09f600789a484f70b54295427580f2144a139c31f0b29037e06f828c84db0fd4247426585360e5a131c3390605096e27e81dd0501095e1b8855a839714440e5424f849e09640674107820e096c067409981ca02620f7c2cf03dd094600180010402141a126c409026e076c096424b87fe27f2118c3e51935089e2cd85a908f10896017826280b3009c030805901f902261168088832b058c1b2801a8077065413c826b084600ea110c07901f9085e1fd8b9083fb0a7401241ed87fa2cd20f5cb9107f62e320f3c071022e044c0d5812f011e131401241c98936132a080c101039214ba021c32118b20fd415a80430519078e1e483cd07b5077e06b80d104620b8a021c287061a0c241fa8042839f)) (q (ReplayFast.packedGroup 6 0x96c2708143019207540e98377098e05dc1e2403f881e1064291857d0ade104c002841d0272278c5b9890516de0184100870f0182032429e81d503a60dc41b981ad02ee019c01f82b48273001420e85570402279c19b82a28217001420e83bb0215043e1e98007000a01dc291857d018e105420e810f073e104c62085230afa15bc09c8451149e2de44f2820516e104e609c8a310aaa293209cc13915e227241028aec827304e410080c9028206cc1af41398aaa2dda087c3d3000e001420e832902172ce422884e6818f101c0c0822f068a12bc0b981ff0332031a01dc3d3000e001401d8b4d148a009c1cf813d16a900ee1e98007000a01dc0878523081e15f420c803b0216103c20c8005096604e41cf856102d2055615c8a4f16e20a8c4f24139800a0eec220410f800e00b401381791481042e4ef8b31148e158415c8157008100ee2038181045e0d14257817303fe00ec063c3870351004603c81e0801b00bc03d8130800f001c0068011074501660e0818680270394123822f0382034411983a1071e0f041df826e80230f4c00882cf000e0034009800108020a641ee89d28023001c0088013001a0a6420083651409005e2ce85bf04c5001e247825d018e029c1e98283027207bc03b8401059e00b4003810b05ea043c00b834d0a760dc41c981ff04020d4c17283b506f6171c219843b045a0af40aa806100b200f4077829283df01ec0f7413980ee0f4c14180c7069608ac01681390802043c1008327181e2f94225841d06523052193c4b317c20c74210832708123032141c07703da0d2c1e981df07a6031c14183fd0802109406584510772009c53c43b9884a1054194855a871b009c529419f833e011a063c3e700ee0f4c06383e903bf00bc098c0fd081e307c2d38478819b00bc16783ce818f0f9c0638403026200cc021806b090a00b42008c1314fe2c94066820102aa01cc2834131871202d425c824703bd031e1f3838d02620f4c14c807b0772100c01685230afa15bc2008c130402031c21b8a7f01e62c921dcc07b045604e4210856106520ae42e884030ac20b0c5418169150d04c61f3838d080601ec1e9829908022e440658a7f02622ffa14cc403053104c614e813086cb26b42f7832f13a505862038160826304c41d340dd880e107406e433789a6096a169c33b05a5098e2a184c504c504e601682d502710bce1f880f48533100450b42538aae110c15141f386f200bc1f1835b066e07cc14c41fb81a2094c0fd42dd81b20342119c1e90b060f820f9c5f70596107c0c0826f079605420e0c32f097e0f840e081e8821f148c299857d021d018e2a3806282df05bc2c4403385860e240f98365006608ca0c3c14f0b1205bc28b83b8829f09e40c388ee8197109416182dd056a0bcc1df80cb029e060425743ef806215ca1f5c9c107f2270a1f1c07b07d50e9e01383a687a70f8c21643a780c2008a19ecabf066b0fe455e431595960bae1fc8acc85c30fe4592427587f22eea121c07300f62c12120cb8307f22e0211ec40709620cf2116c88f11260f4a114c2cd0629089626d8b98843300a424a40c78402031a102c20105d507ee10a822d077107962548ba083c72c6c1fc8b1c815f01c405b80ae83c301dc0388afe818f00a406341bb83c202ca0c9c3410165063e03a8afc82db071424840bb836602ea0a7c2dd05da0b8209dc3a7071d048629289e6800b0014080c0a7043502d6212838904860cd41f782e103c6077a002c299087e0d2c03b800502da02d4114812704ea15940178aa4816b05b42128451043502a61ef83d7071d016e013805a800b05b40548005016a12f403b813b16be2d340eb8341059a13cc0f281fb0202165c2cc81ff0b4e30d409081a5094211ec10c84ed09e22d7423485ad06e2089410240b580ee02d45aa8565005e2a8a05ac0b5015b04040ff80ac816b0b342bf40ad80ee145422d8552800b00145b0845716bd00160028b7904ea2d52002c00500ee0b540a78b57005e1592054c16d02f202a45b08b5f029e0b5454e40a981522a8c13d83110bde293c0dd857681530cec0b6842500ee063c22f84590a5e02d40ff80ef095e090405480ad032505e60bc823c869f0d3c1edc31101450e7e19c8498800b001454d427380f201dc59e41ef859e11da0b6c29902da10fa0e5c59d0b5611e2002c005154906ee22789e483170ce41ed416d82da062c05384e68317062c0b680310376072c54581ef15d9072e01881bb00e6072c27b800b03de278a0e5c2cd08ed06ee19081bb051d062e0b682730afe01dc4ee8a9b005a05ec02d8a45014e062c0058ae706420f840f481f50395062e016839f03160c022bfc2d51535016e004805a8acb0cec1ed44778062042c23b85368ac7163c5ac4457969a0b340a742a98b1e2daa0b6c1ed02da14140b682730afe0b64148c031059a0a420b6c16d04e6115c5a882a900620a4619d829088af049c01882cd07ba115c16683f915d6002c09c452580162bc2175c0290aae0024292427383da086c2b1827316b60bac2b28a4a8b230a6c11d42eb96c62d6c4f18029053a00241754563843607b421f82730ac617bc1cb8311053608ec1a545638b221084228834b00f60fe45248b6900520ce42b189e08b230fe41a58a4916d600a40ad82010ace05022c6c2010aaf00a42ab43bb8672) (ReplayFast.packedGroup 6 0xc841f081e903ea039404d80470816068c17c80d107020df4071801c81370f840f481f501ca000c08880570136093c08383f30259068e072804d18c209ac2ac409381ca022c2c383c3071e0f7c1d0809281ab07fc06a80d701b203bc04681a3015d033e0ec8c6080b705ec02d400781aa001c06740df945a00a4554409795b62b2c5628063155101be0378321012e037a02cc1d708e9010e14e821e8067029c021803300b101fe03f800283b307d40fc811482a307640a84223837e0d5c0a1418180060604203845282a3000c2038345030205441b58195049a0d420a8c22302a1041626884cf099a0412104c05304120a5a0ecc2d7070609120d8c1d90362044a117c4970a12045a031c03100f6018a0cec069094505462d080f1033a0542082c105095d08b6018802d1585086e161839705d2012a10cc3f91789083e5f583f917e505ce0b98a6e8417280c1fc8a04840b002c26541fb87f22f2a0fbca0b07f228220f9c3f9177105be0b789cb001609f20f0c4fb0501061e0c381e1139d07c608c80cb021d07be1ae81f683c3061c00789a883bf077c59083ff1645077e1fd82e083ab075450883ff141d07561fd83f9142d074e03884c101fa14cc0e0c431082e14e20dcc313063e15520dbc405046e0eb20a6c331036d04260a681088367002c4d541ad95ae0fe456f41a987f612020ccca57014e140a0c7c3f9160d00160028bbc830f002c0048a368183002c0048a3e80b301641c480c1072a14041c880d482f32a241ff8a808233147c08c4177945a0fe4517405b85a2016a0b9c3f914d905be00580091465058e0c78b9482bf08040b1815e82d301ec28e416388fa14ca039c07315e601d45bd407380f601cc57a40c38646071c2c5846b0612030c04e415d85960a920a8c42b08ca0bdc078413b84c2035c06784ff027505361eb83bd03e102b60a880ad0299055e07282b7011505560e1816b022d053e13a8bb88287015c089413987f22ef2085c46d0846083c27d813880cf019c08541398736137a090c12107fe0fe4603412787fe299a07fc51901fd043e293810e8143028404a412587da2b52090cc1107f6300204ac1e9012a0f82042c08501e9018e1bc82b10b5216f4031411994fe0fec53c410f979e0fec5e140cd85860332085c4d5071a2a9a080cbab07f62e9207fcbe907f62fd207acc1307f6300a06ec3ff07f23012066c33b0975032e00482188183045c08a840506ea035205ec35d073102b60b180a5841a006a042c3f9060d020e00483a680d3075c0414067805a0fba030c1c70371016618d80fe807700bc01d403f94320fe45094013883a09141598289057e0492006c02d02b9001e1e180f8800b0fe45df40038006001c0804003800e003454c8013165a00b459e83d300b22cec167803f000600141a78b46800b0f4c003800d1532016459d803f00062cf4002803d010900fe59e803f168e09cc0664059801a001c02c89db099200240798a4280b3001c0068b3d07a6001420e8a9900262cb4016827313b601a45a0825b1486056c1b884c3090d00fe11e8004802700340038b3d13b62a641e9800500260024521803f167608fc07a403f800e00344ed80130012032c521401387a6001c0068b3d067609cc54c8013069a2cea009c3d3000e003419d8005068a054c4ed8a990196290c0138487093a02f2006c00d000e1152006c007002600341e9812704ae086a01dc2cf0181004e1e98007000a003406e821a801b00ec006803f00c201a400389df00162ba402c83d3000e004c0024061800e00fc033803b001a02b41e980610016042c16780010676029408c812106e203940fd808a807b0b3c01e410b800e2b9c02cc0e500b102b61e9800700c2002c05680f5859e0014000833b0656004c09040c1867609da056c00500262b9a033c069007500fe1e98007000a12cc28283d3000e0014259803b001a0c3401f813d096a0b3c000833b015a13ac08c837101ca022c0a7820b02dd003601d8007001a01a413983d3000e077c5a6400d8076019c03483d3000e03040068b2f018f00b424a40c1800a060420f815103fe030403080c700f600bc16781f30551031e002841f16a22d5422882d880c3279c03089dc818301ec297845f002d01a61e9800701f60012033c03b000e0f4c0338069169a09cc0ef406987a6001c002841b01e9019e01d830d07a6001c01f8067000a12cc09e84d880cf01ec19c834d165e00b41cf403f87a6001c11f8004807700fc01d40618676029201fc007050e0024003845c807b0ce41ed85448077001c01d803d007e277c13983d3059e00bc0038562807f0f4c167802f000e01ec1e782a913cd00f61e98007000a12cc01e807b0a0900f61e9803b059e00bc003803d0ac6277a01ec3d3007600bc07e8c1f000e00142598343000a04f426b403b87a6001c0028407007600fc5ab8b4d148a277403d8027052a01842be803d165e0804387853d03a205d409680b1025e0c4403483a6807b0f4c03d8027081e10640038005048e0d140a9825b007a0dc416e403f800e00fc0138286807f001c03b83d3000a148c2b7857d018e00fc5b08b310402055c0a0403f87a6001c00280770a4615f4063840f08321074087807d02160e7c01f813308a2055201fc005087a148c2b7857d0bee00fc52888a7114a293452582010e1e))) (q (q (ReplayFast.packedGroup 6 0x299425981268067005426d800500a6019c019806703e6136c02380150576014c0ad80611782012c55d406180a601ec03184871581011e00a805313ea018c4ff4005802a0014033814f008e01ac0308abf00a600c44fc8b991612002c036843917a62f4409e8069179901ae00a804701e50186293805300d6018457e8a8f00c614d458784b3161501860308133097e0db416282a080d701ac02982190a6a0cd2035c07500a600c4259806b155a2e744f684c100b231042d5855c80d7014c03181fa80cf00641208225067a00b403e83f900d6019c03a89f90016074c0af855f01a901f6016806700d601d403e810f13ee022c034844b178901ae035818f161101ae087804f808e013a033c0150009016603a800b0455014e00c824080a3044c08a80fb0469003600c800d01bd013e00c832f013d012e10082528093005404b8ab28067297c530806314d5005600a8048803b0374298401b805a0ec200ac01b003a11bc01980a701d6000c00a815518de0d640a14015803600742378033014e03ac204810900060fdc04380bf002a07bc18c8369058a0a2c17e804b036a013c0ed404b9832113412680570095006e053801d000600cc237840907ee042400c8197002a006c18c842706d202541628087051602fc17e8185049a015c1ce401d803a029c272401d8006006c068801d00a20d0403b834d014e1442028c0a702410076001803300a2002c053801d03bd014605381d4806700cc0538078808302840898115050a08d42ba826b09d100de01a81b3147100d6007800913a100ce01b8077006610d40018019014e014401a804100d6144201ac003014e00cc21a856f006a00642ab81ff00a611c40ac8015036e0c6c1c580d3045e0d8a029c033086a15bc01a858d014e0212028c019014e085a01bc077006610d401a80030032029c01b850b0082085c21a856f0b1a0212020c1eb056203d201bc0d1014e01dc07e8c1f00320104298803709e60b342378477172501060688077081e169c11480dc806b00d400c8198806b034403b8033006a11c4053806b02b2005428583110082014401b846280a326bc05d8a3a808329c401b8a82806b00cc21a800300ee029c15881788067000c00c803300cd00ae1a08058803700cc00cc0030082022416080190102059400d82690131006e0018019010205942cf804101120b04015801b00a60fc41fa81cd022a047c1d480ef04be0a040ea83af03be04840eb80ae8033000c0208089005607fc04881450032093404e40198122052400181650b3e01440ff804101120b040158035013606540e6811502460fdc00c846f013b07541d781210392077a00cc473029a02f400c84a681230224020839100050226001859f037e0244052856d0005014604480508123000c0df809b0b3e00d402983f107ea02040b28147003602440ee80a701390246001859f037e02040b2801b00a6051c0b383f50136010401a80910a7e09641d4409182220eac0c6837f07be0f5c05480ed0335020600181130236052a03fc187031613d2037c48b03120a3a02ec5110396043a020c00318de000c040817f00de045c04d8041006a01741fa807f0a220c241bf83aa80ff000c0378115010205fc02e811f07ea0fc4106809b006a01fc061809c80ff000c040817f00ba0fd405c807e80df01040018035038e1442020c047000601bc020803501220f440df858b0102026c0bf820d00ba0fc41fa83ab06120dfc08f809d85c604ea048c00300de010401a807f010231bc08a817f041a026c08e88ef023e039c13080f709ca02441f280cf013a0c4408780ad859e14ac07f40918592104203fc4090006167c01a848d010231bc0ed817f041a039402e813b07ea0b8a037c003038e0ebc03b80030b3e06f40e1801b02fe071c0d5802b00fe014c0a583f1022204b40e8807900dd01fe0ff81a70afa148c03cc11900120752037c4b7075d010601a806e8057000c2cf8041005601340748079053e006a03cc17f0ae101060b3802b806a00ac289802702e500ae015802f02ed009614e8024806f0b341ad830106660dc41874035806a00dc07180f9020a058201bc0b5000602440df80fe806b0bfc001842500fe00d401b82b902a605940568091035e09a40df8079013206c41268040815b000c0d481ad037e024202cc07700b101c603c82d280bb0174056402580e2009204ac269012903e620e815081e7090c0b140e584ce042a029c0530005038e20f818081c309b4249858505cd0346053810e81072a0457180831435028613c827102e20ab204dc59f0846082202ec165040d004e20e803508c2101c25981c50312004c24982d700b9024601b8165012100962e1802480d3002c260822103820c12020c09b008213d40c3850f00d2077a04dc027023101062078419023201040ea40998752001c07c83d501d90256236840903ba0782049c01709e9022e5e48439160d01b603d815e8093029c1d74047800600760aa801d008e0f5c1c2808b0422033c04c81bd00ae006c0cf8142808f039405082c501c2012200ec0f3012a0554023801d01260854072815704d207fc1b88311065e23bc0d583af0a9603fa023c01d01ca03cc023832d0136161c068821300da0e3a04dc0f3003a039416f8093049201b61ec800318ae01b42a7404783d20f840fa830a803b) (ReplayFast.packedGroup 6 0x10542ce840f0b4e000c0af8007080e018410182cb00260c1423c8bfb0a9a2f5a009c01505d5003e006801502a6002400384070046012c0b4800f14ea0c14515400f801a00240038409080e008c0a98177005a0c141dd8a84801300540038409080e008c0a9804b030e0024005850d09ea009c51040078046011c006801d000e12c4025802302a600b40098347092a15ac2878141040203044d9800f13b1004e00a800d003200b4003804b00060074008802302a600040c38033045605d42ce85ab025a11e40978069089614b401a8012800f003400a804b0022008c0a98007005a00ac0c3805d00c20c1407e829d06de2c7c20b8020800f003401180450032010400e800708ce000c011804b0002013c0ba812d0a5a16040b6831100a613e405840538a1e014a027c00d02a6159c09f40478082011c02584f90929011e0068045805205da020c00d002a012c008802302a600040c38041005228aa020c015008e03f40ba8417025a04bc4df8a9303fa2b2a015c00d005a008c0a9804b068e018c24a40078032008c0258003036e0104296837504ce001a011c003003a06fc0008057004606ac088804f05360a2c1cb80450056041c096402b802a012c001801d037e0a6c14680c50622000420384090b4a04a40068103000a0164015817b05aa1efc34b80ab0fb500ae00a84e30a42064401581e3016e26fa02cc015001a001402c8acf1592148454b8ab70062067202cc015041e001429583b307f20aba027c00d000a054c025804f00be073c033840705e6146c11d859d0622028c50380591629019e006800300460444002815300be00b40278001025a05d409f8569183e146a02fc04f0006008c088801d037e012c00281ab00ae000402f812d0676146c2c9854900ce0a3c25d83111372023c5464067808a041a02fc4090a420edc271404f801a000c0118005003a06fc02b815300960004033802d039e00540d5804f080e10245d483b717f1013e00a8003022204b402f81830ade2c7c24d8a0c8047003400a8003003a06fc02b8153009e0c44192806d05160a6c0028c9d0046073c18a80050b220a2a011c04b000600bc0028115025e01d407d823b002a00345678b1f141a00b40114075801a00540258003003a00bc08a811b024600140d0812f00e608ec1168acf163e008c5064073802a12c407884fd04aa047202ac40708122872011c00b006614dc02a802280db003400a804f0622000c08a812f00960ae4161800500da01cc56589bf045a00960128a9280e7012c03883eb001a00c4025823b053a2acc54a800b094501c654889bd00862b12036c00d000a012c016806d00e2082c11d829d17422c4c00580b080e30cec177406d801a005401680050096000c0178115025e01a416780db08ee07dc035c01500160a7458d4069802a2f5458880251401013e001801d022a05ac147828d058e0b1409182a106ba0382025c04b003b13940348511000a005400681d500d6007401680ff009e09ec2bd807880d7005400680ff01f607c2034c01509ca00141ed80ac80bf00340a9805f09de04fa031c56b06061432027c015092a03fa000c04f00020744031847f001a0054002802d092a0402031c00d002a0014001804b005e01ac01680630262104c07e856f0862154420b806d13de2bfc5cf81e70166054c1a082a7060601a2036c0c7001901ae00a800d156226e454684950676032c18b81bb04ca2892034c44b1751014e00a800d156226e45598a25005201c2028c01509ba01441fc8ba507762eca028c015174e0eec5db404f809e00041d7404f8002012c10284aa800300140e8800300ee013c025806900a601ac036800304460774039800b04d6003400c800103a2000c08f812b022a087412881ab02f6069422f8017063a01445944017802a2c5c00b8b1080e7003400a80010006088c13581d100e6047c08a821d04a206ac0bd81a50af215f460f85bd025601d41788a0080eb006418e8051143d01ce00181d100db089c0364053801a000c03b81d100d600b402984b680d7013c001806904460774025807703a201ac036c57d034a014e0d5805280d70054002859b088a16f41788ad1137e064c5494069809e012c0018077000a074408f8115035606942bc857d183e16f4178801500ce061c0314067802a0c52031c33f0019018600a800d15960c145f5405d802a00344df83051419016e00a81a5096e117c0498186809f001403b804f0356000c029c11f0229013e0e881a50af215f460f85bd002a0bc407f404b809e000a023c529001900ce006802d0a5100be00a8010804f00341d2817c801b006400a8541001a00cc1fc802f000a011c0b780270929011e5c380cd16fd00d61b3835d037e0d52017c033000a0fe4555801500e600bc0988af9001627aa019c1ed009e085a006c005008e2aa40198b3306762df425d82b905de2e141618217001a295c1e480350929011e0198b33037e04dc6378b8f022a2bdc0d58005037227a2019c10d03d9009e52c802715550016001801500662e645df807b000a298c0338bbb00a6018c5e98abf008e2f3425989f9001208ac02e4047800a298c0338bbb00a6016c4fc40338066019c0f94033802a04e401984db00f6011c02989bb0a6a27ec259824a808f00cc02382bb00a6056c2438334808f00140298a270a6a)) (q (ReplayFast.packedGroup 5 0xbc0978005001600440af800f07f2020c14e8a1a801f00540068003000e0024089821b000a28545f880cb14f9002e00180070012044c10d804b005e001408b81ab0a1e13d40eb805a8013003400a80050006001c089812f0096003c004822d00d10026001801d000e001400484070962012c089800f041604bc009800b03c9004e58c804317bd002e006804b0012000c003800f000a044c097811700e206ac017820b0342007c100801b0192002c22f8016801f003400c8003000e044c0d08009003e007420384b1000a012c018800f00260124010829d138e26d40ce89b88043003401884070006007425880070226068400f8035022e07141ac8183000a08ec188828f00de0ae40ae8238802700342038003003a12c400381130342007c025802f000a0b3c01e84770026002c01d8b2a803f005400180070226007408b81c506b2060c203800108ce13f425680f104fe127c01c40138006012c00e80070226045c0e28359005e001401e84070002028c01f848309120f1a007c00d002a00c400484070006001c089801d022e07141ac8183009600bc0d08005025e06ac00782cf044e11dc2be807305da08c416d8c9d077e0f3414580d7057207fc06d806b034e27ba007c015137e00945654009801a00540018007022604d402580090206046c00780310026007c02680d90042008c4df800b1525008e00a83490006000401a8005059e089c2ec820f001a00540bd844708921f6c03283608043005400680310006001c1a4804b005e001408b81ab00420b3c01e802302f60cec3ed4023943a02345934021800a0494148800c801f003400a8003000a001c089812f0096003c01680710459003e00a800d0006001c089811b0012040c1a48005025e012c034807106760084011800f02f61f6a011ca0700162c52010c04b0006001c0028113025e1254034401f802a012c0178005002601fc2864013801a000c003804b005e0014089812f01fa11dc20b82cd07660b3c4e281fd152d003e16a82cd00e201a2004c019003a1024233801f084e005400180070226007408b81c506b2000427d84ad094a09fc1ae842918a9001e002804b005e003400a8021002600a40048007080e008c0a9804b001e0154506850d0775008600483ea8027002401189a30046001c004840702a6012c4d7800f801a0c1418181cf0ad20aac217840d006d002600680070812008c004800f002200a40168a248023012c028400f802a012c008800d001e00a4001800902be054c003840900260eec290800d005210542ce840f0b4e10242038305090e11e460b82b90ac22f9a009c00d002a00240a9800f0052) (q (ReplayFast.packedGroup 1 0x86c0008005005200b40bb4001802a002c00e800108ce0bea005c0090006001c08b835d08520a3c14682bf054100160068003000e0024089821b0096) (ReplayFast.packedGroup 0 0x3003a001c08980090002048c18e4001801a000c00380090226))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18270 : (runProg 6 (evenMask 217) (s18270,get4 s18270 0) p18270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h11 h50 h66 h67 h75 h77 h83 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u83 (R u67 (R u65 Z117 65) 67) 83)
  have u71 := (R u83 (R u67 (R u65 Z126 65) 67) 83)
  have u99 := (R u83 (R u67 (R u65 Z130 65) 67) 83)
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
  have good : Claims4 f s18270 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1484,(R Z6856 u68 68),Z1484,Z1484⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z7835 u116 116) u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3880⟩,⟨⟨Z472,(R (R Z5958 u68 68) u71 71),Z472,Z472⟩,⟨(R u96 Z1656 96),(R Z7030 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2976,Z4950⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6370,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2084,(R (R Z7242 u89 89) u116 116),Z2084,Z2084⟩,Z3260,Z5094⟩,⟨⟨(R u83 Z1187 83),(R Z6658 u116 116),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u77 Z2334 77),(R (R Z7654 u99 99) u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3564,Z5375⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5730,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1530 32),(R Z6884 u71 71),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2724 113),Z4807⟩,⟨⟨(R Z511 u66 66),Z6034,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u116 116),(R (R Z7090 u71 71) u118 118),(R (R (R Z1869 u68 68) u99 99) u116 116),(R (R (R Z1869 u68 68) u99 99) u116 116)⟩,(R (R Z3025 u51 51) u57 57),Z4978⟩,⟨⟨(R u83 Z971 83),Z6492,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R u98 Z2171 98),(R (R Z7278 u116 116) u118 118),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3323,Z5198⟩,⟨⟨(R u96 Z1245 96),Z6712,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2375 112),(R (R Z7706 u89 89) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3656,Z5423⟩⟩,⟨⟨⟨Z270,Z5775,Z270,Z270⟩,⟨Z1572,Z6947,Z1572,Z1572⟩,Z2796,Z4912⟩,⟨⟨(R Z614 u75 75),(R Z6122 u71 71),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u98 Z1955 98),(R (R Z7144 u71 71) u99 99),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3109,Z5006⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z6574 u99 99),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u11 Z2209 11),(R (R Z7517 u89 89) u118 118),(R u11 Z2209 11),(R u11 Z2209 11)⟩,Z3384,Z5286⟩,⟨⟨Z1349,(R (R (R Z6742 u68 68) u71 71) u116 116),Z1349,Z1349⟩,⟨(R u112 Z2430 112),(R Z7781 u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3708,Z5526⟩⟩,⟨⟨⟨Z354,Z5836,Z354,Z354⟩,⟨Z1624,(R Z7002 u99 99),Z1624,Z1624⟩,(R Z2890 u118 118),Z4934⟩,⟨⟨(R Z695 u13 13),(R Z6160 u71 71),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z2028 u71 71) u99 99),(R (R Z7165 u71 71) u118 118),(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,Z3163,Z5034⟩,⟨⟨Z1121,(R Z6612 u118 118),Z1121,Z1121⟩,⟨(R u112 Z2274 112),Z7551,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3460,Z5351⟩,⟨⟨Z1413,(R (R Z6800 u68 68) u116 116),Z1413,Z1413⟩,⟨(R u112 Z2479 112),(R Z7808 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3830,Z5574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5694,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1501,(R (R Z6863 u68 68) u116 116),Z1501,Z1501⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z7841 u116 116),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z4742⟩,⟨⟨Z478,(R (R Z5986 u68 68) u89 89),Z478,Z478⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z7035,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,Z2988,Z4957⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6452 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7260 u99 99) u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u48 (R u32 Z3280 32) 48),Z5137⟩,⟨⟨(R u32 Z1209 32),(R Z6668 u116 116),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u77 Z2339 77),(R Z7667 u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3613,Z5380⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5740,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1534 32),(R Z6893 u71 71),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u50 Z2745 50),Z4848⟩,⟨⟨(R u11 Z519 11),Z6054,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7112 u71 71) u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3049,Z4985⟩,⟨⟨(R u83 (R u67 Z981 67) 83),(R Z6506 u89 89),(R u83 (R u67 Z981 67) 83),(R u83 (R u67 Z981 67) 83)⟩,⟨Z2178,Z7289,Z2178,Z2178⟩,Z3328,Z5203⟩,⟨⟨(R (R Z1280 u17 17) u57 57),(R Z6724 u68 68),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u112 Z2385 112),(R Z7714 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3668,Z5454⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5788,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1577 32),(R Z6953 u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2813 u51 51) u53 53),Z4922⟩,⟨⟨(R u77 Z648 77),(R (R Z6136 u71 71) u99 99),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R Z1974 u118 118),(R Z7148 u71 71),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z3130 u53 53) u57 57),Z5015⟩,⟨⟨Z1077,(R (R Z6584 u99 99) u118 118),Z1077,Z1077⟩,⟨(R (R Z2239 u75 75) u99 99),(R (R Z7533 u99 99) u116 116),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,Z3412,Z5328⟩,⟨⟨(R Z1354 u89 89),(R Z6750 u68 68),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2434 112),(R (R Z7785 u99 99) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3756,Z5538⟩⟩,⟨⟨⟨Z379,Z5857,Z379,Z379⟩,⟨(R u96 Z1644 96),(R Z7007 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2924 113),Z4938⟩,⟨⟨(R u77 Z705 77),Z6178,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u48 Z2048 48),Z7208,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3208 u118 118),Z5044⟩,⟨⟨Z1133,Z6624,Z1133,Z1133⟩,⟨(R u112 Z2281 112),(R Z7555 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3519,Z5357⟩,⟨⟨(R u32 Z1432 32),(R (R Z6823 u68 68) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2483 112),(R (R Z7818 u116 116) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3859,Z5583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u77 Z1508 77),(R (R Z6871 u68 68) u116 116),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u50 Z2642 50),(R Z7846 u118 118),(R u50 Z2642 50),(R u50 Z2642 50)⟩,Z4760⟩,⟨⟨Z497,(R Z6002 u68 68),Z497,Z497⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7045 u71 71),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R Z2997 u114 114),Z4968⟩,⟨⟨Z920,Z6468,Z920,Z920⟩,⟨Z2136,Z7265,Z2136,Z2136⟩,(R u112 (R u96 Z3306 96) 112),Z5157⟩,⟨⟨(R u32 Z1221 32),(R Z6682 u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2349 48),(R Z7679 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3618,Z5394⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5747,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1548 96),Z6903,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2749,Z4877⟩,⟨⟨(R u11 (R Z534 u3 3) 11),Z6076,(R u11 (R Z534 u3 3) 11),(R u11 (R Z534 u3 3) 11)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7121 u71 71) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3075,Z4995⟩,⟨⟨Z1005,(R (R Z6516 u89 89) u118 118),Z1005,Z1005⟩,⟨Z2185,Z7505,Z2185,Z2185⟩,Z3337,Z5217⟩,⟨⟨Z1316,(R Z6729 u68 68),Z1316,Z1316⟩,⟨(R u112 Z2389 112),(R (R Z7720 u89 89) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3675,Z5470⟩⟩,⟨⟨⟨Z308,Z5823,Z308,Z308⟩,⟨(R u96 Z1600 96),Z6958,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2834,Z4926⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R Z6144 u71 71),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z1993,(R Z7156 u71 71),Z1993,Z1993⟩,Z3144,Z5019⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6594 u99 99),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u48 Z2243 48),(R Z7541 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3427,Z5336⟩,⟨⟨Z1360,(R (R Z6758 u68 68) u116 116),Z1360,Z1360⟩,⟨(R u48 Z2463 48),(R (R Z7789 u99 99) u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3761,Z5543⟩⟩,⟨⟨⟨(R u11 (R u1 Z408 1) 11),Z5865,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨(R u96 Z1648 96),Z7013,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2936 113),Z4942⟩,⟨⟨(R u11 Z741 11),(R Z6190 u89 89),(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u112 Z2064 112),Z7214,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3228,Z5056⟩,⟨⟨(R Z1145 u118 118),(R Z6636 u118 118),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2295,(R Z7559 u118 118),Z2295,Z2295⟩,Z3525,Z5363⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z6833 u68 68) u89 89) u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2511 113),(R Z7822 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3868,Z5610⟩⟩⟩,⟨⟨⟨⟨Z154,Z5721,Z154,Z154⟩,⟨(R u32 Z1520 32),(R (R Z6876 u68 68) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2648,Z4775⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z6014 u68 68),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7084 u71 71) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3006,Z4972⟩,⟨⟨(R u83 Z967 83),Z6480,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u98 Z2164 98),Z7271,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3319,Z5194⟩,⟨⟨(R u96 Z1238 96),Z6696,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7700 u89 89) u99 99) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3647,Z5405⟩⟩,⟨⟨⟨Z263,Z5760,Z263,Z263⟩,⟨(R u96 Z1558 96),(R Z6911 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u50 Z2753 50),Z4905⟩,⟨⟨(R u11 Z568 11),Z6090,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨Z1924,(R (R Z7125 u71 71) u89 89),Z1924,Z1924⟩,(R Z3103 u116 116),Z5000⟩,⟨⟨(R (R Z1041 u68 68) u116 116),(R Z6528 u89 89),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨Z2203,Z7510,Z2203,Z2203⟩,Z3359,Z5241⟩,⟨⟨Z1332,(R (R (R Z6737 u68 68) u71 71) u89 89),Z1332,Z1332⟩,⟨(R u48 Z2405 48),(R (R Z7770 u99 99) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3701,Z5487⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5827,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1604 96),(R Z6977 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2838,Z4930⟩,⟨⟨Z671,(R (R Z6152 u71 71) u118 118),Z671,Z671⟩,⟨(R Z2024 u99 99),(R (R Z7161 u71 71) u116 116),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3154,Z5030⟩,⟨⟨Z1103,Z6602,Z1103,Z1103⟩,⟨(R u48 Z2259 48),(R Z7546 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3452,Z5344⟩,⟨⟨(R u11 Z1379 11),(R Z6763 u68 68),(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u112 Z2474 112),(R (R Z7803 u116 116) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3824,Z5549⟩⟩,⟨⟨⟨(R u11 (R u1 Z421 1) 11),Z5872,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,⟨(R u96 Z1652 96),(R (R Z7022 u116 116) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2959,Z4946⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z6206,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u112 Z2071 112),(R Z7233 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3248,Z5065⟩,⟨⟨Z1162,Z6646,Z1162,Z1162⟩,⟨Z2312,Z7566,Z2312,Z2312⟩,Z3555,Z5368⟩,⟨⟨(R u96 Z1456 96),(R (R (R Z6851 u68 68) u99 99) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u50 (R u49 Z2523 49) 50),Z7828,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3872,Z5657⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5679,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1489 u13 13),(R (R Z6857 u68 68) u116 116),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7836 u116 116) u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3881⟩,⟨⟨Z473,(R Z5962 u68 68),Z473,Z473⟩,⟨(R u96 Z1657 96),Z7031,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2982,Z4951⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6380 u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z7243 u89 89) u118 118),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3262,Z5096⟩,⟨⟨(R u83 Z1192 83),(R Z6660 u116 116),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u77 Z2336 77),(R (R Z7655 u99 99) u118 118),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3566,Z5376⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5731,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1531 32),(R Z6889 u71 71),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2725 113),Z4816⟩,⟨⟨(R u11 Z513 11),Z6036,(R u11 Z513 11),(R u11 Z513 11)⟩,⟨Z1871,(R Z7093 u71 71),Z1871,Z1871⟩,Z3046,Z4979⟩,⟨⟨(R u83 (R u67 Z972 67) 83),(R (R Z6498 u89 89) u99 99),(R u83 (R u67 Z972 67) 83),(R u83 (R u67 Z972 67) 83)⟩,⟨Z2172,(R Z7280 u116 116),Z2172,Z2172⟩,Z3325,Z5200⟩,⟨⟨Z1255,(R (R Z6713 u68 68) u71 71),Z1255,Z1255⟩,⟨(R u112 Z2376 112),(R (R Z7707 u89 89) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3660,Z5427⟩⟩,⟨⟨⟨Z289,Z5776,Z289,Z289⟩,⟨(R u32 Z1573 32),(R Z6948 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2797,Z4913⟩,⟨⟨(R (R Z616 u68 68) u75 75),(R (R Z6126 u71 71) u89 89),(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u98 Z1957 98),(R Z7145 u71 71),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3115,Z5012⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z6576 u99 99),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2227,(R Z7519 u89 89),Z2227,Z2227⟩,Z3385,Z5298⟩,⟨⟨Z1350,(R (R (R Z6743 u68 68) u71 71) u118 118),Z1350,Z1350⟩,⟨(R u112 Z2431 112),(R (R (R Z7782 u99 99) u116 116) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3710,Z5529⟩⟩,⟨⟨⟨Z359,Z5849,Z359,Z359⟩,⟨(R u32 Z1632 32),(R (R Z7004 u99 99) u118 118),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R Z2891 u116 116),Z4935⟩,⟨⟨Z697,(R Z6162 u71 71),Z697,Z697⟩,⟨(R (R Z2029 u71 71) u99 99),(R (R Z7166 u71 71) u118 118),(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,Z3181,Z5035⟩,⟨⟨Z1122,Z6614,Z1122,Z1122⟩,⟨(R u112 Z2275 112),(R (R Z7552 u116 116) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3465,Z5353⟩,⟨⟨(R u32 Z1414 32),(R (R Z6801 u68 68) u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2480 112),(R Z7809 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3854,Z5576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5704,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u77 Z1502 77),(R (R Z6864 u68 68) u118 118),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u50 Z2639 50),(R Z7843 u118 118),(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z4743⟩,⟨⟨Z479,(R (R Z5996 u68 68) u99 99),Z479,Z479⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z7039 u71 71),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R Z2993 u114 114),Z4958⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6458 u99 99),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7261 u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u48 (R u32 Z3283 32) 48),Z5138⟩,⟨⟨(R u32 Z1215 32),(R Z6672 u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u77 Z2340 77),(R Z7668 u118 118),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3614,Z5390⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5741,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1535 32),(R Z6894 u71 71),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u50 Z2746 50),Z4860⟩,⟨⟨(R u11 Z522 11),(R Z6066 u99 99),(R u11 Z522 11),(R u11 Z522 11)⟩,⟨Z1899,(R (R Z7113 u71 71) u118 118),Z1899,Z1899⟩,Z3050,Z4992⟩,⟨⟨(R u83 (R u67 Z982 67) 83),(R Z6508 u89 89),(R u83 (R u67 Z982 67) 83),(R u83 (R u67 Z982 67) 83)⟩,⟨(R u98 Z2179 98),Z7292,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3331,Z5205⟩,⟨⟨Z1307,(R (R Z6725 u68 68) u116 116),Z1307,Z1307⟩,⟨(R u112 Z2386 112),(R Z7715 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3670,Z5460⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5813,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1579 32),(R Z6954 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2823,Z4923⟩,⟨⟨(R u77 Z654 77),(R Z6138 u71 71),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1977,(R (R Z7152 u71 71) u116 116),Z1977,Z1977⟩,(R (R Z3131 u53 53) u57 57),Z5016⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z6586 u99 99),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R Z7534 u99 99) u118 118),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,Z3417,Z5330⟩,⟨⟨(R Z1355 u89 89),(R Z6752 u68 68),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2435 112),(R (R Z7786 u99 99) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3758,Z5539⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5859,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1645 96),(R Z7008 u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2927 113),Z4939⟩,⟨⟨(R u77 Z706 77),Z6180,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u48 Z2050 48),(R Z7209 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3210 u118 118),Z5046⟩,⟨⟨Z1138,Z6628,Z1138,Z1138⟩,⟨(R u112 Z2285 112),(R Z7556 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3521,Z5358⟩,⟨⟨(R u96 Z1440 96),(R (R Z6824 u68 68) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2484 112),(R Z7819 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3860,Z5585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5711,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u77 Z1512 77),(R (R Z6872 u68 68) u116 116),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2645,(R Z7847 u118 118),Z2645,Z2645⟩,Z4762⟩,⟨⟨Z498,(R Z6003 u68 68),Z498,Z498⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7046 u71 71),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R Z2998 u114 114),Z4969⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6470 u116 116),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z2146,(R Z7266 u116 116),Z2146,Z2146⟩,(R u112 (R u96 Z3309 96) 112),Z5178⟩,⟨⟨(R u96 Z1229 96),(R Z6684 u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2350 48),(R Z7680 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3642,Z5397⟩⟩,⟨⟨⟨Z247,Z5748,Z247,Z247⟩,⟨(R u96 Z1549 96),Z6905,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2750,Z4900⟩,⟨⟨(R u11 (R Z536 u3 3) 11),(R Z6078 u116 116),(R u11 (R Z536 u3 3) 11),(R u11 (R Z536 u3 3) 11)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z7122 u71 71) u89 89) u116 116),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3077,Z4996⟩,⟨⟨Z1015,(R Z6520 u89 89),Z1015,Z1015⟩,⟨Z2189,(R Z7506 u116 116),Z2189,Z2189⟩,Z3339,Z5225⟩,⟨⟨Z1317,(R Z6730 u68 68),Z1317,Z1317⟩,⟨Z2401,(R (R Z7721 u89 89) u116 116),Z2401,Z2401⟩,Z3677,Z5473⟩⟩,⟨⟨⟨Z309,Z5824,Z309,Z309⟩,⟨(R u96 Z1601 96),Z6974,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2835,Z4927⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R (R Z6146 u71 71) u116 116),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1994,(R (R (R Z7158 u71 71) u116 116) u118 118),Z1994,Z1994⟩,Z3147,Z5020⟩,⟨⟨Z1095,(R Z6596 u99 99),Z1095,Z1095⟩,⟨(R u48 Z2247 48),Z7543,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3428,Z5337⟩,⟨⟨(R u11 Z1363 11),(R (R Z6759 u68 68) u118 118),(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R u48 Z2471 48),(R (R Z7790 u99 99) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3763,Z5544⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5869,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1649 96),(R Z7017 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2942 u89 89),Z4943⟩,⟨⟨(R u11 Z742 11),(R Z6198 u99 99),(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u112 Z2065 112),(R Z7227 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3234,Z5057⟩,⟨⟨(R Z1147 u118 118),Z6640,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2301,(R Z7560 u118 118),Z2301,Z2301⟩,Z3528,Z5365⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z6834 u68 68) u89 89) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2512 113),(R Z7823 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3869,Z5611⟩⟩⟩,⟨⟨⟨⟨Z158,Z5723,Z158,Z158⟩,⟨(R u32 Z1521 32),(R (R Z6877 u68 68) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2718 113),Z4776⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z6020 u68 68),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1818,(R Z7087 u71 71),Z1818,Z1818⟩,Z3009,Z4973⟩,⟨⟨(R u83 (R u67 Z968 67) 83),Z6484,(R u83 (R u67 Z968 67) 83),(R u83 (R u67 Z968 67) 83)⟩,⟨(R u98 Z2167 98),(R Z7272 u116 116),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3320,Z5195⟩,⟨⟨(R u96 Z1241 96),Z6700,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2361 48),(R (R Z7703 u89 89) u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3649,Z5407⟩⟩,⟨⟨⟨Z267,Z5764,Z267,Z267⟩,⟨(R u96 Z1559 96),Z6913,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2754,Z4906⟩,⟨⟨(R u11 Z569 11),Z6092,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨Z1934,(R (R Z7138 u71 71) u99 99),Z1934,Z1934⟩,(R Z3104 u116 116),Z5001⟩,⟨⟨Z1042,(R Z6532 u89 89),Z1042,Z1042⟩,⟨(R u11 Z2204 11),(R Z7514 u89 89),(R u11 Z2204 11),(R u11 Z2204 11)⟩,Z3372,Z5252⟩,⟨⟨Z1333,(R (R (R Z6739 u68 68) u71 71) u99 99),Z1333,Z1333⟩,⟨(R u48 Z2409 48),(R (R Z7771 u99 99) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3703,Z5505⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5832,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1606 96),Z6979,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2839,Z4931⟩,⟨⟨(R Z692 u13 13),(R Z6154 u71 71),(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R (R Z2025 u71 71) u99 99),(R (R Z7162 u71 71) u116 116),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,Z3155,Z5031⟩,⟨⟨Z1105,(R Z6606 u116 116),Z1105,Z1105⟩,⟨(R u48 Z2261 48),(R Z7547 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3454,Z5345⟩,⟨⟨(R u83 Z1395 83),(R (R Z6795 u68 68) u89 89),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u112 Z2475 112),(R Z7804 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3825,Z5560⟩⟩,⟨⟨⟨(R u1 Z426 1),Z5879,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1653 96),(R Z7024 u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u50 Z2961 50),Z4947⟩,⟨⟨Z777,(R Z6212 u116 116),Z777,Z777⟩,⟨(R u112 Z2073 112),Z7236,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3250,Z5078⟩,⟨⟨Z1164,Z6648,Z1164,Z1164⟩,⟨(R Z2318 u13 13),(R Z7636 u89 89),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3559,Z5372⟩,⟨⟨(R u96 Z1457 96),(R (R Z6852 u68 68) u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z7829,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3873,Z5665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5681,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1490 u13 13),(R (R Z6858 u68 68) u118 118),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u113 Z2612 113),(R Z7837 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4733⟩,⟨⟨Z474,(R Z5974 u68 68),Z474,Z474⟩,⟨(R u96 Z1658 96),Z7032,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2984,Z4952⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6383 u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7258 u99 99),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3264,Z5105⟩,⟨⟨(R Z1198 u71 71),(R Z6664 u116 116),(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u77 Z2337 77),(R Z7661 u116 116),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3589,Z5377⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5738,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1532 32),(R (R Z6890 u71 71) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2726 113),Z4820⟩,⟨⟨(R u11 Z516 11),Z6045,(R u11 Z516 11),(R u11 Z516 11)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7094 u71 71),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3047,Z4981⟩,⟨⟨(R u83 (R u67 Z979 67) 83),(R (R Z6500 u89 89) u99 99),(R u83 (R u67 Z979 67) 83),(R u83 (R u67 Z979 67) 83)⟩,⟨(R u98 Z2176 98),(R Z7284 u118 118),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3326,Z5201⟩,⟨⟨(R (R Z1278 u17 17) u57 57),(R Z6719 u68 68),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2377 112),(R (R Z7712 u89 89) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3663,Z5430⟩⟩,⟨⟨⟨Z293,Z5785,Z293,Z293⟩,⟨(R u32 Z1575 32),Z6951,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2807,Z4916⟩,⟨⟨(R Z617 u68 68),(R (R Z6128 u71 71) u89 89),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u98 Z1963 98),(R (R Z7146 u71 71) u116 116),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3121,Z5013⟩,⟨⟨Z1070,(R (R Z6580 u99 99) u116 116),Z1070,Z1070⟩,⟨(R Z2236 u99 99),(R Z7520 u89 89),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3393,Z5317⟩,⟨⟨Z1351,(R (R Z6744 u68 68) u71 71),Z1351,Z1351⟩,⟨(R u112 Z2432 112),(R (R Z7783 u99 99) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3733,Z5534⟩⟩,⟨⟨⟨Z360,Z5855,Z360,Z360⟩,⟨(R u32 Z1642 32),(R Z7005 u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2892 u116 116) u118 118),Z4936⟩,⟨⟨(R u77 Z702 77),(R Z6164 u71 71),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u48 Z2041 48),(R Z7204 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3184,Z5036⟩,⟨⟨Z1126,Z6616,Z1126,Z1126⟩,⟨(R u112 Z2279 112),(R Z7553 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3512,Z5355⟩,⟨⟨(R u32 Z1420 32),(R Z6804 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2481 112),(R Z7811 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3855,Z5581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5706,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u77 Z1506 77),(R Z6865 u68 68),(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u50 Z2640 50),(R Z7844 u118 118),(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z4745⟩,⟨⟨Z480,(R Z5998 u68 68),Z480,Z480⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z7042 u71 71) u89 89),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R Z2994 u114 114),Z4966⟩,⟨⟨Z883,(R Z6460 u99 99),Z883,Z883⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7263 u99 99),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u48 (R u32 Z3284 32) 48),Z5154⟩,⟨⟨(R u32 Z1216 32),(R Z6676 u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u77 Z2341 77),(R (R Z7673 u116 116) u118 118),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3615,Z5391⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5742,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1546 96),(R (R Z6895 u71 71) u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u50 Z2747 50),Z4868⟩,⟨⟨(R u11 Z531 11),Z6070,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨Z1900,(R (R (R Z7119 u71 71) u89 89) u99 99),Z1900,Z1900⟩,Z3051,Z4993⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R (R Z6510 u89 89) u116 116),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R u98 Z2180 98),(R Z7501 u89 89),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3333,Z5213⟩,⟨⟨Z1314,(R (R Z6726 u68 68) u118 118),Z1314,Z1314⟩,⟨(R u112 Z2387 112),(R Z7716 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3671,Z5466⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5815,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1580 32),Z6956,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2828,Z4924⟩,⟨⟨(R u77 Z660 77),(R Z6140 u71 71),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1989,(R (R Z7153 u71 71) u118 118),Z1989,Z1989⟩,Z3132,Z5017⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6588 u99 99),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z2241 u75 75) u99 99),Z7539,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,Z3424,Z5332⟩,⟨⟨(R Z1356 u89 89),(R (R Z6753 u68 68) u89 89),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2436 112),(R (R Z7787 u99 99) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3759,Z5540⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5861,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1646 96),(R Z7010 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2930 113),Z4940⟩,⟨⟨Z723,Z6186,Z723,Z723⟩,⟨(R u112 Z2058 112),(R Z7210 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3211,Z5053⟩,⟨⟨Z1142,(R Z6630 u116 116),Z1142,Z1142⟩,⟨(R u112 Z2286 112),(R Z7557 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3522,Z5360⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z6830 u68 68) u89 89) u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2485 112),(R Z7820 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3862,Z5592⟩⟩⟩,⟨⟨⟨⟨Z152,Z5712,Z152,Z152⟩,⟨(R Z1514 u89 89),(R (R Z6873 u68 68) u116 116),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2646,(R Z7848 u118 118),Z2646,Z2646⟩,Z4769⟩,⟨⟨Z501,(R Z6004 u68 68),Z501,Z501⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7047 u71 71) u116 116),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2999,Z4970⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6472 u116 116),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z2158 u34 34),Z7268,(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u112 (R u96 Z3310 96) 112),Z5189⟩,⟨⟨(R u96 Z1232 96),(R Z6688 u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2352 48),(R (R Z7698 u89 89) u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3644,Z5403⟩⟩,⟨⟨⟨Z261,Z5750,Z261,Z261⟩,⟨(R u96 Z1556 96),(R Z6906 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u50 Z2751 50),Z4903⟩,⟨⟨(R u11 (R Z538 u3 3) 11),(R Z6082 u118 118),(R u11 (R Z538 u3 3) 11),(R u11 (R Z538 u3 3) 11)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z7123 u71 71) u89 89) u118 118),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3078,Z4997⟩,⟨⟨(R u83 Z1016 83),(R Z6524 u89 89),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u11 Z2193 11),(R Z7507 u118 118),(R u11 Z2193 11),(R u11 Z2193 11)⟩,Z3341,Z5229⟩,⟨⟨Z1327,(R (R Z6731 u68 68) u71 71),Z1327,Z1327⟩,⟨(R u48 Z2402 48),(R (R Z7724 u89 89) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3697,Z5482⟩⟩,⟨⟨⟨Z310,Z5825,Z310,Z310⟩,⟨(R u96 Z1602 96),Z6975,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2836,Z4928⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R (R Z6148 u71 71) u116 116),(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨Z1996,(R (R Z7159 u71 71) u116 116),Z1996,Z1996⟩,Z3152,Z5021⟩,⟨⟨Z1101,(R Z6598 u99 99),Z1101,Z1101⟩,⟨(R u48 Z2248 48),Z7544,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3430,Z5340⟩,⟨⟨(R u11 Z1372 11),(R Z6760 u68 68),(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨(R u112 Z2472 112),(R Z7797 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3820,Z5547⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5870,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1650 96),Z7018,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2946,Z4944⟩,⟨⟨(R Z748 u13 13),Z6202,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u112 Z2067 112),Z7231,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3235,Z5058⟩,⟨⟨Z1148,Z6642,Z1148,Z1148⟩,⟨Z2306,Z7564,Z2306,Z2306⟩,Z3531,Z5366⟩,⟨⟨(R u96 Z1451 96),(R (R Z6849 u68 68) u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2515 113),(R Z7824 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3870,Z5612⟩⟩⟩,⟨⟨⟨⟨Z159,Z5726,Z159,Z159⟩,⟨(R u32 Z1522 32),(R Z6879 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2719 113),Z4778⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z6022 u68 68),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1828,(R Z7088 u71 71),Z1828,Z1828⟩,Z3018,Z4974⟩,⟨⟨(R u83 Z969 83),Z6486,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z2169,(R Z7273 u118 118),Z2169,Z2169⟩,Z3321,Z5196⟩,⟨⟨(R u96 Z1242 96),Z6704,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2362 48),(R (R Z7704 u89 89) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3651,Z5414⟩⟩,⟨⟨⟨Z268,Z5765,Z268,Z268⟩,⟨(R u96 Z1560 96),Z6915,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2787,Z4907⟩,⟨⟨(R (R Z612 u68 68) u75 75),(R Z6102 u71 71),(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R Z1950 u34 34),(R (R (R Z7139 u71 71) u99 99) u116 116),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3105,Z5002⟩,⟨⟨Z1044,(R Z6570 u99 99),Z1044,Z1044⟩,⟨(R u11 Z2205 11),(R Z7515 u89 89),(R u11 Z2205 11),(R u11 Z2205 11)⟩,Z3375,Z5269⟩,⟨⟨Z1347,(R (R Z6740 u68 68) u71 71),Z1347,Z1347⟩,⟨(R u112 Z2428 112),(R (R Z7776 u99 99) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3704,Z5508⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5833,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1607 96),Z6980,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2841,Z4932⟩,⟨⟨(R Z693 u13 13),(R Z6156 u71 71),(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R (R Z2026 u71 71) u99 99),(R (R Z7163 u71 71) u118 118),(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,Z3156,Z5032⟩,⟨⟨Z1114,(R Z6608 u116 116),Z1114,Z1114⟩,⟨(R u112 Z2269 112),Z7549,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3455,Z5346⟩,⟨⟨(R u83 Z1404 83),(R Z6798 u68 68),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u112 Z2476 112),(R Z7805 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3827,Z5562⟩⟩,⟨⟨⟨Z459,(R Z5883 u71 71),Z459,Z459⟩,⟨(R u96 Z1654 96),(R Z7026 u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2962,Z4948⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6216 u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u112 Z2074 112),(R (R Z7239 u89 89) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3255,Z5080⟩,⟨⟨(R u83 Z1181 83),Z6652,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u77 Z2328 77),(R (R Z7637 u89 89) u116 116),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3560,Z5373⟩,⟨⟨(R u96 Z1458 96),(R (R Z6853 u68 68) u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R (R Z7833 u116 116) u118 118),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3874,Z5666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z5684,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨(R u77 Z1500 77),(R Z6859 u68 68),(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z7840 u116 116),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z4736⟩,⟨⟨Z475,(R Z5982 u68 68),Z475,Z475⟩,⟨(R u98 Z1749 98),Z7034,(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2985,Z4956⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6450 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z7259 u99 99) u116 116),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,(R u48 (R u32 Z3274 32) 48),Z5128⟩,⟨⟨(R u32 Z1203 32),(R Z6666 u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2338,(R Z7662 u118 118),Z2338,Z2338⟩,Z3595,Z5379⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1533 32),(R (R Z6892 u71 71) u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2731 u118 118),Z4843⟩,⟨⟨(R u11 Z518 11),Z6047,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7110 u71 71),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3048,Z4983⟩,⟨⟨(R u83 Z980 83),(R Z6502 u89 89),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R u98 Z2177 98),Z7288,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3327,Z5202⟩,⟨⟨(R (R Z1279 u17 17) u57 57),(R (R Z6720 u68 68) u89 89),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u112 Z2378 112),(R (R Z7713 u89 89) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3665,Z5453⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5787,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1576 32),Z6952,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2810 u51 51) u53 53),Z4921⟩,⟨⟨(R u77 Z647 77),(R (R Z6134 u71 71) u99 99),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u98 Z1968 98),(R (R Z7147 u71 71) u118 118),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R (R Z3127 u53 53) u57 57),Z5014⟩,⟨⟨Z1072,(R (R Z6582 u99 99) u118 118),Z1072,Z1072⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z7521 u89 89),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,Z3395,Z5319⟩,⟨⟨Z1353,(R (R Z6746 u68 68) u71 71),Z1353,Z1353⟩,⟨(R u112 Z2433 112),(R (R Z7784 u99 99) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3738,Z5536⟩⟩,⟨⟨⟨Z377,Z5856,Z377,Z377⟩,⟨(R u96 Z1643 96),(R Z7006 u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2921 113),Z4937⟩,⟨⟨(R u77 Z704 77),(R Z6168 u71 71),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u48 Z2047 48),Z7207,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3207,Z5042⟩,⟨⟨Z1127,Z6618,Z1127,Z1127⟩,⟨(R u112 Z2280 112),(R Z7554 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3515,Z5356⟩,⟨⟨(R u32 Z1426 32),(R Z6805 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2482 112),Z7813,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3858,Z5582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1507,(R (R (R Z6869 u68 68) u116 116) u118 118),Z1507,Z1507⟩,⟨(R u50 Z2641 50),(R Z7845 u118 118),(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z4751⟩,⟨⟨Z483,(R Z6001 u68 68),Z483,Z483⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z7044 u71 71) u99 99),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R Z2996 u114 114),Z4967⟩,⟨⟨(R u50 Z901 50),Z6462,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7264 u99 99),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u112 (R u96 Z3300 96) 112),Z5156⟩,⟨⟨(R u32 Z1219 32),(R Z6680 u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2342,(R Z7675 u116 116),Z2342,Z2342⟩,Z3616,Z5393⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5746,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1547 96),(R (R Z6896 u71 71) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2748,Z4870⟩,⟨⟨(R u11 (R Z533 u3 3) 11),Z6074,(R u11 (R Z533 u3 3) 11),(R u11 (R Z533 u3 3) 11)⟩,⟨Z1905,(R (R Z7120 u71 71) u89 89),Z1905,Z1905⟩,Z3054,Z4994⟩,⟨⟨Z989,(R (R Z6512 u89 89) u116 116),Z989,Z989⟩,⟨(R u98 Z2182 98),Z7504,(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z3335,Z5214⟩,⟨⟨Z1315,(R Z6727 u68 68),Z1315,Z1315⟩,⟨(R u112 Z2388 112),(R (R (R Z7718 u89 89) u116 116) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3672,Z5467⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5816,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1599 96),Z6957,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2833,Z4925⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R Z6142 u71 71),(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨Z1990,(R Z7154 u71 71),Z1990,Z1990⟩,Z3143,Z5018⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6590 u99 99),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z2242,(R Z7540 u116 116),Z2242,Z2242⟩,Z3425,Z5334⟩,⟨⟨Z1359,(R Z6757 u68 68),Z1359,Z1359⟩,⟨(R u112 Z2437 112),(R (R Z7788 u99 99) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3760,Z5541⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5863,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1647 96),(R Z7011 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2933 113),Z4941⟩,⟨⟨Z724,Z6188,Z724,Z724⟩,⟨(R u112 Z2061 112),Z7213,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3222,Z5055⟩,⟨⟨(R Z1143 u118 118),(R Z6632 u116 116),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u112 Z2287 112),(R Z7558 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3524,Z5362⟩,⟨⟨(R u96 Z1445 96),(R (R Z6832 u68 68) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2487 112),(R Z7821 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3866,Z5597⟩⟩⟩,⟨⟨⟨⟨Z153,Z5714,Z153,Z153⟩,⟨Z1519,(R (R Z6875 u68 68) u118 118),Z1519,Z1519⟩,⟨Z2647,Z7851,Z2647,Z2647⟩,Z4774⟩,⟨⟨Z504,(R (R Z6008 u68 68) u116 116),Z504,Z504⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7049 u71 71),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3005,Z4971⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6476 u118 118),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z2162 u34 34),Z7270,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3317,Z5193⟩,⟨⟨(R u96 Z1236 96),Z6692,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z7699 u89 89) u99 99) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3645,Z5404⟩⟩,⟨⟨⟨Z262,Z5751,Z262,Z262⟩,⟨(R u96 Z1557 96),Z6910,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u50 Z2752 50),Z4904⟩,⟨⟨(R u11 Z567 11),(R Z6084 u118 118),(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7124 u71 71) u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z3099 u116 116),Z4999⟩,⟨⟨(R u83 Z1017 83),(R Z6526 u89 89),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u11 Z2202 11),Z7509,(R u11 Z2202 11),(R u11 Z2202 11)⟩,Z3352,Z5235⟩,⟨⟨Z1328,(R (R Z6734 u68 68) u71 71),Z1328,Z1328⟩,⟨(R u48 Z2404 48),(R (R Z7725 u89 89) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3699,Z5484⟩⟩,⟨⟨⟨Z320,Z5826,Z320,Z320⟩,⟨(R u96 Z1603 96),(R Z6976 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2837,Z4929⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R (R Z6150 u71 71) u118 118),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨Z2017,(R (R Z7160 u71 71) u116 116),Z2017,Z2017⟩,Z3153,Z5029⟩,⟨⟨Z1102,(R Z6600 u99 99),Z1102,Z1102⟩,⟨(R u48 Z2254 48),Z7545,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3451,Z5342⟩,⟨⟨(R u11 Z1376 11),(R Z6762 u68 68),(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R u112 Z2473 112),Z7799,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3823,Z5548⟩⟩,⟨⟨⟨(R u11 (R u1 Z420 1) 11),Z5871,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨(R u96 Z1651 96),Z7020,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2958,Z4945⟩,⟨⟨(R u77 Z766 77),Z6204,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u112 Z2070 112),(R Z7232 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3236,Z5064⟩,⟨⟨Z1151,Z6644,Z1151,Z1151⟩,⟨Z2307,Z7565,Z2307,Z2307⟩,Z3533,Z5367⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z6850 u68 68) u99 99) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7825 u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3871,Z5649⟩⟩⟩,⟨⟨⟨⟨Z161,Z5728,Z161,Z161⟩,⟨(R u32 Z1523 32),(R Z6880 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2720 113),Z4805⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z6030 u71 71),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R Z1844 u34 34),(R (R Z7089 u71 71) u116 116),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R (R Z3023 u51 51) u57 57),Z4976⟩,⟨⟨(R u83 (R u67 Z970 67) 83),Z6488,(R u83 (R u67 Z970 67) 83),(R u83 (R u67 Z970 67) 83)⟩,⟨(R u98 Z2170 98),Z7274,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3322,Z5197⟩,⟨⟨(R u96 Z1244 96),Z6708,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2364 48),(R Z7705 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3654,Z5416⟩⟩,⟨⟨⟨Z269,Z5771,Z269,Z269⟩,⟨(R u96 Z1561 96),Z6916,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2795,Z4911⟩,⟨⟨(R (R Z613 u68 68) u75 75),(R Z6114 u71 71),(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u98 Z1951 98),(R (R (R Z7140 u71 71) u99 99) u118 118),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3108,Z5004⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z6572 u99 99),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u11 Z2208 11),(R (R Z7516 u89 89) u116 116),(R u11 Z2208 11),(R u11 Z2208 11)⟩,Z3378,Z5277⟩,⟨⟨Z1348,(R (R Z6741 u68 68) u71 71),Z1348,Z1348⟩,⟨(R u112 Z2429 112),(R (R Z7777 u99 99) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3706,Z5524⟩⟩,⟨⟨⟨Z353,Z5834,Z353,Z353⟩,⟨(R u96 Z1608 96),(R Z7001 u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2866,Z4933⟩,⟨⟨(R Z694 u13 13),(R Z6158 u71 71),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R Z2027 u71 71),(R (R Z7164 u71 71) u118 118),(R Z2027 u71 71),(R Z2027 u71 71)⟩,Z3157,Z5033⟩,⟨⟨Z1116,(R Z6610 u118 118),Z1116,Z1116⟩,⟨(R u112 Z2273 112),Z7550,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3456,Z5347⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z6799 u68 68),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2477 112),(R Z7807 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3828,Z5564⟩⟩,⟨⟨⟨Z471,(R Z5956 u68 68),Z471,Z471⟩,⟨(R u96 Z1655 96),(R Z7028 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2965,Z4949⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6366 u99 99),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2083,(R Z7241 u89 89),Z2083,Z2083⟩,Z3256,Z5092⟩,⟨⟨(R u83 Z1185 83),(R (R Z6656 u116 116) u118 118),(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨(R u77 Z2330 77),(R (R Z7638 u89 89) u118 118),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3561,Z5374⟩,⟨⟨Z1466,(R (R Z6855 u68 68) u99 99),Z1466,Z1466⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7834 u116 116) u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3875,Z5667⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18270 ok18270)
