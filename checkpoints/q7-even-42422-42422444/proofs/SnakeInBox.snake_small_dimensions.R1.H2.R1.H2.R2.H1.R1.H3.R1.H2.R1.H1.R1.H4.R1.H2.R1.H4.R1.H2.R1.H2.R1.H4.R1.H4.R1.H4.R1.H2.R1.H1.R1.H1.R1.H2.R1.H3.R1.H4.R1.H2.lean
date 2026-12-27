import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s18132 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043681238323460374586) (lf 90117) (lf 90117)) (node (lf 8120639529) (lf 84670582833166) (lf 8120639529) (lf 8120639529)) (node (lf 17114587351) (lf 134148606820422) (lf 17114587351) (lf 17114587351)) (lf 3391829)) (node (node (lf 30238650343447) (lf 88520081588236) (lf 30238650343447) (lf 30238650343447)) (node (lf 516153) (lf 882795691481792534) (lf 516153) (lf 516153)) (lf 111225898279994892218925104) (lf 981863889644052496)) (node (node (lf 303139) (lf 97867339808806) (lf 303139) (lf 303139)) (node (lf 990906280989720716) (lf 8560172040397571784730) (lf 990906280989720716) (lf 990906280989720716)) (lf 1153060609204125884) (lf 8043708236831480463376)) (node (node (lf 11879702701) (lf 76968364195852) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 945863679390810150) (lf 65426780905495) (lf 65426780905495)) (lf 3309861) (lf 8043708244528061857822))) (node (node (node (lf 109962438312080) (lf 9298140900131284402234) (lf 109962438312080) (lf 109962438312080)) (node (lf 11584834534455804051482) (lf 8187592718) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1826977) (lf 3178857)) (node (node (lf 32437673615371) (lf 97867339808782) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105529) (lf 97864722563094) (lf 2105529) (lf 2105529)) (lf 138555110105268) (lf 927836086473162787)) (node (node (lf 1324087979945549858) (lf 882803394304573490) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1818831) (lf 9002956948562189631514) (lf 1818831) (lf 1818831)) (lf 2105597) (lf 6346391615862070296604)) (node (node (lf 102816619602099) (lf 738667309400621068) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564384921) (lf 1108000964973576230) (lf 14564384921) (lf 14564384921)) (lf 3408175) (lf 9298239969427482083368))) (node (node (node (lf 112710479126669) (lf 8855401038958056620110) (lf 112710479126669) (lf 112710479126669)) (node (lf 8389107757) (lf 127550328717326) (lf 8389107757) (lf 8389107757)) (lf 66527500509225) (lf 3539313)) (node (node (lf 85837127663781805736280076) (lf 8658042894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561924391109) (lf 1108013059601661974) (lf 116561924391109) (lf 116561924391109)) (lf 1144050661371592886) (lf 1080976068271767587)) (node (node (lf 1532079) (lf 141301337702470) (lf 1532079) (lf 1532079)) (node (lf 14027432081) (lf 945846087204519972) (lf 14027432081) (lf 14027432081)) (lf 3449251) (lf 8043618171436002656284)) (node (node (lf 12685058227) (lf 8560172032700990390284) (lf 12685058227) (lf 12685058227)) (node (lf 122060489244826) (lf 97863783202866) (lf 122060489244826) (lf 122060489244826)) (lf 3440961) (lf 7896134300734210031662))) (node (node (node (lf 1187857) (lf 9371927891819419615318) (lf 1187857) (lf 1187857)) (node (lf 4228309023) (lf 8188166158) (lf 4228309023) (lf 4228309023)) (lf 68726792233005) (lf 3309947)) (node (node (lf 86441664369572614550798358) (lf 141297579507738) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 6107553869) (lf 801725399423041562) (lf 6107553869) (lf 6107553869)) (lf 1702429936701104218) (lf 1144052852273938467)) (node (node (lf 61027123585063) (lf 1157559260223012968) (lf 61027123585063) (lf 61027123585063)) (node (lf 14564368595) (lf 90168141332516) (lf 14564368595) (lf 14564368595)) (lf 3424537) (lf 6863008537417445982238)) (node (node (lf 65424633159703) (lf 115454224023566) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832803997) (lf 1044942873877610564) (lf 14832803997) (lf 14832803997)) (lf 3375433) (lf 9371864823832450269238)))) (node (node (node (node (lf 2483134469) (lf 9371864826031473524794) (lf 2483134469) (lf 2483134469)) (node (lf 12416639129) (lf 945846087204503566) (lf 12416639129) (lf 12416639129)) (node (lf 17114587295) (lf 115456103776338) (lf 17114587295) (lf 17114587295)) (lf 3408225)) (node (node (lf 1252047979033067543) (lf 945844441829752844) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 96718788214909369626001440) (lf 97859890626582) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2007157) (lf 981870486713819164)) (node (node (lf 29140078370853) (lf 10805100582) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989319) (lf 9076680874462378754074) (lf 6375989319) (lf 6375989319)) (lf 115457138711704186634616894) (lf 6862891440528599253016)) (node (node (lf 11879686313) (lf 945832893064790028) (lf 11879686313) (lf 11879686313)) (node (lf 135254830153943) (lf 107760327360550) (lf 135254830153943) (lf 135254830153943)) (lf 3309863) (lf 9150566932148176764958))) (node (node (node (lf 1812062219) (lf 9371873840927309676616) (lf 1812062219) (lf 1812062219)) (node (lf 105015911276699) (lf 1044932977064558606) (lf 105015911276699) (lf 105015911276699)) (lf 1810593) (lf 3244397)) (node (node (lf 10404368998033204142090) (lf 107760797122574) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9445588753034933305504) (lf 107759522054166) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2023543) (lf 918829986595848227)) (node (node (lf 31338833174565) (lf 945853789087875122) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965263) (lf 1044919783328120858) (lf 7583965263) (lf 7583965263)) (lf 3187075) (lf 7379409283991684235292)) (node (node (lf 12483723443) (lf 76970511876108) (lf 12483723443) (lf 12483723443)) (node (lf 1794139) (lf 134148204101670) (lf 1794139) (lf 1794139)) (lf 3195187) (lf 9371765739143089799212))) (node (node (node (lf 112160656195725) (lf 8855419053356566134862) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685107357) (lf 135247849635854) (lf 12685107357) (lf 12685107357)) (lf 136905372803273) (lf 3252619)) (node (node (lf 121506572230797) (lf 17247289366) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834058006599) (lf 1108019656671526934) (lf 47834058006599) (lf 47834058006599)) (lf 66528440393833) (lf 963883575726948387)) (node (node (lf 59927477723173) (lf 17247879238) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033618231379) (lf 1107975676205776932) (lf 50033618231379) (lf 50033618231379)) (lf 3162383) (lf 9371864809538799108124)) (node (node (lf 12416622757) (lf 1044912086343794700) (lf 12416622757) (lf 12416622757)) (node (lf 6241869853) (lf 945853785531105330) (lf 6241869853) (lf 6241869853)) (lf 3547567) (lf 9150548926545760272430))) (node (node (node (lf 11879456909) (lf 9298239996915272777818) (lf 11879456909) (lf 11879456909)) (node (lf 8523341855) (lf 738675003700232214) (lf 8523341855) (lf 8523341855)) (lf 1639378441399271468) (lf 3473789)) (node (node (lf 999903581619609754) (lf 88521021685786) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 181425459019852) (lf 84669643407386) (lf 181425459019852) (lf 181425459019852)) (lf 1702429936633724986) (lf 6862900443329807499280)) (node (node (lf 11142328850567662002190) (lf 141303619682412) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14295916741) (lf 90167336337444) (lf 14295916741) (lf 14295916741)) (lf 3195163) (lf 7379535385880762466334)) (node (node (lf 135802505322675) (lf 134148203397134) (lf 135802505322675) (lf 135802505322675)) (node (lf 1826911) (lf 115456103563334) (lf 1826911) (lf 1826911)) (lf 3195211) (lf 9150512902146787754038)))) (node (node (node (node (lf 1253521) (lf 9298086856935755857978) (lf 1253521) (lf 1253521)) (node (lf 16711622837) (lf 107756703236110) (lf 16711622837) (lf 16711622837)) (lf 1056857) (lf 3514795)) (node (node (lf 10330573028833030774806) (lf 1157559254048997388) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564833) (lf 7248068630) (lf 1564833) (lf 1564833)) (lf 1675407239156768852) (lf 918821190502735902)) (node (node (lf 10773132750418740527108) (lf 115457378631718) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 61029271330887) (lf 84669643669530) (lf 61029271330887) (lf 61029271330887)) (lf 140754602934462) (lf 7895918115857467949080)) (node (node (lf 16174686377) (lf 76974001340428) (lf 16174686377) (lf 16174686377)) (node (lf 8120901717) (lf 7382548518) (lf 8120901717) (lf 8120901717)) (lf 3424553) (lf 9372080983420424912926))) (node (node (node (lf 15944059559941) (lf 9372081006510169096264) (lf 15944059559941) (lf 15944059559941)) (node (lf 4094124085) (lf 107756837699598) (lf 4094124085) (lf 4094124085)) (lf 2105553) (lf 3285391)) (node (node (lf 102265185861787) (lf 115459526115342) (lf 102265185861787) (lf 102265185861787)) (node (lf 46734143692805) (lf 7248330774) (lf 46734143692805) (lf 46734143692805)) (lf 69826975031351) (lf 1135002771930857507)) (node (node (lf 11879653541) (lf 141299190448178) (lf 11879653541) (lf 11879653541)) (node (lf 7583965257) (lf 1107970178648211482) (lf 7583965257) (lf 7583965257)) (lf 3252619) (lf 8043492070646436053020)) (node (node (lf 11363464596172608782372) (lf 1098955282677284876) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8255135771) (lf 8188182566) (lf 8255135771) (lf 8255135771)) (lf 3391797) (lf 8043744281021662281772))) (node (node (node (lf 918828892453732493) (lf 9298239990318203011150) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16980091061) (lf 1098993765584617486) (lf 16980091061) (lf 16980091061)) (lf 136355549880520) (lf 3449251)) (node (node (lf 17044242358287) (lf 141302814277654) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167328839) (lf 738675005982015514) (lf 179226167328839) (lf 179226167328839)) (lf 136905775554793) (lf 1144027563506122787)) (node (node (lf 11068532865974057410572) (lf 141301337915474) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 120410953392339) (lf 8560172045895129923620) (lf 120410953392339) (lf 120410953392339)) (lf 3408145) (lf 9372080982320913285148)) (node (node (lf 9002857885867424759972) (lf 1044912086746726412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241755165) (lf 97864723054642) (lf 6241755165) (lf 6241755165)) (lf 3260741) (lf 9372080992216517935150))) (node (node (node (lf 12147990681) (lf 9372081028500401651824) (lf 12147990681) (lf 12147990681)) (node (lf 17114325179) (lf 945840589646282774) (lf 17114325179) (lf 17114325179)) (lf 69826438094895) (lf 3383707)) (node (node (lf 270367) (lf 1157559254988521498) (lf 270367) (lf 270367)) (node (lf 1679437) (lf 84670582931482) (lf 1679437) (lf 1679437)) (lf 68727329366077) (lf 9297870661063897497616)) (node (node (lf 3288719401) (lf 141303619682414) (lf 3288719401) (lf 3288719401)) (node (lf 9003002018649834406084) (lf 945853783786012710) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326235) (lf 7896044219945569435678)) (node (node (lf 1515577) (lf 84664945688590) (lf 1515577) (lf 1515577)) (node (lf 8523604055) (lf 127550731649094) (lf 8523604055) (lf 8523604055)) (lf 3391821) (lf 9298122883533751631926)))) (node (node (node (node (lf 1646745) (lf 9298122885732774887482) (lf 1646745) (lf 1646745)) (node (lf 1531963) (lf 7248068622) (lf 1531963) (lf 1531963)) (lf 1827037) (lf 3228003)) (node (node (lf 1269787) (lf 90170758299662) (lf 1269787) (lf 1269787)) (node (lf 1548449) (lf 882803388063301654) (lf 1548449) (lf 1548449)) (lf 139104933028053) (lf 1144001175226703902)) (node (node (lf 11544101029) (lf 17247879206) (lf 11544101029) (lf 11544101029)) (node (lf 14899871951) (lf 84670583193626) (lf 14899871951) (lf 14899871951)) (lf 1056893) (lf 8043618169236979400728)) (node (node (lf 11289668611578937106466) (lf 945832893064855564) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 8120901657) (lf 1044950569250865190) (lf 8120901657) (lf 8120901657)) (lf 3375405) (lf 8855274917277769089064))) (node (node (node (lf 42334217707533) (lf 9372026965513663807564) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094074925) (lf 107759522054158) (lf 4094074925) (lf 4094074925)) (lf 1908841) (lf 3441009)) (node (node (lf 119859250970779) (lf 141303619682318) (lf 119859250970779) (lf 119859250970779)) (node (lf 1459212463588810756) (lf 8187854870) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 140204444672183) (lf 981884780365135907)) (node (node (lf 1044936280432255140) (lf 107760797139012) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 16174948559) (lf 84670583521306) (lf 16174948559) (lf 16174948559)) (lf 3326211) (lf 9371657643955939688476)) (node (node (lf 101716973740197) (lf 7748434228663000907788) (lf 101716973740197) (lf 101716973740197)) (node (lf 999920078253867162) (lf 882803390747803698) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391803) (lf 9372080991117006307372))) (node (node (node (lf 43433863667727) (lf 9372026969911710318676) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564735) (lf 127551536955406) (lf 1564735) (lf 1564735)) (lf 1117024664621220008) (lf 3187075)) (node (node (lf 52231030431771) (lf 141303753916438) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729259987013) (lf 738675008666370074) (lf 57729259987013) (lf 57729259987013)) (lf 69827377979483) (lf 1135026961187029027)) (node (node (lf 11611185293) (lf 115459526443090) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 90167201808420) (lf 1744981) (lf 1744981)) (lf 3522833) (lf 8043555122140730982430)) (node (node (lf 30239992635415) (lf 2550317070) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353243) (lf 107760327376964) (lf 16980353243) (lf 16980353243)) (lf 3211591) (lf 9372026952319524274228))) (node (node (node (lf 12080873624) (lf 10805583994) (lf 12080873624) (lf 12080873624)) (node (lf 12819226783) (lf 1098962979258581014) (lf 12819226783) (lf 12819226783)) (lf 1974385) (lf 711647908310794256)) (node (node (lf 1319071) (lf 141298250334244) (lf 1319071) (lf 1319071)) (node (lf 7315496973) (lf 8560090975604278968346) (lf 7315496973) (lf 7315496973)) (lf 140754468896988) (lf 7896026197850478526480)) (node (node (lf 7583703085) (lf 141303753949302) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003847) (lf 1098976173398310950) (lf 65426781003847) (lf 65426781003847)) (lf 3359007) (lf 9297996769550045495326)) (node (node (lf 3825639465) (lf 1044919782924828686) (lf 3825639465) (lf 3825639465)) (node (lf 14967070927) (lf 134148204118086) (lf 14967070927) (lf 14967070927)) (lf 3227987) (lf 9150666024534118629430))))) (node (node (node (node (node (lf 286725) (lf 8855337977568157040698) (lf 286725) (lf 286725)) (node (lf 8120639513) (lf 90162503909390) (lf 8120639513) (lf 8120639513)) (node (lf 14967038111) (lf 135248118464582) (lf 14967038111) (lf 14967038111)) (lf 3424597)) (node (node (lf 47830836387863) (lf 801729253753634828) (lf 47830836387863) (lf 47830836387863)) (node (lf 516129) (lf 945846087204503574) (lf 516129) (lf 516129)) (lf 140753663492272) (lf 1143993478645309456)) (node (node (lf 319523) (lf 141299189956646) (lf 319523) (lf 319523)) (node (lf 120960239378572) (lf 882790196608270362) (lf 120960239378572) (lf 120960239378572)) (lf 2089087) (lf 9372026932528314974224)) (node (node (lf 11879702697) (lf 801717702841450508) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068499) (lf 107759522054182) (lf 135804653068499) (lf 135804653068499)) (lf 3326245) (lf 8043735266125826129950))) (node (node (node (lf 1006739467) (lf 9371927876426256826426) (lf 1006739467) (lf 1006739467)) (node (lf 12685107379) (lf 882803388063301646) (lf 12685107379) (lf 12685107379)) (lf 1810649) (lf 3211625)) (node (node (lf 50029859659787) (lf 141299189956622) (lf 50029859659787) (lf 50029859659787)) (node (lf 1450145) (lf 107756837699606) (lf 1450145) (lf 1450145)) (lf 136355885252788) (lf 981879282806915107)) (node (node (lf 1324087980348203042) (lf 97861232902177) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1712209) (lf 9076743924857162055706) (lf 1712209) (lf 1712209)) (lf 2105593) (lf 6641539521041959993372)) (node (node (lf 102266796671155) (lf 8560027917512914272268) (lf 102266796671155) (lf 102266796671155)) (node (lf 16711885013) (lf 115456908869670) (lf 16711885013) (lf 16711885013)) (lf 3440943) (lf 9372026945722454507560))) (node (node (node (lf 112711552868493) (lf 9150548944137946316878) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107741) (lf 7248330766) (lf 8389107741) (lf 8389107741)) (lf 1621361844068098120) (lf 3178869)) (node (node (lf 10478164998020239958028) (lf 17247977486) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13691846853) (lf 135247849947158) (lf 13691846853) (lf 13691846853)) (lf 136356019486902) (lf 1117004865827602467)) (node (node (lf 12483674284) (lf 141302814277702) (lf 12483674284) (lf 12483674284)) (node (lf 16174948553) (lf 90167201546276) (lf 16174948553) (lf 16174948553)) (lf 3482023) (lf 9150422815860589019164)) (node (node (lf 12148170917) (lf 882782500161093644) (lf 12148170917) (lf 12148170917)) (node (lf 1810525) (lf 97863917420594) (lf 1810525) (lf 1810525)) (lf 3473729) (lf 8043708253324154880046))) (node (node (node (lf 82209907429036952849072140) (lf 9372026971011221946454) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341879) (lf 134148204118030) (lf 8523341879) (lf 8523341879)) (lf 1639378441600868428) (lf 3342715)) (node (node (lf 86441664369572614550798350) (lf 945844442769276954) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5302231051) (lf 882790193923670042) (lf 5302231051) (lf 5302231051)) (lf 1702429936701104186) (lf 7895891089861657165840)) (node (node (lf 61026049777679) (lf 1157560359734657128) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206611) (lf 945846088949710884) (lf 134705007206611) (lf 134705007206611)) (lf 3473689) (lf 7896026205547059920926)) (node (node (lf 93694038668630720082395158) (lf 127550328324110) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980353229) (lf 1098986069003452484) (lf 16980353229) (lf 16980353229)) (lf 3457353) (lf 7896134305132256542774)))) (node (node (node (node (lf 4630618117) (lf 7896134307331279798330) (lf 4630618117) (lf 4630618117)) (node (lf 16711622839) (lf 90167201529870) (lf 16711622839) (lf 16711622839)) (node (lf 778329) (lf 1098993765584846930) (lf 778329) (lf 778329)) (lf 3440993)) (node (node (lf 1252047979033116695) (lf 1157540562351046668) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1564861) (lf 107756703236118) (lf 1564861) (lf 1564861)) (lf 68727597867093) (lf 1134992876326117404)) (node (node (lf 29139809902597) (lf 17247551526) (lf 29139809902597) (lf 29139809902597)) (node (lf 7449731143) (lf 882790197547794458) (lf 7449731143) (lf 7449731143)) (lf 115457138711701987074490430) (lf 7895909108658213191704)) (node (node (lf 11879686289) (lf 1044912086343335948) (lf 11879686289) (lf 11879686289)) (node (lf 5973401685) (lf 115454224416806) (lf 5973401685) (lf 5973401685)) (lf 3326247) (lf 9298140884738121613342))) (node (node (node (lf 122891) (lf 9298239987019668127816) (lf 122891) (lf 122891)) (node (lf 12819325083) (lf 97863917256718) (lf 12819325083) (lf 12819325083)) (lf 1777873) (lf 3260781)) (node (node (lf 10404369013426366930954) (lf 10805100558) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1613893) (lf 1098986069003108374) (lf 1613893) (lf 1613893)) (lf 69827109511255) (lf 927837185984806947)) (node (node (lf 57727112241189) (lf 1157540564901183538) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465169) (lf 9003056027753991962650) (lf 5436465169) (lf 5436465169)) (lf 3195139) (lf 7526983236581629083676)) (node (node (lf 12483739827) (lf 945832893064986636) (lf 12483739827) (lf 12483739827)) (node (lf 8255135827) (lf 8188166182) (lf 8255135827) (lf 8255135827)) (lf 3277107) (lf 8043618180232095678508))) (node (node (node (lf 112161729937549) (lf 9150566958536455831630) (lf 112161729937549) (lf 112161729937549)) (node (lf 16980091067) (lf 8187854862) (lf 16980091067) (lf 16980091067)) (lf 136905372803241) (lf 3277175)) (node (node (lf 14832345229) (lf 141299189956630) (lf 14832345229) (lf 14832345229)) (node (lf 1468220762757857351) (lf 134148606820374) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 113643749955258445950812216) (lf 981897974504865827)) (node (node (lf 59926403915789) (lf 141303753916486) (lf 59926403915789) (lf 59926403915789)) (node (lf 185823237144659) (lf 90168141070372) (lf 185823237144659) (lf 185823237144659)) (lf 3211535) (lf 9298140883638609985564)) (node (node (lf 16443187381) (lf 1098955282677547020) (lf 16443187381) (lf 16443187381)) (node (lf 6241820749) (lf 945853785665323058) (lf 6241820749) (lf 6241820749)) (lf 3178821) (lf 9371909855430677545006))) (node (node (node (lf 14026940557) (lf 9372026973210245202010) (lf 14026940557) (lf 14026940557)) (node (lf 12819325111) (lf 801725399422943254) (lf 12819325111) (lf 12819325111)) (lf 69826572574799) (lf 3506557)) (node (node (lf 999903581619609754) (lf 141297579819034) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 181424653697034) (lf 84669777625114) (lf 181424653697034) (lf 181424653697034)) (lf 2072701) (lf 7526983229984559317008)) (node (node (lf 12752126127) (lf 141303753916524) (lf 12752126127) (lf 12752126127)) (node (lf 16443416787) (lf 90168141660196) (lf 16443416787) (lf 16443416787)) (lf 3244315) (lf 7527109338470707314718)) (node (node (lf 104465954169010) (lf 135247849242638) (lf 104465954169010) (lf 104465954169010)) (node (lf 6376087639) (lf 1098993765584617542) (lf 6376087639) (lf 6376087639)) (lf 3244363) (lf 9298086854736732602422)))) (node (node (node (node (lf 1384593) (lf 9371873833230728282170) (lf 1384593) (lf 1384593)) (node (lf 12416524441) (lf 4697931790) (lf 12416524441) (lf 12416524441)) (lf 729121) (lf 3539297)) (node (node (lf 1261056277933719577) (lf 88520082276364) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 2105535) (lf 7382286358) (lf 2105535) (lf 2105535)) (lf 1675407239156768820) (lf 927828389891694622)) (node (node (lf 99517413531813) (lf 141301337702438) (lf 99517413531813) (lf 99517413531813)) (node (lf 61028197523471) (lf 84669777887258) (lf 61028197523471) (lf 61028197523471)) (lf 1153061708849987774) (lf 8043492068447412797464)) (node (node (lf 16174686353) (lf 693631310174011404) (lf 16174686353) (lf 16174686353)) (node (lf 5973385241) (lf 134148203790374) (lf 5973385241) (lf 5973385241)) (lf 3457321) (lf 9371765736944066543656))) (node (node (node (lf 42332338626565) (lf 9371900864724097204300) (lf 42332338626565) (lf 42332338626565)) (node (lf 4094124077) (lf 945863679390810126) (lf 4094124077) (lf 4094124077)) (lf 1712289) (lf 3309935)) (node (node (lf 119857371906203) (lf 141301337702414) (lf 119857371906203) (lf 119857371906203)) (node (lf 46734412128261) (lf 7382548502) (lf 46734412128261) (lf 46734412128261)) (lf 1684412239320891446) (lf 1144009971319816227)) (node (node (lf 128104984289445) (lf 1157560356110778418) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436416017) (lf 84670583504922) (lf 5436416017) (lf 5436416017)) (lf 3260675) (lf 8855148809891132719132)) (node (node (lf 11363716799950966136882) (lf 76974001537036) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510733439131) (lf 134148606820390) (lf 121510733439131) (lf 121510733439131)) (lf 3424565) (lf 9298140892434703007788))) (node (node (node (lf 25840603766799) (lf 9372026966613175435342) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992669) (lf 115456908869646) (lf 12684992669) (lf 12684992669)) (lf 136355549880488) (lf 3473785)) (node (node (lf 34636696870935) (lf 17247862806) (lf 34636696870935) (lf 34636696870935)) (node (lf 1646665) (lf 7748371185964799000602) (lf 1646665) (lf 1646665)) (lf 9445854497302812229816) (lf 981902372551442467)) (node (node (lf 11879686309) (lf 141301337931858) (lf 11879686309) (lf 11879686309)) (node (lf 14363033811) (lf 882795694300626980) (lf 14363033811) (lf 14363033811)) (lf 3440913) (lf 6862945487022662680606)) (node (node (lf 1499191) (lf 9076842996352382992396) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 9076897060438632464434) (lf 8389369885) (lf 8389369885)) (lf 3293509) (lf 9371765743541136310324))) (node (node (node (lf 14295474329) (lf 9372081032898448162936) (lf 14295474329) (lf 14295474329)) (node (lf 12819292335) (lf 1044919782924828694) (lf 12819292335) (lf 12819292335)) (lf 1648386740367253582) (lf 3473791)) (node (node (lf 270365) (lf 88521021800474) (lf 270365) (lf 270365)) (node (lf 7315529805) (lf 7231925402294775332890) (lf 7315529805) (lf 7315529805)) (lf 114852675792889672658288700) (lf 7895963147455695224848)) (node (node (lf 3288719377) (lf 141303753916526) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 1044932977064558630) (lf 1761367) (lf 1761367)) (lf 3391773) (lf 8043618172535514284062)) (node (node (lf 3825655861) (lf 882790193923571726) (lf 3825655861) (lf 3825655861)) (node (lf 8523604047) (lf 7382859846) (lf 8523604047) (lf 8523604047)) (lf 3490127) (lf 9371909859828724056118)))) (node (node (node (node (lf 1646761) (lf 9371909862027747311674) (lf 1646761) (lf 1646761)) (node (lf 33539064487963) (lf 7382286350) (lf 33539064487963) (lf 33539064487963)) (lf 1827033) (lf 3260771)) (node (node (lf 32437673631771) (lf 10804838414) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105533) (lf 97861232902166) (lf 2105533) (lf 2105533)) (lf 139104933028021) (lf 918826688060915747)) (node (node (lf 12080971941) (lf 141303619682342) (lf 12080971941) (lf 12080971941)) (node (lf 1704143) (lf 8560235090792355086362) (lf 1704143) (lf 1704143)) (lf 1056889) (lf 9371864807339775852568)) (node (node (lf 1378131176279400482) (lf 76973061881868) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14564384981) (lf 115455969345574) (lf 14564384981) (lf 14564384981)) (lf 3391789) (lf 9150422822457658785832))) (node (node (node (lf 42333143932933) (lf 9372062994310682837068) (lf 42333143932933) (lf 42333143932933)) (node (lf 4094074909) (lf 1098986069003108366) (lf 4094074909) (lf 4094074909)) (lf 66528037642313) (lf 3457393)) (node (node (lf 1286173) (lf 141303753916430) (lf 1286173) (lf 1286173)) (node (lf 1459212463857246212) (lf 115455969345558) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 136905775308983) (lf 981886979388424227)) (node (node (lf 12550791341) (lf 1157552660737228868) (lf 12550791341) (lf 12550791341)) (node (lf 14027448465) (lf 1098962979661971482) (lf 14027448465) (lf 14027448465)) (lf 3350935) (lf 7527091322972686172188)) (node (node (lf 12416622771) (lf 801717706734059532) (lf 12416622771) (lf 12416622771)) (node (lf 999920078253867162) (lf 882803390882021426) (lf 999920078253867162) (lf 999920078253867162)) (lf 3350935) (lf 7896026214343152943150))) (node (node (node (lf 9961593097067841052682) (lf 8855419057754612645974) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4228341815) (lf 7382859790) (lf 4228341815) (lf 4228341815)) (lf 68727060930637) (lf 3219847)) (node (node (lf 34636696838159) (lf 10805526550) (lf 34636696838159) (lf 34636696838159)) (node (lf 12101532535098593321028) (lf 9002749782979330211866) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 69827377979451) (lf 1144034160575987747)) (node (node (lf 12684992653) (lf 141301338030162) (lf 12684992653) (lf 12684992653)) (node (lf 64327135158341) (lf 90167336026148) (lf 64327135158341) (lf 64327135158341)) (lf 3211543) (lf 8043564129339985739806)) (node (node (lf 65424633258023) (lf 97859890495502) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 945863681269973060) (lf 14832853149) (lf 14832853149)) (lf 3260743) (lf 8043618185729653817398))) (node (node (node (lf 14228357272) (lf 88520081391628) (lf 14228357272) (lf 14228357272)) (node (lf 17114325167) (lf 1107970178647539734) (lf 17114325167) (lf 17114325167)) (lf 62129856946281) (lf 783705503086960656)) (node (node (lf 1319069) (lf 882795697723179044) (lf 1319069) (lf 1319069)) (node (lf 59928551661581) (lf 801725404254978074) (lf 59928551661581) (lf 59928551661581)) (lf 140754468896956) (lf 9371765723749927010320)) (node (node (lf 3288670225) (lf 76967290454028) (lf 3288670225) (lf 3288670225)) (node (lf 47834326425623) (lf 1107983372787269670) (lf 47834326425623) (lf 47834326425623)) (lf 3178789) (lf 9371783745845017919518)) (node (node (lf 3825639449) (lf 84669643309070) (lf 3825639449) (lf 3825639449)) (node (lf 17114587355) (lf 135247849963590) (lf 17114587355) (lf 17114587355)) (lf 3277139) (lf 9372026953419035902006))))) (node (node (node (node (node (lf 286731) (lf 8043699252721969889338) (lf 286731) (lf 286731)) (node (lf 12416639157) (lf 882795691481792526) (lf 12416639157) (lf 12416639157)) (node (lf 17114587343) (lf 1044950569653698642) (lf 17114587343) (lf 17114587343)) (lf 3318163)) (node (node (lf 47832447049751) (lf 882794047046451212) (lf 47832447049751) (lf 47832447049751)) (node (lf 499761) (lf 90167335747606) (lf 499761) (lf 499761)) (lf 140753663295664) (lf 981868287690563608)) (node (node (lf 417827) (lf 107762944606246) (lf 417827) (lf 417827)) (node (lf 990906280989720716) (lf 882790196742488090) (lf 990906280989720716) (lf 990906280989720716)) (lf 69827243729007) (lf 9372080975723843518480)) (node (node (lf 11879702673) (lf 882782497342078988) (lf 11879702673) (lf 11879702673)) (node (lf 1108007568621101266) (lf 1098986069003108390) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3211559) (lf 8043744273325080887326))) (node (node (node (lf 1812045835) (lf 9150666026733141884986) (lf 1812045835) (lf 1812045835)) (node (lf 12685107355) (lf 97861232902158) (lf 12685107355) (lf 12685107355)) (lf 1810641) (lf 3178861)) (node (node (lf 50031738740763) (lf 107756703195150) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 945863679390810134) (lf 2105521) (lf 2105521)) (lf 138554908508340) (lf 1080958476085461027)) (node (node (lf 1384489) (lf 97867339972658) (lf 1384489) (lf 1384489)) (node (lf 5436465229) (lf 945840592331096090) (lf 5436465229) (lf 5436465229)) (lf 2105585) (lf 6715326497336932417564)) (node (node (lf 102266796671155) (lf 738667312890281996) (lf 102266796671155) (lf 102266796671155)) (node (lf 14564368537) (lf 127550731649062) (lf 14564368537) (lf 14564368537)) (lf 3457327) (lf 9372062974519473537064))) (node (node (node (lf 112711552966797) (lf 9298122896727891165262) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107381) (lf 7382548494) (lf 12685107381) (lf 12685107381)) (lf 1621357445551554600) (lf 3277173)) (node (node (lf 10537361549) (lf 88521021014038) (lf 10537361549) (lf 10537361549)) (node (lf 14228717765) (lf 134148204118038) (lf 14228717765) (lf 14228717765)) (lf 139654554370230) (lf 1135019264605519907)) (node (node (lf 1417261) (lf 10805411910) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 90167335764004) (lf 16174948497) (lf 16174948497)) (lf 3514795) (lf 9297996768450533867548)) (node (node (lf 134702322573477) (lf 9076680866765797359628) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241869901) (lf 1098976173398474802) (lf 6241869901) (lf 6241869901)) (lf 3506497) (lf 9371873826633658515502))) (node (node (node (lf 10035389090458612408334) (lf 9298276023513268551766) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4228243487) (lf 8188182542) (lf 4228243487) (lf 4228243487)) (lf 1639378441600868396) (lf 3391869)) (node (node (lf 104464343359642) (lf 1157540563290570778) (lf 104464343359642) (lf 104464343359642)) (node (lf 6107537419) (lf 84667093270554) (lf 6107537419) (lf 6107537419)) (lf 13946306041455445753914) (lf 5829873768000938803216)) (node (node (lf 11142112670088899641358) (lf 141302814425192) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832804051) (lf 945846089083928612) (lf 14832804051) (lf 14832804051)) (lf 3490073) (lf 8043600158137004769310)) (node (node (lf 93696104730989123407855654) (lf 7247937550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832738461) (lf 1044950569250865222) (lf 14832738461) (lf 14832738461)) (lf 3539273) (lf 8043708257722201391158)))) (node (node (node (node (lf 4630814725) (lf 8043708259921224646714) (lf 4630814725) (lf 4630814725)) (node (lf 12416622761) (lf 90167335747598) (lf 12416622761) (lf 12416622761)) (node (lf 761945) (lf 115456909099090) (lf 761945) (lf 761945)) (lf 3473761)) (node (node (lf 1253401) (lf 1044923633632083980) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 4697931798) (lf 1564857) (lf 1564857)) (lf 68727597867061) (lf 774706000279396382)) (node (node (lf 10773096719422698307588) (lf 115454224154657) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5302181903) (lf 945840589646643226) (lf 5302181903) (lf 5302181903)) (lf 140204310257855) (lf 8043483061248158040088)) (node (node (lf 16174686381) (lf 76973061816332) (lf 16174686381) (lf 16174686381)) (node (lf 8120901719) (lf 127550328717350) (lf 8120901719) (lf 8120901719)) (lf 3375401) (lf 9371927861033094037534))) (node (node (node (lf 221195) (lf 9372026963314640552008) (lf 221195) (lf 221195)) (node (lf 12550824091) (lf 1107983372787269646) (lf 12550824091) (lf 12550824091)) (lf 2105561) (lf 3211631)) (node (node (lf 10404369013426501148682) (lf 8657616910) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 46734412161093) (lf 107760327360534) (lf 46734412161093) (lf 46734412161093)) (lf 69827109511223) (lf 981880382318559267)) (node (node (lf 10920724719606218145828) (lf 1157552659529269298) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7583965261) (lf 1044919784133427226) (lf 7583965261) (lf 7583965261)) (lf 3219847) (lf 7822131141761518780444)) (node (node (lf 1482805) (lf 76973062012940) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 134148204118054) (lf 6107586587) (lf 6107586587)) (lf 3309875) (lf 9371864818334892130348))) (node (node (node (lf 918828892453732493) (lf 9298140911126400680014) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058221) (lf 115455969345550) (lf 12685058221) (lf 12685058221)) (lf 132506789159081) (lf 3408249)) (node (node (lf 8117414157133615939724) (lf 107762944606230) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 179225630408775) (lf 738675003834531866) (lf 179225630408775) (lf 179225630408775)) (lf 113643749955258445145505848) (lf 1080977167783411747)) (node (node (lf 11068316686594672459788) (lf 17247977542) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 185823505580115) (lf 882795691616272420) (lf 185823505580115) (lf 185823505580115)) (lf 3244303) (lf 9371927859933582409756)) (node (node (lf 12685058213) (lf 1107962482066505740) (lf 12685058213) (lf 12685058213)) (node (lf 6241820701) (lf 945853786470629426) (lf 6241820701) (lf 6241820701)) (lf 3195205) (lf 8855419035764380090414))) (node (node (node (lf 114910844559501) (lf 9298276037806919712880) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819325103) (lf 882790193923571734) (lf 12819325103) (lf 12819325103)) (lf 69826572574767) (lf 3539325)) (node (node (lf 122058542678175) (lf 141297579835418) (lf 122058542678175) (lf 122058542678175)) (node (lf 181425459003402) (lf 1098962979258679322) (lf 181425459003402) (lf 181425459003402)) (lf 68727732084845) (lf 7895918111459421437968)) (node (node (lf 1450033) (lf 10805526636) (lf 1450033) (lf 1450033)) (node (lf 16443449557) (lf 882803388063301670) (lf 16443449557) (lf 16443449557)) (lf 3277083) (lf 7600896314765679738910)) (node (node (lf 1107989974287311026) (lf 8187461646) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8523604059) (lf 1108000964973576262) (lf 8523604059) (lf 8523604059)) (lf 3293515) (lf 9371873831031705026614)))) (node (node (node (node (lf 1646737) (lf 8043735281518988918842) (lf 1646737) (lf 1646737)) (node (lf 16711622825) (lf 115454224154638) (lf 16711622825) (lf 16711622825)) (lf 663585) (lf 3162467)) (node (node (lf 1515673) (lf 10804707342) (lf 1515673) (lf 1515673)) (node (lf 1548473) (lf 135247849373718) (lf 1548473) (lf 1548473)) (lf 1675407238955171892) (lf 981871586225446942)) (node (node (lf 98967590600869) (lf 141302814277670) (lf 98967590600869) (lf 98967590600869)) (node (lf 100949364644900102929432590) (lf 1098962979258941466) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105473) (lf 7527091320773662916632)) (node (node (lf 1466419) (lf 882782497342144524) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 135247849635878) (lf 8120901705) (lf 8120901705)) (lf 3506473) (lf 7379535391378320605224))) (node (node (node (lf 24740957921293) (lf 9298140910026889052236) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124061) (lf 1044942872669356046) (lf 4094124061) (lf 4094124061)) (lf 9445732885817342951584) (lf 3375473)) (node (node (lf 981886983952629915) (lf 141302814277646) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1459212463857270853) (lf 134148203790358) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1684415537855774774) (lf 918833285130780707)) (node (node (lf 12416524453) (lf 141299190546482) (lf 12416524453) (lf 12416524453)) (node (lf 7583965201) (lf 1098962979259269146) (lf 7583965201) (lf 7583965201)) (lf 3293443) (lf 9150296715071022415900)) (node (node (lf 11363716797751741530148) (lf 7231925394598193938444) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122610245066907) (lf 882803388197666866) (lf 122610245066907) (lf 122610245066907)) (lf 3359031) (lf 9372026947921477763116))) (node (node (node (lf 43432789811215) (lf 9372062995410194464846) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091053) (lf 127550597431310) (lf 16980091053) (lf 16980091053)) (lf 131957033337000) (lf 3506553)) (node (node (lf 52228882915351) (lf 17247879190) (lf 52228882915351) (lf 52228882915351)) (node (lf 44535120453701) (lf 8560027925209495666714) (lf 44535120453701) (lf 44535120453701)) (lf 9445854497302006923448) (lf 1080983764853276707)) (node (node (lf 11879686285) (lf 1157559258746617938) (lf 11879686285) (lf 11879686285)) (node (lf 14631469267) (lf 882795695105933348) (lf 14631469267) (lf 14631469267)) (lf 3457297) (lf 8043537107742221467678)) (node (node (lf 31339772698647) (lf 1107962482066833420) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853205) (lf 945863679390826564) (lf 14832853205) (lf 14832853205)) (lf 3342661) (lf 8043618184630142189620))) (node (node (node (lf 14295670937) (lf 141302814277665) (lf 14295670937) (lf 14295670937)) (node (lf 12819292319) (lf 84669643309078) (lf 12819292319) (lf 12819292319)) (lf 1648386740367253550) (lf 3506559)) (node (node (lf 270361) (lf 141297579933722) (lf 270361) (lf 270361)) (node (lf 7315497029) (lf 801725400765317146) (lf 7315497029) (lf 7315497029)) (lf 114852675792889672121417788) (lf 8043564121643404345360)) (node (node (lf 7583703087) (lf 17247977582) (lf 7583703087) (lf 7583703087)) (node (lf 48934106488855) (lf 97863783039014) (lf 48934106488855) (lf 48934106488855)) (lf 3440925) (lf 8855274911780210950174)) (node (node (lf 3825655849) (lf 84667093172238) (lf 3825655849) (lf 3825655849)) (node (lf 8523603999) (lf 135247849947206) (lf 8523603999) (lf 8523603999)) (lf 3162451) (lf 9150566945342316298294)))) (node (node (node (node (lf 13490266257) (lf 8855419042361449857082) (lf 13490266257) (lf 13490266257)) (node (lf 67624059232283) (lf 134148203528206) (lf 67624059232283) (lf 67624059232283)) (lf 1827025) (lf 3309923)) (node (node (lf 50029859676187) (lf 8657354766) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 97863917256726) (lf 1515697) (lf 1515697)) (lf 136905641074869) (lf 981877083783626787)) (node (node (lf 12081004709) (lf 141303753916454) (lf 12081004709) (lf 12081004709)) (node (lf 14899871951) (lf 945840591391571994) (lf 14899871951) (lf 14899871951)) (lf 1056881) (lf 9372026936926361485336)) (node (node (lf 1378133375302656034) (lf 76974001405964) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14564384969) (lf 115456103563302) (lf 14564384969) (lf 14564384969)) (lf 3440941) (lf 9371846801737359360040))) (node (node (node (lf 42334217805837) (lf 9372081008709192351820) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107765) (lf 107760327360526) (lf 8389107765) (lf 8389107765)) (lf 66528037642281) (lf 3482023)) (node (node (lf 10478020867438799962124) (lf 8187551758) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 117111747322053) (lf 115456103563286) (lf 117111747322053) (lf 117111747322053)) (lf 139654621749462) (lf 927853678659469347)) (node (node (lf 1433773) (lf 141300398391364) (lf 1433773) (lf 1433773)) (node (lf 14027432137) (lf 1107970178916728858) (lf 14027432137) (lf 14027432137)) (lf 3416479) (lf 7896026204447548293148)) (node (node (lf 134702591025331) (lf 882782497476739084) (lf 134702591025331) (lf 134702591025331)) (node (lf 122060556427418) (lf 882803391687327794) (lf 122060556427418) (lf 122060556427418)) (lf 3375425) (lf 9150404811357684154414))) (node (node (node (lf 9961593105863934074890) (lf 9150566962934502342742) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4228341807) (lf 134148204101646) (lf 4228341807) (lf 4228341807)) (lf 68727060930605) (lf 3244411)) (node (node (lf 52228882882575) (lf 738678859909857306) (lf 52228882882575) (lf 52228882882575)) (node (lf 15638012101) (lf 9076536759274302636058) (lf 15638012101) (lf 15638012101)) (lf 68727731871803) (lf 1135039055815114787)) (node (node (lf 846773498580074636) (lf 141302814310504) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 64327672045637) (lf 1098968476817080356) (lf 64327672045637) (lf 64327672045637)) (lf 3277079) (lf 6862999530218191224862)) (node (node (lf 65424633258007) (lf 107756703105038) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832804045) (lf 945863682075279428) (lf 14832804045) (lf 14832804045)) (lf 3293511) (lf 9297996782744185028662))) (node (node (node (lf 14228553880) (lf 725164211797442572) (lf 14228553880) (lf 14228553880)) (node (lf 17114325151) (lf 84670582833174) (lf 17114325151) (lf 17114325151)) (lf 111225898279995991998988336) (lf 918813493921341456)) (node (node (lf 1319065) (lf 90170758578212) (lf 1319065) (lf 1319065)) (node (lf 100344827939109294114897932) (lf 882790194058133530) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1153060609204125884) (lf 8043618164838932889616)) (node (node (lf 7583703081) (lf 693631310173945868) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003799) (lf 97864722563110) (lf 65426781003799) (lf 65426781003799)) (lf 3195173) (lf 8043681222930297585694)) (node (node (lf 8120639541) (lf 1098962979258581006) (lf 8120639541) (lf 8120639541)) (node (lf 14967070879) (lf 8188182598) (lf 14967070879) (lf 14967070879)) (lf 3293523) (lf 9372062982216054931510))))) (node (node (node (node (node (lf 141839281766404) (lf 9298077849736501100602) (lf 141839281766404) (lf 141839281766404)) (node (lf 12416639145) (lf 90164651393038) (lf 12416639145) (lf 12416639145)) (node (lf 14966972575) (lf 1044950570459005010) (lf 14966972575) (lf 14966972575)) (lf 3375457)) (node (node (lf 1252030385236410391) (lf 88520081850380) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 401441) (lf 90168141053974) (lf 401441) (lf 401441)) (lf 1153054011328954544) (lf 918820090991108124)) (node (node (lf 1351717) (lf 141300398063654) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 9002893898167406329882) (lf 1695823) (lf 1695823)) (lf 69826975227999) (lf 5829873772398985314328)) (node (node (lf 16174686383) (lf 76970511679500) (lf 16174686383) (lf 16174686383)) (node (lf 122060287959250) (lf 1107993268392067110) (lf 122060287959250) (lf 122060287959250)) (lf 3260711) (lf 8855419026968287068190))) (node (node (node (lf 106507) (lf 9371864833728054919240) (lf 106507) (lf 106507)) (node (lf 12819325107) (lf 945853783786012686) (lf 12819325107) (lf 12819325107)) (lf 2105565) (lf 3195245)) (node (node (lf 50031738707979) (lf 107762944606222) (lf 50031738707979) (lf 50031738707979)) (node (lf 2105505) (lf 107759387836438) (lf 2105505) (lf 2105505)) (lf 1135043461982617780) (lf 1135001672419213347)) (node (node (lf 26940786663461) (lf 97865192489010) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465225) (lf 1044919783193903130) (lf 5436465225) (lf 5436465225)) (lf 3162371) (lf 6862900449926877265948)) (node (node (lf 12215287987) (lf 801717702841647116) (lf 12215287987) (lf 12215287987)) (node (lf 16711884953) (lf 7382859814) (lf 16711884953) (lf 16711884953)) (lf 3506479) (lf 9372080988917983051816))) (node (node (node (lf 94568470151309) (lf 9371909873022863589454) (lf 94568470151309) (lf 94568470151309)) (node (lf 12685107373) (lf 134148203790350) (lf 12685107373) (lf 12685107373)) (lf 1621361843598065704) (lf 3211639)) (node (node (lf 103914386186381) (lf 141297579147286) (lf 103914386186381) (lf 103914386186381)) (node (lf 14228750533) (lf 8188182550) (lf 14228750533) (lf 14228750533)) (lf 2039929) (lf 1144026463994478627)) (node (node (lf 59926672416805) (lf 17247862854) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 1098968476816818212) (lf 1728595) (lf 1728595)) (lf 3547567) (lf 9371783744745506291740)) (node (node (lf 16443154611) (lf 882782500966400012) (lf 16443154611) (lf 16443154611)) (node (lf 8389369947) (lf 97864722726962) (lf 8389369947) (lf 8389369947)) (lf 3522881) (lf 8043744282121173909550))) (node (node (node (lf 10035389090458612408332) (lf 9372081014206750490710) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8523341871) (lf 134148606820366) (lf 8523341871) (lf 8523341871)) (lf 1639371844329504812) (lf 3416479)) (node (node (lf 122056529404058) (lf 1157552657918656538) (lf 122056529404058) (lf 122056529404058)) (node (lf 6107553803) (lf 945840589646381082) (lf 6107553803) (lf 6107553803)) (lf 1702428837122097210) (lf 6715317483540607893520)) (node (node (lf 11142328850567662002214) (lf 17247879276) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 134704470319301) (lf 945846089889234980) (lf 134704470319301) (lf 134704470319301)) (lf 3522841) (lf 9371765731446508404766)) (node (node (lf 135802102669491) (lf 7382155278) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353181) (lf 115455969345606) (lf 16980353181) (lf 16980353181)) (lf 3162443) (lf 8855364996966898057270)))) (node (node (node (node (lf 1170973288927690757) (lf 8855364999165921312826) (lf 1170973288927690757) (lf 1170973288927690757)) (node (lf 12416622745) (lf 97859890626574) (lf 12416622745) (lf 12416622745)) (node (lf 761937) (lf 127551537004648) (lf 761937) (lf 761937)) (lf 3490145)) (node (node (lf 10330573028833030774806) (lf 141296640294924) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564849) (lf 115454224154646) (lf 1564849) (lf 1564849)) (lf 68727329169461) (lf 783713199668355102)) (node (node (lf 10773132748219717271556) (lf 115459526115366) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7449731087) (lf 1044919782925189146) (lf 7449731087) (lf 7449731087)) (lf 1153061708849987774) (lf 6862900447727854010392)) (node (node (lf 11879653521) (lf 1107962482066046988) (lf 11879653521) (lf 11879653521)) (node (lf 5973401625) (lf 7248330790) (lf 5973401625) (lf 5973401625)) (lf 3408169) (lf 9372026940224896368670))) (node (node (node (lf 1155085) (lf 9372062992111659581512) (lf 1155085) (lf 1155085)) (node (lf 855787295844221082) (lf 97864722563086) (lf 855787295844221082) (lf 855787295844221082)) (lf 1777825) (lf 3244399)) (node (node (lf 120409073901723) (lf 17247551502) (lf 120409073901723) (lf 120409073901723)) (node (lf 42336097181701) (lf 127550328717334) (lf 42336097181701) (lf 42336097181701)) (lf 66528440148023) (lf 1080959575597105187)) (node (node (lf 10920940896786848227364) (lf 141299190431794) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 5436448785) (lf 1098962979259252762) (lf 5436448785) (lf 5436448785)) (lf 3227907) (lf 7895918118056491204636)) (node (node (lf 64324987412517) (lf 76973196230668) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694811) (lf 135247849963558) (lf 67626072694811) (lf 67626072694811)) (lf 3326259) (lf 7896134299634698403884))) (node (node (node (lf 112161730035853) (lf 9371927887421373104206) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685058205) (lf 115456103563278) (lf 12685058205) (lf 12685058205)) (lf 136904835670185) (lf 3424633)) (node (node (lf 1302559) (lf 10805100566) (lf 1302559) (lf 1302559)) (node (lf 179226167279687) (lf 7231862351899992031258) (lf 179226167279687) (lf 179226167279687)) (lf 113643749955257345633878072) (lf 1135020364117164067)) (node (node (lf 11068532865974057410596) (lf 1157552661676752978) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 185823505596499) (lf 7748515306650433257508) (lf 185823505596499) (lf 185823505596499)) (lf 3293455) (lf 9372026939125384740892)) (node (node (lf 16443154597) (lf 76974001799180) (lf 16443154597) (lf 16443154597)) (node (lf 8389369933) (lf 1098976173398802482) (lf 8389369933) (lf 8389369933)) (lf 3227973) (lf 9372062977818008420398))) (node (node (node (lf 936845490254913676) (lf 9372063014101892137072) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819325087) (lf 84667093172246) (lf 12819325087) (lf 12819325087)) (lf 62129856700463) (lf 3359103)) (node (node (lf 1318945) (lf 1098966830100152346) (lf 1318945) (lf 1318945)) (node (lf 181425459019786) (lf 1107970178647638042) (lf 181425459019786) (lf 181425459019786)) (lf 68727329366109) (lf 8043492064049366286352)) (node (node (lf 3288719405) (lf 17247977580) (lf 3288719405) (lf 3288719405)) (node (lf 16443416773) (lf 97861232902182) (lf 16443416773) (lf 16443416773)) (lf 3293467) (lf 7822257243650597011486)) (node (node (lf 135252682408119) (lf 738675003700232206) (lf 135252682408119) (lf 135252682408119)) (node (lf 6376054863) (lf 115456908869702) (lf 6376054863) (lf 6376054863)) (lf 3342667) (lf 9371900852629469298742)))) (node (node (node (node (lf 1384601) (lf 8043744288718243676218) (lf 1384601) (lf 1384601)) (node (lf 16711622809) (lf 127550328455182) (lf 16711622809) (lf 16711622809)) (lf 106390194915959185433296928) (lf 3195235)) (node (node (lf 1777817) (lf 88521021014030) (lf 1777817) (lf 1777817)) (node (lf 1548465) (lf 8187592726) (lf 1548465) (lf 1548465)) (lf 13724936103172250435636) (lf 1080950779503992862)) (node (node (lf 98967590600869) (lf 17247862822) (lf 98967590600869) (lf 98967590600869)) (node (lf 14899871951) (lf 1107970178647900186) (lf 14899871951) (lf 14899871951)) (lf 1056895) (lf 9371765728147973521432)) (node (node (lf 32439284441139) (lf 76970511745036) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973286937) (lf 8187854886) (lf 5973286937) (lf 5973286937)) (lf 3522857) (lf 8043618178033072422952))) (node (node (node (lf 42333143965709) (lf 9371927886321861476428) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107771) (lf 107759387836430) (lf 8389107771) (lf 8389107771)) (lf 2900002) (lf 3408241)) (node (node (lf 119859250954395) (lf 17247879182) (lf 119859250954395) (lf 119859250954395)) (node (lf 1459208065542299652) (lf 135247849635862) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 140204444672215) (lf 981883680853491747)) (node (node (lf 15637749925) (lf 107756837699617) (lf 15637749925) (lf 15637749925)) (node (lf 14027448525) (lf 1107970178648227866) (lf 14027448525) (lf 14027448525)) (lf 3318163) (lf 9297870667660967264284)) (node (node (lf 11363716799950966136868) (lf 801717704183922700) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122060556427474) (lf 7748515314347014651954) (lf 122060556427474) (lf 122060556427474)) (lf 3424567) (lf 9372062976718496792620))) (node (node (node (lf 43433863553039) (lf 9372081009808703979598) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091037) (lf 127550731649038) (lf 16980091037) (lf 16980091037)) (lf 136355079848104) (lf 3539321)) (node (node (lf 52228882915343) (lf 141303619682326) (lf 52228882915343) (lf 52228882915343)) (node (lf 48933166964805) (lf 738675008532152346) (lf 48933166964805) (lf 48933166964805)) (lf 9445854496202495295672) (lf 1117012562409111587)) (node (node (lf 12684992677) (lf 1157560358258262098) (lf 12684992677) (lf 12684992677)) (node (lf 14631485651) (lf 945846087204782116) (lf 14631485651) (lf 14631485651)) (lf 3490065) (lf 6862963501421172195358)) (node (node (lf 34638307680295) (lf 90162369576974) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853197) (lf 107759522070596) (lf 14832853197) (lf 14832853197)) (lf 3162439) (lf 9371864822732938641460))) (node (node (node (lf 14295670941) (lf 17247862817) (lf 14295670941) (lf 14295670941)) (node (lf 17114325175) (lf 84669777526806) (lf 17114325175) (lf 17114325175)) (lf 1648379043718479918) (lf 3539327)) (node (node (lf 270353) (lf 90170758316068) (lf 270353) (lf 270353)) (node (lf 5167947789) (lf 7748434236359582302234) (lf 5167947789) (lf 5167947789)) (lf 114852675792886373586534460) (lf 7527091316375616405520)) (node (node (lf 3288702993) (lf 135250735743094) (lf 3288702993) (lf 3288702993)) (node (lf 52232641470487) (lf 97863917256742) (lf 52232641470487) (lf 52232641470487)) (lf 3490077) (lf 9150422816960100646942)) (node (node (lf 3825655833) (lf 945840589646282766) (lf 3825655833) (lf 3825655833)) (node (lf 14967070935) (lf 8188166214) (lf 14967070935) (lf 14967070935)) (lf 3195219) (lf 9298140897932261146678)))) (node (node (node (node (lf 13490266265) (lf 9150566947541339553850) (lf 13490266265) (lf 13490266265)) (node (lf 67623924949019) (lf 135247849373710) (lf 67623924949019) (lf 67623924949019)) (lf 2105567) (lf 3342691)) (node (node (lf 50031738724379) (lf 17247289358) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 1098976173398310934) (lf 1515681) (lf 1515681)) (lf 138555110105300) (lf 918828887084204067)) (node (node (lf 1324083581899038754) (lf 17247977510) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14899871951) (lf 945840591525789722) (lf 14899871951) (lf 14899871951)) (lf 2105599) (lf 9372080980121890029592)) (node (node (lf 1378133375436873762) (lf 693631310979350540) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16711885015) (lf 1098993765584617510) (lf 16711885015) (lf 16711885015)) (lf 3359023) (lf 9371864816135868874792))) (node (node (node (lf 95118293082253) (lf 8043744299713359953998) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094009373) (lf 115454224416782) (lf 4094009373) (lf 4094009373)) (lf 62129453998121) (lf 3506545)) (node (node (lf 10478164998020239958042) (lf 10805526542) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 116561924391109) (lf 115456908869654) (lf 116561924391109) (lf 116561924391109)) (lf 139654621749430) (lf 981896874993221667)) (node (node (lf 1532077) (lf 107762945048644) (lf 1532077) (lf 1532077)) (node (lf 16174948557) (lf 801730896981180452) (lf 16174948557) (lf 16174948557)) (lf 3424517) (lf 9371765730346996776988)) (node (node (lf 103915996995749) (lf 7748515293456293724172) (lf 103915996995749) (lf 103915996995749)) (node (lf 120960977617050) (lf 1044932977064722482) (lf 120960977617050) (lf 120960977617050)) (lf 3408193) (lf 9371765740242601426990))) (node (node (node (lf 9961593105864873598986) (lf 9298140915524447191126) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8523341883) (lf 135247849947150) (lf 8523341883) (lf 8523341883)) (lf 62129722466349) (lf 3277179)) (node (node (lf 52231030431767) (lf 882794047985975322) (lf 52231030431767) (lf 52231030431767)) (node (lf 1044953874766045380) (lf 738675009471676442) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 69827243499579) (lf 1144046255204073507)) (node (node (lf 1433647) (lf 141302814326888) (lf 1433647) (lf 1433647)) (node (lf 12544308438262711230532) (lf 1107975676206039076) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3408153) (lf 8043591150937750011934)) (node (node (lf 34638307581975) (lf 4697800718) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980353237) (lf 1044942873072304196) (lf 16980353237) (lf 16980353237)) (lf 3342663) (lf 9371846809433940754486))) (node (node (node (lf 14228553884) (lf 738678858970333196) (lf 14228553884) (lf 14228553884)) (node (lf 9371806279240076607646) (lf 90162503909398) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 111225898279995991730552880) (lf 927820693310300176)) (node (node (lf 1319057) (lf 945846092506480676) (lf 1319057) (lf 1319057)) (node (lf 120960239378628) (lf 7748515301152875118618) (lf 120960239378628) (lf 120960239378628)) (lf 140754468700348) (lf 9371864802941729341456)) (node (node (lf 7583703057) (lf 738667307118739468) (lf 7583703057) (lf 7583703057)) (node (lf 52232641372183) (lf 107756837699622) (lf 52232641372183) (lf 52232641372183)) (lf 3227941) (lf 9371864810638310735902)) (node (node (lf 3825541145) (lf 1107970178647539726) (lf 3825541145) (lf 3825541145)) (node (lf 14967038159) (lf 1108019656671526982) (lf 14967038159) (lf 14967038159)) (lf 3342675) (lf 9372080996614564446262))))))
set_option maxRecDepth 524288 in
private def p18132 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x151c2cb40d78a3e148c3fe80c10e2e080c3f785250ff60e343ef843b072a0cc429087ff0a2a10c42138969099e116c32987e10a86178c16d864f05560c12060c0d70a3e14943fd85230ffa0e343ef843b072a14843ff8515054a0a6c656893d00ea01cc3e9873f047a07f426780c10c9a057429e8107194d24f606b851f0a461ff4290893d0ffd32b63f780d70a3e14943fd85230ffa14843ff87a908ba25a449ec48d12791fbe2928523071a11443f7464f805e147c29287fb0a461ff41c687df08760e5419885150406133c3278541018203d42a9873f007e1bec0bf8066818300bc28f85250ff6148c3fe838d0fbe10ec1ca85210ffe145465e80c108b61bec02187e08fdf122406b851f0a4a1fec29187fd071a1f7c21d83950a421ffc218842712ba117422d87a90fc21fbc182802f0086011437d873f0182080c0fe8717127b01d43e947ef86de035e1c682c50a42147c3ff85230ffa1fbc24585250ff60e343ef843b0862109c49e87e1060a00bc3b3896908ba1ea402180450df61cfc06b820104061e4c00b8716927b116c156893c8ecf148c290849e8183148428f87ff04860f4c29287fb066a05fc07b85230ffa145415380c081af148428f87ff04860f4c29287fb066a05fc07b85230ffa1454153848b07220306267864d0c9e14f42a085730aa6182c0608063082e026406b8cad0ecd0e3628f85250ff6148c3fe838d087a006c3c9487780ce154c3f9c5410ac2024a06fc5210a3e1ffc28a841f054e0a4c1e98243082e030414480df013203a43b3438d8a3e14943fd85210ffe10c4213838d08ba116c3d487e110ee1fcc6608305005e010c02286fb0e7e03dc0bf83d304861fb42a8853d0ae6030a43bc51f0a4621dc3fe47f38a3e148c3fe87ef072214843ff848b0a2a133c32985430b26193c2a085530a4a1fec1c6845b0fc211743d48431084e0a9414d8cc30fda0c140ae82dd020e258409784a702261e4a3f6c02f00861bec07b8cbe871b147c29187fd0a4a1fec29087ff0a2a330c3f686390a82193c43b838d0fde122c1c884ce871b147c29187fd10ee257416e85250ff6330c3f686390a82164449e894705a60d643f9838d07321c5c00f8793025e003416782b9184a175a43bc20104061e4c00f87168fe7147c29287fb19861fb431c85410c9e158443b85230ffa14843ff8515099e133424687f30fa6024465c47ed8a3e14943fd85150862107c2408329063e1fb2661c17d02fe1e4c00e86fa8fe712a428f842d083e251c1c483810fe5330628f85250ff614843ff82bd0fc2116c16e895c997f0cd40334cbd84860f4c26784f70c9a32ee3338664997301d438b45818b02174e30285d28acf151c2b34cb78a4614840e784a0996b10dc2e586590c2932ce14d8293045d32c601582ea995f2534185897498db0d3c2fdc0070bf618c4299412398a6048a2c5c58b18da0b3a656c293083e03aa300c4170c020d7a654c41719521422655c417190232a63378606994f16c40db424981f6092413582a8994b0dbc03e44878a4a121a2dfc5bf0511328e2a386129923150432740bd992202f2650c6670b35326e07d83e5008a0332300c6090cce1802307c5450c1e105a337c6710cdd156e32d855a96cf0eb45b341b18512326c0d84c9f8cce16c264ec289193716c433385be8ad719242b54c99889e135a64bc2bd06e1325632885b2992714841f184fe81cb03e40724c918aee0a242a285c48a030f8c2804c8f838601e2646c0f904de03922a5c54b0cb617a262ecc5d0b09322e2f585f89913139c2b78c878c0a1982642cc150bd1320e1218c7e8a9b19242a6450b8a2e0fcc2854c818a2e142a63fc51907a60a2406185bf18fb199c2b94c7b86d20d5231bc6670c6d1976324865c98f3056402346258cb21892294c5290c4a118a63bc1cf023931d6629811e8a5b14b4639c617086d1e6e2c3855d8c6215723ccc5250a42147c42b846d10a11e5629285230f361e5421d879898e318142ee452f8a5e001a29bc0070a6b14dc29a453b8a76162a637c58b05a231b629d85de98d714b42ec82d08ad30344056805f0ad2196c2a54c69861a30c2622c103188a048a633c1030a4a148c228845305a60494166811f0bba18142c447f98a4a148c21f84410ff131961bc8c6385a231861a78c5f8bb2317632d85f68bd719242f545278576172c2948527000d316e0ac811c98b3003408845838a76160a2facc250be91f9e238846d0fcd31360818c4c989f313c1a645fd8c0a17f262bc48f0c3710dc1a6861b18ab18c42fd4c53886e161432d861698a30d3c0cf8c4f8bfa18142d64c4d82c6048a625c12b0241312608181db187310dc61c819e988f148c28f82a1052607ac25f4c458b0a14b42d4819e988730542d4419b833616a42968585024123660ec88d89883186c21b457b8cb215ea61ecc3d187f30e421b4c3d835e067260bcc170bd530ee291852106d6127a61cc61b0b5718c42d54c3785da001c2f586490a5d1f3e25887ce986b12bc42a4c338a4614840e284a0986314c41774c2f8c0a17b2616c2ed0a6314c42f54c2b85de0b44614cc1d0bd1309e2f38c258cb2172a611c1c70941308621b82d1183f185c60ec65b0bb114c62988c1b8c3210da60cc84f08da212260bc6490c31305632d85849827040c0914199820a0662608c1050335) (ReplayFast.packedGroup 6 0x147c2928431083e0a94149806f117203b4381878f00aa18ea03ac51f0a4a01443a7852110e2148c437848b091a14f2028c5210a3e1494438824307a6148c437805110b2030403a871d07320cc203ac0c10a42147c292887104860f4c07980410a4621bc28a8431084e0a9414d860d00ea1f6405f85750aee15042a285b30cd607f427b810702ba15ca060c5250a3e109c20f82a705260302028c51f0a4a109c20f82a705260144060c09901d21e3c04e83bd10d5014628f85230a4a21bc1c8852110e2122c12183d301e6010428a8431084e02fc2ba85770a821514301866b06be13dc155830100a2030417d8890866303cc1018093066202fa2c9c1a1045d15ce181859700a107f624681fd036d1586121840f87a6030e07980c2879f218c2578090865f18f42c942e182b20462142c5230a420d9c24f40db8ca21582022c5c10511010628f85230a4a21bc06d871d04060e64017852110e20a6c0208285048609043a787b5018a326c01f80510e060cbc2af40418a3e148c292886f01b61c741018399005e148443882e1081e0f4c1e7874f00a2011402087b50e0605dc2afc0f510ed14f642c80770fb10b8628f852501b61c74218842d084e107c153829301da1e3c29e808310c60c641c388531876157c1a8836910d60bfc17080508abf036c290851f0a4a21c4291886f10b201ec24580c511e2034445c453d8a3e148c292886f01b61c74101839901ea00bc29088710a2a109c20f808f0c8e157c244853d0ae6199430a84f30e9e03141de88c7076221aa323c51f0a46149443780db0e3a080c1cc80f5005e148443888d7011e122c246855f10b21f6429e80770ae618543a7463b8632214a306c5210a3e1494438852310de122c246885900ea1f622dac6710b69036e01785250a3e1484438852310de005c00c860d00221e8c22c80dd0f1e1c0c100887511a222d40bd80db01a2320c47380c50e9d132e10184cb0c73024c32a85658c22159231bc9430616257a30ac24301850f462a280f50aca024a06ec5250a3e037421d83d081bb149428f80dd1059182e2b086510c15183620f82a7052603b22bcc6710af1178e32d86468a6714cc003419b8206066a2d8c94712a20de44b545978a4a148428f85b10c1a21c22aac5230a42308a253c92f12d60a84149855487a311043d140dd887a1e72039c5230a4201cc03884a6818303042918521094201dc24f40c18b36122402885250a46148428f80c110e221cc3a8832d01e60f442f187a7040210f42cb85210a3e107c14982a701da1e4429188730a2a10c421682df116a24ec4a188d11062037416b8417099e324430545978bc6165a306c45f0f71178e0be85250a460a941508139003611420bec1cf00f2005c08d40c18ece03040be45b18a4a147c2d8417d8a46148425040c186d6073c0e380750b36149429182a50542178c060845102710306150829303d60244216841f070e0a9c076805108620a94010806f009e0514060817c8bcb24cc46c891c8183149429184590a3e116c06088630f1e1e8c4168085088223422f1c5250a4610c4216801b08a60b7a2d8c45b08c21ed2028c5250a460144229801b0a4a148c228459b86de0b1a2acc013002a11622a3c2dd0585075e15d8581021d05f649782a10526245c0f588d303b2024205ec5470ab10146291851f1076149441c85b10f3e10f420f82a70526014404c85e280a302f4028859b0a3e0a6c152815d0a4620ec29288390b621e7c21e841f054e0a4c47380c5045a03b405840bd80a2166c28f829b054a0574291883b0a4a20e42d8879f087a21d40be8201005e148441e85150bca02640628749048602f449682a1052624540eb81eb01211796291851f1076149441c85b10f3e10f449688e71966259410f88088bc7234407488b501a21dfa2d8c051054a0a8409c459b8a3e148c41d8521107a149441c87ad08ba257421d843d104e006c3cf42cb8596154660f8436871b18dc2cd4051820e148c28f883b0a4a20e42a8843b087a209c3cf801d0dfe014407b838d02261f5c291851f107607f4290883d047a149441c843d0f3e10ec41381b70b6214f42af801f0e360e64049438d80a2147c29288390a4220f43d6845d18ee25a2028c51f0a4620ec29288390aa210ec413843d0f3e007437f8521107a123424587d71066044c3d680510719165e291852508a5155648b81ed0aa7076c04845518a461544292813708a5154628f8521107a257465b896109da25922a1c615086d120621b8c1705d50e3603b8748866315cc333855e81bf150c31d40d79012137441b40518176051422e803500a2223a060c5250a46148428f887310de1edc22d80431075024629285230a42147c28a87ff0ff61ff41c687df06620e5421d80c10e2e03d410180910f5205e422e80d70901024628f80910fc2147c29287fb0a421ffc22d85230ffa0e343ef843b01821c5c101839506621454152829301be12040ba816b0f7d037e07a80d78fe618e2048c51f0a461ff40608717040603d41c687df072a14943fd833101ae00bc02280430e7e1bec0bf87ed0aa2154c2aa853d0a82150c2b985610b86183406f809081af147c29187fd0a421ffc06b848d0fa6030438b82030a4a1fec1c687df08760e541988431084e0a9414d830502ba0aac083811305b61e4c2f2817d025e)) (q (ReplayFast.packedGroup 6 0xef429286ff0f3201cc23684d9109110fe02885230a3e12f420f84bf084e0ef41b981d3020625244af88ed0ae600b425387170a5a040c2ec8585059e10fc090453d8a42147c2d944a792ce14942918521027e0684250897109da30b43d9845f10d1014629285230862107c15082930aaa0c5c02881ed0a7a25d449a8979195e129c0ed87e70f1914f602885550862107c18b853d094e141431d44a7808218cc23d84a68a7b0a4c15081ed0aaa040c4af853d086e185c32d85d90b0a04843fc8647059d014630180508c3f203c26d88508a7b24c40ed897280a301442168427083e0ef426ec38906ad0146218842d084e107c1c283b7062e155402886030c9e193429e84dd0e7232bc31c44dd85260a840f6860d0cca187c26e453d85260a840f68431083e0c5c2168385043204fc29e8739195e1d42301c2a105260eee11681ef035501462aa8427083e0edc216838505420a4c37a83bb0e3a07b4659864f09ba1c5c028847b0c0515564a4894b128625343c8850500810eee213841f076e10b41c286f50e3a0eec30687170ece1d3c23d85b087771bd438e8431083e0c5c21383b7085a0e1408185230a4208640a0866507760684250855506f216c430c89548aab1d1c3e385770ef50eee2aa83ba8c9b0a4c152816a8a7b109c20f83b70c9e0a4c15081ed0cca1c6c29e80910aee187c32643bb883e109c1dd842d070a148c21883170dea1c74332853d0eb618dc2bb871f12e2132442e461f86f2187a3cec077016d1bfe291851f097e12f40e983730dfd153e302854e8f2b0e041684793923a058c4b944b18a46147c2588c35012112c625584b10fd11e464a4847b128d1e363c686fe8f1f1324259478d89561fa2325c6310c951dfe0808c588cbf18c432f477b8a4614844b9895f12e2259c264886509da25d23b3c71f12e51d46291851f108e210c3f18751095a25aa364c05700b21bb2326c5230a42147c42386c91086211431c89731262254c4ba84ad0c991d6e20f8427077610b41c285250a46147c0af87470e721c744258849109e12ac23689728e8f18e43a389748e73253439c89788e7f1cfc48e47518a4a1484420884508ba1eba3a7c94312c60de44a7474d861e0c344a44749845a06aa3a3c5210a3e109c20f8847108a1bec26d83bb045a202a39fc90b06f2244a39cc37912b50c7e20f8431063e25d44a4871f061a1bea38fc94906f2254a0cfc105033d075e08081d68e37141448c893112a6040c0ed871a8e3b0eac1d888e48aa7154c46144dd89ba0054290809109ba136c3fb471b8122148c29083ab0fee1fd426d84ab18a11c5e2928521008221a426d881c8e0b1494290804109b2214230cc4ed086e139c32e86188e07040c61046ff98de304a37dc5210a3e211442384d9107d1836290851f0c1a005440d84d9103118be324862e8ccb149428f897312ae0c2c1d586648deb32bc4bc895b11ea0eb4632466598321f0a306c5210a3e183440b4655820a30e2329c1030245193e14982a103da14844ba891912e624c44a9810303b60de404887f109b6193626c8c508c770a4c15081ed0bca0244290897912e62474499830b0c76136c3f54535886e001c29a861c8c8f25cc1c088d48c77149431d46398a4a147c31c87c08c7731143f380908bcb191c46485e503ba240a305c0dd0a4a148c30584db0f2a209422088028c17149429185210c150376291851f0082037431d843f105d154e14982a103da22dc44f88bb114614142a9452b85a2001c2ec865b0a55191e2f281db03c2232a31dc5230a3e03743d2453d8a46147c29e4639908e11b4420453d8a7a18e425684ab0f7518e628f85230a7a024425787ca8c5b196c316463385420a4c0f680510121187e0ed892a8c1b217c26d88608c1721b43d084411055180e48b896b03b624ba26ec52101221f6c26c87dc802b137c26e80148b67165c42784db1099165e290851f101a204c26c88108b171eac26d87b28aef11c423780408ae723b41d889748ab3040c63a45578aae1bbc02c86f48aaf015402b875a8a8b1b4421b454181e607fc049447788ee0bac61786328a270fec289453d8f7a1f3c3e44515812a01f212bc25709fd0cf619e83d7086911fe28e847e89ef1484108849b09a513d612184f48997106420e830289170dac1aa43cf84060e6420b860b011d0e560ae81428663162c090431998a60482180c61f086d0a9e100812e802b148428f852310e601041538431083e0a4c00a8831087603b43c88301116a234418c871f00221c1402a831f10ad0c6607885210a3e148c4398395008210ec28a842d083e080c0418867071212a431c84cc8603148428f841f052610c415283010e0a0c7c0b585210a3e215c02087d108de0cc200ac431083e0c6400a43318a42147c42b87d100ae22da00ac5210a3e215c19880150e0a0a9c20f829301da1e4402a88b686bf18442ab43318a42147c02082a5052611bc0b587d0860314942918558853705fc19a806283fb148c28f84bc81d30dbc16240c186de01ea03ac0750e9a1d1c052873880eb01d43bd809d104502fe15e830480eb027c04d878c80e7010428f847b08de23ac4b783b1109d014648a896303b624b2020c51f0a46149443780510e9e01d402080730e3a03d428a8399099612a4216841f05420a4c0f78389079d010603a8041054e) (ReplayFast.packedGroup 6 0x15f62be8c1502411bee06f867287a30f441444615801a0b6430a46f587aa0ef2338c47b0c16119a333c30b05d519962798cbb0b7d196e17a82bb05da19661ac83a906a919460f081208c9f0dcc326c35906a519260e181a88c8f0b1c1ac84948c8b222c44482a88c87239447182a88c7b076c608463b85f20bd44da4639831a121231bc1ad0235181e0ed8121024a181a319c1370235161e32585868c0f181c08d45e586fa1792318c379059d18a60e281a68c47131c24f462185ba0b1230fc2f5057518762d585328c2f082c2184615856e16040864573861a15cc166461382be304a308c36506a918361b482c48c1718942a1460998e20b42303c1ad18210ce619c8484857f0b4c15f460585de180e645834c8be711ec22245f184320a122f6c1dd0b8117960f0808a8bbb0bac61382b68aa315442ecc30b05a1172e2ad808a8b93154416745c785e20d6416345c585ea12022e1cc2705d517060d78c1089670b4c1ac82c4888312cc22081208b7b0b6416745778aee10da2ddcc5f069516e629b85ad182116de1d3807c839b073408e45b384ea03b22d8c1ad094516be2e784fd08d1169663985e30965167e30786748b2f13ac23c84628b23147c2694585818a013a2bbc5fd069515ce17582d305e20b0a2b8cc8b05d915be17c82ea8adb0eb41a74555861a0b421e7c0f5079d154e0798c7e8a830e4c2a044f58a3213d22a2c0f30c29148e2918c98899f146c26744cd8a361332284c5170a110436080810c82230404088410f8202043a033c0f700cd018e07b8062812703d4049408f81ea023a279c51909e511f628e847c8a7f18442f940078b76001a29cc5bb0b5d14962dd85708a4318142b7451f8c7a1692007c651001d144e32885b68a23199c2f8450f8cce16e2280c6310c8913fe318856c89fb192431444fb8cb6188a27cc6590c85137632c8620886f187421b44178c26105a26bc609082d135630384168513171414444d38b860a22007c53f001d001e29c800681c303c407040e381e2038a032c0f700c90676082819c8243040c090411f8206047a264c51f0a25095e2908256853703dc14d44b18a421402037c0ff00dd033607d80cc81db03e407644858a4a1212241c5250905129e29184d68877148c26a44318a46134a073c0f901cd03ae07c80ea885b147c28844278a3e143a20fc52109fd0eee29084fc870b148427d43218a4213e218dc2890b820a96328859085430a2420b8ca30b8d0a1606280b683fb16f414440dd851217242e340738206312a028c37901b90106190841d0635005600a852300a2147c25f81d300821494485810308a6049418c40158862107c18b852300a2147c00a84bf03a601040fe83730a4a1484623845108a60b4c092831f123e246448b830b05a2175c2ec86590cb6172c30b82a112360a14619849f120e23e41ac8072854310dc27686ce852700b40f6c2f5185902460158c6880a3147c218841f054a0a4c0288949129a252c4858505062e22bc0b5874d02c61f12028c0410a4a148c218841f05420a4c18b845108a60b4c09283bb03da014404883a90aa61d3421d82cd0bb2177432d86050bd2185c2c48555020a0e1448e8793023d02461dd805105260a840f68431083e0c5c2a9874d0bca02421ddc427083e0a84149842d07760ef2216c41f002a10b426e443b92e612c421d43858a3e14142a240918a4202443f584d90fc9014614982a103da0142198c1690c6a048e338859e802b048c4578941129a25242928431084e107c18b83b707561d342538015109211b40a087c28247148c28f842d083e1324091431f82060cc2091c123061610b420f8385084e0edc218831700820a94149816b0c721cfc39c8c670cca058c1bc88b28247109c20f83b7085a0e144b9831f116d014648f893512f2076c09140418082014448544a7929a250428f8427083e0edc3a683ab109d01060288431083e010418b8c470a4a109c20f8919122a247c48b847b0616129c382822d077a21222aac8a300560bba296c10518a113261c384bc887f0c2c06ec3ab18c501060208051123d010621f80dd00a210c420f8317008110ee0158c2a85bf321c2f640418a46147c218842d122a2474282830b00822154264843b123620a414282de887f014448c40dd886210b4213841f070a14b418b83b7087e1d3c2d880dd08f6050402085050cc914f661482ee887f10c420f8317087d14b6213841f076e10b41c285250a42254c3b389670c1a0eac09f885b10be11743d8443f86161bea091c09112ea14942918431083e0c5c3f38caf0f1901ce00682b880a301440398c4681bb109c20f83b708620c5c18580158b2e005429e407380a2040c291851f097a0dcc039894d195e3082039c0510a46147c25e841f097e10c418b837303a6040c039822d01ba10fc4a187910246129e02085250a42187a21fc52300a2147c25f81d3097a0dcc06e84a70a46147c25e83730e0503764a487030e9a22da039c431083e014418b8525084e0ef421f8073128623843c883b110921c5c2bb81410f9901ce213841f077a10c418b842d0a46147c25e84bf070e148415282a10a5a12841428c3303420b7c09c807311ce18dc1d8853c80e701cc06e846b0c1514b6291851f097e074c25386ff00e61e644ae84ed12c1129e08181238aee048a039c427083e))) (q (q (ReplayFast.packedGroup 6 0x121232bc17701f603e43988641917e034446d417788420a4421681768b3f03fc07c86e902fe1dd204ec0f901f61ddc04e87428b1703e407d8744899f03e407d80fd0e120274387444f81360f4c3c542cb81f203ec07e871301361c320bbc4290532107c07f80f901f610cc03a87a70fce1bf43f482cb02ee05fc2c5863910390b2e07d874108520a6420f882107a6090c07c877307ea09a407e871901fe1bf428b80ef08660a8c227828901ba19dc32b8c810952167c40e848708720b2c40f844910020ccc1cb82a0859703ec3a084290532107c41083d301f21dcc1fa80fd0e3203fc37e85170f5a03bc1cc860f099e0ccc19584ed059625122cfc0ef01ba190407e871901fe1bf4217829f066a19ec1508439073210ec40f444f81f21dcc1fa826901fa1c6407f86fd0a2e10bc14f80ef03fe07dc10181fb0f2e1f6c40f87d50896207419a844f08761f4c25484bb102a320440b838b0b3d113e21c844f08fe200431f83970c1d112e21982a30896121a3f4c4290532107c07c80fb00ea1e9c3f3842108660a8c242881d08d60c5c40647a781f203ec26f84db0f4d1f9e07c80fb09b21d163a287788fcb03fc07d8299054601240ae47e390fa0be447447e1840a07ba3efc3f7070d172616c85c88fbb002400682fc8fb30f6c06647d7880603aa3e9c211093a129a3e8c029000d1f3e08180068f9b08b432447cb838a12923e4c1a9040a06aa3d9c26b023a1ecc08d47c798d617da127c001049d1c76169812508ad1b8e07f80fb00911b7e07c80fb005a00ac44b80b10f620864450889b0caa076444a46dd89a21282305c4ed0c1504e614f82a302711b3604780db00891af612184f28d5f134422b461d8c3a067a355c3af069d1a0e37680810dc519fe186852a8cf705fc19a847e881310240764679875e0d32302c4190beb109418e41b5993a06d22f4c1cf02350d2e1bd834a8bcf0314058433986720c3c1868bc28bbb09f420480ea8b870d6403e454984ea0aa21f1c3d9083d01761f1869300ba19e21f1c3e30cf6016433f43e380a60174355433994560c2c51242eb85b20ada127c35b0be9032626d84df0db1031e06380c90d5e11c436640c988da11ac35540c78da21b7c23786b280ab1b4434c80550d0500561fb80148007040c08280030dba2dda02ec05700aa1a3a001c103020a0174570800516fa104c00184f90bcd017608281030f8e0ce40ac87ad000a093c2a485e705d60bc4025804f018e032402e814316ea095c115845f05c21a940c882a880bb018400281050206057c02e8a0e849f040c0828b7d09f2000e082810307c62dc43e3833902b2000c127811d16ea17a40d6836716f213b424a43e3820a040c001800516fa0eac30243398006041408187c7000a269c2e18b6d0bd22dd417c82eb0bce189427c83e3028a04740d687c916f20ce424a43e385f20414081846906de0f8a233c71d09e50f8e5bc833989da2df2001c3590bd20ce4081810516da269c17b8003000a0bac2f3862505a61f1c5ba8b6f05b22dcc09b8119028a119c23c845486730d642f4824f820a040c3e382e102b204745b685dd049e2dd41f18c79031e041408187c705c2056408e8b6d0bba093c5ba83e3067231e21f1c3e505fe095c19b833f0d410ce6081810516ea1f1c1708159023a2db42ee824f06820bfc242841907c60c5c350424f8f8e041408181590d7a012c027818f049e2dd419c845f07ce107a2eec10502060bd45ba4003800a000c2ee45e9820a040c00282c5058e0b4c17882eb0bd230741668b6e8b87001400182f70b860aea3e4cc770f8d1b760828103061e283a09ac13502311b060e4813502351a960ac82e1041a04722f9c5d709ba17ca265c45f09961efc350c6a10d9a1174367445f88be1b0434f845d0d89117e352845f08b61a9a352c6a508c21b723e3c101020a040c59f47c5897e13141cf84a68f83101421647bf866e0c723dec3fb08591eee1ac84a28f73040408181ff06370c6c09647b7868a0e760c98484802b0e7400a47b5861e0bba3d9c207048d152e002830f05de152c02f42478312091c15441cd82ae07323d8c0f901f608b405847ad8f5a040408188f68f5f03ec07e8c8e8beb17d415d47ad81fa03ec082810300f2070c48047a9805e057233ec0350cf917d62fa834c8ccb03ec07e807a8a47068405840af84de0ff405780ea88270ec4177417988ba05e21eec40d0822104c26d825f0cc9085610a852282f305e423e425584aa107a1d3c3a7094d0cf61eb83dd06a9005600a833c849300541244435802a10d2154c01505511e9e3a5878a8e8b02743a246fb8df6142a3d2c1ad09291bee37d847e8f470fd41348ca88eb30fd413482a08eaf1e8c15d470b8e5e020438547218e421d6404f87568f47040465a431982060c623d0c5fd06991e7e0ec8c108e97208404d874a8e7300a439c4799875a0d32298c53105d11e4e00682b68f23031403f478d8206314c626477b845a02e23b3c57b0efd15a6014856889570dac1a942cb89560b2a2d2c1dd0b491d6e0b185588ea306bc38b460b8c1611a23a7c00d05751d36095811e8e8f313c0ce473f83a606b40d34637824a18da39cc0d100bd16062c0811089d3197c274471f82c6047a38eccbb09ad1c6e1d5834e8e2f041461f8c108e0b040c60d470383b2195237fc00d0219) (ReplayFast.packedGroup 6 0xe9e17a8260872f00340808c41060209842808583092a118408843938f9e0c021c7c3ab0c350cce0e984c2865f087c1d7852c862f087c1d78746860b17ec1a64303805615ca165c5170eb10a9e08285a4851304146364281805619fa13ec1011879096e07b87b8817f096c05f4263820a1f42130c00d0ead095e0168412848709c43de421584ea1f5a101c27d081107ee10b83a682ef09c426440ef87ce095a06fc3a901b70dcc1ab40d9844606fc0d240d7878210641df40d587b20eea060c17508fd02fe11881f309a502d607f80f90f021c0402987c2811f071c0d4404d826e046201bc0f901f602d401b88f301f203ec05a8037011e0134210829908520a4420f80c1085a02fc41a84df107903062108291100e10b405fc0d709b2136c402409f89a2114204ec4d108a5023e214843305fe023c07d80fd0181023e07d843308520c0c07f8047028a03e405a803711d2013407e88ef11e613b4234862b0a0219941ac87a500f101d60958614809b03fc07d82f10fc6013463c87e4806f027407d808f006e029407f80f9013e1b943848733066a05fc28e80fd0e0e05dc14c8433085202fc1dd8737078e08dc398807504be25b422d872b01aa0e4c1cb872d0e520af417f40d581f203f407d8707085e03bc26a82a10cde07dc10185090e4a1cd42548616817f027407d808f006e029407f80f9013e1b943848733066a05fc28e80fd0e0e05dc07784890e1e1cdc1e3823709e619ac3078393071e0e64396872f0e6a1274140872300ea07ec1ee409d811e03ec07c842105220fb42168074806f03fc07c8433054603543748037066a12143ba4037811e133c01b809d073203bc07c80fb01aa1c9c1e480df0e6201d41f684170406159c049403781be03e406a808f01f6085401b80d907d60fb43b8828100e900de07c80d501f61c9c04784cf085e0a7c1c9838f072e1dbc3b88769050201d406d859f006e02fc21d84a70fa612ec24c875d0ec2162c11e81fb04c6154a05fc0db0b3e03e43ba821501fe1ba421084330872019c1af863f08fe11ac18b876c806f03e407f86e901f61c9c2198429005e00dc05f876a81b710cc15180da842b03e407f86e908660a8c19a83330eea1da406dc449090d036604780f901f6035439383c9099e03bc30784d7082e19ac2ca8c7d0ace03643ba844b0ea607fc04940d9811e03e407d80d50e4e0f2407f86e9099e05dc217829f053210a423c817f01b612241dd84a70b1610e427a845b08ba1dac39082150ede036407c80fb0e4e090c130802f081d098614c843308520a8c0ae830502260af422a421581f203ec39382990546123c2a2875d005e057408381130ea607fc09740db81f203ec393829908521af43bc83bb093603663ae81fb012503560bb8640811f036c21982a3011e121440e408f81fa036c38c808f103e037c07d874101fe1bf407c877301de0a6421480d5083e1d2a06ac17f0732080c121821501b20354366421584860f4c19a817f0732080c15080d3079d023e06f80db01fa1c6407d874101fe1bf407c877302ee10bc14f80ef053210a4197808f03fe07dc0fd87970fb61f5422584b9103a01d419a83f504c20eec21882150e9612a440083d3072e1e8a130c0fd0e3203ec3a080f90ee603bc244849d093620543a583cd0726119a06fc17710f1023e06d8261065e037c07e871901f61d0407f86fd01f21dcc0bb842f053e03bc14c842905460a242df804506be15941658cbb054a200404787970a82205415383bb094e1d2c21c844907a613d4097881d020e0cd422e80670f521eaa047c0db04c20cbc06f80ff0dfa05dc225808f066a2072130c0f90ee603ec134826100ea12e43ed432f81f6036c3a080f90ee60a64214823b04861f5427b874a811f03f438c80fb0e8203e43b9842f01de0a242df856519760b2c4008215054e20541e68393011e0a82165c565072e024a153c48909321d2c1e984f281bf03fc37e817b02fe1e5c225881c81b705dc07f80f901de03ec1658657013608d437780db081610442068393071e0e5c1cc87830f0a1df43c480df050201d4153832f01ba05ec0bf8755089a1e1a197c42f01f207fc0fd87550ebe127410a42a7885e0a7c07c86770cda1424254843109121264389428188420a4425b842681bf03e407d825b04be1d9425c807481b703e432b809b01fe1bbc11a82cb01de03ec06d875502f607fc06f80750e121e1c28e83350502096c3b284b90f1210f42af81ff02f603e407d8299054600bc01a8721012605742b18107065e0a9a140c1ff07a1037e16581ff01fe03e404d86ef046a03bc28b825f07a1036e07c8657013603fc37782cb02ee03bc07d82990852146c06d828103ee080c0fd87650f121d7c2258787066a12e403a80df095212ec3c283f10a1219d4307844f09ef126c1dd40df81f203ec04d84b900ea03fc3778335046a10bc14f80ef09ee10ec30b844f0f1610e4244897709e619a433580df0c1e141c33d44b988420a4425c842681b703e407d80db04be01d4398c421052210b2387c2990852107a06dc657013603fc07c86ef08660a8c06d817f0e1d1c4e279878a81b703bc32b809b0a3608d402280db01260b2a226c43305461134243451b81f2147428d878708961e22387c4850f0d1c361bd834e87a305ec1e8408f81aa023a384c4330546)) (q (ReplayFast.packedGroup 6 0x1a040c1869d030e1b5428e832b01d61a5413486a3000603840ff8685010205ec35c82390466109c35b41ff800606040c2868103061a740c386d50a3a03dc35182970202040c20981b10d6e071c0e18071008e10245a18385099506c60b68101020a07e40d840e184d21a0407b86a302da040408181ff0d0a104c07086b703f20c6a070c6a302da1a0413481ff0d0a104c20383f504d203dc0018101006a05342cc8ca10af216fc07081f501361ae4213c1a10d75104e11c823f0d6e101e038868883ff000c0808105020607fc0bd812d047208cc2c686b70d7616d40d081e30d710cae00180ed0ef5018e001832b0ef6101c031432b8306060400183150d2a0cac080810307d319a450180d114fd0cae0e18114862b0a3c072406388261b2a02bc297020610641f4840708061b2c1ab86d30826033434480570d5a061c0c086d50d4611ac01a89ae80af0cac0b681010206015c133847102ce169c28f835f0a7e19cc03183150a1600d41bc86a302a62822209c0030f9a1026080810314060c3c5a24343845a050a197c227084d0c5e3d981a8860b0f541cd83f70869005600a82c4856316dc2514289804e0bdc176425b8756138200ac2c7002a0d5210dc1c70f21083e015858a83af00ac2b941b7801614b20bdc17b04b5066e00681d6814f083c0e840a1861a12da049c0a701260b641d684d28127029c1bd80a1012615c42fb8c1d0bb22e92097c11d03360462053c0a70812002c09781b7171e18542bf41b7875a1024000810503b206dc0688509043e19ba0dbc1050526290a097c9a90b76273a053c409001a04141498b58814b041429a40a3868618e2050c439060a024c052832f014219dc05140a1801a04141588b488127024c05040a588720c141978093001a028c33b83171695028e21c8093001a002c051813705c226c42b189ac81472d1c2b18b42812700341bd81d90cea16242d68c130242067c6088171043607e409785950b1e159464f81b70a8a15042fb82d7012502861bd81d9014a028405380a309b502960ec837b020a14cc14480a50b490cbe182810507d50c1618284130972002c00684c906fa077419785528993273430a8b5e897312e41be81dd065e17945cb44b9860a2e5401685a5043e300a209c30509722ffc32b8c00862f0eb418b430589ca0eb418284130aa60c5e18b83590991154e33b8b608827104c25cc5630aa617fc29c8581033e087c5fb441380162d744e5813705c10c160168105060a12e420944e5801a00b42728413060b0eb4016830506b218740d685b9172e132610f84c88b7304142dc44e5801a1902209cc010cc62e4a199c37306650c5e268821f075e19e418b85f90bfe06b432e85390dba067c27581d308261392264c61d0cda06b4275819d0992139a2f9c30b05990f2629d86068127024c1e442e5886e0b9429a444388f617cc22140a58aba029404540a186f602841a7467f86b2129218fc12b063d0ac621b8c7106f20b3c158857681eb03c407a80868cf70bec4d84677839e18ca33acc710bfa1264158834a8cdf0a4c5fb402580160092336c4d1093d10fe1bd843e85670eb4016861b056630b2028c30b00a119ae28284e08cd3040c0808acc833706b4092819a8cc7087c2d2465783ba0df419742b3856614d2204c105081119061ad8305820a0c122d2c1050b4918fe01589fc8c7b0d6c30d462b85ee266a2f9c5f308c513fe200842c805300a406884ff0a6513ce0d684f28bcb0df40ee8105188219542ae8c550bca02941a745b1898e16c2311c02b004e260230ec4d10945185e26887ba8c2b056463b44bd89a212f2307c3b105d9180e11581428b97041462985ca8bf70ec45b345f389d6188a2e5c1d90e2e18dc09045bb843e1c0a2dcc1d90b71017e0b1805e8b4b076430e4587801a161a2cfc30f17d11426284819e85cb00042e985fd05ca0aea2c5c30f1861161e08085348b0307645c7457f8ac62e4a23bc30f08ed0a4e1d6829289ff13fc056457d83b23132207c02d081d158e17a856280cf05cc03380bd082d15ce186853d0aa90b9e1bd8535086e31c42fe84a705ce0d3a26dc4db033d15c61bd856c8acf0d6c2bb4563805a0eb42b8855386b61e622a2c35b0695009601280068a830dec1ad85bb093114b617d82ea8a370f1c62184d88a1302b429085ac8a0f023404344f7996a0baa27ac57d021d13ce275844e89bf131c22344d98256136226dc5cb0b5113660ec812089ab06b408744d386f6318424c44cf8be60b32050c5f70a5a156c050808a899314e433143eb86f60faa25cc35b060b0eb40168304896f0dec1d68c62894f0dec168449d86f61f1c1a5449986f60b3a247c2270551121e20c8423070d11fe062807a88d30f1c52842118422129a233c0fb01fe011a05dc0bb015511862808494859703c4165445586820bfa229c4ed09cd113e088846909fa15fa226c2a9089709cc0d544498b021d3a21ec0fd01f601e2190c3d9064110c620e83bc8827140c25f44118a06138a207c3ad05d910360c2816a88170404180800d07b91026016853487e3061c0b543ed85ea0ba21e9c12b07a50fae1ee85ff0ad90f76016800687a7078409085870f1d0f460d7863c879f048c0b443cd98ba047a1e4c55b01110d361d6802d186d0b96172834c878f06bc3cf43c1845a06a21dfc60305d9) (ReplayFast.packedGroup 6 0x2e1202bc6c50d0e1ad435486c70d361b0c348851901e609a40b88056805f1a2c362803d0d4d0016017804100b203541838219000a040c4d989ad0192114a06ac03500060104116808100e201540ac804f07b60ef202ec69f0cfa1a1a017c003008208b41118035005e1f6402a80810006070c37a807e80b3000c020822704461eb402c82a9006a08b402a81b9034e081c104811702b21f6403c405980aa054c14e8059000600d40208227044607bc0d381c501aa017202cc0550006010411382230f5a0364154815300b103660dc81e7034d016601a80030082088c1f180410432000c1168227010203ac01a824301b2016402a805d038a1b7406b81910905017601a8003008208b404080d90486089c0758219020601643db805d1442287450d8a1909da1ac437084710d9d01c61eb83bc80b3040c0638a1b00e21a3402c816f0d1d03660a0804081af071408b407195d60344549405982020014081869300e21a3434b8bb115d60ca405685210cc2139c22e824102f20e340a740558102000c0208227045a00d408081030cd2280c07580d704862d1402a8a7f01a21a4c038847107e21a3a02ac6990da2015402c840d0d65035e0018041045a020401a85f5077902fe0f380be81930b7c17740bf8376069a04dc42307790206020803507f20fec1fe809b083a000c113822d043219a40408101020602fc501839d00b902fe0808103018e2d1204dc0030386000c11382230f5a040c0d3813f022a081c1548183031e064402e80c714350206080810314062d140af816b030e020453f40718d3201c4349408181a215a434c807188d61a5a031c1ab0fc206a2020c035008201c40318101020629fc5a28a0302be02040b58297030e0604204854b01a22b3405883db1686107c350845f07f21efa040c44b000501c60208279006a01be1fe80ec808300d4001806f035601041fe85b28083000c1a181a9049a018c0588041007f062c01f815c80830104038406f80de00d2038c10102060174501406f800606ac0d4820500de01c403187ad0202050c12682a90316063404d83f907f6020204dc101077a10b4302808180ba031c506407183560ff410a80d70dea0d4a037c28b00c6000c0808103035606a41f1827703d22d2c5a18b451692141437084ed038e2d1a031c6490005018605882750355010e0df81a8807308c40bd40358006010c03180d90086000c0e1806300c200d43d68003044e0aa40218039027606e408e4063806a00e4139816a80c3069400140578202041411e848d0369010e0218039006a05aa021c03900060404081822704f209ec35d877b0d2a19a436d809b0d1203bc0648b4a80731ab401c817502e61b5402b868080731ab4021803500061eb4080810300721a04031869500a605942d182a50a2601841118227055207c403786b9040e04b434e406f83e2000c082810303c60794042808109521b4c34282170dae12b436d8401065d01863568103008600e434080630d2a014c0b285a10a1e048c07b80350f5a041435d80e10d1201bc07786d90a3208dc0fe81f100c20aa2037c2530285018608286ad0086018c34a810300721a0402981650b42143c35d80e10d12147c09180f700c21ae435d80ef0db2146411b80bf03fa1adc0fb80710d09018635d86ad008600e434080630d2a014c001877b020609dc36d89f11442026c03080c880c700d400187ad00c601bc05b834304a606ac3e4854880df01bc13a80e480df06ac0014063800608b464640438006099c12e82650db61aec34a822d0bb900e602186ad020600e40b34057806a015a021c03500861ab201cc6ad006a00e4021c0430daa015e1a28484808711b423786db0d960cec202831c8073000c09186350b42328401a803900ae01bc021803f02b61afc34487b70daa018c078c22d016d018e09186350b42143c00187ad020a1474196847d08b61b641c2841f0832039c34a8063091e1aec070c09b046a0882031c0f3000607c40de81fd04761ada02bc42506460d041a286bf0daa11f422d82550db100e600180350f5a04043518343028608641118227055200e4037842506820d1409a841f08be2da201cc101000a00bc352814d15b22dac120823f191202aa01ac003051e05b414b8063006a1a040c9818b031e0d0c34e80570072039434a403980060d0c35186ad0202040c078826502ce168401c8ca1005e0534120823f0db20186077868880af00d434081930daa018c356828f08da11bc36d87c10d9500e636a851d0d4604042d08123194200e4344823f03fa05340a781f9040200f422e86b70dae1afc36c849b096100e63518101019a0f941f386d908be09040a7403580c61ab414b816d0006040c02b869d0312064435183430daa0c5434a805304ca05942d3835f053600bc01a80390d121afc1f280cc80af018c147800300c20394076820306861b6c0aa805680c3018c356810102061a540298a0300c61ab4081816d0d2a014c1328165024603dc0a986a3113a276403086b9010207d4342841303f9018635180630d5a040c0b6869500a609940b28123024a03dc0308003113a03840d086b7047205ee0fc81fc81c31a8c03186ad0d2a0994001877b0d7608cc0bd4063851e018c070842d0db505ee340869d01ee000c080810303621adc0e183e881c30a3c0318181030a)))) (q (q (q (ReplayFast.packedGroup 6 0xee07e80ff00421ebc01d843c80a700a40f38291053e0a641518645041210bc2108387110e0dec02940338052006c0838033042e079c0f44033805200cc15e86648077044c104803b06f6243c07289288077082448480e5124900ce07f80f901f600ec37280330e5500ee07f80f9007600c43754053820e082414f80f90522085c44181eb110207643b1401b805208242178421053e03fc07c829905460a4407e8185001222340f380f30c8a0e1c0fe82d306f612642eb85db09ba157400d86ed01161c440fb805302562202029c445088e0cd40bf83990abd006e0148185001207f4148829f05320a8c0f38645111a082407982d30932177c29d837b085e10841c380ff0036220443d812b0e9a014c37941858052082407d80fd03ce23fc0fe80f305a612642ed8c5500f60d641a5413981fe03e407d86ed00621cba079c0ff01fa04e401040ef86d6071c25240e583b204ba014c0ef03ca083c10080e5030a03cc104889307620844014887a8423003410b418581ca08040f287b101e621f2072c0270422080410782f700160a7c14c82a3052203940c288f30c860eac1104185830a088e104823304462562119c209075a00a20c2c185116103962108429077a0d541ac80e484470ec401440e580160392108c7b103c9080610781e50f621b8c442821111be24fc1d882008423002410842178f5e21fa108c7af11f5083e10c82168153034405441e98372088a0f2c6df0446083c10880f303d2221c1d481e510f50846111820f00160bdc1088220841f088c104829f01fe03ec148892103d624140ec86df041e08642d28049110a08bc37b80310e7508be07f80fb007600cc37340b5884210a41a383ab076e02d2111c421053210a4148822f077a00da110c14d05d903ce07f80fb01e5082644a8209119e236c0f283a9076207a44624217884210a401b820f077908562c1813a84230ea40f440f381e60122107c0f901f602c2105c42f0852325a104c02b1129080646f88a7005223320ffc0270add07f6443800911f907d662a813283e717ac09641f1983a045a0f6c00d021d07a607c80fb0165079e07d80fd06d201ea0f2c30d02d9078e21080f901f610a401b80b107710716177814d8bd605320dfc64b026502d607f80f90aae02d20dec30d059906e621080f901f610a41db80b28007000c0f641b5800615420d9c0030acd06c600182e4804b000c01241a180060e4a0c9c003071d064600182b2831f000c149418d800618f20c5c003041d062600182e6830f000c27b418580060d320c1c00307b9060600183ea82f7000c2e441798006182a0bbc0030a6905d6001828082e7000c30d416d800630c20b3c0030aed0596001867082bb000c240414f800617120a6c0030a5d04ee00183008267000c62041318006150a096c0031835048e0018436822f000c6394115800614da003c003000d0416001852a8207000c30c409180060242080c003185903de0018c568053000c01440f3855603be219842905fd03ae0e7843c81cb000c29340e1800614c206cc3a30b6d035e1b784a280af0e141f18057083d03561d083a506a503361cf82108193286c1858a12818f044c25240af83e6065c0d9408181022fbc1d88b0c81030eb41d58b1880e305640a1406d82a604c408c405d838a0c5a02cc1a10f3a0d5202bc36306a901562f18c15183a0de40ed84410c61013e1b5835506a618741fb82b10711010e03c807d07c2033201ac9f70762294a017c02f075a0ec45ee402f96160eac57f40058bf62b7c1d58ad28007000c01780050202040c33483b11695000e0818101005e000c1168005075202dc01a804300ee0d52021cb4b07562d0201ac3c1000500be00187cd005e000c0dc80350086081c08a4043805e000c0dc81a6806b00bc14a805502b2033400181b9034e082403c402f800600bc02780350446107c00283a902060f7c02b4035805e000c01a804280af0d54020404380860e12027c7cd000500be00187cd000a040c020805d00ae00bc20e80050752000c1ab81ab07fe100402c8273028618e408180c7009d017602b802f0006070c0018227000a0ea408181a7008201661ab838303dd015e00283a900061eb408187cb038a12841d180350446089c154815301ae04cc020843b034e12ec1ab4035800607140d4402f8f5a00bc0a981570552000c11380050752000c081804106ae0d540d5839b03d20e22017c003005e088c021402f800a0ea43d68103006a01041ab835500aa0e6c21a802f066e0cfc08c8003020600143d6804f00ae05040c1844c80af000c0a180c7044e10b2027cbb107622baa017c055000600bc06681c30c92012c0d3806d049100be0028103009e00bc5d589b308be0be41a2805c80ab00141d481030c220102017c10307622ba44cf84ed005d01060208ba307622b9a020c3ab075a2bc201ac00502062ecc1d88aec800b000c3d68103006a01041168223044e020402a807101aa1f64002805900ae0aa40a980af019226c45d48b8505f6117c0c9805c819302bc02a80030082020411680350dea1f2a057c00300820204116803507b20ef202bc0030082088c01a83e30006015401a8041045a020402c8005044603543ec80710282015a02cc0710dea0b1a02bc003037207c408180d9034e05dc103820b015e015c2508ba90cf6) (ReplayFast.packedGroup 6 0x2c8409981310a02189458e84ed05ba18842a3835905e2124423184c708f211421b3c367161a045c0918c1d185e0c0c4fb436786ce18821cac01516490c1e56f8395060d0e5e1bc80550bee1c6a183c18705572b4c155830686fb1cfc0874187830e2c24585837d026631541cc8afc86fb061c57e8aff16122c2c08b8c1d16060df41d4835706e61764582437d824630bc099865f022e18b45828505061619ac239845b05d1061e0c3837d15ba2c5c59e8b310593048c617813318aa04c461283ab05ea0fb43c982c90e350e4e578839315c90df60c38397026631541c9871b06fa29ba1ccc3790e350e5e58c8379022e30742ec8b38872b2b441c9c37903e9061e1c98395162d04e616c800d0272061a1cacb3105ea048c617801b13fd0e4e1b68363024630bc0988c25022e3074006838f07260e9c1ac83550137026c1a9439394ea0e042aa89fa871f2c444fa802b0cb50e3658c8b3305ea006c50041fd95aa2b4416c81fc870f0bd400d4385803627e21b6c123185e2c3458e82f5003627da1b1c123185e2b4456b82f5003627ba1afc2f7047a1964130434d86b606c21a5cb0f162a2bd40d781ea868b076c38b433f95f20f44595433b82560c6219bc1ad0c2e0d2a0c0c3790301007e0e780e9003e329219ac17909da0bc432340eb81d61922197c2dd01d10cae0ec831886530dbc163866d047e324a191c3190276074c2c184d5034d0c760e9831880770bec01d424386ae090c0d5420786b20e5a066c0cd040d0c6e60e8c15059e1c7409042078356081c25f404f838e013a18bc2d30c1907f60fe8ad8862b0c3c0a74307802a2b3a182c3ab04790c061858254856f182409142a9843e067205dc4ed14a101fe05d807e8303059c2598180852317bc154420384060a42147c037056d09ae139826b051e0a2c1ca42ed8c3a13cc33642e7893212cc1a5409381262f3a172c02d005625f20f6c12b026204ec2bd853b03da0b7e39f8120822b00ac08a42bd82260bd42d74211838e084215dc1230bfa1aaa0ebc37303ad0ace00681a085630bd409185d305690aa62ea865a82b7056c0b542a586161e52151c02d13e1014e029813a853f3244266429d875a062a14dc009130907d61d581f485330bd430f82b706b20b4c04f4287898e11620b1c02b02c611da141c415050e0a0c23586fa852f072c28a405d85b2017432782ce83a30a3c0e84029805a00a214ac36d05610836016820c8417002c1054293805a183a108c36f04210186114806081af071c06b424b84960f8a128c00d089108fe268849f04a21872079c23f01e50a4626284bf090e08fc201839f01c907d60fa834e85030c2c52d4093958a2cd45f18093181501ee1cd807a82fb05f41408b9506f62e82140c37d07022e2a13bca9f03b62b2213ac1e117a500e62bc8038813f19b42cb809e8487090c262426f861614f42ec409b87ee026c1c4426d826211ec294408385ea020a134c02702ed09960e7807e84ab009c17b815c849f0314023424d87560242124c5171955091e28b83f3082d090613a80b4847f10742158386847b009c080423b898612fc13884fe846f031403c40eb838603ac0d3423582460c4c304420985b208242de423387c20dc2117c1c7034d075e1d481d6844707c42aa41d183a209e4058414185b20502110cc71185e0c0a10bc02b0f69081e138842c81d709ac08e811b040e03aa108c0e9003201f2107c30f05ee32c2106c3b10201082e17d814b089d03b617a862a816702cc07680b684130dcc32682b884030bd40c341fd861605020fbc30b029d07ae09581ec83d30ecc308407b874201ea0f3c2f902f10796122826b0b25003e007862881db09bc07641e3966e29dc0f08aea83a3091413680b483730eac0804185835a170a0c0c1f10c6105ae14b828b02d6050a0bfc4e9026502be11880ae82fb2a3454a8379151d05060f882cc8273045c60e81a105c60b32089c00d0c3d00561b480148117304c3cd808a81ff0d9c00a4043852a083402140fd875605b207dc14f16c503e6000810e80bb0b6415a4015802a0d4a007c00f00b90056007801481e7003c18240eb801e091a072c00f086902d600782a88107093c1ad83be80a700ac003403b857600de612813080530eb4080401b861a32c2007c01b001e082421084330052078c10c8141063a00dc11188b1030222aa01bc8f311c602d444b403383e2129a018c30b04ad00a60f38028801f003c2338029084210a40f3801b077204fc01b401b8052079c0dc400f801e00a4104842f08420a7c07c80fb0532006c019800903ce188447f81fd070e0dbc079837b087a226402980d103a200c429188dc8067006c0148209085e108414f80ff01f20a64151829101fa079c31082dd0c8a07f41c38359110200841bd887b024a12741a586c90799006e01480ff01fa0b7409b8020801f006c019800f00761ebc14f829103d500ee07e80fb00f603ac01481e7041210bc210838700a608bc018803b0106082c38a403181fe03ec39e80310df1014e10480ff01f203ec07e80850e1600c4341400f910e00a400d8107055608242178421053e03ec14c842905460a4410b81e7110619141c3837b001e22040f5857503b21cf42b087f102fa0eea019c01b0066039402940f3841210bc210837b070e04e2072c02903ce10bc21083870272)) (q (ReplayFast.packedGroup 6 0x62c4eb4139875604e407042498492124a0a8c02b02a1071606b8a80820b071406f81048477134411d405d824631c42e9805c85770dec15d42dd8c26050a16ac027049506160158027130500de38b8185006d042e085817685730be40dc423380fa08cc03c42a78056009c4c4429b85f60592149c53907910a362e589e0847b0be411e426b88160012121c2f5052508c65aa800b1349076e0ed8213863218dc38b41f99406003450841718486003414d410b83b6042a097c0091389028e4f5897b13b605640ed812e806f00dc15c405f80560c3c02f406382e2097411881f90145018603080c50f9a084a030c061045a018a109c22d0e9209ac03141dd83ba0a9c2d887168077002c01d41d1851a0742021c2130085007e00f85e88583009c17240f386a203ca01fc253007d07ce0f98282857b000c50c42ab83a61d2214cc1730b8e04020b4c1d90215028e2c88168813b1abc051809c83030604166429785ee26ea0bac37b02e90a460068009137d0a26095832a850f0dec2aa416d861605b2141c30f196109be0168176841f083c642871e84b7083c2f587048497002c0bb4249898e1302085c71702160c62121ca05001625fa11cc2d3088501fe1ac834900fd08d60068009138103be3b38130811f03bc245824b011d07f623c828683c7088409141e186f608d20e3c37b03e906c61b4835318f60dcc1d4826e83170c2c01580fc830f0eac0e2417f86f206d20b7c3ab0315058e18780fc82a30c3411a80bf81be05b204dc02b062900be0f882a4800b001401780bf01360a5457841398b8e05ca05fc005005e0054573402f800a00bc5668ae315ca2bc41648ae8815f0c2c07e402f800a2b345718ae715d200bc04dc02b13e100be0068006800b02fc0178005013602bc5878b2d165210fc53940af827204ac08b8133063213ec62a81d302a2064c38d835906e60b1405784c282a32c6453e80d7167103361788359058102fe01780bf019a2b4c58d8af702560c640ec8a70819b005400240bf805e001404d82ab02a2033458d8b2102562c940998319163a197c0e984ed017e06ac3e2821908210336017809b000a058c095831903a6090c0d383830199058e5878117183a0da463d835306e60e0c16783bd05a60cf4160415181fe2c6c58e8b1f161a04ac0c0830b099d00be0178005072a048c6178117183a2c641818a0082732b7c5688ad9087e29a206bc30b006500be16e80058272035c017800502a22b3c5808af3160e146c53641518362003418381310276078c61287cf02820b8c1754005805e035c0028acf16022bcc08b8c1509b229b2057c2d309bd001604d8139005e035c0028163075604c4099857b18aa061c09581eb065e1bfc38d8373047204ac0918c2f0512045c60a84890e9a0c640b781d302a213142ce8503192a02bc0bf4187961e0b24593416395f62cb4095832b14f900161a3800515aa2b5c001800104022b42017c0d702720d1c04d8163159e00bc5858b010266315408b8c1500e61c6c0e98373098a140c0bf82190355058e09c8163030e06c61a38005031a2b6a0b1c0d70272058c00681230646045409589f882c70d1c56f8005025a19740e3808f0432139c275867f02e5035e09c80d716162bf409185fd03c229b206bc1390136058c06b81b1030f061c14141b18362048c09685fd0cba064c38d835906e619b425e84eb0a06096a0d8c4d1001a2bec58c81b106b218740d682ed1671035e0b1800d01ae07f40c3c3ab031a092206bc0d70756134400681310646309431281250532115c53a8b1105a6134a06bc4d1001a2ccc0c380d7183a30540a28a7d0522049422b82d309322c62148c11f0242057c0e9823b02850a0e00681fc84932c541648b2e83fb2ccc14b8b3a82c70d1c0028ad7000604b4091800109fa174c15e413982722bfc57e812318e22c142ec837306ae0ea404889f2827309240fe813902c60bd40068123040230bc1c24163961e2c4c17a847b02c627d209ccb2702722c42124c36d01360d8c14882f5001a10e42548123026204cc1d38c710ba630bc312865f06b20e341c787930cb60a641a9835505aa0b5c1b983830752176416883bd06120f0c31f810309da1384231828304be0922148cb11024631c461789fb00560c342aa80df05dd001e0038290865f0034100811715ea305426c8a6e860f0d3459542ed836a0ccc38b42bd852e0a6456d429786b6094601b861e83c708541a541878b9a189c14c40d785ea00341768359057a094427581ad0db9026e04d8aef06ce0e4c573409b81ae2cf40c3813318aa026c5918b1714f607861bd871a81af061c18381e101ae078c197813b0a720a5c08b8c15027614e419f812b0ca229ac1e8839716290cbe09d8539072a0a5e57d83d11675078e19781e3075603a41698297025604ec09881330a76137462a8121088e12bc38d429781d20b4c58784d314e5078e57d8b19165a015408b418185a603a206bc1e1060e061c0c080d7052e0e6409d853b0ca20c64537805103c50e660998c5502560e64587429796762c64596837907a629f20d2c21903490a560dc85c70325035e1b780d7038e0a5414b843a8303061c0f08181072b064c1ac86208303060458c41e1860e061c16e81e101370da404d8c7a86cf00540c341e1963604ac18c81e114e10b761ca8367002a) (ReplayFast.packedGroup 6 0x3a45e04055807601f40e7805502b20b840268125022e048c60a85d300260484025818705e20d6c0c681b3056a025c040837905b22b0202ac03b00a9002e0918093001619d40a840558582075a01dc07d007618cc62d811b023a04940a2805502f6076c05d4055822e04ec09185d302de172c1498055158206dc561403b80da01f40d681cf00e202bc01d834502dd02be03680af00e308ac06281d100e102be03e813b02de0a4c0574093858205da03ec09318b601f41608123185e079204bc16702e60dec040407d839a01b404986330236049400f822b027a057c13c827b04e602e41d483e300fa12941ac811f0f42162203ec07d012e07ec3ef84c080fb01f411980f301b2130209ec22b063a062a049c6c100da007c0e781bd027a024a0ebc16f0b9605dc00581508127075c04941e5838a03b420781b914f9075e0ac8071009a079413887c48127024c00581c502a325ec0a88996838b172c0b741bd8d82073c0d6806d037a04f609e827b04e601343e241bd845601c40c581d3027614e4608816e8317080c13f80b9016214340e2409382ee024c040818d005a2c52049c123185e06241a6809314f200c45654151858205420c3c27703b209d20c2c36b04c905ee4db8bc1177e0a6c5e140e9830a05ec0748a2482f7054412589b682df061419c815d029e0a5a0a8c30d02ee057415781bc81d303a451441418056075a07cc5cb132d03a616c820102f60004074406d839a01b436080b481d30ac41a4800280ab03a40a0805506162752074c9d102fe274a05dca49139a083c5fd403b97fe27345fa803b17d902be09685cb0bd603b400d89ea815b04ec2e58293156d021617c80270655007e00a801e806b2aec2e58bc880530c2c0c3401f8052041c00f8035149a078c5f340358052041c00f8035148629841408138806b00a4083801f03c62fcc0b78bf6805300d4042821100520dbc31080af0b360bc407482d3015902be5e58abd05123012056c705022e17ac60e82830be628fa014c59b05e203a4169821106de188405d80ad01d20b4c2cd82f1075602bc01481b9060a00140158317130d02ee05d83ab022e048c60a85fd0e3603e40a884d305c9054655984d917e103e654e837b178502ee5e88ac717fa303c1bd81d9063d02be18582cd18520ba2056c705022e17ac60e82830be6292a042c085006a02b438285eb046a03e2056c035010a02b405787050262045c2f584f9183a03e41858031059a0014169822d03c60b145288359035206b405d849481f30c2451f8249196204ac178854717c902be042815117d102b66068a5300560c3c3ad815d02560bc42a38c06810b021401a80ad026204cc09683950af617ac2d583ab0316085c057843f144a0f1c52340af93b627a44f189df035e04ac07c80ae8317062c17240ad85ce04cc08b81230b56305410980d7015a15f45e3421393da088455c418b8b56315438d837b17f20f1c5e140ad945e0f1c5334085806a084c1d582990e0a0e5409981170ad617ac62a8c15042e062c21f871b14820cec0e980850e9206ac0028219005a02b20c5c3ab042e277c4f18031031601ca14cc3ab02663154172871b06f60a6452242e593ce0934559421385ce1c142a685eb0426292c10b805f07520b9404042e794ca2b1c5fe830d00650a361e0800484932fa43ad8a3e817702ec526423583c604cc2d58a2708d22782109c1e305ce27b20d2c1970b8105460f18a4e81470bc42cd4035803e05445ac401f846a03ec00f80a3006a0a3451340358146294c52887cd038600d40d2811a814703ac1898213052a000401380a30636291a109ca2513b60624000829481470eac09985cb0426140432f80a3032f074c09185fd09da040c1a784e1032e0dcc2818248866702d411381a8865f2f342e58abe862728bc2e589ec85cf04cc08b8c55183a0b9a11ac0fb01d608d400f83130056078c14a8bea862700ac18981e3052a2fa20d2c1250632040c0e981a4862704cc3ad8501024a046c08c81ad028a0cd2121c22b016908d611a81e30b962ae211ac1e3178d08c611a831282c7090c11840fb82a2281c197816301f505360a68282853300ac14c416382a22d84015816316b506f60f881bc82b708940ad432f802a05445a68b5901362d6a11fc15f028a0d0a104c5d50bbe08220ffc30d03fd075e013898483030c2c0c040bf861a00ac05f822282db12ac0eb848a81bf06d406f816c80af134424f823f00ad0cae185815c86470c3412b431b831227a2053c47f014e1e4218bc36f01d2006423f407b80f60e2218ac00d001226f2189cb510016268a184c59f147d0c1e3338bba85df003400489948487003400489c6825f003409741bf837e12d20facbdb0486302207dc0fb16ad07161ed83b680b308b43a483c100b2179c1da85b282a307140008151141a0c340fa8b53029e2da20e2c1c502a30bbc07d815114160c0e17580db82460ea463880db0bb106c600081b085f70c5c16642ef85de03ec0a88a0485df03ec15bc30b05570da41a98373056d07d600a80fb81f607d20e2c0531419062e155800481f707140c58a09062600ac07d403b86b600ea175c30b05d50bb618d85a90bee0cdc60842eb85ea03820e2c1c503eb2d94542837b03ea2daa172c0cf0ef5071617281c5169d0b960c581e31411062e06b8a83150e))) (q (q (ReplayFast.packedGroup 6 0x1e038804f000e00cc0394007800e04b42f5805d13f6296c521803114c101760038a43002a296c02c8a3706022632003c007091200bc005801500ca0a32003c015091201c421c802f00ca002c0d481a701f608640e9800709da0174098812d022e0c64312865d182a049c08484e3182605e42328267065a11b419880c0800f002c07d8a3d001a00b4003404f805e002c0478005005a013c52580df14c9013e038802f0016023c0028077009e01cc10683b105e2040c2a3821900ca06a2047c077005e013c03983c1003e019203bca5b022e30745218a5f054a2792027c04f00e30054017808f0136074c04e807100ed027604e817680e30164038409d801603ec006833b1469026e03981a7013606b4032800b01f604c42bd809d03d628da04ec00b01f6161c51a4071801603ec098857b02e201c451a835f1315026e0d3800b01f60004117807300ca04c42bd807114a901de005802d000901ce039801f143901ce5238a1d00e628ec00580fb001a0c6c5284073947601cc07d8a5d0136298a039c00b143901960d6805d147a07c4017800b01f606b40328373040e0d4a032c02f001603ec525807714b200340d682cf05a20c9c16b806509de13c4077845d028e27b404589ed1496230445e812d0c5e299418880730542058423a406585ea0b4c00580fb001a06b44f6808b00ca044c0cd85cf0ba2049427e850108c607f424b4065835a002c07d820b132227b452582d7064e003446088bd06b20d74156835506a6113c19083f700b206ec0e08149028e039c5008065082e0c445324065817a0374032825901a602d403486f080e701cc123408b8252075427a407381ba0b2c0ef826701150176017800b01f613b40918025026204ec0968c7106b213e429d865d06aa0d4c24983a906e60e4408184e10432097c0d581d300ba28c41678121182601cc168832705b6049c23883cf0bc10176012835906aa0ea408182190356074c098813b0a7615ec00580fb0efe051416e402f805e0174509407d9302188c17b807b8192057202eca1f024631c44ec82a51435013602689f1005e0174255807d091603ec1fb835f1302031403d405d81fe2842026ca21076200b400a82bd142100be50c8015142200bc07d804d142e284c17a805c809b28840268137143205140ac809d1302079c50e402f802a284450c800d000e0a8c3118059005d008e4e180231471018e08b8c150caa1c5c0318c12812f007c51e4081803e2ab202bc195005d014610c809280670dac02b402f805e2ddc5b7805101022dc41858033151102060d8830b141e00ac0824051805e2db45b7805116e22dd41648b7c80a300bc5bb8b6f01362dd2017c02f17222a4c5d88051170600540e38b9c80a300340918115143500be017808100a22e3c00a8b8b172e0eac09d81330a72140432f8097034a2e4a04bcb9703260d640988625022e13ec1948b8d052a04e416282e3047101460288a97061600cc1558ba280a3014408b8c1d0616025c04f82b717362e645cf82cd035e13b401282d3019a09b204fc117183a060204bc1e30652286408b8c1d061600545cf81af004a12cc1664081805e02040068097171e0bd4509802b0299025e0068097152e2eac0c48ba301370e9c32c82ea812f003404b82c903122a4204bc107024630bc01880050262189400681150602286417a83a705d60a3c1ac83a905a60d544d580970402027c5cc4097973e17c413e408195162dfc5c4843f015901461858117183a0eac0c980e106b20bc415f82cc805f01445bb8b6f151200bc5bd405180a22ebc5ca8081170e0c2c0918c71152a035c17d8ba0810300340918115143d014609d85390102014454685ed172600541b7817d03b9014602881e3143501460918015044228840288a148103048c617808117222e0c5d383871435020604b8081013602b65c080bf1421026e0918c71054a2a3c1818a90812f05fc040cb7f171e026c5094077801a04ac10485830a760b7c087407182560df419d40478616036c07040138026011a036c22d0e921f24120402589da1184099401b845206aa005c0eb0036007c0058bb5003e172c551400b8016007c012801f00360204036801f004a002a036c01b003e048c2e58c2f13ba007c4ca81ff154d006e00f800b004a05bc005801f003600960ac806d05c2316c009807118f2012c065807705fe10c41aa401b8036172c07c89df04b62aca00dc00b00fa048c61785d3027614e42e5806d0036051408e8119009a06b4092855902be180c04b82a9004a267204bca75132606dc539401b81da006c4bd89e913da079c4f240938bce08dc067850681032ee40918c2f136a18ec013830680fb0dac63b85e909160614063825307c501560158027131d002e036800b0386089c08d81a3024a0c72021ca9905762ed2005c01f0016010c5db801f0016172c55240438016010c00f8a2315322ed40f08bba8087002c00f85cb1546277401dc24d155900d6186830f17ad002e0758043001600ec00f82e1024a04ec091853b185e00d41978055049200b40fb81f480ab27dc38f8b1e807700ec0218159049e04d403480b500e2316a021c00b038a27844cc825b1579002e00581c318b6002c0e187cd039a047402181530665010e0e48043023500ee0ab822502d5002e03e803b00aa18cc62d800b015a) (ReplayFast.packedGroup 6 0x102c00e4017802a0b54007800b134200340298986802b003c0058b4d002a2bf4008831504d226f200ac003005a2f540078bd9075624e449b800b169a04b4091820d032603f42b585fd07960c942b6838b07de180426b8c7d0a22005c10e826f0012030c51880a90029005e09d8583025a19742b584530156139c3ee82fd007a03dc08840078022058a001c003002e02fc007801f000e277200bc02f06be000c05f800f000e002c2c3802d000a00444bd4003801e007c017801b001a000c003835f132e004400b401b800e2a8a00ac01f1545000e0018015001e007c003800f005e2abc0f68aa28007003c0128015003e003c005801b000a00b40038ab915460ec40018ab08037001c01783c10e9206b41028aa303de006c01f8602804b001c01281d31536001c007800b0e9206ac55c8ab1000a08641d8810304762ad2012c007001e2acc3c689de802b2a6c003c00f008200bc19d800b000e04ec0c18005006a00ac00a875102ee009c00889cb0066272200ac02f004a003c020831902120cec025800b000e04ec0c18005006a00ac00a8bc68083012c007800b000e04ec0c18005026215ec01a802b005e07645e38041021a04ac00acbbf00662f045e281e70029010601a804b001e076400580070276060c002802f1782052c00a40258096003c00381310af604cc2808035005612a4017808b021e04440958127008207640ef8bc7124e248c5df803317822f140a484ed004a01142498391053d010600381310af600bc0888145001e012c09985ab022e305401a8c1302be050c10c819917861e345124035806a001c007802f001604ec05f8183000a012c020835f0022260a020c04b001e002c003813b0306001401a80191776037c01380408097003c00580070276060c00281310af600bc1e08749035a074c0888047847e194a020c011136900d60158007001e00bc00581d9067606840168027000a045c60e8011006a12ac01983730bb2274201ac00f005e01040ec875100e500ae007800b006a00b40028061006a00ac023804b145a0e0401581b51455012e02380350056003c0ec804b0702045c18c81b5037e156c28b80f500c5012e00781d9001600d40168005022e1c5c381855b035a08640498054808f003c0058035005a00140138047009600444e6404b801e0764005802d000a009c01581170e2e31242ad81ad0432024c4c34047806a00ac5124041805600d60bb8007805e0034007800b0032048c0b48c2f000e02fc18a8bd90022001401a8256800f001c5114037804e0682017c00f003b002c07d4019803e003a00bc9df006e29ba00ac011136d004e0088004801f006400a801d00262d044868911008e00040048a8f00822b9c0078b9b01a20c340968223012205742a6837506fe0f14179873900ce016a009c019003a00545ce80171702004c5cd80851355005e00a8019002e2b9c00e8b9d005e0cac0138040802f00b400c8015173a007400b832a803300641d5801d0122003a024c1ad00fd007602489a9003a0be45c74049802a2e2c0088ae5001e0a745c8404780a6003a00ac015017e003a020c0111355006600c8b89172e003c015830d029e2eaa00cc05d172d004e00c82f1002500e60058004806f098c09d4015806e00545bf4037971e0bd400eca1303e62e42009c011002500660ac82e105860074025401785e200bc5c082c706b22e6c17c89ab18b6028c0d68ba3004a015a009cae7008200b408040118022004c2c282f1003e00e401580688023004409f806c8027004c11b847f002203140ad806d0456005c0378371039600da00bc41907aa02ca009c01100ca02540ad801900d90046008836106ca031400b8013009201ac07283b5027e0a12009c0110026005c1b4836505e2051407d805906b2031417f841d01660ea410a8261020200040158111009e288a00bc01106ca0da42c2801705fd004e06281590026046201fc14501dd00660aa8242802f093c1a08584802301640388051018a11fc255848b0022012417880d5002e00641fb83890d5e01940a280fb007e122c1d48015009a05b40238a3900ea295a026c04d148a29040b28a42809b00ac080403f89160ea4026803f01c101c6062815918f2161400a81e908a901a601f815c80b30164034406f8846106c1db80b280db031414285e707fa0edc1ea83d708fe00440244069818a08b407885e707fa0edc1ea83d70f2216140e0815500d90196008824e80a3029c06287910516091402840579726015c5c2805d83c6003a02bcbad001e0c3c015814f1751014605b806f016100fe186830f172100de05a806902aa093a017c2f51735006e139801a801f00bc50a8039142228640288037141e00bc50a80391422003c50c8251031e00fc1ac89f10436188a01fc0391422286417a807a806f015c01f8615006d015e50c802f142a00e4508805180e6020c1d58a20807f00e403e8a10807328840178a15019204e201bc05701f5003e00781f880430004010805100b9008600580fb026616ac08b8c150ab602640ec8c11033e0c6460980f5035a086412e8125024e057c0a18021011a0224043837b06ee038c4568038804300dc03c82d3007e008202ec02712f5014600580fb026616ac08b855b00a227b44ef82c913c901460ec8c11033e06b4028404f835a06bc3c8836b00e5)) (q (ReplayFast.packedGroup 4 0x3c00a802f000a0204177899500362aa2004c015003a0044007802f000a0064005800902562f845ef89c10462006a004c00f005e001400c8025022e305400880270e3e008c4e180090149009e008800f0032001400581711472261400d8a3c804b003400c8005177200640068005177a2bcc1d58011047a26d2010c00f001603ec002800d001e007c0108af300060034007801f002200144da8bbd176e009c15c8bb88043003c0108005003e0074008814102150086007801f000a2c24007801f002204bc00282691389004e00280a115590036001800f002a001400c81230a9e30bc0068bdd14660c8c048801d07521dec067805f17b500360028019002a048c2fe800d147a0eac38689dc801b048c6388005050e00ea002c005005e0034009401d8072003a006c1310af6003c1e08749035a074c023877e800b00140018015001a2f2c5e680030616048c12a8c2f137200c4012400d802a00bc006801c800b003c005800501f5004e007800b04d50016002800f0566002c0168012800b001400182a70b0d00160078123001a002c08a8191014a0084002402580222bda00ec01d0312276a00ec24d02ea2a8200dc0270051005e0998c55032606e407e871b07960fbc192838b09ae14443ee8176802b003c00f8017001e002c0098015001e) (q (ReplayFast.packedGroup 3 0x40098096800300040018009000e0ebc10f813b024605cc29285390bfa0674024834e8013000c003800d000a00640218bbc8007003c00f8003000a003c0068bb7000e2f7410f865503b22a92003c003000a00640038aff0022000c00380050032003c0178291006e26fa003c015001e009401780050032002409180230042002c00e8017049a001c08a4017825a197409884f9115228f445283ab032e00440a080168013006c004800500322aaa011c01b0012009400c802f000a1d44555401b801200940078019005e00140ec875101ae2f8a004c025001e008400a800909a2006c0ec837b05d9006e00c801d0022) (ReplayFast.packedGroup 0 0xe09bc007801f002a003c0018007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18132 : (runProg 6 (evenMask 217) (s18132,get4 s18132 0) p18132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h68 h69 h73 h74 h85 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s18132 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1431 32),(R (R Z7081 u71 71) u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2433 112),(R (R Z7795 u99 99) u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3708⟩,⟨⟨Z518,(R Z6050 u83 83),Z518,Z518⟩,⟨(R u32 Z1628 32),(R Z7310 u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2866,Z4029⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6406 u83 83),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1972 u101 101),Z7447,(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R Z3210 u118 118),Z4878⟩,⟨⟨(R u96 Z1229 96),(R (R Z6888 u71 71) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2209,(R Z7590 u83 83),Z2209,Z2209⟩,Z3495,Z5287⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5745,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R Z1487 u21 21),(R (R (R Z7106 u71 71) u83 83) u125 125),(R Z1487 u21 21),(R Z1487 u21 21)⟩,(R u112 Z2476 112),Z3793⟩,⟨⟨Z632,(R Z6126 u71 71),Z632,Z632⟩,⟨(R u96 Z1654 96),(R (R Z7352 u75 75) u125 125),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2994 u114 114) u121 121),Z4337⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6494,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R (R Z2029 u71 71) u99 99) u101 101) u119 119),Z7471,(R (R (R (R Z2029 u71 71) u99 99) u101 101) u119 119),(R (R (R (R Z2029 u71 71) u99 99) u101 101) u119 119)⟩,(R u112 (R u96 Z3306 96) 112),Z5058⟩,⟨⟨Z1281,(R Z6950 u99 99),Z1281,Z1281⟩,⟨(R u112 Z2275 112),(R Z7616 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3538,Z5413⟩⟩,⟨⟨⟨Z288,Z5824,Z288,Z288⟩,⟨(R u32 Z1534 32),(R (R Z7139 u71 71) u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2648,Z3832⟩,⟨⟨Z695,(R (R Z6167 u71 71) u125 125),Z695,Z695⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7386 u75 75),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R Z3048 u121 121),Z4605⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),(R Z6576 u99 99),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R u112 Z2071 112),(R Z7494 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3333,Z5143⟩,⟨⟨(R u74 Z1339 74),Z6995,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2347 u101 101) u125 125),(R (R Z7700 u99 99) u118 118),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,Z3616,Z5560⟩⟩,⟨⟨⟨Z353,Z5856,Z353,Z353⟩,⟨(R u32 Z1578 32),(R (R (R Z7166 u71 71) u118 118) u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2754,Z3871⟩,⟨⟨Z747,(R Z6316 u99 99),Z747,Z747⟩,⟨(R u37 Z1873 37),(R Z7412 u83 83),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R (R Z3126 u53 53) u57 57),Z4729⟩,⟨⟨Z1166,Z6664,Z1166,Z1166⟩,⟨(R u74 Z2166 74),(R (R Z7538 u99 99) u125 125),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3434,Z5247⟩,⟨⟨Z1380,(R (R Z7061 u71 71) u75 75),Z1380,Z1380⟩,⟨(R u112 Z2387 112),(R Z7758 u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3652,Z5679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5724,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1445 96),(R Z7088 u71 71),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2437 112),(R (R Z7823 u118 118) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3759⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6074,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1642 32),(R (R Z7321 u75 75) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2946,Z4169⟩,⟨⟨Z894,(R (R Z6414 u83 83) u99 99),Z894,Z894⟩,⟨(R u37 Z1988 37),Z7451,(R u37 Z1988 37),(R u37 Z1988 37)⟩,Z3234,Z4910⟩,⟨⟨(R u96 Z1238 96),(R Z6894 u71 71),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R Z7596 u83 83) u125 125),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,Z3505,Z5304⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5767,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1504,(R Z7122 u71 71),Z1504,Z1504⟩,(R u112 Z2480 112),Z3813⟩,⟨⟨(R Z640 u9 9),(R Z6131 u71 71),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1658 96),(R (R Z7358 u75 75) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2999,Z4385⟩,⟨⟨Z991,Z6506,Z991,Z991⟩,⟨(R u48 Z2038 48),(R Z7475 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3318,Z5063⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R Z6962 u83 83) u99 99),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2295,(R (R Z7624 u83 83) u118 118),Z2295,Z2295⟩,Z3555,Z5453⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5828,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1548 96),(R (R Z7143 u71 71) u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2671,Z3854⟩,⟨⟨Z706,(R (R Z6244 u75 75) u83 83),Z706,Z706⟩,⟨Z1770,(R Z7395 u75 75),Z1770,Z1770⟩,Z3054,Z4625⟩,⟨⟨Z1113,(R (R Z6588 u99 99) u119 119),Z1113,Z1113⟩,⟨Z2084,(R Z7499 u83 83),Z2084,Z2084⟩,Z3382,Z5164⟩,⟨⟨(R u74 Z1347 74),(R Z7003 u99 99),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2352 48),(R Z7713 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3620,Z5574⟩⟩,⟨⟨⟨(R u68 Z391 68),Z5864,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1582 32),(R Z7293 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2759 u50 50) u53 53),Z3877⟩,⟨⟨(R Z773 u75 75),(R Z6330 u118 118),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R Z7418 u83 83) u118 118),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,(R (R Z3131 u53 53) u57 57),Z4773⟩,⟨⟨(R Z1172 u21 21),(R Z6680 u118 118),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u74 Z2171 74),(R (R Z7557 u118 118) u119 119),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3443,Z5258⟩,⟨⟨Z1399,(R (R Z7065 u71 71) u75 75),Z1399,Z1399⟩,⟨Z2401,(R (R Z7778 u99 99) u119 119),Z2401,Z2401⟩,Z3663,Z5684⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z5730,(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,⟨(R u96 Z1452 96),(R (R Z7097 u71 71) u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2466 48),Z3763⟩,⟨⟨(R Z590 u4 4),Z6092,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1646 96),(R (R (R Z7327 u75 75) u83 83) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2967 u50 50) u57 57),Z4217⟩,⟨⟨(R Z908 u50 50),(R Z6423 u83 83),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1994,(R (R Z7456 u99 99) u118 118),Z1994,Z1994⟩,(R (R Z3261 u119 119) u125 125),Z4931⟩,⟨⟨(R u96 Z1245 96),(R (R Z6900 u71 71) u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z7601 u83 83) u99 99) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3510,Z5312⟩⟩,⟨⟨⟨Z258,Z5788,Z258,Z258⟩,⟨(R u32 Z1520 32),(R (R Z7128 u71 71) u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2484 112),Z3823⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6142 u71 71),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1727,(R (R (R Z7365 u75 75) u99 99) u118 118),Z1727,Z1727⟩,Z3018,Z4413⟩,⟨⟨(R u68 Z1027 68),(R Z6520 u119 119),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u48 Z2047 48),(R Z7481 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3322,Z5068⟩,⟨⟨(R Z1328 u10 10),(R Z6968 u83 83),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u37 Z2315 37),(R (R (R Z7629 u83 83) u119 119) u125 125),(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3564,Z5494⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5833,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1558 96),(R Z7155 u71 71),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2675 u114 114) u115 115),Z3861⟩,⟨⟨Z735,(R Z6272 u75 75),Z735,Z735⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7402 u99 99),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3080,Z4645⟩,⟨⟨(R Z1119 u21 21),(R Z6636 u118 118),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2110,Z7525,Z2110,Z2110⟩,Z3393,Z5192⟩,⟨⟨Z1355,(R Z7023 u119 119),Z1355,Z1355⟩,⟨(R u48 Z2363 48),(R (R Z7729 u119 119) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3637,Z5586⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5871,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1602 96),(R Z7300 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2807,Z3881⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6340,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1924,(R (R Z7422 u83 83) u125 125),Z1924,Z1924⟩,Z3176,Z4782⟩,⟨⟨(R u32 Z1206 32),(R Z6692 u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2183,(R Z7581 u83 83),Z2183,Z2183⟩,Z3449,Z5262⟩,⟨⟨Z1413,(R (R Z7069 u71 71) u83 83),Z1413,Z1413⟩,⟨(R u48 Z2407 48),(R (R Z7783 u99 99) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3672,Z5696⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),Z5741,(R u68 (R u67 Z176 67) 68),(R u68 (R u67 Z176 67) 68)⟩,⟨Z1466,(R (R (R Z7102 u71 71) u83 83) u118 118),Z1466,Z1466⟩,(R u112 Z2472 112),Z3769⟩,⟨⟨Z618,(R Z6114 u71 71),Z618,Z618⟩,⟨(R u96 Z1650 96),(R Z7343 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2984,Z4249⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z6436 u83 83) u119 119),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z2025 u71 71) u99 99) u101 101),(R (R Z7460 u99 99) u125 125),(R (R (R Z2025 u71 71) u99 99) u101 101),(R (R (R Z2025 u71 71) u99 99) u101 101)⟩,(R u48 (R u32 Z3280 32) 48),Z5007⟩,⟨⟨(R Z1275 u9 9),(R Z6925 u75 75),(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2261 48),(R Z7612 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3527,Z5369⟩⟩,⟨⟨⟨Z263,Z5813,Z263,Z263⟩,⟨(R u32 Z1530 32),(R (R Z7133 u71 71) u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2628,Z3828⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6160 u71 71),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z7369 u75 75) u99 99) u125 125),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z3032,Z4493⟩,⟨⟨(R Z1037 u83 83),(R Z6535 u99 99),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u112 Z2064 112),(R (R Z7485 u119 119) u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3327,Z5072⟩,⟨⟨Z1335,Z6985,Z1335,Z1335⟩,⟨(R Z2343 u101 101),(R Z7692 u118 118),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3591,Z5508⟩⟩,⟨⟨⟨Z320,Z5849,Z320,Z320⟩,⟨Z1572,(R (R Z7162 u71 71) u125 125),Z1572,Z1572⟩,(R Z2680 u114 114),Z3866⟩,⟨⟨Z740,(R Z6288 u75 75),Z740,Z740⟩,⟨Z1821,(R Z7407 u119 119),Z1821,Z1821⟩,Z3108,Z4701⟩,⟨⟨(R u85 Z1127 85),(R Z6650 u125 125),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2136,(R (R Z7534 u99 99) u118 118),Z2136,Z2136⟩,Z3399,Z5217⟩,⟨⟨Z1374,(R (R (R Z7055 u71 71) u75 75) u83 83),Z1374,Z1374⟩,⟨(R u112 Z2377 112),(R (R Z7740 u99 99) u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3644,Z5649⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z5951 u125 125),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1606 96),(R Z7304 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2840,Z3981⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6352 u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u37 Z1934 37),Z7438,(R u37 Z1934 37),(R u37 Z1934 37)⟩,(R (R Z3205 u118 118) u125 125),Z4843⟩,⟨⟨(R u32 Z1216 32),(R Z6712 u125 125),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2203,(R Z7585 u83 83),Z2203,Z2203⟩,Z3460,Z5266⟩,⟨⟨(R u32 Z1424 32),(R Z7076 u71 71),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2429 112),(R (R Z7791 u99 99) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3701,Z5702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z1432 32),(R (R Z7082 u71 71) u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2434 112),(R (R Z7796 u99 99) u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3710⟩,⟨⟨Z519,Z6058,Z519,Z519⟩,⟨(R u32 Z1630 32),(R Z7313 u75 75),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R (R Z2888 u118 118) u119 119),Z4045⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6408 u83 83),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z7448 u118 118),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z3211,Z4900⟩,⟨⟨(R u96 Z1232 96),(R Z6890 u71 71),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2227,(R (R Z7593 u83 83) u119 119),Z2227,Z2227⟩,Z3496,Z5293⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5746,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1497 85),(R Z7118 u71 71),(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u112 Z2477 112),Z3794⟩,⟨⟨Z633,(R Z6128 u71 71),Z633,Z633⟩,⟨(R u96 Z1655 96),(R (R Z7353 u75 75) u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2996 u114 114) u121 121),Z4349⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z6497 u99 99),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z2030,Z7472,Z2030,Z2030⟩,(R u112 (R u96 Z3309 96) 112),Z5060⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6953,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2280 112),(R (R Z7617 u83 83) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3539,Z5414⟩⟩,⟨⟨⟨Z289,Z5825,Z289,Z289⟩,⟨(R u32 Z1535 32),(R (R (R Z7140 u71 71) u99 99) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2649 u50 50) u51 51),Z3842⟩,⟨⟨(R Z697 u10 10),(R (R Z6168 u71 71) u125 125),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z7390 u75 75) u118 118),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R Z3049 u115 115) u121 121),Z4609⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6580 u99 99),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2073 112),(R (R Z7496 u83 83) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3335,Z5145⟩,⟨⟨(R u74 Z1341 74),(R Z6997 u119 119),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2348,(R (R Z7701 u99 99) u119 119),Z2348,Z2348⟩,Z3617,Z5561⟩⟩,⟨⟨⟨Z377,Z5859,Z377,Z377⟩,⟨(R u32 Z1579 32),(R (R Z7167 u71 71) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2755 u50 50) u53 53),Z3872⟩,⟨⟨Z748,Z6322,Z748,Z748⟩,⟨(R u37 Z1875 37),(R Z7413 u83 83),(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R (R Z3127 u53 53) u57 57),Z4745⟩,⟨⟨Z1167,Z6668,Z1167,Z1167⟩,⟨Z2168,(R Z7547 u118 118),Z2168,Z2168⟩,Z3436,Z5252⟩,⟨⟨Z1381,(R (R Z7062 u71 71) u75 75),Z1381,Z1381⟩,⟨(R u112 Z2388 112),(R Z7763 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3656,Z5681⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5726,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1446 96),(R (R Z7090 u71 71) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2457 48),(R Z7827 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3760⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6076,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1643 96),(R (R Z7322 u75 75) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2958,Z4181⟩,⟨⟨Z897,(R (R Z6416 u83 83) u99 99),Z897,Z897⟩,⟨(R u37 Z1989 37),(R Z7452 u125 125),(R u37 Z1989 37),(R u37 Z1989 37)⟩,Z3236,Z4915⟩,⟨⟨(R u96 Z1241 96),(R Z6895 u71 71),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2243 48),(R (R Z7598 u83 83) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3506,Z5305⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5784,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1506 85),(R (R Z7124 u71 71) u119 119),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u112 Z2481 112),Z3814⟩,⟨⟨(R Z643 u9 9),(R (R Z6134 u71 71) u99 99),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1712,(R Z7359 u75 75),Z1712,Z1712⟩,Z3005,Z4389⟩,⟨⟨Z993,Z6508,Z993,Z993⟩,⟨(R u48 Z2039 48),Z7476,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3319,Z5064⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z6964 u83 83),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u37 Z2312 37),(R (R (R Z7626 u83 83) u118 118) u125 125),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3559,Z5459⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5829,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1549 96),(R (R (R Z7144 u71 71) u99 99) u125 125),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2672,Z3855⟩,⟨⟨(R u74 Z715 74),(R Z6252 u75 75),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7396 u75 75) u125 125),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z3075,Z4629⟩,⟨⟨Z1114,(R Z6596 u99 99),Z1114,Z1114⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7500 u83 83) u125 125),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3384,Z5185⟩,⟨⟨(R u74 Z1349 74),(R Z7006 u99 99),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2359 48),(R Z7714 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3632,Z5576⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5865,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1599 96),(R Z7296 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2795,Z3878⟩,⟨⟨(R Z774 u71 71),(R Z6332 u118 118),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R Z7419 u83 83) u119 119),(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,Z3158,Z4775⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R Z6684 u118 118),(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨(R u74 Z2172 74),(R (R Z7563 u119 119) u125 125),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3445,Z5259⟩,⟨⟨(R (R Z1407 u75 75) u83 83),(R (R Z7066 u71 71) u75 75),(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R u48 Z2402 48),(R Z7779 u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3665,Z5685⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),Z5731,(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,⟨(R u96 Z1456 96),(R (R (R Z7098 u71 71) u83 83) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2467 48),Z3764⟩,⟨⟨(R (R Z591 u4 4) u10 10),(R Z6098 u125 125),(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1647 96),(R (R (R Z7328 u75 75) u83 83) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2968 u50 50) u57 57),Z4221⟩,⟨⟨Z920,(R Z6424 u83 83),Z920,Z920⟩,⟨Z1996,(R (R Z7457 u99 99) u119 119),Z1996,Z1996⟩,(R Z3262 u119 119),Z4932⟩,⟨⟨(R u96 Z1247 96),(R Z6917 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2255 48),(R (R Z7602 u83 83) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3512,Z5362⟩⟩,⟨⟨⟨Z260,Z5801,Z260,Z260⟩,⟨(R u32 Z1521 32),(R Z7130 u71 71),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2485 112),Z3824⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6144 u71 71),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1730,(R (R (R Z7366 u75 75) u99 99) u119 119),Z1730,Z1730⟩,(R (R Z3023 u51 51) u57 57),Z4417⟩,⟨⟨Z1028,Z6528,Z1028,Z1028⟩,⟨(R u48 Z2048 48),(R (R Z7482 u118 118) u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3323,Z5069⟩,⟨⟨(R Z1330 u10 10),(R (R Z6970 u83 83) u125 125),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2328,(R (R Z7631 u83 83) u125 125),Z2328,Z2328⟩,Z3566,Z5501⟩⟩,⟨⟨⟨Z308,Z5834,Z308,Z308⟩,⟨(R u96 Z1559 96),(R (R Z7157 u71 71) u125 125),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R Z2676 u114 114) u115 115),Z3862⟩,⟨⟨Z736,(R (R Z6276 u75 75) u118 118),Z736,Z736⟩,⟨Z1818,Z7404,Z1818,Z1818⟩,Z3101,Z4673⟩,⟨⟨(R u85 Z1122 85),(R Z6640 u119 119),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7527 u119 119),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3394,Z5197⟩,⟨⟨Z1360,Z7025,Z1360,Z1360⟩,⟨(R u48 Z2364 48),Z7730,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3639,Z5597⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5872,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1603 96),(R Z7301 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2808 u51 51) u53 53),Z3884⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6346 u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u37 Z1927 37),Z7434,(R u37 Z1927 37),(R u37 Z1927 37)⟩,Z3181,Z4793⟩,⟨⟨(R u32 Z1209 32),(R Z6696 u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2189,(R Z7582 u83 83),Z2189,Z2189⟩,Z3452,Z5263⟩,⟨⟨(R u32 Z1414 32),(R Z7072 u71 71),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z7787 u99 99) u118 118) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3686,Z5697⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),Z5742,(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,⟨Z1472,(R (R (R Z7103 u71 71) u83 83) u119 119),Z1472,Z1472⟩,(R u112 Z2473 112),Z3771⟩,⟨⟨Z621,(R (R Z6118 u71 71) u83 83),Z621,Z621⟩,⟨(R u96 Z1651 96),(R (R Z7344 u75 75) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2985,Z4277⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6440 u83 83),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R (R Z2026 u71 71) u99 99) u101 101) u119 119),Z7468,(R (R (R (R Z2026 u71 71) u99 99) u101 101) u119 119),(R (R (R (R Z2026 u71 71) u99 99) u101 101) u119 119)⟩,(R u48 (R u32 Z3283 32) 48),Z5028⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R Z6927 u75 75) u118 118),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2269 112),(R (R Z7613 u83 83) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3528,Z5370⟩⟩,⟨⟨⟨Z265,Z5815,Z265,Z265⟩,⟨(R u32 Z1531 32),(R Z7134 u71 71),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2645,Z3829⟩,⟨⟨Z671,(R Z6164 u71 71),Z671,Z671⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7378 u75 75) u118 118),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z3035,Z4533⟩,⟨⟨(R u85 Z1070 85),Z6548,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2065 112),(R Z7487 u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3328,Z5129⟩,⟨⟨(R u74 Z1336 74),(R Z6987 u118 118),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2344 u125 125),(R Z7693 u119 119),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3613,Z5526⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5853,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1573 32),(R (R (R Z7163 u71 71) u118 118) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2748,Z3868⟩,⟨⟨Z741,(R (R Z6290 u75 75) u125 125),Z741,Z741⟩,⟨(R Z1844 u4 4),Z7408,(R Z1844 u4 4),(R Z1844 u4 4)⟩,Z3109,Z4705⟩,⟨⟨(R u85 Z1129 85),(R Z6652 u125 125),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2144,(R (R Z7535 u99 99) u119 119),Z2144,Z2144⟩,Z3424,Z5230⟩,⟨⟨Z1375,(R (R Z7057 u71 71) u75 75),Z1375,Z1375⟩,⟨(R u112 Z2378 112),(R Z7750 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3647,Z5658⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6030 u71 71),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1607 96),(R Z7305 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2841,Z3993⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6362,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1943,(R Z7443 u125 125),Z1943,Z1943⟩,(R (R Z3206 u118 118) u125 125),Z4848⟩,⟨⟨(R u32 Z1218 32),(R (R Z6885 u71 71) u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2204,(R Z7586 u83 83),Z2204,Z2204⟩,Z3488,Z5267⟩,⟨⟨(R u32 Z1425 32),(R (R Z7077 u71 71) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2430 112),(R (R Z7792 u99 99) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3703,Z5704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5720,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1440 96),(R Z7085 u71 71),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2435 112),(R Z7819 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3756⟩,⟨⟨Z531,Z6062,Z531,Z531⟩,⟨(R u32 Z1633 32),(R (R Z7316 u75 75) u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R Z2890 u118 118) u119 119),Z4101⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6410 u83 83),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1976 u118 118),(R Z7449 u119 119),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3222,Z4903⟩,⟨⟨(R u96 Z1235 96),(R Z6891 u71 71),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2236 u99 99),(R Z7594 u83 83),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3500,Z5298⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5747,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1500 85),(R (R Z7119 u71 71) u99 99),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u112 Z2478 112),Z3810⟩,⟨⟨Z634,(R Z6129 u71 71),Z634,Z634⟩,⟨(R u96 Z1656 96),(R Z7355 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2997 u114 114) u121 121),Z4353⟩,⟨⟨Z989,(R Z6498 u99 99),Z989,Z989⟩,⟨(R u48 Z2032 48),(R Z7473 u125 125),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5061⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R Z6958 u125 125),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2281 112),(R (R Z7619 u83 83) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3540,Z5416⟩⟩,⟨⟨⟨Z293,Z5826,Z293,Z293⟩,⟨(R u96 Z1546 96),(R (R (R Z7141 u71 71) u99 99) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2651 u50 50) u51 51),Z3847⟩,⟨⟨(R u74 Z702 74),(R Z6234 u75 75),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7392 u75 75) u119 119),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R (R Z3051 u115 115) u121 121),Z4613⟩,⟨⟨Z1095,(R (R Z6582 u99 99) u118 118),Z1095,Z1095⟩,⟨(R u112 Z2076 112),(R (R Z7497 u83 83) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3337,Z5146⟩,⟨⟨Z1342,Z6999,Z1342,Z1342⟩,⟨(R u48 Z2350 48),(R Z7702 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3618,Z5565⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5860,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1580 32),(R (R (R Z7169 u71 71) u119 119) u125 125),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2756 u50 50) u53 53),Z3874⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z6324,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u37 Z1880 37),(R (R Z7414 u83 83) u99 99),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z3128 u57 57),Z4751⟩,⟨⟨(R Z1169 u21 21),(R Z6672 u125 125),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u74 Z2169 74),(R Z7548 u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3437,Z5253⟩,⟨⟨Z1382,(R (R (R Z7063 u71 71) u75 75) u118 118),Z1382,Z1382⟩,⟨(R u112 Z2389 112),(R Z7776 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3660,Z5682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5727,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1450 96),(R (R Z7091 u71 71) u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2461 48),(R (R Z7829 u119 119) u125 125),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3761⟩,⟨⟨Z565,Z6078,Z565,Z565⟩,⟨(R u96 Z1644 96),(R (R (R Z7323 u75 75) u83 83) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2959,Z4193⟩,⟨⟨(R Z906 u50 50),(R Z6421 u83 83),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u37 Z1990 37),(R Z7454 u99 99),(R u37 Z1990 37),(R u37 Z1990 37)⟩,Z3256,Z4916⟩,⟨⟨(R u96 Z1242 96),(R (R Z6896 u71 71) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2248 48),(R (R Z7599 u83 83) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3508,Z5306⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5785,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1509 85),(R Z7126 u71 71),(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R u112 Z2482 112),Z3820⟩,⟨⟨(R Z644 u9 9),(R (R Z6135 u71 71) u99 99),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1723,(R (R Z7361 u75 75) u125 125),Z1723,Z1723⟩,Z3006,Z4401⟩,⟨⟨(R Z1010 u4 4),Z6512,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u48 Z2044 48),(R Z7478 u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3320,Z5066⟩,⟨⟨Z1307,(R (R Z6966 u83 83) u118 118),Z1307,Z1307⟩,⟨(R u37 Z2313 37),(R (R Z7627 u83 83) u119 119),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3560,Z5480⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5830,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1556 96),(R (R Z7153 u71 71) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2673,Z3859⟩,⟨⟨Z721,(R Z6254 u75 75),Z721,Z721⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7398 u83 83),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3077,Z4633⟩,⟨⟨(R Z1116 u21 21),(R (R Z6600 u99 99) u125 125),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7522 u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3385,Z5186⟩,⟨⟨(R u74 Z1350 74),(R Z7007 u99 99),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2361 48),(R Z7717 u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3633,Z5577⟩⟩,⟨⟨⟨Z395,Z5869,Z395,Z395⟩,⟨(R u96 Z1600 96),(R Z7297 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2796,Z3879⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R Z6336 u119 119),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),(R Z7420 u83 83),(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,Z3163,Z4778⟩,⟨⟨Z1201,(R (R Z6686 u118 118) u125 125),Z1201,Z1201⟩,⟨(R u74 Z2178 74),(R Z7578 u83 83),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3446,Z5260⟩,⟨⟨(R Z1408 u83 83),(R (R (R Z7067 u71 71) u75 75) u125 125),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u48 Z2404 48),(R Z7780 u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3668,Z5686⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z5733,(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,⟨(R u96 Z1457 96),(R (R Z7100 u71 71) u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2469 48),Z3765⟩,⟨⟨(R u74 (R u68 Z605 68) 74),(R (R Z6106 u71 71) u75 75),(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u96 Z1648 96),(R (R Z7330 u75 75) u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2971 u50 50) u57 57),Z4233⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6428 u83 83),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z2002,(R Z7458 u99 99),Z2002,Z2002⟩,Z3264,Z4993⟩,⟨⟨Z1254,(R Z6922 u75 75),Z1254,Z1254⟩,⟨(R u48 Z2259 48),(R (R Z7603 u83 83) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3514,Z5363⟩⟩,⟨⟨⟨Z261,Z5809,Z261,Z261⟩,⟨(R u32 Z1522 32),(R Z7131 u71 71),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2487 112),Z3826⟩,⟨⟨(R Z668 u69 69),(R Z6148 u71 71),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7367 u75 75) u99 99),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R Z3025 u51 51) u57 57),Z4433⟩,⟨⟨(R u68 Z1029 68),(R Z6532 u125 125),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u48 Z2050 48),(R Z7483 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3325,Z5070⟩,⟨⟨(R Z1331 u10 10),Z6982,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2334,(R Z7688 u99 99),Z2334,Z2334⟩,Z3572,Z5505⟩⟩,⟨⟨⟨Z309,Z5836,Z309,Z309⟩,⟨(R u96 Z1560 96),(R (R Z7158 u71 71) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2677 u114 114) u115 115),Z3863⟩,⟨⟨Z737,(R (R Z6280 u75 75) u119 119),Z737,Z737⟩,⟨Z1819,Z7405,Z1819,Z1819⟩,Z3103,Z4693⟩,⟨⟨(R u85 Z1124 85),Z6644,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7530 u125 125),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3395,Z5203⟩,⟨⟨Z1368,(R Z7032 u119 119),Z1368,Z1368⟩,⟨(R u112 Z2375 112),(R Z7734 u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3641,Z5603⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5930,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1604 96),(R (R Z7302 u75 75) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2809 u51 51) u53 53),Z3885⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6348 u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u37 Z1930 37),(R Z7435 u99 99),(R u37 Z1930 37),(R u37 Z1930 37)⟩,Z3182,Z4821⟩,⟨⟨(R u32 Z1210 32),(R (R Z6700 u119 119) u125 125),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2198,(R (R Z7583 u83 83) u118 118),Z2198,Z2198⟩,Z3454,Z5264⟩,⟨⟨(R u32 Z1418 32),(R (R Z7073 u71 71) u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2411 48),(R (R Z7789 u99 99) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3697,Z5699⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5743,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1476,(R (R Z7104 u71 71) u83 83),Z1476,Z1476⟩,(R u112 Z2474 112),Z3773⟩,⟨⟨Z622,(R (R Z6119 u71 71) u83 83),Z622,Z622⟩,⟨(R u96 Z1652 96),(R (R Z7349 u75 75) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2988,Z4293⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6444 u83 83),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),(R Z7469 u118 118),(R (R (R Z2027 u71 71) u101 101) u119 119),(R (R (R Z2027 u71 71) u101 101) u119 119)⟩,(R u48 (R u32 Z3284 32) 48),Z5053⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R (R Z6931 u75 75) u125 125),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2273 112),(R (R Z7614 u83 83) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3530,Z5381⟩⟩,⟨⟨⟨Z267,Z5816,Z267,Z267⟩,⟨(R u32 Z1532 32),(R (R Z7136 u71 71) u125 125),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2646,Z3830⟩,⟨⟨(R Z692 u10 10),(R (R Z6165 u71 71) u125 125),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1749,(R (R Z7379 u75 75) u119 119),Z1749,Z1749⟩,(R (R Z3046 u115 115) u121 121),Z4589⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),(R Z6552 u118 118),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R u112 Z2067 112),(R Z7488 u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3331,Z5132⟩,⟨⟨Z1337,(R Z6992 u99 99),Z1337,Z1337⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z7696 u125 125),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3614,Z5529⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5854,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1574 32),(R (R Z7164 u71 71) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2749,Z3869⟩,⟨⟨Z742,Z6294,Z742,Z742⟩,⟨(R u68 Z1860 68),Z7409,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3115,Z4713⟩,⟨⟨(R Z1147 u118 118),(R Z6656 u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2153,(R Z7536 u99 99),Z2153,Z2153⟩,Z3427,Z5236⟩,⟨⟨Z1376,(R (R Z7058 u71 71) u75 75),Z1376,Z1376⟩,⟨(R u112 Z2385 112),(R Z7753 u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3649,Z5661⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6042,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1608 96),(R (R Z7306 u75 75) u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2864,Z4013⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6366 u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1950,(R Z7444 u99 99),Z1950,Z1950⟩,(R Z3207 u125 125),Z4854⟩,⟨⟨(R u32 Z1219 32),(R Z6886 u71 71),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2205,(R (R Z7587 u83 83) u125 125),Z2205,Z2205⟩,Z3489,Z5272⟩,⟨⟨(R u32 Z1426 32),(R Z7079 u71 71),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7793 u99 99) u119 119) u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3704,Z5706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z5723,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u96 Z1444 96),(R (R Z7086 u71 71) u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2436 112),(R Z7822 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3758⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6066 u99 99),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1639 32),(R (R Z7319 u75 75) u125 125),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R Z2892 u118 118),Z4153⟩,⟨⟨Z883,(R Z6412 u83 83),Z883,Z883⟩,⟨Z1977,Z7450,Z1977,Z1977⟩,Z3228,Z4904⟩,⟨⟨(R u96 Z1236 96),(R (R Z6892 u71 71) u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z7595 u83 83),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,Z3503,Z5303⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5760,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1503 85),(R Z7121 u71 71),(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u112 Z2479 112),Z3811⟩,⟨⟨Z638,(R Z6130 u71 71),Z638,Z638⟩,⟨(R u96 Z1657 96),(R (R Z7357 u75 75) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z2998 u114 114),Z4361⟩,⟨⟨Z990,(R Z6499 u99 99),Z990,Z990⟩,⟨(R u48 Z2035 48),(R Z7474 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3317,Z5062⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z6960 u83 83),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2287 112),(R (R (R Z7623 u83 83) u118 118) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3542,Z5417⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5827,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1547 96),(R (R Z7142 u71 71) u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2652 u50 50) u51 51),Z3852⟩,⟨⟨Z705,(R Z6236 u75 75),Z705,Z705⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z7394 u75 75) u119 119) u125 125),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z3052,Z4617⟩,⟨⟨Z1108,(R (R Z6584 u99 99) u118 118),Z1108,Z1108⟩,⟨Z2083,(R Z7498 u83 83),Z2083,Z2083⟩,Z3339,Z5147⟩,⟨⟨(R u74 Z1343 74),(R Z7000 u125 125),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2351 48),(R (R Z7704 u99 99) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3619,Z5572⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5862,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1581 32),(R (R Z7171 u71 71) u125 125),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2757 u50 50) u53 53),Z3875⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z6328,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u37 Z1886 37),(R Z7416 u83 83),(R u37 Z1886 37),(R u37 Z1886 37)⟩,(R (R Z3130 u53 53) u57 57),Z4756⟩,⟨⟨(R Z1170 u21 21),(R (R Z6676 u118 118) u119 119),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2170,(R Z7551 u125 125),Z2170,Z2170⟩,Z3439,Z5257⟩,⟨⟨Z1390,(R (R (R Z7064 u71 71) u75 75) u119 119),Z1390,Z1390⟩,⟨(R u112 Z2390 112),(R (R Z7777 u99 99) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3661,Z5683⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z5728,(R (R Z61 u4 4) u10 10),(R (R Z61 u4 4) u10 10)⟩,⟨(R u96 Z1451 96),(R (R Z7096 u71 71) u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2462 48),(R (R Z7839 u119 119) u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3762⟩,⟨⟨(R Z588 u10 10),(R Z6084 u118 118),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1645 96),(R (R Z7325 u75 75) u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2965,Z4197⟩,⟨⟨(R Z907 u50 50),(R Z6422 u83 83),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u37 Z1993 37),(R Z7455 u99 99),(R u37 Z1993 37),(R u37 Z1993 37)⟩,(R Z3260 u125 125),Z4926⟩,⟨⟨(R u96 Z1244 96),(R Z6899 u71 71),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z7600 u83 83) u99 99) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3509,Z5309⟩⟩,⟨⟨⟨Z247,Z5787,Z247,Z247⟩,⟨(R Z1515 u125 125),(R (R Z7127 u71 71) u125 125),(R Z1515 u125 125),(R Z1515 u125 125)⟩,(R u112 Z2483 112),Z3821⟩,⟨⟨Z660,(R (R Z6136 u71 71) u99 99),Z660,Z660⟩,⟨Z1725,(R (R Z7364 u75 75) u99 99),Z1725,Z1725⟩,Z3009,Z4405⟩,⟨⟨(R Z1015 u4 4),(R Z6516 u118 118),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u48 Z2045 48),(R Z7480 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3321,Z5067⟩,⟨⟨Z1316,(R (R Z6967 u83 83) u119 119),Z1316,Z1316⟩,⟨Z2314,(R (R Z7628 u83 83) u119 119),Z2314,Z2314⟩,Z3561,Z5482⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5831,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1557 96),(R (R Z7154 u71 71) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2674,Z3860⟩,⟨⟨Z724,(R (R Z6258 u75 75) u99 99),Z724,Z724⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7401,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3078,Z4641⟩,⟨⟨(R Z1117 u21 21),Z6632,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7524,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3388,Z5189⟩,⟨⟨(R u74 Z1353 74),(R (R Z7008 u99 99) u125 125),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2362 48),(R Z7727 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3635,Z5585⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5870,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1601 96),(R (R Z7298 u75 75) u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2797,Z3880⟩,⟨⟨Z777,Z6338,Z777,Z777⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),(R Z7421 u83 83),(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,Z3175,Z4779⟩,⟨⟨(R u32 Z1203 32),(R (R Z6688 u118 118) u125 125),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u74 Z2182 74),(R (R Z7579 u83 83) u99 99),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3447,Z5261⟩,⟨⟨(R (R Z1411 u75 75) u83 83),(R Z7068 u71 71),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u48 Z2406 48),(R (R Z7781 u99 99) u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3670,Z5692⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),Z5738,(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,⟨(R u96 Z1458 96),(R (R Z7101 u71 71) u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2471 48),Z3767⟩,⟨⟨(R u74 (R u68 Z606 68) 74),(R Z6110 u71 71),(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨(R u96 Z1649 96),(R (R (R Z7331 u75 75) u83 83) u125 125),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2972 u50 50),Z4237⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6432 u83 83) u118 118),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z2024 u99 99) u101 101) u119 119),(R Z7459 u99 99),(R (R (R Z2024 u99 99) u101 101) u119 119),(R (R (R Z2024 u99 99) u101 101) u119 119)⟩,(R u48 (R u32 Z3274 32) 48),Z5001⟩,⟨⟨Z1255,(R (R Z6923 u75 75) u99 99),Z1255,Z1255⟩,⟨(R u48 Z2260 48),(R (R (R Z7604 u83 83) u99 99) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3515,Z5368⟩⟩,⟨⟨⟨Z262,Z5810,Z262,Z262⟩,⟨(R u32 Z1523 32),(R (R Z7132 u71 71) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z3827⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6156 u71 71) u119 119),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7368 u75 75) u99 99),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z3031,Z4449⟩,⟨⟨(R u68 Z1031 68),(R Z6533 u99 99),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u112 Z2058 112),(R Z7484 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3326,Z5071⟩,⟨⟨(R Z1333 u10 10),(R Z6983 u99 99),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2342 u101 101) u125 125),Z7690,(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3575,Z5507⟩⟩,⟨⟨⟨Z310,Z5837,Z310,Z310⟩,⟨(R u96 Z1561 96),(R (R Z7159 u71 71) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2678 u114 114) u115 115),Z3864⟩,⟨⟨Z739,(R Z6284 u75 75),Z739,Z739⟩,⟨Z1820,(R Z7406 u118 118),Z1820,Z1820⟩,Z3104,Z4697⟩,⟨⟨(R u85 Z1126 85),Z6648,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7532 u99 99),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3397,Z5211⟩,⟨⟨Z1371,(R (R Z7054 u71 71) u75 75),Z1371,Z1371⟩,⟨(R u112 Z2376 112),(R (R Z7737 u99 99) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3642,Z5624⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z5934 u118 118),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1605 96),(R (R Z7303 u75 75) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2810 u51 51) u53 53),Z3886⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6350 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u37 Z1931 37),Z7437,(R u37 Z1931 37),(R u37 Z1931 37)⟩,Z3184,Z4840⟩,⟨⟨(R u32 Z1215 32),(R Z6710 u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2202,(R (R Z7584 u83 83) u119 119),Z2202,Z2202⟩,Z3456,Z5265⟩,⟨⟨(R u32 Z1419 32),(R Z7075 u71 71),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7790 u99 99) u118 118) u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3699,Z5700⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5744,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1485,(R (R Z7105 u71 71) u83 83),Z1485,Z1485⟩,(R u112 Z2475 112),Z3774⟩,⟨⟨Z628,(R (R Z6120 u71 71) u83 83),Z628,Z628⟩,⟨(R u96 Z1653 96),(R Z7350 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2993 u114 114) u121 121),Z4333⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z6448 u83 83) u125 125),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R (R Z2028 u71 71) u99 99) u119 119),(R Z7470 u119 119),(R (R (R Z2028 u71 71) u99 99) u119 119),(R (R (R Z2028 u71 71) u99 99) u119 119)⟩,(R u112 (R u96 Z3300 96) 112),Z5056⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z6933 u83 83),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2274 112),(R Z7615 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3536,Z5389⟩⟩,⟨⟨⟨Z287,Z5823,Z287,Z287⟩,⟨(R u32 Z1533 32),(R (R Z7138 u71 71) u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2647,Z3831⟩,⟨⟨(R Z694 u10 10),(R (R Z6166 u71 71) u125 125),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7382 u75 75) u125 125),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R (R Z3047 u115 115) u121 121),Z4601⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R Z6566 u125 125),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R u112 Z2070 112),(R Z7490 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3332,Z5137⟩,⟨⟨Z1338,Z6994,Z1338,Z1338⟩,⟨(R (R Z2346 u101 101) u125 125),(R Z7699 u99 99),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,Z3615,Z5531⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5855,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1576 32),(R (R Z7165 u71 71) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2750,Z3870⟩,⟨⟨Z743,Z6310,Z743,Z743⟩,⟨(R Z1865 u99 99),(R Z7410 u125 125),(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z3121,Z4717⟩,⟨⟨Z1148,(R Z6660 u119 119),Z1148,Z1148⟩,⟨(R Z2162 u10 10),(R Z7537 u99 99),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3433,Z5242⟩,⟨⟨Z1377,(R (R (R Z7059 u71 71) u75 75) u99 99),Z1377,Z1377⟩,⟨(R u112 Z2386 112),(R Z7755 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3651,Z5671⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6046,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1624,(R (R Z7307 u75 75) u83 83),Z1624,Z1624⟩,Z2865,Z4017⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6374,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1971 u101 101) u118 118),Z7446,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,(R (R Z3208 u118 118) u125 125),Z4875⟩,⟨⟨(R u32 Z1221 32),(R Z6887 u71 71),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2207,(R (R Z7588 u83 83) u99 99),Z2207,Z2207⟩,Z3491,Z5284⟩,⟨⟨(R u32 Z1430 32),(R Z7080 u71 71),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2432 112),(R Z7794 u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3706,Z5707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18132 ok18132)
