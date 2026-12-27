import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28891 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9076437670186895654920) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486540) (lf 7748524301755060109326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 9224119724561060380708) (lf 1728595) (lf 1728595)) (lf 9445881521099733975230)) (node (node (lf 7527046286980976582794) (lf 8707754990291166740488) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16577388711) (lf 93468420816916) (lf 16577388711) (lf 16577388711)) (node (lf 14564368537) (lf 9224434977634488516646) (lf 14564368537) (lf 14564368537)) (lf 3506491)) (node (node (lf 84628054252200188107210772) (lf 1044912086343434252) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96718788214909369626001440) (lf 909820588183601174) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2007277) (lf 8560235113882099269700) (lf 2007277) (lf 2007277)) (lf 3178869)) (node (node (lf 1384489) (lf 9076743917160580661260) (lf 1384489) (lf 1384489)) (node (lf 981897982156300426) (lf 882796790993436698) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16980549845) (lf 129756465823826) (lf 16980549845) (lf 16980549845)) (lf 9298086840443081441308))) (node (node (node (lf 11208302727) (lf 945830694041600008) (lf 11208302727) (lf 11208302727)) (node (lf 855780697969082534) (lf 8707908115977032499214) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 48933972369477) (lf 9002893903664964468772) (lf 48933972369477) (lf 48933972369477)) (lf 3449251)) (node (node (lf 7600842263877932630150) (lf 9224416946743304585224) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416524441) (lf 115458653700116) (lf 12416524441) (lf 12416524441)) (node (lf 1126021967399051474) (lf 7453376411968333201450) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3227975)) (node (node (lf 1286173) (lf 9224110704167666089996) (lf 1286173) (lf 1286173)) (node (lf 954875284611965060) (lf 1126007667169984534) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8255283307) (lf 137452107808836) (lf 8255283307) (lf 8255283307)) (lf 3277179)) (node (node (lf 97318121808009) (lf 9224479999337111142412) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713566560397) (lf 1107978974740693018) (lf 112713566560397) (lf 112713566560397)) (node (lf 13798732086116386258998) (lf 9224471042715391262824) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 9150566937645734903848))) (node (node (node (lf 110511187435657) (lf 1098953083653931016) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653521) (lf 882786895388655636) (lf 11879653521) (lf 11879653521)) (node (lf 121510330671253) (lf 9076843009546522525732) (lf 121510330671253) (lf 121510330671253)) (lf 3490065)) (node (node (lf 7674566190327676371080) (lf 666609712409772044) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107771) (lf 107756703137814) (lf 8389107771) (lf 8389107771)) (node (lf 14832803997) (lf 8707809052178392956970) (lf 14832803997) (lf 14832803997)) (lf 3490139)) (node (node (lf 999903581619609742) (lf 8707628891700623392780) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729259987013) (lf 1062964968028782614) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484269) (lf 9003056051943247773766) (lf 16980484269) (lf 16980484269)) (lf 7379400270195359711248)) (node (node (lf 96218878664843) (lf 1098956382188781582) (lf 96218878664843) (lf 96218878664843)) (node (lf 52232104534087) (lf 1126008766681628698) (lf 52232104534087) (lf 52232104534087)) (lf 2056315) (lf 1318938))) (node (node (node (lf 42333143965709) (lf 7748398197666958622728) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685058213) (lf 9932324884) (lf 12685058213) (lf 12685058213)) (node (lf 999917878962176198) (lf 107763280150566) (lf 999917878962176198) (lf 999917878962176198)) (lf 3309863)) (node (node (lf 99516339658901) (lf 891789696731103244) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228341807) (lf 11006148630) (lf 4228341807) (lf 4228341807)) (node (lf 14966972575) (lf 9076897056040585953322) (lf 14966972575) (lf 14966972575)) (lf 3211625)) (node (node (lf 12148088997) (lf 8560181039900245147660) (lf 12148088997) (lf 12148088997)) (node (lf 128107132035209) (lf 16778215446) (lf 128107132035209) (lf 128107132035209)) (node (lf 8255332435) (lf 9224416983027188301898) (lf 8255332435) (lf 8255332435)) (lf 7600770210677578252312)) (node (node (lf 97318390292645) (lf 91268994875406) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1108015258624950298) (lf 1712209) (lf 1712209)) (lf 139654822838458) (lf 7305541231908302716936)))) (node (node (node (node (lf 9463472261) (lf 6272559592575707807752) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 9002902898769591320590) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107603027) (lf 7748398213060121411620) (lf 6107603027) (lf 6107603027)) (lf 1056893)) (node (node (lf 25840603766799) (lf 111059801817096) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639543) (lf 7305793440084505690132) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694859) (lf 9076897053841562697766) (lf 67626072694859) (lf 67626072694859)) (lf 3473729)) (node (node (lf 828750302635262088) (lf 1107962482066145292) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1548473) (lf 11408850966) (lf 1548473) (lf 1548473)) (node (lf 2007205) (lf 9076743947946906239044) (lf 2007205) (lf 2007205)) (lf 3162487)) (node (node (lf 57727112241189) (lf 9003056020057410568204) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 1062940778772611098) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 134154512400466) (lf 2023543) (lf 2023543)) (lf 7527046288075924013086))) (node (node (node (lf 13356032135) (lf 1098953083653898248) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 9003074035555431710734) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 7748542328248197529636) (lf 64327403610181) (lf 64327403610181)) (lf 3178761)) (node (node (lf 1187857) (lf 137448081276936) (lf 1187857) (lf 1187857)) (node (lf 11585104751533025091610) (lf 9076843000750429503508) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869853) (lf 108863060230186) (lf 6241869853) (lf 6241869853)) (lf 3375433)) (node (node (lf 85837127663781805736280084) (lf 7748380185467472363532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 179225630408775) (lf 1062958370958917654) (lf 179225630408775) (lf 179225630408775)) (node (lf 8255266859) (lf 8560199086184591867974) (lf 8255266859) (lf 8255266859)) (lf 3441021)) (node (node (lf 8560118009301034123428) (lf 8707529813608332689422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724033677) (lf 1044942872669356058) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654621749430) (lf 135256305746036) (lf 139654621749430) (lf 139654621749430)) (lf 9372062982216054931510))) (node (node (node (lf 7379454317793297612932) (lf 6272631650169745866760) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550856885) (lf 9932292116) (lf 12550856885) (lf 12550856885)) (node (lf 65426915254295) (lf 135250937036836) (lf 65426915254295) (lf 65426915254295)) (lf 3490077)) (node (node (lf 188437) (lf 7748299120674179547148) (lf 188437) (lf 188437)) (node (lf 8389107741) (lf 129749620047894) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 9224317886243199926314) (lf 6376087631) (lf 6376087631)) (lf 3440993)) (node (node (lf 270353) (lf 9224137725765430362124) (lf 270353) (lf 270353)) (node (lf 57729259970569) (lf 1126015363751493654) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380161132188794928) (lf 134153707094086) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 9371648630159615164432)) (node (node (lf 102266259734699) (lf 765690004797341710) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912858300559) (lf 1062964968028782618) (lf 114912858300559) (lf 114912858300559)) (lf 114248139091603013227069530) (lf 134149076582426))) (node (node (node (lf 1207006484530069517) (lf 9002776794681489833992) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16443154597) (lf 6125057704176870785044) (lf 16443154597) (lf 16443154597)) (node (lf 8120901719) (lf 108862791794726) (lf 8120901719) (lf 8120901719)) (lf 3195179)) (node (node (lf 954848893111279748) (lf 1062926485121318924) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8523341871) (lf 765703198936973334) (lf 8523341871) (lf 8523341871)) (node (lf 1827033) (lf 7748524331441874059332) (lf 1827033) (lf 1827033)) (lf 3178861)) (node (node (lf 1368103) (lf 9076689873965052117004) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 747687700647411738) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528306159669) (lf 9224434997425697816650) (lf 66528306159669) (lf 66528306159669)) (lf 7526983236581629083676)) (node (node (lf 95119232770189) (lf 8560054940210190172174) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448785) (lf 16778215450) (lf 5436448785) (lf 5436448785)) (lf 114852675792889672658288700) (lf 76974940848136)))) (node (node (node (node (lf 10000375941) (lf 81372987424776) (lf 10000375941) (lf 10000375941)) (node (lf 11142112670088899674126) (lf 9002920913168100835342) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 7718264915) (lf 9002776810074652622884) (lf 7718264915) (lf 7718264915)) (lf 2105597)) (node (node (lf 1215997190170869775) (lf 8560235080896750436360) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 94300641405253634983526424) (lf 8707745989688981749780) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608357357961242) (lf 7453367404769078444074) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178821)) (node (node (lf 32437673631771) (lf 7231862344203410636812) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 891820483057057814) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 9003056050843736145988) (lf 66528037642313) (lf 66528037642313)) (lf 3277175)) (node (node (lf 97318121824421) (lf 9003074034455920082956) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 1125991174495322138) (lf 44535388872717) (lf 44535388872717)) (node (lf 69827109511223) (lf 9224471030620763357266) (lf 69827109511223) (lf 69827109511223)) (lf 7600896314765679738910))) (node (node (node (lf 1188989886728896521) (lf 747672307484540936) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703087) (lf 137448483930126) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530437) (lf 9002920925262728740900) (lf 119311307530437) (lf 119311307530437)) (lf 3178765)) (node (node (lf 79724190736521) (lf 5460875833932270125068) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819325099) (lf 135249863294996) (lf 12819325099) (lf 12819325099)) (node (lf 8389369933) (lf 7748542331546732412970) (lf 8389369933) (lf 8389369933)) (lf 3293515)) (node (node (lf 846764701413179532) (lf 9002758782482003574796) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 117661570236615) (lf 945866977925742614) (lf 117661570236615) (lf 117661570236615)) (node (lf 68726792478765) (lf 8560235114981610897478) (lf 68726792478765) (lf 68726792478765)) (lf 3506559)) (node (node (lf 8560118009301034107016) (lf 78067070582798) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8707854109071898132676) (lf 1107993268392067098) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 66528440393833) (lf 945832896219463692))) (node (node (node (lf 11476770955) (lf 7231871349203642138632) (lf 11476770955) (lf 11476770955)) (node (lf 1523894) (lf 738671705165348884) (lf 1523894) (lf 1523894)) (node (lf 65427317907479) (lf 7231889380094826070054) (lf 65427317907479) (lf 65427317907479)) (lf 3195173)) (node (node (lf 679959) (lf 9002677717688710758412) (lf 679959) (lf 679959)) (node (lf 16980091067) (lf 137447140966422) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 9076843012845057409066) (lf 14967070935) (lf 14967070935)) (lf 3539297)) (node (node (lf 1319057) (lf 8560172032700990390284) (lf 1319057) (lf 1319057)) (node (lf 110514274869385) (lf 1108013059601661974) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153054011597586640) (lf 115462277578826) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 7379472327789397770256)) (node (node (lf 1417261) (lf 1044913185855062030) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 1126015363751493658) (lf 122609439694991) (lf 122609439694991)) (lf 140204713140443) (lf 13154656324))) (node (node (node (lf 112710479093899) (lf 8560172030501967134728) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424645268) (lf 9224110708565712601108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901705) (lf 9002920926362240368678) (lf 8120901705) (lf 8120901705)) (lf 3359023)) (node (node (lf 3691192343) (lf 1125976880844029964) (lf 3691192343) (lf 3691192343)) (node (lf 12819325087) (lf 1044926379994693654) (lf 12819325087) (lf 12819325087)) (node (lf 1777873) (lf 9002902928456405270596) (lf 1777873) (lf 1777873)) (lf 3285391)) (node (node (lf 161631833489447) (lf 111060070252556) (lf 161631833489447) (lf 161631833489447)) (node (lf 50033081294923) (lf 945846087204503578) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727329169461) (lf 9076897073632771997770) (lf 68727329169461) (lf 68727329169461)) (lf 7527046286976412385308)) (node (node (lf 130304007577765) (lf 7453367389375915655182) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948559) (lf 6272640672762163413028) (lf 16174948559) (lf 16174948559)) (lf 9445872513900345131196) (lf 639585915353808904)))) (node (node (node (node (lf 13221666949) (lf 747672307484508168) (lf 13221666949) (lf 13221666949)) (node (lf 97318524477583) (lf 115458251046926) (lf 97318524477583) (lf 97318524477583)) (node (lf 14363033811) (lf 7748515306650433257508) (lf 14363033811) (lf 14363033811)) (lf 3219847)) (node (node (lf 113809185431691) (lf 9076743914961557405704) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622839) (lf 8560199058696801173524) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 107763548586026) (lf 122610245066955) (lf 122610245066955)) (lf 3293509)) (node (node (lf 50031738724379) (lf 8560027917512914272268) (lf 50031738724379) (lf 50031738724379)) (node (lf 178126521434181) (lf 1062957271447273494) (lf 178126521434181) (lf 178126521434181)) (node (lf 1621357445551554600) (lf 9003074065242245660740) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3449251)) (node (node (lf 97318121824393) (lf 135249326424076) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082885) (lf 1044928579017981978) (lf 114912724082885) (lf 114912724082885)) (node (lf 65428660084791) (lf 9224435013918372233320) (lf 65428660084791) (lf 65428660084791)) (lf 9298059825442386935848))) (node (node (node (lf 92918464454789) (lf 945830694041632776) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879702673) (lf 81365605466132) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206611) (lf 115459727441956) (lf 134705007206611) (lf 134705007206611)) (lf 3211535)) (node (node (lf 114910844559503) (lf 8707502790911056789516) (lf 114910844559503) (lf 114910844559503)) (node (lf 1126004373065261226) (lf 9224480003735157653524) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16980353243) (lf 9002920928561263624234) (lf 16980353243) (lf 16980353243)) (lf 3293523)) (node (node (lf 17044242358287) (lf 7305676342096147333132) (lf 17044242358287) (lf 17044242358287)) (node (lf 117661570228358) (lf 1098989367538040854) (lf 117661570228358) (lf 117661570228358)) (node (lf 13429788193594314407980) (lf 9076743949046417866822) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 7526956208386795044880)) (node (node (lf 1342130966160048171) (lf 945833992576483342) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8707854107422429315212) (lf 1062958370958917658) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9445854497302812360920) (lf 111059332055062))) (node (node (node (lf 13624500363) (lf 91268592222216) (lf 13624500363) (lf 13624500363)) (node (lf 11363716799950966136852) (lf 891794094777647124) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804250415303) (lf 9076563787469136674854) (lf 135804250415303) (lf 135804250415303)) (lf 3162407)) (node (node (lf 3557007381) (lf 738667307118805004) (lf 3557007381) (lf 3557007381)) (node (lf 12684992669) (lf 909817289648668694) (lf 12684992669) (lf 12684992669)) (node (lf 14967038159) (lf 9224434979833511772202) (lf 14967038159) (lf 14967038159)) (lf 3260771)) (node (node (lf 160531650773029) (lf 9076680866765797359628) (lf 160531650773029) (lf 160531650773029)) (node (lf 119310502125705) (lf 1108015258624950294) (lf 119310502125705) (lf 119310502125705)) (node (lf 8255348851) (lf 8707908148962381332554) (lf 8255348851) (lf 8255348851)) (lf 7896125277042280857616)) (node (node (lf 59926672416805) (lf 1107963581577773070) (lf 59926672416805) (lf 59926672416805)) (node (lf 936862535504150670) (lf 1108013059601661978) (lf 936862535504150670) (lf 936862535504150670)) (lf 139654890217690) (lf 630578716367486984))) (node (node (node (lf 112711552868493) (lf 9076680864566774104072) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639143) (lf 9224119715764967358484) (lf 12416639143) (lf 12416639143)) (node (lf 16711885015) (lf 127554489745446) (lf 16711885015) (lf 16711885015)) (lf 3309881)) (node (node (lf 5838725143) (lf 882782497342177292) (lf 5838725143) (lf 5838725143)) (node (lf 17114325175) (lf 1107976775717404694) (lf 17114325175) (lf 17114325175)) (node (lf 1941737) (lf 8707773037675025088580) (lf 1941737) (lf 1941737)) (lf 3457393)) (node (node (lf 100067236446375) (lf 8560235083095773691916) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486246157188956235) (lf 1098968476816801818) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13724936101522781667380) (lf 127557442535506) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 7600896313666168111132)) (node (node (lf 130304812884109) (lf 9002893891570336563214) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432081) (lf 8707610890496253411364) (lf 14027432081) (lf 14027432081)) (lf 2089087) (lf 7748272096877392019464))))) (node (node (node (node (node (lf 1138821) (lf 666607513118081032) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 8560181040999756775438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 50033618231379) (lf 7231889378995314442276) (lf 50033618231379) (lf 50033618231379)) (lf 1153061709118423230)) (node (node (lf 7527046286980775231620) (lf 108860778528776) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989974287311014) (lf 9002776801278559600660) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564270233) (lf 134151559610406) (lf 14564270233) (lf 14564270233)) (lf 3350935)) (node (node (lf 84628054252200188107210760) (lf 1062926485121351692) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 945849385739436054) (lf 1564861) (lf 1564861)) (node (lf 1941701) (lf 8707809066472044118084) (lf 1941701) (lf 1941701)) (lf 3277173)) (node (node (lf 26940786663461) (lf 9224317869750525509644) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263389532298) (lf 891803990382395418) (lf 113263389532298) (lf 113263389532298)) (node (lf 16980549813) (lf 9003074072938827055186) (lf 16980549813) (lf 16980549813)) (lf 9298275991627431346204))) (node (node (node (lf 13355786375) (lf 1044909887320145928) (lf 13355786375) (lf 13355786375)) (node (lf 792729753094504590) (lf 127552879132686) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 51132995625029) (lf 9076680879959936892964) (lf 51132995625029) (lf 51132995625029)) (lf 3482023)) (node (node (lf 7600842271574581174410) (lf 129751499767816) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1531963) (lf 9002956945263654748180) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051466) (lf 7748524317148222898218) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3260743)) (node (node (lf 15944730714125) (lf 6272640659568023879692) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 909835981346619414) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 9076897070334237114436) (lf 7315742795) (lf 7315742795)) (lf 3375485)) (node (node (lf 101716168319113) (lf 666610811652964366) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629963) (lf 1125993373518610458) (lf 130306960629963) (lf 130306960629963)) (node (lf 136905775308983) (lf 134156257230956) (lf 136905775308983) (lf 136905775308983)) (lf 7527109346167288709164))) (node (node (node (lf 6198790635083801870468) (lf 1107960283042889736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16174686377) (lf 909808493555531796) (lf 16174686377) (lf 16174686377)) (node (lf 9003002018649834406084) (lf 9224416962136467374116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3424537)) (node (node (lf 7674638256168252850316) (lf 6124985642184786214924) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094074925) (lf 108856348983318) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 115460130095146) (lf 14832738461) (lf 14832738461)) (lf 3318163)) (node (node (lf 270367) (lf 93467883945996) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 14093533206) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127393965) (lf 129755660517446) (lf 139104127393965) (lf 139104127393965)) (lf 7526974222785304559632)) (node (node (lf 102815948431499) (lf 1125977980355657742) (lf 102815948431499) (lf 102815948431499)) (node (lf 43435743043599) (lf 945866977925742618) (lf 43435743043599) (lf 43435743043599)) (lf 69827377979499) (lf 1056794))) (node (node (node (lf 42334217707533) (lf 8560054936911655288840) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685058197) (lf 1098959680723697684) (lf 12685058197) (lf 12685058197)) (node (lf 1108007568621101266) (lf 9002893904764476096550) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3326247)) (node (node (lf 117110136316053) (lf 909804095509020684) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341791) (lf 1098968476816801814) (lf 4228341791) (lf 4228341791)) (node (lf 17114587295) (lf 9224471008630530801706) (lf 17114587295) (lf 17114587295)) (lf 3260777)) (node (node (lf 12148121765) (lf 8707754992490189996044) (lf 12148121765) (lf 12148121765)) (node (lf 128107668906121) (lf 1108019656671526934) (lf 128107668906121) (lf 128107668906121)) (node (lf 2007157) (lf 129755928952906) (lf 2007157) (lf 2007157)) (lf 7600842268271616311320)) (node (node (lf 97318390292621) (lf 7231889366900686536718) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465229) (lf 1126029657402867738) (lf 5436465229) (lf 5436465229)) (lf 2072701) (lf 7748263089678137262088)))) (node (node (node (node (lf 10000343173) (lf 7748299118475156291592) (lf 10000343173) (lf 10000343173)) (node (lf 26941189316623) (lf 9076689875064563744782) (lf 26941189316623) (lf 26941189316623)) (node (lf 7718215763) (lf 8560054952304818077732) (lf 7718215763) (lf 7718215763)) (lf 1056889)) (node (node (lf 43432789811215) (lf 9002920909869565952008) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639465) (lf 7453367392674450538516) (lf 3825639465) (lf 3825639465)) (node (lf 50033349713947) (lf 9224471006431507546150) (lf 50033349713947) (lf 50033349713947)) (lf 3506497)) (node (node (lf 972878685320454292) (lf 1125976880844062732) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1548465) (lf 1098971775351734294) (lf 1548465) (lf 1548465)) (node (lf 1613989) (lf 9224317900536851087428) (lf 1613989) (lf 1613989)) (lf 3211639)) (node (node (lf 57727112241161) (lf 9076842996352382992396) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 11140382746) (lf 59928551710789) (lf 59928551710789)) (node (lf 69827109511283) (lf 135254024044626) (lf 69827109511283) (lf 69827109511283)) (lf 9150359766565317345310))) (node (node (node (lf 891803995215036551) (lf 1107960283042856968) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1450033) (lf 9224434964440348983310) (lf 1450033) (lf 1450033)) (node (lf 64327672045637) (lf 8560199067492894195748) (lf 64327672045637) (lf 64327672045637)) (lf 3211529)) (node (node (lf 9346855575561) (lf 9076897037348888281096) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107371) (lf 9224416953340374351892) (lf 12685107371) (lf 12685107371)) (node (lf 6241820749) (lf 9002902914162754109482) (lf 6241820749) (lf 6241820749)) (lf 3162443)) (node (node (lf 103914386137229) (lf 8560036924712169029644) (lf 103914386137229) (lf 103914386137229)) (node (lf 179226167279687) (lf 13288128534) (lf 179226167279687) (lf 179226167279687)) (node (lf 7181262891) (lf 8707773038774536716358) (lf 7181262891) (lf 7181262891)) (lf 3506557)) (node (node (lf 8560081976655523119240) (lf 81373390077966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323533) (lf 1062957271447273498) (lf 130306155323533) (lf 130306155323533)) (node (lf 136356019486902) (lf 137455329034356) (lf 136356019486902) (lf 136356019486902)) (lf 630578716837249032))) (node (node (node (lf 7379454317793767399558) (lf 7231862342004387381256) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12483739828) (lf 1098959680723664916) (lf 12483739828) (lf 12483739828)) (node (lf 65426781003847) (lf 137449960325156) (lf 65426781003847) (lf 65426781003847)) (lf 3522845)) (node (node (lf 221205) (lf 8559955859918876213260) (lf 221205) (lf 221205)) (node (lf 12685107381) (lf 213014) (lf 12685107381) (lf 12685107381)) (node (lf 6376054863) (lf 8707908131370195288106) (lf 6376054863) (lf 6376054863)) (lf 3473761)) (node (node (lf 1319071) (lf 7305793435686459179020) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485861384) (lf 1062977062656868374) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13577380161131920359472) (lf 137452242026566) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 6346391609265000529936)) (node (node (lf 95669055742090) (lf 882783596853805070) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912858267791) (lf 14093533210) (lf 114912858267791) (lf 114912858267791)) (lf 114248139091603013227069498) (lf 135247849332762))) (node (node (node (lf 1207006484530167821) (lf 9076563770976462258184) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16443154581) (lf 6272631656766815633428) (lf 16443154581) (lf 16443154581)) (node (lf 5973401625) (lf 8560199068592405823526) (lf 5973401625) (lf 5973401625)) (lf 3244331)) (node (node (lf 954862087519273109) (lf 9395421196) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8523341855) (lf 882796790993436694) (lf 8523341855) (lf 8523341855)) (node (lf 1827025) (lf 8560181070686570725444) (lf 1827025) (lf 1827025)) (lf 3244397)) (node (node (lf 30239724216359) (lf 9224263826554996965388) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769480) (lf 765702099425329178) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727329415253) (lf 134153975529546) (lf 68727329415253) (lf 68727329415253)) (lf 7600770212876601507868)) (node (node (lf 130304812884139) (lf 8707628892800135020558) (lf 130304812884139) (lf 130304812884139)) (node (lf 7583965201) (lf 1108019656671526938) (lf 7583965201) (lf 7583965201)) (lf 114852675792889672121417788) (lf 9002641686692668473352)))) (node (node (node (node (lf 11074117765) (lf 9076464691784659927048) (lf 11074117765) (lf 11074117765)) (node (lf 11142112670088899641358) (lf 9076707889463073259534) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12470512453668972429395) (lf 9076563786369625047076) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 2105593)) (node (node (lf 1216014783430656015) (lf 8707809033486695284744) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639157) (lf 107762072190996) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 7748515309948968140842) (lf 121510733439179) (lf 121510733439179)) (lf 3195205)) (node (node (lf 50029859676187) (lf 7305649320498383061004) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734412161093) (lf 909834881834975254) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129453998121) (lf 9076843027138708570180) (lf 62129453998121) (lf 62129453998121)) (lf 3309943)) (node (node (lf 101716168335525) (lf 9076861010750892507148) (lf 101716168335525) (lf 101716168335525)) (node (lf 59929625468997) (lf 882798990016725018) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528440148023) (lf 9224480037820018114642) (lf 66528440148023) (lf 66528440148023)) (lf 7896107270340352737310))) (node (node (node (lf 1188989886728962057) (lf 765686706262458376) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7583703057) (lf 9076897040647423164430) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771155) (lf 9076707901557701165092) (lf 134704738771155) (lf 134704738771155)) (lf 3244301)) (node (node (lf 114908697059469) (lf 7231763265011608305676) (lf 114908697059469) (lf 114908697059469)) (node (lf 16845889723) (lf 137448886583316) (lf 16845889723) (lf 16845889723)) (node (lf 8389369885) (lf 8560199070791429079082) (lf 8389369885) (lf 8389369885)) (lf 3342667)) (node (node (lf 990879889489035404) (lf 9076545758776975998988) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 963883583378350214) (lf 1044946171204288534) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 59930564993069) (lf 8707809067571555745862) (lf 59930564993069) (lf 59930564993069)) (lf 5756068777307456864272)) (node (node (lf 1400875) (lf 882783596853772302) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1126007667169984538) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 113643749955258445950943320) (lf 9395511308))) (node (node (node (lf 13624254603) (lf 7453232278088559411208) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 747678904554307604) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 7453250308979743342630) (lf 65426780905495) (lf 65426780905495)) (lf 3227941)) (node (node (lf 679963) (lf 9076464693983683182604) (lf 679963) (lf 679963)) (node (lf 12685058221) (lf 747687700647411734) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 9224416965435002257450) (lf 14967070927) (lf 14967070927)) (lf 3162467)) (node (node (lf 1351717) (lf 8707745985290935238668) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 1126027458379579414) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153054011597390000) (lf 9002956974950468698186) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 9371720687753653223440)) (node (node (lf 24741897609229) (lf 1062927584632979470) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439662223) (lf 1062977062656868378) (lf 122609439662223) (lf 122609439662223)) (lf 140204713140411) (lf 17248583748))) (node (node (node (lf 95117487743109) (lf 8707745983091911983112) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 7453232284685629177876) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 9076707902657212792870) (lf 8120901657) (lf 8120901657)) (lf 3457327)) (node (node (lf 30238650343447) (lf 738667307118837772) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 1062940778772611094) (lf 17114325179) (lf 17114325179)) (node (lf 9445732885817342951584) (lf 9076689904751377694788) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375473)) (node (node (lf 161631833538599) (lf 9002920912068589207564) (lf 161631833538599) (lf 161631833538599)) (node (lf 58829174317131) (lf 1044925280483049498) (lf 58829174317131) (lf 58829174317131)) (node (lf 13724936103172250681428) (lf 9224471026222716846154) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 7895981168451274506268)) (node (node (lf 130304007577741) (lf 7748515294555805351950) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448465) (lf 7231871364596804927524) (lf 14027448465) (lf 14027448465)) (lf 9445872513900345000124) (lf 6272532570977943535624)))) (node (node (node (node (lf 13221798021) (lf 765686706262425608) (lf 13221798021) (lf 13221798021)) (node (lf 105015105904807) (lf 9002956941965119864846) (lf 105015105904807) (lf 105015105904807)) (node (lf 14631469267) (lf 8560172045895129923620) (lf 14631469267) (lf 14631469267)) (lf 3252619)) (node (node (lf 113811198713999) (lf 9224317867551502254088) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 111060607123476) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356819) (lf 9002893906963499352106) (lf 138003676356819) (lf 138003676356819)) (lf 3342661)) (node (node (lf 3959676955) (lf 90169349013516) (lf 3959676955) (lf 3959676955)) (node (lf 178126521466949) (lf 13153894422) (lf 178126521466949) (lf 178126521466949)) (node (lf 1621361843598065704) (lf 9224434994127162933316) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3187075)) (node (node (lf 128104984289447) (lf 137448349712396) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323595) (lf 1062942977795899418) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826975031351) (lf 134155988795496) (lf 69826975031351) (lf 69826975031351)) (lf 9371846801737359360040))) (node (node (node (lf 110510650499205) (lf 1044909887320178696) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174686383) (lf 738671705165316116) (lf 16174686383) (lf 16174686383)) (node (lf 121510330785941) (lf 9002956954059747770404) (lf 121510330785941) (lf 121510330785941)) (lf 3293455)) (node (node (lf 114908697043081) (lf 78074720927756) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124085) (lf 90162369609750) (lf 4094124085) (lf 4094124085)) (node (lf 14832853149) (lf 9076707904856236048426) (lf 14832853149) (lf 14832853149)) (lf 3424597)) (node (node (lf 86441664369572614550798358) (lf 7453250294686092181516) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 1107996566926999574) (lf 1646665) (lf 1646665)) (node (lf 13429734148749316948012) (lf 9224317901636362715206) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 7600743184681767469072)) (node (node (lf 1342130966965354539) (lf 1044913185855029262) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8707854109071898083468) (lf 13288128538) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9445854497302812229816) (lf 1318934))) (node (node (node (lf 909820592747806859) (lf 7231889363602151653384) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12416622757) (lf 945837291111399444) (lf 12416622757) (lf 12416622757)) (node (lf 122609976631495) (lf 7453367402570055188518) (lf 122609976631495) (lf 122609976631495)) (lf 3211559)) (node (node (lf 5704491029) (lf 747674506507763724) (lf 5704491029) (lf 5704491029)) (node (lf 16980091053) (lf 945846087204503574) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 134151828045866) (lf 17114587351) (lf 17114587351)) (lf 3309923)) (node (node (lf 160532187643941) (lf 9224254819355742208012) (lf 160532187643941) (lf 160532187643941)) (node (lf 128106595147913) (lf 1126029657402867734) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679251) (lf 127556905664586) (lf 7852679251) (lf 7852679251)) (lf 9371864802941729341456)) (node (node (lf 33538124849165) (lf 1125977980355690510) (lf 33538124849165) (lf 33538124849165)) (node (lf 999913480378728590) (lf 1126027458379579418) (lf 999913480378728590) (lf 999913480378728590)) (lf 139654890217658) (lf 6124949611188743929864))) (node (node (node (lf 6346382602072256233604) (lf 9224254817156718952456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16577405111) (lf 7453250299084138692628) (lf 16577405111) (lf 16577405111)) (node (lf 14564384921) (lf 9076843010646034153510) (lf 14564384921) (lf 14564384921)) (lf 3359035)) (node (node (lf 5838921751) (lf 891789696731136012) (lf 5838921751) (lf 5838921751)) (node (lf 12819226783) (lf 1125991174495322134) (lf 12819226783) (lf 12819226783)) (node (lf 2007273) (lf 111063828348996) (lf 2007273) (lf 2007273)) (lf 3482023)) (node (node (lf 95668787273862) (lf 8707809035685718540300) (lf 95668787273862) (lf 95668787273862)) (node (lf 1486246157188972619) (lf 1107975676205760538) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139104933028053) (lf 9003056058540317540434) (lf 139104933028053) (lf 139104933028053)) (lf 7896125283639350624284)) (node (node (lf 6936768500368374268044) (lf 9076680867865308987406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948553) (lf 91270471270436) (lf 16174948553) (lf 16174948553)) (lf 14093889002893577273406) (lf 8559928836122088685576))))) (node (node (node (node (node (lf 1138823) (lf 666607513386516488) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488437388) (lf 8707754993589701623822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 63227757764691) (lf 7305676355290286866468) (lf 63227757764691) (lf 63227757764691)) (lf 1153061708849987774)) (node (node (lf 7527046286980976582788) (lf 9002902895471056437256) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825655861) (lf 9076563777573532024852) (lf 3825655861) (lf 3825655861)) (node (lf 16711884953) (lf 135251071254566) (lf 16711884953) (lf 16711884953)) (lf 3375425)) (node (node (lf 101715094446217) (lf 9395453964) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564857) (lf 1044928579017981974) (lf 1564857) (lf 1564857)) (node (lf 1941669) (lf 115461874925636) (lf 1941669) (lf 1941669)) (lf 3309941)) (node (node (lf 31338833174565) (lf 8707908114877520871436) (lf 31338833174565) (lf 31338833174565)) (node (lf 119860459298954) (lf 945847186716147738) (lf 119860459298954) (lf 119860459298954)) (node (lf 16443416757) (lf 9076861049233799479378) (lf 16443416757) (lf 16443416757)) (lf 7379454321087469649950))) (node (node (node (lf 11208351879) (lf 1062924286098063368) (lf 11208351879) (lf 11208351879)) (node (lf 855780697969082510) (lf 9003056021156922195982) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 64327135158341) (lf 7748524313849688014884) (lf 64327135158341) (lf 64327135158341)) (lf 3514795)) (node (node (lf 7600842271574581174406) (lf 134149546344456) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 33539064422427) (lf 8707908119275567382548) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126020867820241098) (lf 8560181056392919564330) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3293511)) (node (node (lf 33537051025421) (lf 7231871351402665394188) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834058006599) (lf 945864778902454294) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 9224471022924181962820) (lf 7315742763) (lf 7315742763)) (lf 3391869)) (node (node (lf 128104984289417) (lf 6272559595874242691086) (lf 128104984289417) (lf 128104984289417)) (node (lf 121509793849485) (lf 891820483057057818) (lf 121509793849485) (lf 121509793849485)) (node (lf 140204310192311) (lf 135255768875116) (lf 140204310192311) (lf 140204310192311)) (lf 9371864818334892130348))) (node (node (node (lf 7379382255801213173892) (lf 1125974681820807176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16174686353) (lf 1044916484389912596) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834291348) (lf 129753378816036) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3375389)) (node (node (lf 7674638256168252850312) (lf 7231790286609372577804) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094074909) (lf 115454224056342) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 9002956957358282653738) (lf 16980353181) (lf 16980353181)) (lf 3375457)) (node (node (lf 270365) (lf 9002776796880513089548) (lf 270365) (lf 270365)) (node (lf 57729259986953) (lf 1098993765584617494) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399170220) (lf 9003074066341757288518) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 8855139796094808195088)) (node (node (lf 102816082649227) (lf 738668406630465550) (lf 102816082649227) (lf 102816082649227)) (node (lf 52232104501263) (lf 13556596762) (lf 52232104501263) (lf 52232104501263)) (lf 68727732068411) (lf 2105370))) (node (node (node (lf 42334217805837) (lf 8707628889501600137224) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443220149) (lf 1107966880112656404) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568621101254) (lf 9076680881059448520742) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3522857)) (node (node (lf 117110136348821) (lf 945832893064855564) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341883) (lf 1107975676205760534) (lf 8523341883) (lf 8523341883)) (node (lf 106390194915959185433296928) (lf 9224480015829785559082) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309929)) (node (node (lf 12148056197) (lf 108861046964236) (lf 12148056197) (lf 12148056197)) (node (lf 7969930299079227113608) (lf 1126034055449444374) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727597867123) (lf 9003074068540780544074) (lf 68727597867123) (lf 68727597867123)) (lf 9150485864056349065240)) (node (node (lf 130304007577771) (lf 7305676343195658960910) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465225) (lf 16375513114) (lf 5436465225) (lf 5436465225)) (lf 68727732084845) (lf 8559919828922833928200)))) (node (node (node (node (lf 11074084997) (lf 8559955857719852957704) (lf 11074084997) (lf 11074084997)) (node (lf 34637770743847) (lf 9224263827654508593166) (lf 34637770743847) (lf 34637770743847)) (node (lf 63228026216531) (lf 8707628904894762926116) (lf 63228026216531) (lf 63228026216531)) (lf 1056881)) (node (node (lf 43433863553039) (lf 9076707886164538376200) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639449) (lf 7748515297854340235284) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694811) (lf 9224480013630762303526) (lf 67626072694811) (lf 67626072694811)) (lf 3522881)) (node (node (lf 972878685320454280) (lf 6125057699778824273932) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1515697) (lf 1107978974740693014) (lf 1515697) (lf 1515697)) (node (lf 1099008067021340836) (lf 8707908145663846449220) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 3228023)) (node (node (lf 57727112224777) (lf 9224416948942327840780) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 1098969576328445978) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528440377431) (lf 137453047332946) (lf 66528440377431) (lf 66528440377431)) (lf 6862972508620426952734))) (node (node (node (lf 1122313) (lf 1125974681820774408) (lf 1122313) (lf 1122313)) (node (lf 3288719401) (lf 134149948997646) (lf 3288719401) (lf 3288719401)) (node (lf 64327135043605) (lf 8707773020082839044132) (lf 64327135043605) (lf 64327135043605)) (lf 3293449)) (node (node (lf 26939175837705) (lf 9224470989938833129480) (lf 26939175837705) (lf 26939175837705)) (node (lf 16845873339) (lf 129752305074196) (lf 16845873339) (lf 16845873339)) (node (lf 8389369941) (lf 9076689890457726533674) (lf 8389369941) (lf 8389369941)) (lf 3195211)) (node (node (lf 121506572181645) (lf 8707610877302113878028) (lf 121506572181645) (lf 121506572181645)) (node (lf 179226167328839) (lf 1107994367903711254) (lf 179226167328839) (lf 179226167328839)) (node (lf 1941613) (lf 111063962566726) (lf 1941613) (lf 1941613)) (lf 3383707)) (node (node (lf 8560118005452542083208) (lf 9076464695083194810382) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121509793800333) (lf 13153894426) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654554370230) (lf 137455463252086) (lf 139654554370230) (lf 139654554370230)) (lf 630578723279699976))) (node (node (node (lf 7379454317793767399556) (lf 90169080578056) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1491124) (lf 1107966880112623636) (lf 1491124) (lf 1491124)) (node (lf 47834326425623) (lf 9076897052742051069988) (lf 47834326425623) (lf 47834326425623)) (lf 3359007)) (node (node (lf 679957) (lf 8707529812508821061644) (lf 679957) (lf 679957)) (node (lf 12685107373) (lf 134148203429910) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 127554758180906) (lf 6376054815) (lf 6376054815)) (lf 3490145)) (node (node (lf 1319069) (lf 7453367388276404027404) (lf 1319069) (lf 1319069)) (node (lf 114912455614661) (lf 15570108438) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057660081) (lf 8560235117180634153034) (lf 132507057660081) (lf 132507057660081)) (lf 7526983229984559317008)) (node (node (lf 102266125508746) (lf 891790796242763790) (lf 102266125508746) (lf 102266125508746)) (node (lf 122609439695047) (lf 1098993765584617498) (lf 122609439695047) (lf 122609439695047)) (lf 114248065300118170422165562) (lf 135248588226586))) (node (node (node (lf 86321394720907) (lf 9224137723566407106568) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973625493) (lf 90169885884436) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901717) (lf 8707773021182350671910) (lf 8120901717) (lf 8120901717)) (lf 3309867)) (node (node (lf 954862087250813060) (lf 1098955282677153804) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819325111) (lf 891803990382395414) (lf 12819325111) (lf 12819325111)) (node (lf 1810649) (lf 8707755023276515573828) (lf 1810649) (lf 1810649)) (lf 3309933)) (node (node (lf 1324087980348211239) (lf 7748542315054057996300) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8560262142083443753096) (lf 882795691481792538) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 64329148440629) (lf 135253487173706) (lf 64329148440629) (lf 64329148440629)) (lf 6862963500321660567580)) (node (node (lf 130303739125901) (lf 93468018163726) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448525) (lf 1126034055449444378) (lf 14027448525) (lf 14027448525)) (lf 139105067245805) (lf 9076428662987640897544)))) (node (node (node (node (lf 13221601413) (lf 74768535699464) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510375) (lf 8560235084195285319694) (lf 97318524510375) (lf 97318524510375)) (node (lf 120410953392339) (lf 7305793448880598712356) (lf 120410953392339) (lf 120410953392339)) (lf 2105585)) (node (node (lf 1216014783430770703) (lf 115457848393736) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639145) (lf 9224254823753788719124) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 8560172049193664806954) (lf 138003542139091) (lf 138003542139091)) (lf 3227973)) (node (node (lf 3959660571) (lf 7453223273088327909388) (lf 3959660571) (lf 3959660571)) (node (lf 1459212463857270853) (lf 945863679390810134) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 66527500509225) (lf 9224416979728653418564) (lf 66527500509225) (lf 66527500509225)) (lf 3342711)) (node (node (lf 92919941079177) (lf 9224434963340837355532) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 891806189405683738) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826975260759) (lf 129757942218856) (lf 69826975260759) (lf 69826975260759)) (lf 9150485867354883948574))) (node (node (node (lf 92919001325703) (lf 882780298318921736) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702701) (lf 9224470993237368012814) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 8560235096289913225252) (lf 119311307530389) (lf 119311307530389)) (lf 3293453)) (node (node (lf 97316511015049) (lf 7748272099076415275020) (lf 97316511015049) (lf 97316511015049)) (node (lf 138001528610987) (lf 9076897043945958047764) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832853205) (lf 8707773023381373927466) (lf 14832853205) (lf 14832853205)) (lf 3457357)) (node (node (lf 990895282853224596) (lf 9224119711366920847372) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 113263121064070) (lf 1062960569982205974) (lf 113263121064070) (lf 113263121064070)) (node (lf 62129722466349) (lf 115462009143366) (lf 62129722466349) (lf 62129722466349)) (lf 5829855753602429288464)) (node (node (lf 1342104577880981547) (lf 891790796242731022) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8707800064226900869260) (lf 945864778902454298) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136905775554793) (lf 1098955282677243916))) (node (node (node (lf 11476787339) (lf 8560036922513145774088) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299813) (lf 765693303332225044) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311441748167) (lf 8707628905994274553894) (lf 119311441748167) (lf 119311441748167)) (lf 3309861)) (node (node (lf 1220629) (lf 9224038646573628030988) (lf 1220629) (lf 1220629)) (node (lf 12685058205) (lf 765702099425329174) (lf 12685058205) (lf 12685058205)) (node (lf 17114587355) (lf 129753781469226) (lf 17114587355) (lf 17114587355)) (lf 3195235)) (node (node (lf 29140078370853) (lf 107761535320076) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 15838576662) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153054011328954544) (lf 9076743951245441122378) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 7527109330774125920272)) (node (node (lf 59926403964965) (lf 9529671694) (lf 59926403964965) (lf 59926403964965)) (node (lf 999913480378728646) (lf 15570108442) (lf 999913480378728646) (lf 999913480378728646)) (lf 139105067032763) (lf 1126015364221583442))) (node (node (node (lf 112709673787525) (lf 107761266884616) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424633159703) (lf 91269397528596) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 9224281855247157641254) (lf 14564384981) (lf 14564384981)) (lf 3473717)) (node (node (lf 47830836387863) (lf 747674506507796492) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 11140382742) (lf 12819292335) (lf 12819292335)) (node (lf 942187) (lf 9224263857341322543172) (lf 942187) (lf 942187)) (lf 3408241)) (node (node (lf 100617059377319) (lf 9076707888363561631756) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519692063703115) (lf 1062939679260966938) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 13724936103172250681396) (lf 9224480033421971603530) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 9150359765465805717532)) (node (node (lf 103915460010125) (lf 8560172033800502018062) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432137) (lf 7453232293481722200100) (lf 14027432137) (lf 14027432137)) (lf 9445872513899808129212) (lf 7231763262812585050120)))) (node (node (node (node (lf 7231862348606289805445) (lf 882780298318888968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 9076743918260092289038) (lf 96218744414351) (lf 96218744414351)) (node (lf 14631485651) (lf 8707745998485074772004) (lf 14631485651) (lf 14631485651)) (lf 3318163)) (node (node (lf 6420178585566483398790) (lf 127552476479496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622745) (lf 9076707892761608142868) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855819) (lf 9076680883258471776298) (lf 138003407855819) (lf 138003407855819)) (lf 3162439)) (node (node (lf 6107160603) (lf 9002749775282748817420) (lf 6107160603) (lf 6107160603)) (node (lf 14295834821) (lf 1098986069003108374) (lf 14295834821) (lf 14295834821)) (node (lf 16712016041) (lf 134153572876356) (lf 16712016041) (lf 16712016041)) (lf 3219847)) (node (node (lf 101716168335497) (lf 9076897039547911536652) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082829) (lf 11408850970) (lf 114912724082829) (lf 114912724082829)) (node (lf 13798732086666477846582) (lf 137454523727976) (lf 13798732086666477846582) (lf 13798732086666477846582)) (lf 8043744278822639026216))) (node (node (node (lf 110512261111941) (lf 1062924286098096136) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879686313) (lf 747678904554274836) (lf 11879686313) (lf 11879686313)) (node (lf 117112149942421) (lf 9076743930354720194596) (lf 117112149942421) (lf 117112149942421)) (lf 3440913)) (node (node (lf 114910844559497) (lf 9002650696090946486284) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094124077) (lf 91262015455254) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 9224281857446180896810) (lf 14832804045) (lf 14832804045)) (lf 3539285)) (node (node (lf 104464343359630) (lf 7748398199865981878284) (lf 104464343359630) (lf 104464343359630)) (node (lf 44535120453701) (lf 1126010965704917014) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429788191944845393964) (lf 8707908146763358076998) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 6346382602065745772560)) (node (node (lf 1342130966965370923) (lf 1062927584632946702) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1695823) (lf 1098987168514752538) (lf 1695823) (lf 1695823)) (lf 9445854497302006923448) (lf 2105366))) (node (node (node (lf 1155085) (lf 7305676339897124077576) (lf 1155085) (lf 1155085)) (node (lf 12416622741) (lf 1044916484389945364) (lf 12416622741) (lf 12416622741)) (node (lf 135804653068499) (lf 8560172046994641551398) (lf 135804653068499) (lf 135804653068499)) (lf 3227943)) (node (node (lf 5704687637) (lf 765688905285681164) (lf 5704687637) (lf 5704687637)) (node (lf 16980091037) (lf 1044925280483049494) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 135251339690026) (lf 14967038111) (lf 14967038111)) (lf 3342691)) (node (node (lf 160532187676709) (lf 7453376395475658784780) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455598217) (lf 16375513110) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255365235) (lf 9003056054142271029322) (lf 8255365235) (lf 8255365235)) (lf 6346382606463792283672)) (node (node (lf 59927477723173) (lf 8707601871202370748430) (lf 59927477723173) (lf 59927477723173)) (node (lf 999913480378695822) (lf 15838576666) (lf 999913480378695822) (lf 999913480378695822)) (lf 1144052860663316666) (lf 6272523563778688778248))) (node (node (node (lf 7526974222789667537028) (lf 7453376393276635529224) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819292327) (lf 7748398204264028389396) (lf 12819292327) (lf 12819292327)) (node (lf 14564368585) (lf 129753513033766) (lf 14564368585) (lf 14564368585)) (lf 3391803)) (node (node (lf 1253401) (lf 909804095509053452) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 882798990016725014) (lf 17114325167) (lf 17114325167)) (node (lf 1908933) (lf 9002920942854914785348) (lf 1908933) (lf 1908933)) (lf 3506545)) (node (node (lf 100066833784966) (lf 115458116829196) (lf 100066833784966) (lf 100066833784966)) (node (lf 120410416455883) (lf 1125990074983677978) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712114389) (lf 9076843034835289964626) (lf 16712114389) (lf 16712114389)) (lf 8855355975473992138780)) (node (node (lf 8707709976289488486564) (lf 9224254820455253835790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399313) (lf 9002758795676143108132) (lf 14027399313) (lf 14027399313)) (lf 1153061709118619870) (lf 78074452492296))))) (node (node (node (node (node (lf 9262121092) (lf 6051198663690790535176) (lf 9262121092) (lf 9262121092)) (node (lf 1433647) (lf 108861181181966) (lf 1433647) (lf 1433647)) (node (lf 63228026200147) (lf 7453250307880231714852) (lf 63228026200147) (lf 63228026200147)) (lf 1056895)) (node (node (lf 1171471) (lf 8707773004689676255240) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 9224137730163476873236) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 137450094542886) (lf 1794139) (lf 1794139)) (lf 3408193)) (node (node (lf 119307280490633) (lf 1098955282677186572) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564849) (lf 1062942977795899414) (lf 1564849) (lf 1564849)) (node (lf 2007237) (lf 9002956971651933814852) (lf 2007237) (lf 2007237)) (lf 3342709)) (node (node (lf 22542605918217) (lf 127552744914956) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860593516682) (lf 1044926379994693658) (lf 119860593516682) (lf 119860593516682)) (node (lf 1135043461982617780) (lf 9224435001823744327762) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9150341752166807830558))) (node (node (node (lf 13355835527) (lf 9126985736) (lf 13355835527) (lf 13355835527)) (node (lf 855780697969049742) (lf 129751902421006) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 46734814781461) (lf 8707755005684329529380) (lf 46734814781461) (lf 46734814781461)) (lf 3547567)) (node (node (lf 7600842271574514024582) (lf 135249057988616) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 67623924883483) (lf 127553281785876) (lf 67623924883483) (lf 67623924883483)) (node (lf 1126021967331868874) (lf 8707755008982864412714) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3342663)) (node (node (lf 51129237069837) (lf 7453232280287582666764) (lf 51129237069837) (lf 51129237069837)) (node (lf 1468220762757857351) (lf 1044943972181000214) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8255266891) (lf 9224480030123436720196) (lf 8255266891) (lf 8255266891)) (lf 3416479)) (node (node (lf 6789194545579406164104) (lf 8559955861018387841038) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871693) (lf 945863679390810138) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654621749462) (lf 137454792163436) (lf 139654621749462) (lf 139654621749462)) (lf 7896107283534492270646))) (node (node (node (lf 7379454313395251101828) (lf 6125057697579801018376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8855234388183685070992) (lf 1062930883167830036) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761367) (lf 9003074047650059616292) (lf 1761367) (lf 1761367)) (lf 3473693)) (node (node (lf 7674638256168252833928) (lf 7453151215494289850380) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107765) (lf 127550328356886) (lf 8389107765) (lf 8389107765)) (node (lf 9298154428528259072156) (lf 9076743933653255077930) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3408225)) (node (node (lf 270361) (lf 9076563773175485513740) (lf 270361) (lf 270361)) (node (lf 57729796874309) (lf 1108000964973576214) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974385) (lf 9224434995226674561094) (lf 1974385) (lf 1974385)) (lf 9150287701274697891856)) (node (node (lf 837765199746654346) (lf 747675606019424270) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912858300615) (lf 1044950569250865178) (lf 114912858300615) (lf 114912858300615)) (lf 68727731871803) (lf 134148203487258))) (node (node (node (lf 1206988891270283277) (lf 93467615510536) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12148056213) (lf 1125981278890573844) (lf 12148056213) (lf 12148056213)) (node (lf 5973401685) (lf 9224254833649393369126) (lf 5973401685) (lf 5973401685)) (lf 3162411)) (node (node (lf 810733705035423876) (lf 1044912086343401484) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4228309039) (lf 1125990074983677974) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 7453376426261984362564) (lf 1827037) (lf 1827037)) (lf 3342697)) (node (node (lf 810742502202318980) (lf 9002902897670079692812) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8560226109437932765320) (lf 1126035154961088534) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528306159701) (lf 9076861044835752968266) (lf 66528306159701) (lf 66528306159701)) (lf 6346391615862070296604)) (node (node (lf 103915460059301) (lf 7748398200965493506062) (lf 103915460059301) (lf 103915460059301)) (node (lf 7583965261) (lf 16509747226) (lf 7583965261) (lf 7583965261)) (lf 68727329366077) (lf 8707493781512778776584)))) (node (node (node (node (lf 13221568645) (lf 8707529810309797806088) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 111060204470286) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107619411) (lf 93469494558756) (lf 6107619411) (lf 6107619411)) (lf 2105599)) (node (node (lf 43433863667727) (lf 9224281838754483224584) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639513) (lf 8560172037099036901396) (lf 8120639513) (lf 8120639513)) (node (lf 67626072629275) (lf 7305793452179133595690) (lf 67626072629275) (lf 67626072629275)) (lf 3547567)) (node (node (lf 2080612379) (lf 6272631652368769122316) (lf 2080612379) (lf 2080612379)) (node (lf 9445588753034933305504) (lf 1125993373518610454) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1908841) (lf 127556503011396) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 89464347790445215167578120) (lf 129751768203276) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 59928551710733) (lf 1107976775717404698) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528440377399) (lf 9076897078030818508882) (lf 66528440377399) (lf 66528440377399)) (lf 7379517371482252951582))) (node (node (node (lf 40133852274697) (lf 738665108095582216) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 135249460641806) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632852) (lf 111061680865316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326217)) (node (node (lf 82209907429036952849072136) (lf 9224479997138087886856) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001394393259) (lf 134150351650836) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241820701) (lf 9224263843047671382058) (lf 6241820701) (lf 6241820701)) (lf 3244363)) (node (node (lf 121508719730837) (lf 91268860657676) (lf 121508719730837) (lf 121508719730837)) (node (lf 118211393167559) (lf 1126008766681628694) (lf 118211393167559) (lf 118211393167559)) (node (lf 68726792478797) (lf 9002920943954426413126) (lf 68726792478797) (lf 68726792478797)) (lf 3473791)) (node (node (lf 8560118009301034123400) (lf 9224038647673139658766) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960629901) (lf 1098986069003108378) (lf 130306960629901) (lf 130306960629901)) (lf 2039929) (lf 945832893064945676))) (node (node (node (lf 9597722763) (lf 9076536749378697986056) (lf 9597722763) (lf 9597722763)) (node (lf 1523892) (lf 1125981278890541076) (lf 1523892) (lf 1523892)) (node (lf 65426781003799) (lf 9224471005331995918372) (lf 65426781003799) (lf 65426781003799)) (lf 3178789)) (node (node (lf 221207) (lf 81373255860236) (lf 221207) (lf 221207)) (node (lf 12685107357) (lf 135247849275414) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 9003056036550084984874) (lf 8523604047) (lf 8523604047)) (lf 3514795)) (node (node (lf 1319065) (lf 7748515293456293724172) (lf 1319065) (lf 1319065)) (node (lf 119310502125765) (lf 1099005860212703254) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789224625) (lf 8707809069770579001418) (lf 132506789224625) (lf 132506789224625)) (lf 6862963493724590800912)) (node (node (lf 102266259726474) (lf 945833992576516110) (lf 102266259726474) (lf 102266259726474)) (node (lf 113813078204559) (lf 1108000964973576218) (lf 113813078204559) (lf 113813078204559)) (lf 114248139087094465260372026) (lf 11408850977))) (node (node (node (lf 112709673787531) (lf 7748515291257270468616) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915996881045) (lf 9076536755975767752724) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385241) (lf 111061815083046) (lf 5973385241) (lf 5973385241)) (lf 3326251)) (node (node (lf 954862087519248516) (lf 1107962482066112524) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819325103) (lf 909818389160312854) (lf 12819325103) (lf 12819325103)) (node (lf 1810641) (lf 108864805060676) (lf 1810641) (lf 1810641)) (lf 3342701)) (node (node (lf 161631296618535) (lf 8707773006888699510796) (lf 161631296618535) (lf 161631296618535)) (node (lf 1663051) (lf 891802890870751258) (lf 1663051) (lf 1663051)) (node (lf 66528305913909) (lf 137452510462026) (lf 66528305913909) (lf 66528305913909)) (lf 7379472334386467536924)) (node (node (lf 97318390243469) (lf 7305793436785970806798) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 1126035154961088538) (lf 14027448521) (lf 14027448521)) (lf 139105067180221) (lf 5460875831733246869512)))) (node (node (node (node (lf 11074183301) (lf 738665108095549448) (lf 11074183301) (lf 11074183301)) (node (lf 97318524510351) (lf 8707809036785230168078) (lf 97318524510351) (lf 97318524510351)) (node (lf 119861130461395) (lf 7453367401470543560740) (lf 119861130461395) (lf 119861130461395)) (lf 3187075)) (node (node (lf 96216999387275) (lf 9002956938666584981512) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639129) (lf 108861583835156) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 8707746001783609655338) (lf 138003542139083) (lf 138003542139083)) (lf 3260741)) (node (node (lf 6107144219) (lf 7748371178268217606156) (lf 6107144219) (lf 6107144219)) (node (lf 178125984563269) (lf 1044942872669356054) (lf 178125984563269) (lf 178125984563269)) (node (lf 1621361844068098088) (lf 129755526299716) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3424633)) (node (node (lf 128104447402149) (lf 134149814779916) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 945849385739436058) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826975260727) (lf 9003074085033454960744) (lf 69826975260727) (lf 69826975260727)) (lf 9298086841542593069086))) (node (node (node (lf 110511187370119) (lf 891787497707880456) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702697) (lf 9224480000436622770190) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785989) (lf 8707809048879858073636) (lf 121510330785989) (lf 121510330785989)) (lf 3326221)) (node (node (lf 114908697059465) (lf 8559928838321111941132) (lf 114908697059465) (lf 114908697059465)) (node (lf 16845856939) (lf 9224470996535902896148) (lf 16845856939) (lf 16845856939)) (node (lf 14832853197) (lf 111062083518506) (lf 14832853197) (lf 14832853197)) (lf 3277139)) (node (node (lf 990895282853224588) (lf 7231889365801174908940) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117661167575174) (lf 13556596758) (lf 117661167575174) (lf 117661167575174)) (node (lf 68726792233005) (lf 9002956972751445442630) (lf 68726792233005) (lf 68726792233005)) (lf 6420151563962208682000)) (node (node (lf 10994736881380318609451) (lf 909805195020648462) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8707854109071898132620) (lf 1044943972181000218) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136905775456441) (lf 93467145748502))) (node (node (node (lf 13624270987) (lf 8707610875103090622472) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 882786895388688404) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 93469628776486) (lf 135804250415315) (lf 135804250415315)) (lf 3326245)) (node (node (lf 1946361877) (lf 76967558955020) (lf 1946361877) (lf 1946361877)) (node (lf 16980091061) (lf 882795691481792534) (lf 16980091061) (lf 16980091061)) (node (lf 14967070879) (lf 9003074050948594499626) (lf 14967070879) (lf 14967070879)) (lf 3228003)) (node (node (lf 1315079681447624741) (lf 9002893890470824935436) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128107668906183) (lf 1099008059235991574) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986913395) (lf 9224317903835385970762) (lf 7986913395) (lf 7986913395)) (lf 7600959357463881646096)) (node (node (lf 59926403964941) (lf 1098956382188814350) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 1099005860212703258) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204578660539) (lf 630578716099051528))) (node (node (node (lf 95118293082253) (lf 9002893888271801679880) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503480342) (lf 9076545763175022510100) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564384969) (lf 115459861659686) (lf 14564384969) (lf 14564384969)) (lf 3359031)) (node (node (lf 47832447000599) (lf 765688905285713932) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 1098969576328445974) (lf 12819292319) (lf 12819292319)) (node (lf 23757471850) (lf 7748542345840383574084) (lf 23757471850) (lf 23757471850)) (lf 3441009)) (node (node (lf 100616656707719) (lf 9224281840953506480140) (lf 100616656707719) (lf 100616656707719)) (node (lf 1486246156383649867) (lf 11006148634) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 13724918087124272185396) (lf 8707908153360427843666) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 9371720694350722990108)) (node (node (lf 130304812884133) (lf 107761669537806) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948557) (lf 8560036937906308562980) (lf 16174948557) (lf 16174948557)) (lf 9445872510601273245884) (lf 7305550239107557474312)))) (node (node (node (node (lf 9597689991) (lf 909801896485765128) (lf 9597689991) (lf 9597689991)) (node (lf 105015105904783) (lf 9224317870850037137422) (lf 105015105904783) (lf 105015105904783)) (node (lf 1744981) (lf 107763145932836) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 7600770206283894702214) (lf 9003056017858387312648) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622837) (lf 8707809040083765051412) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253867210) (lf 9224254835848416624682) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211591)) (node (node (lf 6107389979) (lf 9076536751577721241612) (lf 6107389979) (lf 6107389979)) (node (lf 14295867589) (lf 1107993268392067094) (lf 14295867589) (lf 14295867589)) (node (lf 1117024664621220008) (lf 135253084520516) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3244411)) (node (node (lf 128104447402121) (lf 9224470992137856385036) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793849541) (lf 1098971775351734298) (lf 121509793849541) (lf 121509793849541)) (node (lf 13798705064518622036022) (lf 9076897090125446414440) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 9150548923247225389096))) (node (node (node (lf 92919001391241) (lf 9127018504) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686289) (lf 765693303332192276) (lf 11879686289) (lf 11879686289)) (node (lf 134704470319253) (lf 127554355527716) (lf 134704470319253) (lf 134704470319253)) (lf 3457297)) (node (node (lf 6493974569610265067656) (lf 666609712141336588) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094124061) (lf 93461307146262) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 8560235099588448108586) (lf 16980353237) (lf 16980353237)) (lf 3359067)) (node (node (lf 122058542678175) (lf 8560054939110678544396) (lf 122058542678175) (lf 122058542678175)) (node (lf 48933166964805) (lf 1044950569250865174) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484301) (lf 127556637229126) (lf 16980484301) (lf 16980484301)) (lf 6862891436130552741904)) (node (node (lf 102816082665643) (lf 9529638926) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523139655) (lf 1107994367903711258) (lf 44535523139655) (lf 44535523139655)) (lf 9445854496202495295672) (lf 270362))) (node (node (node (lf 24740957921293) (lf 7453250292487068925960) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443187381) (lf 1062930883167862804) (lf 16443187381) (lf 16443187381)) (node (lf 135804116164807) (lf 8707745999584586399782) (lf 135804116164807) (lf 135804116164807)) (lf 3260711)) (node (node (lf 46732801155093) (lf 882782497342144524) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341815) (lf 1062939679260966934) (lf 4228341815) (lf 4228341815)) (node (lf 17114587343) (lf 137450362978346) (lf 17114587343) (lf 17114587343)) (lf 3178857)) (node (node (lf 1315079681447624741) (lf 7748524300655548481548) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119310502109321) (lf 16509747222) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986896979) (lf 9076843030437243453514) (lf 7986896979) (lf 7986896979)) (lf 6420178589958019465240)) (node (node (lf 59926403915789) (lf 7231871352502177021966) (lf 59926403915789) (lf 59926403915789)) (node (lf 999912930287337614) (lf 1099008059235991578) (lf 999912930287337614) (lf 999912930287337614)) (lf 138555311210682) (lf 7231754255613330292744))) (node (node (node (lf 7527046280383705464964) (lf 7748524298456525225992) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16577454263) (lf 8560054943508725055508) (lf 16577454263) (lf 16577454263)) (node (lf 16711885013) (lf 9076861025044543668262) (lf 16711885013) (lf 16711885013)) (lf 3473723)) (node (node (lf 13745439023113) (lf 945832893064888332) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 891806189405683734) (lf 17114325151) (lf 17114325151)) (node (lf 1908901) (lf 9224281871739832057924) (lf 1908901) (lf 1908901)) (lf 3539313)) (node (node (lf 100067236438150) (lf 9002956940865608237068) (lf 100067236438150) (lf 100067236438150)) (node (lf 119860593524939) (lf 765703198936973338) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905641074869) (lf 9224416987425234813010) (lf 136905641074869) (lf 136905641074869)) (lf 9371864809538799108124)) (node (node (lf 8707655931444491223180) (lf 7453376396575170412558) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948497) (lf 9076545771971115532324) (lf 16174948497) (lf 16174948497)) (lf 1153061709118619838) (lf 9002650693891923230728))))))
set_option maxRecDepth 524288 in
private def p28891 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b060078e468d1f003c3bb46098536388a2d9c60b0b6504a60a281288bf7181c2fd4101828e0402081c147020517a630485e88bd718242f545498c1a1522325c68f0c951a0e36786c08c6f1a0c31b462f8d0618ba31ac6c30c6918b6361862c8d6b1bec35a46738df619ca33ec7270cf91b6e37887028d971c3c37546338e1e18ca364c71d0dc118ae38e862a8d8f1c6c380468b8e361b7a27bc6db09ed139636584e48cf31b2427243018d8e1392148c68b0601050e33c82908277050c09d40af829202ba38bc4d30e2d183e3078e729c4f054473a461582a239ba0a7c14f1cc1184e1668e6a829b053471340c782a2031a060c151018102fe0a880be818b05440624135829a04d2061c151018504ce0a68132826305340984137829a04da09fc14b027d155630a85548aa718542a945518c2a1542308c52b06f1042e0a7810a8bef18442fb45bf8c2616fa302c60f0c0916f630985bc8b77184c2dd45b98c2616e20a0c14b0281180e30786028c03183c30045ff8c1e17fa2fec60f0bf917d630885f48be718442f945f18c2217c2751c0511d4539a60a78e688da301641c3468d86021394368868c9d670754753468586020aa433d86849d63009c19c43df831205c21ecc5270a52148465a422987be13ac1ec422384460c1c1144eaf87160c5a756c2110e5b1bcc338c72d0ce13aae1948ea98d3e1942753c64f02b11b4e36984f69d4b00640034e5d80aa087401280a69b87015472e461d8c3a0dec2438dc308393a8e0f681cc9b87111c6e14ea19c7e0caa6eccdd906f536ee10e802502fd1b5627b8273040e36ec36a4e9f86823a7672083289d3738fc18b4e9984e6093274bc055014d3a5621283189d270d0418a463b8d8618ea748c3410d3a374418a4e8f88a60cb2746c5b10b3d3a2e0c581708e231bc438847218de21c82744c021000d3a1e0ea81ba9bd30e2c6f44e8580e60812717c15d0c9f13dc717864e9d0736bc3494e818d220c6a73fc48f1bc536f6293848f06f5173e2e7871f9b7a1c7a0afc18902bd1b6636c84f69cfb37d40b84e7b9c0605ca73ccdf502e51b7636e84f69cef1b5427b4e1d850609423b6c52b1c391d3e3d1876d00c21d3a6f7c341062d37061338dee809b13dc6e0832880970134000804a9ceb08fc0614e7389aa18121b4c10501d90d9e1b384f106d11c5e1f687169ce30fd425b84f28a9718342a54e6f87fa030a736c2310a9139ae0df87609cd30a5c7304e6789ce13ac1db4e6588ee13641f784f29cc710fc20d463f851e11cc272863f0201398623d810a8cc7198c0b84e5f8642140c1db4e5d843a073a72dc01100a2001a72cc01101d9190637e86cf0c81395e00580068e571cac324c6cf0c91391e1a880488eef0d440234753854e06ea3a4c7770e9201943a9477780c2018c3bb471980ae001a321c7190c8518f632187190c7919de39686768e53015c723463f8c861c6436446238c4618fa326c72d0c991aee39486ba9cab0164003470b8e3a1c2a729c053000d3946141824c9c9f38d40ad4e4d80aa371a725c009000d39266e084f69b6b13dc6da83769c8f009400346f9862e38d40ac46658c461be2313c6270cc9391600880069c870cac720c3191c7f374434e47258e4e1c9271ecdb9037538ee71d831a8c2f185c327815c9c771a6c71cc65702b938de6f881709c6b195434cc6c30d311ca638c87289c6709c41264e3189ca1b2c31186f90a911a4627b86911c5f1c6c3694dd3871a374a716c0311c031964314c71b0c51198e3318e01065538ae12b815c9c530adc2ed4e27897604da3b1c14d059e0bb4187449f8832127a3afc08d01161d7a3b0c23504011c5e1be83d681131d8404487628d0f1a1c18046258c920aa431286808da3189c36846218c421c5a366c6250d9a1392712c2b304fa0942711c2d3047a0c3a710c5050a160ec2084c14f0211387e2408e189c3b0ddc6efcddf0375386e13e830e821b053c241810c9c33053c086413d82960bc409e465b89ee196c0b7467b8e5a19ea70bc2b7039d1a26306854b06021be437d86889c2b10f420d46c58e1e1c7a35fc4e50d7e1cb436246e98cce1a9638d86e88cd71b0c352461b8c3619aa709c20f037938460b78e0f82b637c66f586588cdf013c6f8461f8c3e19ba706c66f062e187c34d4e0b8a560dec704cddf0379381e6ec83289c0b187c3314e038cc60cb4700c61f0d4d18e638e86389bff005c0034dfd801e371a6f1cde309ed1abe38786ae8caf187c32b4dfb80a600541d080829bf305746fbcdeb0ccd1ae636186b88d6f1bc435b4df589ee196e32d871d0da937ce0c4815a9be300540034def802e03ba6f6c38f1bd137ae38d864e8c631c6c3184de98a46379e30e83789b6b36d43574de58162007c02780a09bc71b6c358837a9bc30e2c6e9c3791ba60c5a6efc66d0d631b0c358461d8d6213dc30e86da9bbb013c01380069bb70cb46ecc69f0d59375e1c58dd586f20c6c6e9c6ab1ba31c6c34846198cd2186432d816e9b9f09d40b84dcd83be0e3c6e5c12300d537260278dc7803e001a6e2c04f000d1f161c5831a8f7b1ef406787c49b8713dc1968dc18daa1a7e38e869e8cd719ac0dd4db789ee36dc0de4dbf8e1e19aa6dec61b0daf1b5c27b4dbb8c32196c0b94db989ee36de3358db58e1e1b5a6d9c1731b6319a46d7c71d0cb5) (ReplayFast.packedGroup 6 0x378a80cc45304ea198a80bc55d09ed4056251841a8df307541c586f8a027014403f50119bd6056a807c38d1b69403602a81caa0171a6418c500986360e2404150078a260562802c6cb0a75400e02c81cca00301640e74fff80a60e841c14ffd8786381a7fdc43d08313fe601483369fef0084006819500913fd620a84629fe71b1c369468f80461a3a704ce0906ed3fc60c4816e9fdf095c0ad4fed83a638aa7f5cdd10ccd3fa634883149fcf37c40b74fe59c0a1b9a7f1c15d1fc309cc7efc25304993f760118e4a9fb33f642a2404d868201327edc66b06513f660e881589d1b155c7464fd78ab610942094fd580460cda7e9c0231cad3f460f68051039539b673681ba9f9f07442a24fcd8d220c627bbcf770a353f2e2ce87110db13f262958db49f8f38dc0ac4fc59cee1b2428d4e079c0e0dda7e1c62f0d4d3f06012866e8e5f19943974fbf832a3eea7dec053074e0e0a7ddc02102f53a9e0e98ea69f73195c0ac4e9b86823a6c1944fb7853216f27dac0050006030c0608241009104ce099813705aa03b224fc4ed09d2120423d849e9f6713047d8c2cf026d3ebe25a84a29f5b0b641004fab805205fa7d4c47d08ea0cc27d3c6cb0dad145e2d885169f4708e406349c791ea013c4e34f81819223aa7b2cf6515253d3620f8f4c9e7326fc70dc0c913551f4e06789be8923032c0678a4888073dc427f840282330de408c806a8807100c24847d184ce093a201c6d70d5e0e2c1bc84f70d323ce420144918dae1b2c3578dbf0c66100c2008f710b821f44009801700362a4c4aa81d7071e1c0c03581b903760ddc1bc82c10966048c17084c909211f4636b8dbf1ee23e8c0de81bb040e075c7c087d10fa6255470d800718c2013c10789f69f473e8c36986c71cee1c2c2018f7105463e04284824f04a2347412982730b62167c2bb8683888e1a0620f841889230aa424886830d013e961078c609f47100c7c08f3f1a1d3d461278e251eba3e547a884e70c09386e0bd817f032606447a38e1a9f430ef41964f9f97023e760678aea9f370e2c79d4f99827e029a7cbc2d3046a0c3a7cac5e10bb612e47a84f93819a233a7c8c5b10a353e3e24386109f1b10942bc4f8b8b6215d27a3c2611d91100e7b884ff08053b56388865e88073b542018f8109ee1a646bc8d351e8e341235fc6bf09213e260658aa09f0f07440dd440987860dda201cf8109ee19ac20184090656034458d83411699102627b86990dae1abc2048cee880713dc34c86d70d5e3e042014f85868620ea7c1c44b06553b661f8833488130e2c20486109dab3b6427b86991f02341476a8ef09f03142c7b84eaf86923aba7bfc6af06f13b6676c8f709efb09a41264f7b87f2389a6e2c0131b893de60eb80689eef0cec22383369eeb095c4614f73883e1f12739c38b1ce53dc67978f6f95c2033c5bb4f6d819e2b5a40bc0c9102d0216042800301013dae20d841908aa3c827b4c0291ecf2cac0678bba952f2a5c0648b2a9ecb032458d4f6396363d860678bac9ebf03244674f5d8bbe176c17c860e9eb7272c7acc0cf13653d5e2f085d905a217da7aacba51ea7033c5884f5185ae17da7a7c2990b753d36243841a9e9710e420d4f4986863aba7a3c3411d5d2b6e0678ada8c37186c3294f45978e3d0e0678b3e9e83081c0b94f3f87163cf636b84f70d5e1a6479dc3791e73121c20d841f06353cde1a983571e42107420d845b087213ca79acf09187139ce77884f7077a1a647394f338876106a798c43d0832106c1908455069a3c82380c33b0e013cbe0ea86df8dae36fc0dd82a30da637ac0ea86de9e5b2bd40648a749e570dec794c4471e253c9e17c82509e4b136c20e4f238b0a1432790c495093613ca78fc47708313c762ef85f70606181278dc27507bd3c6625f841a9e2f10dc20d4f159bd63bf2789c48708393b8636b84f70d5e1a64770440988120c6a788c0d115753c3e19d833487ef0fdc2a94f0d87e2154a785c66b06553c260698f0781a22b2a782c19b02f53c0e31b869a9e030d3419a467b8cf60aa277fc0d116553bf60c381589df703444df472d8e5a084a77cc20f1def09d40b94ef5841e05ca779ce4906553bc61c58db49ddf11e42dd4eed9bee06e2775c00b00913ba60ea8eb69dcf1b5c1078dbf03713b961518ee384e60942770c31b08120de276fc20f03711c3e38785fa9dbb034458d44038896100c6774edb868a0caa76cc4f70d621a6428580d3175a3b5e1c583771dab0ef419a833b1d5d3b4e0668a609da30d2441b4ecf81a62e92766c19502cd3b2e2d885769bb70f0c6ed83769d930ab41274485890a03b2763c0d1158d3b1615181ba9d8706440bd4ec1815601a275fc1d51d713af61e18e8e9c8f075472347018e020cd275dc38b084e0c6a75cc18d02b1100e1c5831b08060de273ac0d11ce93ade0dd815d0dc30a8c3704eb586a20c8273ac0d3158d39ce19a833b062d39be0bf817d040e06040dc8e6d9bee0562735c6550cda391a730c61f1c8f05640dc8e238302081c0bd47778b621d7e73b870b0b3d1cc6069872781a22af238ec2730e37099c126470f8d9a1cc2381c1d7071e14f2380c3bd06ed1bee1a8802300891bc61c783768dd70a4c14146e184a6093a36fc24f04a60572367c3c3065918fe0a3863e81131d7c04446c38c1a39b21b4c00b06d1)) (q (ReplayFast.packedGroup 6 0x106481e841a842319c4108511d863238fc7c1511b8686390a88cc2b7049d42160e890848c03180420e503d89a2119281cc49d207240f41c3505ba0b6445e23f8418a22b12d4279511380460d6c19b49c181a227027cdc45f08313b16335869906e538e60ad856f0a3514ce2918f9a8a633b14127452f8a6e14bc18d869b0d2e195c36d853102b914be299852f1c7114de36c86dd1d021b6c32b85790a6e0572888c5231e7d443e22690dca21b148c885c38b1d0144261a08fcca20f12242938dd69d0f3dfc34a49cd83aa37e474343a5874a13ca4dac9b5019e2732882d05d070d440e70c810d08f60cc270fc0e71c3e03ba7fbc27b049938c60ca8ff68293052471844038a46100a778c5231de1426e0ca909a87d305241f450a5804e4292343c2bb0d0d420e02c908281030144040476f80b21dba809d0131f553e5e0088f969f1b156c7c64f8b8aae3e2a765c5571d953cc600c8f30a1b3148c7b847038a461c0a31fc60b0c7d080614a82008183435c06043778a460dda82cd0591f55191e00486468a930fac2a450b9896642e20d6c02521b106ae0d6830d03553f9e02b8fe6a2030a5c0854ff589a23fd280fc021203d413602a904ca1df075c3a8504b80aa412a360c0230d8115fe17990ee85ff11fc2bf414b80ae052a0a0c2ff028140de23c90368c030bcc30050ff8b26146a87ec349063143ee1f980c2a1f301641c250f7a16e0932253c2ab217d0e5e2558396894b129c27384a4a1eb114c19550f38462152a878c3ef070543be2eb84d50c0543b636986c70af143ae22f841c8a9308cc2a44e3184660fac71850e980a60e9c1c250e78912379a6efc5211bbd439612885a50839438e25d813485b312ec16c50e18556093a86fc1d302b143761a08ef2a1b705140a48066a1b308740bd457f853e15fc2df50d7847e031a743c5251d0d435619b83ef0671408e27a90228a6314c42bc50d39c820c9a868c38507da0e1a867c261049d43360078320a19712dc1db50c983ae0e3c32250c78d9219427eac3511fa9431620f80eea187109476550c1801a393285fc21f042e0c3a85ec24f0526094281ec3ed204e107481e841a86e70c5c1b98328a1770acc13f82509b9300246e4415183be05620a5c15102963f9e01383cf013d3e9e0c38fe71df937c66f881589bbf17942ac864d9f4e14f2322c6110a56377a09dc12902761934322437d86fa021285cc2c90bd1037e6e88deb0632037c0ad40f18c5603c4019508f87e6423a85bc29b052605f285ac42d21470d242d883192146146a052c3432031028e0518005014942ce1ad80230669414e021804907fa389a33cc24d04070b2c12841ff83fe0c2c1014201861a0c2414981670a0a080231ec23307d6152a081c28f08e6040c31e80ae87d30fa4255867889c70a5411b8175035d05062718140827b414c09e8250a0a70bdc829814109ae1072858c47d08ea0cda857c029215b129425184d32157116c19c41f789ce13bc1ed41f183ee07c418750a983de07d418750a785f2136c2d28604a14b40c419c50a38d321b9283cc057079e0e0a76cd0791db21552850c02920f60ce423b836ca13f11e42dc509d870a0fcc26983dc8aa30fc42a8509b804200347fb9099852e05f27fbc0430c2a3fda84bc5f10bee139c25c86050bc1425625c85f4a1270be43015091839600140bd41e7839a073c0f381e104360c3a847c2390136030a300c4d50bae1802846c2f505da4002835c2fd20d5422e83a86d1066a0ce482ec4d120b942261fc80c6a10f0e3418b5085840e072a841d00303960bbc11b830ea1030d2418b507f883a106c23a8464a0fb17942e5507b80520cd283cc3fb0aa940b6137902ca0ef00a419c507580b20e0a1dcc3ed07b50ed61dc84ef07693b360068ecca0e711e42df507189be180a837c62f0d3541b61a18316a0d7137c302506981fe00ca833d0410a35419626984d90839418e24e841ca0c3067c7dd505f8e221b8a82ec4771ce1404e0149012a0b70a6428085bea02705ec82b81ce810307b4751808120260b3c0088134a0b30164014900102f6415e0e582ed052a414282ac1cf20a2072a829c2f709ba0502828c23d059a0c3a827c42d0631412e012904aa09b05440a5904b843a0272824c3890635411e19d804a9e2b3c5432c504587e208ec2aa50438682146419490418cd61b9281fc3fb0aa140f623a903b89b213ca81cc49d07090dde1c58376a01b0bc426b813e9d0b08fc74245939b5e1a7c195859302e10b6616c81348183031c0608239201940de2d18f4ea06b11e42de4ff588ea3fd2819c2d3059a093a343c2df050a1a1a818c0a5205f137417b813e8edf073c0e582cd047e08123a8c52503711d063a0806100ca1d423a0c76f00c61d027f2c18b0a363f940b8502d82560044073502b893a106a814c05103960bbc0e65027896e12f420d4f9789da04b421d80ef01d20a7470c47bd8f7a3e5a798c7bd1e613cde3de8f369ed71ef47b54f218f7a3c82738c7bd1ce139963de8e648c131ef430447638f7a1d8a279c7bd09e50c3e3de830e83cb07940e5502587120ef41c150238c360572382c31b0d321c1271cc5791c721c1a30bc2530c2d393e7278318a0430ef4194501f832a05f280ec3cf070d1e8e3d1877102221e22323c0b10089188e31186469fd30e2c7f4501b877a) (ReplayFast.packedGroup 6 0x3a0c87e523d83123f1a6e1c025209a370a89ec19f227948a60149228a47738642768136a46301540e64dc380aa370a0a5c057079e009c0a55229a1660d6c0cf800b24513ac61e78eb0954b015c55251a1868248c43358699234139061a08e4113e548e61a081890cc548de23a85aa8b9b14842e652358a521484653523389d61282918c6550cc2467a6a5cd4b0a5232a2917caff0a522cba916ce05233d48ae2938be8a45305ec8478046a44f136c2fe52258a522d82911c52b161148861fe836ca43f14ac2938b0ea43b083c50c521b8a56330a1acc3590665486666185291b19485e90b8cb10a4e332290bc5290a56355a6d3c5291b4d48566b483d919b1484e6b185271b4d35a6294852b1ad148461c681d30c89483e1c688e8a41b2d842938b36a41714ac59b520997de157c8fb5207a3f2157c5b3520589b6180a76bc5230d361acc76b414b866a052c19c51dba3b6169a882c13701d5052e0a583cf220a41e2837c349031643f48379068a407074429e52018b6a169a8ffc48f06f135566ab855d1aa947f61798604a02708748094417a24a105a8fdc33b066547e65a3855d169147de5e7855d17a1309661284ff1a61375e2918dd69c8f149472351b1a36213e427f8adea3eb2dec27f8bd893bb27742848a28a00f0e540ef9006a3e745b42d544038aae100a735c23b0a190ebe374853a87570eac1d746bd8a561af473551f183aa06e28f7c38b0a4647928f6c34920d1477629191dca3d7148c63746bd87164792325c64b0d7947a61e983cb09e5479e32a91e58d321ac4380c701062d478e2958cd4a33f06248cf51e184ae14522edc5830bb5477e802831a847708ec88951dd8a4a32da8b7c38722de0e1222cc45906b20cda552c14b154904be09780eaa3b716ac17c9070954b41e41e7907b220a41da548ca9109fa140c5524a91951e13e45484dd9853216fa6b2c2f1027d30b61e18dd90d9d1ad635a850b0a0630b235accf90a0a305a272c6b509c9318e62f850118c530c661885050a123592618cc2d0a0230c28ebd1db09fe475a8edd1d916e5311e62384ff0a1235728ecc4fb16f1475e2848bd699af475c2808c1189f22d3a4f9c34113e5303660685050a023042606cc0d0a12335a8ebd1d7169547568ec850523a947666ac84ff1859475e27d8b56a3ab13e461551d3981613ec6085021a0423792623cc3109f630aa60ecc1d0a02140c6104c1d983a141c62351d183ae46a26c1d1d1187614146c151d18a12140461b4c19983230ec2858d06983314242838c18a39f30242848cc4a39b25fc28489169e073c0c03551cb920e141c47c51c98a0e14044a944e189c204fa8e3d1c712a2141c4c451c789f613f44ab51c3a38613e48e2c4fb17bd470e5eb850117a547061ca81df00d546fe8df850b0a0e2b8a8dfcad70a122c728dec8ed0a0e237a8ddc18921bd46e647c850b11e537c60c48df11fe146de531850114bd46d60ef8e2aa34b4694369471f8e3e17328d9c0430c2a0122213c427084a23428d8cb4b0a0a2b728d7cc0b0a1632528d6c8df0a0623a28d5c3951bdd46a629281baa34f06bc0b351a59ba237ba29bc42d04ae156429b4e6b83aa39aa8d1c3410d4e1a6c8d0c329204a37ba8ced19d1a2d467e0ac90851fe146762928c9884db068c1368166a0af094c0ad4dc3843a36ec0d690571b85466e0bd817f052a06c28cccc450a42312a8cbc1891fdd38e60c68e38a32b0d0c194500789ee1b5c36986990d9637ac8038316a3271a7c81051918686413a8c7c4270631434e1a090d2a31b05d48c5c109008540168028694a31314846c0518784720c3a8c2c5251951460e0c680ff069243f48378032a00f401c29d5181850216aa8bfc345031a41a217dc2fb027d425e84b8f5ca2fb0d046f58dd10d1605646f785350a3127ce226832a890727e42ad89f2821304240858483008d01ee03d807f098604d21d7c3af09e545ee2698faea2f30cec1de907a847700a4859819f1f7605f481b823aa2ef0cec2238ff8a2eb02ec1ed517385560b4c0e65171870e0e0c26884b7094145be1e683a480db0014008847b08ee03a40368044a2db0a7c2df516b853a45a623d8e189c9f0d240c68e4ea2630d0489849c3938603244d7444588ea11128b3c38309a612820bcc28102f145960c4834102b63aa41955163856e07328b0c30d044d17362f285cca2bf057429e86cb0ca545760c48a22a2b7276c8acc0cf1385455e17a87bca2ab178c7c55153817601fa8a8c6050bb1453e2788464874b0e741d250ab879a42aa8a6c3430655452e1aa80449f570bb41778faaa2930b3c09a51458baa45128a3c455216210628a2c2d10be5450e2478de6a0770e1c868903aa283139c2748444a27f13bc2788444a27b00840be45378a4214da096c011087604b4077423b865e08ec89e40c58472031289ec32f22773c3428f513987da0cd289bc419083a12d4222513588aa0d5c7fc5133859a021211dc23b0a3d127e24f810a83f307e40f9830ea2630d0c3fd45159bd63744363815b063214542bb4ebb89160de2348c5230d223aea897c281049944b64df912b819e275226fc38721a2137c1ee5093a12616aa894c3430631449e77d8a18a24b12d425e838486eb0e2c1ba512383123b52890c47f0b71447e295837a9dab09d40b88ed51d1940f61a0832a8ce3))) (q (q (ReplayFast.packedGroup 6 0x18761e1861ca6170d240c6815b2613431c28d52f78d324bda983c66b0d320cac982c4470d020c62981c52503ae38f2980c419090e4af28c4c523071646927fec38b1ff940968c48d8c88e719ac34c8329204a0c5a0a4c6610cb219ac31686990d160ca4195803100660c5c18c851b0a32132c23984ab0291402e7458fe50cc215bc80552ff8d063a3297ec5e51f153e6e21e8f9aa22b445420e52fb88be2c8a97cc3411d4237ba97bc6b10a6504ce09980e8a5eb13dc785c3451e1544161a08ea123551c5e72c91048bb709242ed43d789a6000438b832107de0f5c979c41909263992929c41d24a6106a09dc2bf022203d409d4f2785663c9c2f04083800a000404152f186060c2c11252ef8472030a976c4d307b524e617690508c8318f43208938a5ab10fc20c46cd899e0f943665133a5ae23cc5b581d716e93a7625e83f509e5309e1fc8e9c980b0b3c899493987d64b52489c91325da329c0ef89389227309c48981d718094bb60ea81d312c54bae22e841ca5d32f9c565827517154b9e16582ef061d439e2b090e6a5cb15842448de2a5c73c1c5e5516ba2d603a2938c00102b60c6412992709f0710c4279470383ae1c0c2e381ba9c93157c7248f82a5c305cc6d8929ca5bf0fcc8c34f1f88fa3c7a395c72b02514b7667e848b175d4b6e148864902514b665ef81d5173d4b5e96b81df03a62e6a96bc90303aa23da96ac233015d4b4e2698338a42b41dc86a84d309e548260e9815c89bb135c26e841c833b06640ce830ea2f710648bd841ca3ef0d6c01180469ad348242b091f687b335a41ec92150a4632f27d5c251049a3eac165830e8f77062c85147238f761c8a8b4c7bb22d1494e3dd9252a0771eec81d52618f7649828abc7bb22ad49ae3dd926aa4a31eec92843ab8f760eaa8f4c7bb23d145be3dd916ea0731eec81c43a58f760e920fcc7bb03f1129e3dd84a6a1531eec85441e78f76079a0f8c7bb03e142fe3dd90bea0bb1eec82e50558f764152841c7bb210541463dd9050a1171eec84550598f7641623dec7bb0f793cc63dd8f309e6f1eec79b4f6b8f763daa790c7bb1e4139c63dd8e709ccb1eec73246098f761822279c7bb09e50c3e3dd830ea5a3033c56a52cf884a375288ac7bb0672134c86a8419228e4452966c273088e3a32965c0030705435e1a683990706001419a4e9d80f2435a713c0c31c4e3a72964c52306f14b1e29084f6a48f003c38c51dda3ba491a962c1df1d714b0e00280448b9b15642e64e098a563822960c00b0e313f6e1de80a28c37074c30d90de9bf30f0c7ed47c19bf23b7a3ddc7bb019e1f027bfc4871efd4afe0058e88a57b107c6ea52bb8546408a033c10f00cd1bc629186f0a5730adc12852b78a46484a95acdeb1fdd4ace0c392b19c5a05c2957c18702b54ab60068e54a55719840b852a983a648f2953c6a30e223a3294cd2991c254a960e99022a547187c950cef51dca384a94fc1c51eb91e9e2ab86d68f270e3c0eb8dde8f1f1e4c3d380f50f1d1e4e07b80f30f254a7629581b8a5373b7c94ccdb11de94a5e1078df0a52b083c0b75293819e488a38cc01f0e314a4617982b8a51f0a840a7528d84b60932945c4d908c5121623f8484a5130d0472142f7871a3752178c2f105ed4a1e934810a84070a04101912ea50b107420d847509b21192941c28124fd3c66268841a8bef17c42fb84951e314a06232913682ef00040bb8166a0e7015c05350358b7a44bc17f826920e610622dec5bd206a445a93fc17d046e05fa93ec19904323eea2fac5f1212a3d2c2fa4f258c0a183c792527b853a0932934c47b0902106292ac48124d145b62d4925d08f311e48b651878482031a8b4c475097e13ca8b1c2f505de09422f9c2d70be51cbe2d282828bf71cbc2fd472385ea461a33dc67b0e45410e1768282898b13142fb4e9d8472072a361c3ff24a919d611f824102cd14d62d883491fc90b0e14b916885130a5c70c425983120d0474d90430a6a0ca474e83e70d3a1a9c6f5868b1c0a056c28d817102de0b0c144856f01ba096433a86650d8514d674d8535208540660c5834520313b0e10c8ec2a2af0a4c8b191571c2d49e6028917321c149de13d927584ba09321d7c3af037149ce316869900660c6407e9271883e03b2700ce8b031638048f6526f81ce03b42608136a4db10b483750b5831642d2935c4b509aa13ca708c1871c210d8605e81a506c2012a934c0e30215499e13e813ea4cb0164158821b039d498e6368c5b072a249a930c05903cd494e8929252a4bf01640e54ff784b63fda92cd2590949497614085aca4b70944375824ea4b3128425b907485ef0bdc128509183224242270c09d09c202822aac3ff0aa9495e2628136826b130409a5255848a030a848c1e1042a424206fc629030e037c019525388ea40ea928c4b508ea1344279524f896a10fc250524d871a0de2925c4d5083942160c38efd210a05ba82bc18720ad492628484ff199d38c60108e30a2df014c8b7406d88ea01b20a4c60d0291430e2ab90c2a48f478c6b1514b8046452a84dc30d21351d4e29487529ad314946b44da78a4a369a8f1c52323c509b600b826c8c8f007c32346fb801e1bea922c0090162007c0235243804e1c628cdc52b0a4a34aa826c0392335404e014904d00aa404a920c0511fb917b62f685d8a47f) (ReplayFast.packedGroup 6 0x305e9928c1696230324588535b983e141468b4d19983e142468e4ced8756151260ecc1d0a12141468c4c15982a141467653258a1233f2916c65724593eb611f80771f593e964fb8fa5193145ae8b580eea637124c27950e184c643827bbc5b11eee3a3295bc02310c14ab60c5834924e549462ac863ea493033c5cb521580524d1a87fc34503161b2487f5201830e38da2fdc4b71cce128a2a4c5fb0a91069e11b8175034d454625a90b122a1439e1a08e930d060caa171c18d02b504ee171813a875f14941d747778aae1dda6f0c5231bc10b6e14a82da8d9b149c87346078c0e1b328b6c28122d938c60068e308e570b2439551f18a4a47c281bc501206d474e292931a86eb148c1ba51518052485281ad28d206911ae92491d2850f11ac14350cf86de4ada761c0251d85425615590ce92730a5449c42d185a242528a2c4b726493a7623e8e9c9f6b12e48a2445980461162716c47d08be0d4c900926b08391d4610a81e482df38b40b746918abe1a42342c02325590a2e793915084ab1c64003804500a63ed2116c1d50caa19b40ac815d03761d44145822d04aa0b84342446188c249429acc223047240a4113535788ee0ff42795355868206242958fc4987f03444c042df831630fa110c30b04410aee16f82ba8e5742e4259872aa6a73c8420e4edd9dba34128fec4db23f91cee25b84d109e51cde57a8735819e2e2a044c0890e761cd40478736a6a3032c560534f96864d360678bcaa697032c5624871819e2f3a35dc4ad0d7521464258871031221429a4c45f06613ba6359861f0d5637ac2928ee8a68f44bc998c28126614d16268846509da128a9a1d2b922af455c88c516ba2d610629a0c25f04ca0c3a961c0091bb93ec60678ade9cb309ac127843f1cc603ac72c84bb1f6111fe24e837e882f016422f906323b60f342498416879b0f341e384f308fe4c5a92ac29d24a94a7618790a924e306840b342b5856a0c3a8c8c69b0cae1a4c6d790c582e23b7e7f0815a9c6b464471a8fee8c33083c30c8ede8c6300a40bd42fb8c5237ac6e8803301fa49c2050c09f05f60282090c6311ba201ac18d812121891e360ea929c85d70b9417582e90f19155600192c2848b09142aa484b9096306c0c58bf2a24343d433590168af715ec890533f95964cf60658a48a67724ec4b781d5122942562ea9094a61306349848ebe88c313ac2788460a6730e6427953378682413a7dbc1891c6d0bfe23f82ff1f6e0932269c0010006134c26b80a6a66b15843695333849a4cc60bf8250a65f126492950d7878e435a996c4251c85416e1a090f4a06f13e481b905aa40b16ac2d482f3240905fe93f817f216e4b9a995c2631d914c1602b9038a5cb156443452c7883a106c7f9c45b086e13ca16cc5571fe63b2a03ec07d05b201fa945cf250bb14a0e1f783fd013d467613a8e7ca20b155c4345077819e20ca835d12f050209442bf916c9ffb0d04982903c9f870f241c14f69866e4a2c19a4e098a4e4b92062c3f30189221e135824c8ec73f0c8ca460584d6180e127824d054609cc94c45ff8ba6217c29288868ba714ac2918864890b12149468267049e093470f82ed059e1d8c28282db2122059c0bd81ef0ec1137e2ac92c6890b099c8974177a15205da1c3c4850b710bf62918ffc85b70a0c0c8830e83e307c469285611a0d07c62ac855b1a1505960688afc80f70bf4946807b0c0648142ff84e90502460427f8f7d0b7d01ee995857f03e20bf499685d3046e086403d8165250605f48358eab070e000c0b34165800a00a426f407b80f63da403d932b05fa4cb40f885d3046e4a0c0be860520d63c9475584db02ce41dc00b82da80f74cac15b82fd265a07c4282850b0a1213fc10c8239055a15fc15182071c123c9420e841b250644bc223841f02ca0014133807b220a47748ce8cfb12aa345c1c78ddaa33b4a24553cb4d01922a9a882ca2713ee288c88288ba9c13467499789d5178a2f747048b9ca65f4cbc0698cc31aa23604704c3c307163822997c0d314314676285919d1932142c682850b1b6e156c68e532b85fa093c130826904a20a0499585fe9f1303245604bc3819e2c0a201cbcf179a2f242018bc285b70b6c06780d3164929660688abe8c1f034c7c442db9586032452c41f185fa4a3411a830f05b607c485486130f7a092c140860f0bbe17fa996c2ad056e0c3c110928d84f24a32995c505212d407602b901ca6530004993c45f22291a1e19c90d509a612d485884f28cfb117c89b42bb85761a1c33e82a8850f0a1c07b81008d7717a435d842e8ba317442d3532589a60fb4279532380a640e291bc47f246d01be744809700de4bba990d2870902440493d487390e621dc98fc55721b14c762ab84f6a6370e540eb853c8e3f14842ac871ea6330adc846c24f211a094298bc41b0832124c22b84f2818b026c0624fc58aae16c47e2514383a64a72846c2932002400c84687bc9d5709247ae463f8a4e450a1c9c3451d563ae20a4c3410cc21964335862d0d321a2c194832b006637bc28d83e3099605241c9863e9f0b0d0c41e43ff87fe0fe42a24ed19da20d047c24ed19da22eda71fd14d1c7e41b298ac3951d014c4e02c9038a623127470a4e379c6e056a8afc39503be457a6ebc41d0832121c20f8dd6a61f4be45a6520f8716483a986d30709ed)) (q (ReplayFast.packedGroup 6 0x107c22d8455131e14044cb9393131e140c0a085b10aae0bfc0148f7b0e261c2434c8deb0d161b1c765857304ae178c2ce84e5118a063475c8f330a2e146c0e884f30a8e0cec89c85448b3b43f43f442ff8b3a2492163c141131e140c28093930a1e445420c841d0052008c20f82ff058e24c449289330b3b1f6c0c690a2858f0504011898f0a0614049c982c708a325644ce87ed08930d2474c8e4e858f4e4c0c4850f02a6050401480230356263c28082c7239223b43f591831b9e0d2446882fb0cb10b1e9c98189131e140c2d8879f058e237c27282752402094c12780f9201a1e1a163c5570b6206243dd87ad0f561f5c13a8dcf08a2112433086590cbe36bc34c87111cee0c6c163859c8aef093c128925b05260c0c138456f8932124c7c18418872f0624107865a825f098c21d812e828303dc0a0857726e213e49c8414181ee15bc0a0860d072e1ed48d6844d0f5e0a044c9850312b11ebe999824d0042094c272856785c6109e7548eda872f18340a080f70ade4de41a0839712fe267414088ed266639044f98021084e1a743f5818d05f50e5e306814101ee15bc3ef87b10f5e26041409333049a008412987e31c9e0b8c9858deb0cae159c1cb86d28fbf143c21280d111de0a04999824d0042094c97f460d828203dc2b7896312d2257c28085030502259c4a59333049a109401082531c9e1f820a0c0f71f9603dc30680f70ade4de41a088cd0b3e0504472459f884a44720a0c5570b620d04068845321ea050435187e30e2200843ef859e919b25fc180c0d111d903de2b780f7271a4de418085871322259c4ce834111da114c98392f91c8619543728389083e106420d84d108ca49a423b8519030206349b780211dd6170e06488d08a33056c0ac851904a607442a3824f1f6a1512180c0f7060212c64778347819e2422180c8cd11d50b1e6e886c70ae60c6425885c3068e0c0439282c6919b2594067937709f24e342b7845312020d042d8930702821c4c3ec8e8d0fcf00843efc27326651e3e010818102f6081c129815504ae093c46282a3257e07140da8936828306341a290671db503de46680f712c6140c4a540f78ade23349a38025004244bc12991c90ac646b40a9814112a61f9c27e8985031a0b8c1a286510caa1a7c315870b0d620cac8bf803301ee4e6a0a0c253050213e4281836722da25443ef8141031a0b8c1a286510d3e18ac1958033088e1e3a466c56f119a49760109346919b23342b7912f04a6263c27c925d019e4bfe4738e4f0fad49764808e4f0fb141ae20a857f24b923369bc83110ade054c20f841b20d64e1c286842d05024d1c101913d119a00040a6916aa0d715bc27c841b26f241aa2b7c56f125d1b8e37286e30d321c4497f83189ffb033c47a456f8ade25927e5c95f01a223820f2c2ab00aa07941874593883a15fc2d3456fa726164c1ef86610cd61a642b78ffd0ade4e4c2c983df0cbe1c4432c8deb0cc21ac4335818902a647247f78fcb2737158c287850d119a006470a843d090e10642238edb065a0cac74687e70676264c866845707121cec1cc896f0786184445c8e4d128115be9c985930ade183630687b5929e140c4bd460d81a246b22b7c3df0cb21a2c6f586610d3238140c49379068248e40ad83190a32146c306856f0f6a25fc1cb84050db94e6602c9252a72f17dc2ec45938b264e4e9c9898ea72b168c353436184e20c3c21d836109e54e4e27c8986a723034447345938b2624ba9c7c8f5019e236a2d5c0cb1185164e9c68273049a0624129815b0ca22594364869f068240f428d84470b5e164c2d58998a71b263c7e5c50312a913963f385030fbd0f8e2fc8fca872f1a6c353834106520cac6f783730632132c1f183970956119c272538b920e4e2606788eca70f4de44c85385801a3a229c1cfbf032a18529c0c005264d0e4e1398fc684b309641c942d18836140427d824f05a20a629bfc18926fb168c8c8937b8d4e3ff29bcc50126ef23a40678902a6eb062413a8e36a6e74d049ae537181a223a28e4d1c91322140c4ab536f8fce14043f54615800a000c0248043012e08e430a4ec983aa0f7c6d881ba8bbb094485385dc8bef17dc16b8ec8a6db149473b536b8aba4da62948df48bd7000c13380ed049e3ecc073457792f213e44bd42c78aee15cc16385eaa3cf081c8a14eb783a63ada8e1c6550cc2421286fc38d23ce437a048c0091ca5019e0e980ab1dfa083c32886550c7218d4033809099af060410386308b47381432b90c48b0f470c0678cd682ff00940bf4299883209342c382990b4616f29b3c5090a0213ec1358e6325aa49fc72c824d049e134493482d108ca168c2c34fe98a463fa29b2c69b0a654b3600a83a90641455612991551d553dee0148fab259a445203cc0791ef5402e14a829b0499069e14a81a680df0084278835f001e4334023806f02f53a661298e992015191e1838646984f309c0515363833a3eea9b0c29724f537d66fa8ef4a6bf0724304824ea4ff10f421f850ca1ef0ac493b830e9f9716c42ab8fca9f5700a493f90f71f554d76764824d04f20c3a868d0d1070a0e8c27943d187a213ca992c1a5061d42661a78455066d191e12084e088f713b423d86471cbd40fe227877685430a8484c43ad875a0c82262c2dd0989154681f85510669308e61185091a45) (ReplayFast.packedGroup 6 0x14b438483110a1a4d0412782a30556250c0d481b78a4a04260ea8e6c812f00849998109012e49f413e935d0a8e008499982810d46042412782a304fa09e43b2809724fa4d741038521128606f430f8795068e1a8c290855d1b6d030e4ad88f9091e253204bc021266609f413c8109049e1d940ba86a30a5a06dc283800f1d12185404b805b098a03bc18e831f087a1104023908f0472030c1bf935d2465131613e82790eca0a0426282cf026e053415c84e7051506de351852d0e1206a435180212666042438881d512aa081c084824f05461a8c01093330e2214940db82810f3e08e425882070212093c15186a30a4a06dc30f86dd040e042412782a30d4614940db866d0d32008499981750a5a1c242ab855f0f5a1eac27d89968f571eac28647ad8f5a23923d7c4fb0f570b4420f927f2642411c18c479f80424ccc14086a30a4a187c13e810926ba1e7c3cac8ef0f2a23c23cfc02126660424140827d26ba1a8c29280cf1212242c3cac55d0db91d9610a871385560c3a388c24f04f209f4388830f055623dc06788dc8e2308544a1410982120084999827d04f21ef412481cd04a6081c351852d0e12250c48d86a30a4a0754776815c8ce3237c90788e282130084999824902ea1a8c2968709050209e413e80030c2a495404b810704d6098c391830f008e085419d9097021219c499982810e22265c38988df11c223bc2cf88e48e2730fc351871301a2257a389c55721ea1a7c335936d09be337a388d333050209cc27e8987132e266447587111d1a113c229895e8e231c4c33590f512c904263478e6a812f000c880810909e2025c977470980424ccc13c93851f7e065400693830e12099c130872302111c267668613049d121600b84848e0f1c2c7bd46a388924dda2f1c2b7049e177c12985e31f19164e0149150835306a446c40f389a2111c2d88323068240f423286a324d211dc38887651d1a03cc1398795201a0942272c27508a64a9c81e44498a0a03c6078891a8353033c47940f182824e4c4c78501035203c48e4921512621e3c383897f264e117c011841926de107c87e40f1931e140c07888df089203443da444981e2263c28181412726143c28081a9242a2494993932908be008c20c84e508921eac900444984a6095c126824f118a09ec7d98e1e81e305049c981a9242a1c2407888db11ca4c9c22f802308321f5c20f844881e305049c9898f03521c243cf80f10b26008c99387ad819e23fa078c7870dce1e3c0c4834921fa3a6471c920101e219422c9c7090f3e0624280850f0fc6117c20c85930ca236bc1ef87ab84e6093491b91f28b27056c129824d049e40dc2c947878cae38143c3479fa42a3ff23c7c6930d3636bc32b878783121c3676f83de835306a4384c0d101a6235a383c5010601146606888ee835306a44be43ff8d1637ac1a4818d1c72428a1fdc3491d324c2a163ce2f1bc6379c0e883bd071215141fd833483534e4c0a0898f058e06a44cc841b07fe06040c681890a3209cc7d5938e8a33116c22a84470a021c1c2798f2109261462383c60d0fae033c3ec460d80460d5419a83f30096011c9b0860c8a2f237c06788f887ff4e4c4c782c70352266420d84470a020ffc24a84930a2e146628c86e391c6033c47e45198a32151e47880cf1215146629387772715145e0a0898f0a0209cc7d585170aae4e3c13a88f111c61146293844487ff266422883ff125e09d4475451791da09d449843ff88a20504163845b08aa13cc9c9898f0352266420d84470a06140428b91c911da24c46e793751f8e198432c825303a21a646f5868b049a093c1768fb505060ffc9b082950a8e0c5c1c485188a8f472419d834900964dba28bc5b11d1a1c2438a8deb0d1638147f7851b02e2230c492834902b61f6c129824d049e0da4821445182820b1c22d845509e64e4c4c781a91332106c7d58517228a0f1c1f884511ef61c246f586c70a02128c8aa824f1f6a3f6228bc1412726263c4cc850120f60cec9c585b11ef6417c28d45158b621b8c28d44458da61b746f58e05218906a60d484b085ff032446941a982820bfc01182c71fea107c22d8455088e263c281939308a216c42ab81a911be448c4928fab1ef61c343848dbf0d161b1c765857304a6095c3c785e3049e231428d851700163ccc19d854709e60cd41f983ed0f3d06a62d880231fea107c22d84550f5606a419a833b06aa0c6427986930d2e10ec36486db0a363b2c0c48f748353111c22a845b1fea1eac2ab8023083e140c280850f02a60cbc0d49027087612fc9908577088a052c1458707049a09cc74687770e12483428a91231ee91c1e280850f02a6094c1658ecb04e21c1c18686571db23f3c0ae44458a02054c2228273049a0b2c138830d053643ec02544458aae3a3438491e10f0d06a6197802308b6115422284f300163f4c1f980470aaa402c0d480e3060e39423d5c5570b62008c20f8fab1ef61c4c38486990d8e145418d83190ae6094c12b83890676178c12783350f0e002c79984f307e60fc43cfc047127215123c3c8bf019e2302228c451131d197e067890687670fb41d9460d8016053a2cec55d0a4e1b72228c501132d0bfe20f82c7088e263c281850127260bfc0c484510b3a472447687eb247e373a2ced393224646b43dd87d685ff266416381411fea)))) (q (q (q (ReplayFast.packedGroup 6 0x124c0cc414f817a09440e28109012e030c071826b09f6053a0b0c0d31da5053e0a781611f2624a20b0c6a30a4225f499a8e771bd636bc06988f3233e24020a7c55d0ac22602071c0e304a20b2c15881c5044e3f4c186827081c70bd437540c3817a025c0848023001a096c00381c504a20bd414140bd8d4614b42e08109004614840d480e309fe142c28490c10d0a05840b1826704b6154418f85f1076a072409882a305620c3c12380bd029e0ce419a833b0882116c9ab81c3090e030c263841f0da63fa46e88973209e231a0e1c31f0dc637a438f8956829f008c97683db2282136420d8303066d038e08481a90d4614b41698301061a038c11f81c31fa609c42c280230c121a3c0a7833521160cec12b414f821206a4351852d05a60c0418680e303863f4c01186090bea0cdc0a784588beb04240d486a30a5a0b4c180830d01c6070c7e982710b0a13ec0e8809704a60cbc20c85f5122e23944c0892926ea25e22fac6a30a424cd46f5815d1235070e04b81c31c39038e351852d02120b4c0d48301061a170401181cb0006015402c85f5066a0cdc1de81f709b2128c1ed83b907e6452c02381a50c7e141c86680e304e118fe351852d1e46106c3388e090cbe260447f855d0c7d19c64b680d311f9197e3518e090716253a2fac6a30a5a0cec1a8835b1e46095e22081998d46106c24386e30332033c6f088f88333095c0cc444192fa1584068819886070cec3518521077a25f499a8e091ba2231c8c7894c83530aac0d44301a682008c187936105361b0422c835b0a190b4e18183070562081610281c883530b4c0e4411380464c9a084c5c10d4614b40d483010212044c02c932f2716093c1268059039624e49cc84930a120b44927876f0866440402584f31d3a43c2089c109022619c212bc55d11dd044e220830102121b8c351838b0a42044c47688d705a2123c95e41138cbe093413986a309f61424168841f0f8a1a4c6d780cf02e224040c488f282130c0412782a30d46095c38f84872732106c20f84df0d3204243e288fc82130c0412782a30d461c7c243841d088e137c33581a90ab214842f285c1049a11041398e771b5e1eac196817103024e6420d8fb3205e0aac29685f505da025c084811312ba008c993832f05061e7c1869361001a43048d941138f02044c3cb47ab8d460ef43688905021225c23cfc023049e0aac12682ed264e0a0c9b084598092012c00184588f2b06242ae844483c300340f092708ce30c048e593892396141c168843f0196231212bc301049e0a8c351825702a6142c8dc81090b56253212bc301049e0a8c35182572372042448a85ab80b2494c2bcc4870e3d095e220824d0ce2093c1808441054609342d585590d46179429085c10e3e1b4c24386c70836107c2bc825702aa377c1c490f9018613f470a88ca8b5709cc2d54711a0164c92338c273031216ae2ac86a3091b148473e4301888206a412782a3049a09cc18085ab09fa141c28586710d4614842b08e771b5e1c4438f848d23720f7c4804711a38e0f7c48e45ab91f2034c4a743018352093c15185ab0ce20c043518521266a374438f8425090e123424488fd209243e2338c6a30a4223fc4bf81090bca156438f896d0dae121c02c90f90d96072c1c492028b57093413984410b5619c236ad17d0cb119c628484fb0d46148447988ff120215842e1c1891cf916ae06984c5819e2392220c09711ea093c15186a30a5a110449884fb0a12034c49482d124fe16aa22cce850395110647a86a302121c7c4938487091a01649298928835306a404b938e8353093435185210352157436a41a9849a081c13981a90a0e05cc6d786a30a4239dc18ec559132d06a6126824f03521a8c2968613040e0aac17682730882116418e84b185b6059a22cc24d04e6081c12781730cc21a646d786a30a5a184c15582ed0a4209ec1878723046e059c4aa8e770ab21584351852d12fa1ebc4cb4441849a093c0d4820705560bb4139800d00160c7413d830f0e4608dc0b986611b5e145c35185211cee15642b0897d0d321a8c29692870f56012c27d833b260e259a18ec6a30a42247c4ac896902e636bc73b8561063e260427d937f131506a60e282ab05da008c7e98007001e06a418e84a704f612c218ec023040e09cc04b81730cc236bc7028699063a110413d8459264e44041878723046e012c19d84c50a2d151e06788de898b1a8c29083171cee0e2c2b0896c88831a8c4ac8ed712e90c76139820702e636bc35185212116089c1868e770ac20a0c20b87ac8353081c13986a30a42157473c41998d4614b446b86710c7e238a084c48f0e3d025e010933304fa025c0bd93630212250c155935e821306a4010809702f606640c0933304fa4d8c83086a30a5a1c24140831d0a0e042412982d7088213147558920898b0084351852d0e12025c999827d05024d8c0848263098a0bfe17f88ee898b0084999827d012e4d8c351852d0e1241840bd8181033206a418e81090a0e094c1a385250cae098c36e85570b8646f2220d33305021a8c292817b0302261c18f86d30d4637ac3638347123e4bf448e434783aa055a084c24f0546246c351852502f60604084431f8ab215744ce431d8d46149429689110a1a07549a0824f054639b20d4c021012e05ec0cc8181266609f49b190610d46) (ReplayFast.packedGroup 6 0x3b2c4ec42c79eea0b1c5d48b6d17020934129937515810b1e7ba8bc5058e2ddc2ea8b89170a3f0e1c592b9049a2dfc12981d5043d17562ea8bc49f7307547dc87b48bab4ae42ea8f83049a094412982a3204607545e9937515913e0e29590d90da62f4c6f58e999d3209322eacfdf1f310b1e5e28b770a023e0c5c38b85171a155c2d892b9049a09445bf82530a564c2c16c8831083e008c20d8f6b090e17541634f838a022f145bb8f830aae4ae412682531f323ece29586d31bd637cc5ea4f9997324dd455f4f8397ae2b347bdcfdf26e93dd67ba8be6845b148c1164f75975a2f1427d8f750abe13e47bd8f831f2743645ee4f8fa542274a7c1c55f0a5d3dee7c18f7a9f1b4ae4781452f849a4ae41298b9b173e10942974f7ba5722daa7bac4fb0b822f147ba87cb0f9a2dec5d88bcf17d613e45f0852325722e8497b822c9eeb13ec5d68bc509f23dec7c18bdd07163dd486c4f8396ea101c86c4f7b89f22f1495c8edf97362e7c291855709ee3d2c76f4f758aae07545e6824d04a6087a7a5c38b0046479278ec55f1e332f7486c8b9c9e2f03247754f03975643645c94edf90662dac5bf8edf1ddb061c73e4eeb910e297a76fcb7f04ea2afa769ce2526e53b2e0088ddc9d53061c36e8e7d0cae09cc7ef82e29d3b112c1a28edb20823e420f2c4a70562079274cc2531be53a36005826b110e089c076810520853a1e0c38e770da636bc6f58e8582e23a0e7f092ae8b5b1074128857f0b5939ae29484449ccb111c19d8f1f1c86119420f8f189cc33e44863815a9ca312ec2514e4f80aa4d0a720d23f1d1515a62b4851a9c3b27cc19a454f86a6153c28f4e0da2823eba701c24d049e0bb41418295052e3baa6ecc34121ba4cb42918b790a022dd26b2c4951e9534fe1a082fc99db148c528c38b0f61212e29186d886bf0d7c42547a98a4a3b9a300cf1116e1165620e906b0831163e52880c9157510362c484470c021032261c6a71c0a1a74345818b1d16163c28d440d8b3216542c687a8880f2dec2ab8b78880b372441a431589ea101c1958405081a3a1c18a44078d3a1a846e886af062a101c3084071898601c409b4c5d861e066c1414c3f9446356c1e18d3e962b136427883cb08c927ce22a91e89327380c0b84119871e075c29181590caa39b431a86b1023126461aa84f29317034c5a449698b4e37642d642dd85ba495a49cc9390a89258e98b8499083508861778221057124e627c9044923f00647fd843d1cca0c8203ec053087a24e448f807d07e60e0a49cc431086e40ec20e410986420fbc08443d187920f4218fc019087a3fec1908351003224e421e845b06420d3419792c709e612ec18f495f8ff2062c50a495989263c5a1a7c34f004642c4866493988620d3c1908001228d24c659d8b330b622ce2178c2f1027d24a601383329243008c199491f886218fa48bc01901dd0f361e691da8cbf115422d839f122e11541e38ff30cbd245e86b863f06fd1b8e371897b03a630da371c1d70dc6245a48ec3530703015c31f84f3204e0e0248ac0131ca5236e46d908c91ff13cc892931691fb139c27584e909a213648b7855091ef015c01380a126ae0cd246dd00b05560ac48289082919b4994187447b919a2ce223bc00f08ee11d423d48d3801e007c1ae80b70089233659a85e516792316007835111820c848138e5e8df7115422d8351075a13cc96680bb087a4a3c37d43ad802a10dc1d648c383aa1862460c34d004643341f68f0090a33d5c8fe8f1c90970d74279480b8cda18d46e547ed8142031c7d183071f310e7e1cf93388217440493d810a8fbf117c8fe47db89a213641bf47d980ae3f0a3ebcf1709e5192e32581288f7b41e425b901c87c70adc128824f1f2a09cc1f147bb85ae3aaa3dac6b326c91ec622f930121d5164e20c859308390c0e86a8303066d1ebe875845f0b2610623d6c44d18591eae70292a2867321444258339031a31723cfc4010ac2481a3cbc0d101a62b423c0c0cf16411dbe0688aeb103a062c58b431f81de0c7c07446eb81a22b4222cc39508b11a3e1ca868e8dc7077c0ea893c8d831b046c3852919811b06290852519911a3e80283168d0b3a0c840465f883618fe24c931a87470e8c1cd84f28c1f033c5d545f59072032c40545f181924d2a2c2c2751c01154627983bb09a20dfa29ecf03062d14c60658bb0898f033430780d11471116670690ee8883034464943db962a033c5d34357a4922c0a19cc18710950c7e14e910286070d5c2794301819e2f420e7c66d0cce18d435280690c8214ea0c9c2f505da073a0c8c19103260c3a17cc27923190b4e0e986571cc10a6e0678b4884af3f148bb8776848f0e2c29e423f863638ec34a82531b7e14c2113c26b049d087e0ae8e3b0caa107c3588f8f0835085e0029330838713c42758cec8333066412841a98566094412782f90333176c7ca41638aae157c683414fa19e484c2908d6e821341941ea810925e6106a084d12508fa13ca071c217043e1ef49739230818713746b2403b8076030205ec1090d4614b405e80c301c601547268217043e45cc007830f2682143414f829b21660d6c89d40e3818602f404b810901c6097c8b18283017a030c084809701c609ac8b1826504be0c3c11b82390b0a141c011814f228e4454943845b0836183402584f30676)) (q (ReplayFast.packedGroup 6 0x2fac2ad8e7c8b432e845ec82730a022f842a0c1d524790f061fd8405036e2f145bb85a10bc60f045c68b870abe10948868b89056e093c75182530a8223d21e0cb770bc614341e0856d84e615b21e0c5c104e60f045eb842504e60adc1278ea304a61a8c1c6831b1c761a4c0e88daf1e8207222d0cbc50e4e09cc76381890abe29642958e7c8a83430c1c6870487f710140db8273178a0fec5bd8b8f179e2f642a08ba10adb3edc12991188a832e3c0c482730a563ee45f0850117d606247db923d1cfa094c2b681d30c06390448489d91b92210a211c4230a190fee0db840516ee168428681b7080a2f145bb85a107f6108c0db4515871a3cf2211c2b724b63d7417a854103910fee5bb827307f6108c5c48b8d263e2dfa211c2c70846155c5ee8bcd0c9e2e7a1fdc27307f62e145c68b7f170e155c29586d309ee1ddc1ff86b1088e20c420e8419090e107c88f91091f9a0ef45c1833b12410fee13983fb0d22145429587c90aae2f5c5de834107be4c1c330451597322e7c5ca8189068214523e4ce771b5e1c561ef8bd48d2f155c73e43fb8a5a0fec29587c70aae2f5c5669375247a094c0e986030892275c064804f004e391453143fb97322e7c34b81890b621b9c38a83fb1eee008c41947c797aa1c3e0c484448d2f1e1c5cc4691978e2e5c5da9355179916862d085e3856e093c2c18eaa8b432f1428082c70b422e145c4864f16fd168616382730bc61684139869103aa193c94d8bc7139e0624013815923de1952348cb99172e3e6412982d10f1e3dca2f1c563179206a45648283052e396406491b68b433ff40ea864f247a2f1a211c2c71cee36bc20690d907be2e62206c3df17a510160db8273178a10142068bb10abe13e45d58f030a4639dc38584fb056e455c1278f9500a217e447c85a1071e103c6f3440d881a10860688ace881b09cc2e08bc50abe2ddc6ec85230716436427d840d07822e3421292cf0f8a121c34b86db0bc50f061c585230abe44343488e770dba1b4c27b84250842108c531869f1b5e1c2c32b8dd10f8e1f2418b8eeb177a112c0b9833d065a16841e082e90e1d3bae76f8fd3210a210276fc00523dd10362af840d173d38760688ac29bb313e40688ac8957b013c7224405880a2f9a529d2f7045910165d68b8b036e10141398bc509f213ec5298bb517922f34291838b0aae4c7473b90d90d6236bc5cb840902e6273c10380551c2d294e5e28b7709f213ec12f82c71dd62f74327c38b0c9d10165e28b7709f210145c28b890a460e2c12f8b7f0c9f0754529440589f2193c27a855709f610145e6838b04be3b7c96c8a539dd208fc7a68378866f009c70e83368c9f13e427d84050a46436436e86d309ee3b7c32b8dd10d620adc7a5824f0a66415c41c440589f22f7212fc2b70352496a0dbcbe7036e2f1412f8b6917022e0c2028b870682193c5c2859f019a2e344438a528c9f2e0c5c08b8706824ae47e18b7f171214ac2808b8d263a19ac2ded0f5157910162028b850abe4ae45bf90d909f22e22202cb6909f23f0c5c4425f978a097c20285bd0c9e157c95c824d058e094c36e86571be61be65cc90d917a5193e5e2825f080a16f42af864f17522e940c4844b257209341288b9304a60a8c2958db7072e3a9c2b38e77040e272c47c88350d3e3e846f2464f8abe4ae412682530c9e112c2808fe90a564374763464f976e2e546f9852b0c9d16f62af8b6d16e62dbc2258dd8880b097c27c84048a5f2ee45de840d884a4432202cb770abe2f147c6855f178a4ae41268253058e39dc36e86d31b5e195c30f8dd1255e056c0ae8181226613ec29792d921b24a8474a883d1f9e274a163c5230a562e6a12fcbc5058e097c5d48b6d174e3e4c2968501175e155c20292b9172510160c48ba50a563a9c1cb8e7701ee272c87f840484bf0b1c5e28b7704be3f7c95c8fb31fb23e0a12fcbc5058e2ddc7ef825f25723ff212fcf8304be2ed45e38bc903120d0437c425f849a0944129825f1eea16f40ea840d177245945e94ffd97362e645ca8ffb87163fd60c491911bdd3f7e280852d25720934128825305463fa42958ff5176a2f1c7ef8bcc9feb3fd42ab8bbd17ae0d046f993070ca93fd636e8db70cae083c6f9815d255e27440e9883b1b9203da7f4cb99172a2e7c7efc18906823982163cbc5058e13e47c9cbab16da4ae45c98f931e050b1e5e282c716ed3f3e19d9244858f13e495c82c71f663f3c7ecc55725b23dd27e7c52b1cee1b7486c8daf0cae187c126825104a60a8c9508e3d255e274c8998fcb9b9220f27d9cb971dd72e6c5cf85d58a464bdc98e42c789f217541638eeb1f2707547bac24d04a2094c95d4eeb9dd62de60648ac88bab3e4c163d2b9173906de5e28f75058e17545bd8b8f17b2062495c824d04a22e8412982a30a5637cc0db8deb17c21b4c280855b17d517565e285d5170e2e042af92b9049a2dfc129852b21b21b645c486db0a02430c5c645d58abe2f142ea8ba916da062495c8b931e0614ac1cb8ea70a021b744e588f9175e195c013804f1fde391452b45d5978a17542af92b9049a094c7d98b9c8bab2dcc2af92b9049a2dac129852b21b21b645ba86db0a02430c5bc42c79eea2f141638b7b171e2f640c492b9049a09445d0825305462b3c2958df30c36194432989091b5e36fc06492a114ca) (ReplayFast.packedGroup 6 0xe1a36ac84517da2f6c7ea84470b7b448c568424b96ee0b2c05e841306ea141c01681ab030e1004252855f178a1bac293859d09123bb432b82730496056a2d0c0cd14cd102618f843d1faa008c460914708b61cec3eb437596ee02f420984fd06ea2f142048697178a48ac73b86dd1d0e36bc32b85bd0b8e173c2d083df0d6f003c36e8657176e29745eb86b70c3a274235bcdc91c9a24047f68b988b4309d42d045cf907621048cb88048b8f10f44178e148b7b1a5c5e2922b0dba195c73b8daf0b36168413a83df019229722d0cac7159a465c51c459b863e10f470a90270832116c251441388262f9a2c8d23d0a5f09cc7ba441385962ddc05e8bc506ea140c209855717ae0624297856d8ada4ae2297d2d9173e0e4e1c98f748827140c12f82c70df239dc0c48daf1b9e104c86c8abe882706241638e771b5e373c564440d84ea48f21bac50701790c4e2108bce859713f405e41b794c6032456640bd975a2f9c05e8727059606dc05e84011ad22f141ba840d08260c4c2ce8e05176e06246e78ac288272f6c5e081890682112c2cf8663019a2fb4139888714cd10365e28be9080235a418984f909f614ba189c5270db21adc244844b1c92104c18986cc880b0bb415c830905050dd616581b7017a10046b48bc506ea1bac20685270912033499a8dd11d0e101401183ff06763a547e68317083e0e2c52f8e8d17bd1036293848909ee1ac492680cd0b3a381499a8dd11d0e103401183ff06763a542c88501120e396c53145918b3a187c702859087ff0ffc19a45918a4e122427b86b1249a1c3c5cc890125424b0c4e8440d907606246e788148497094c12582a30b9e16442cd87a1213e1e721bacbc506ea1baa202cde910790dd62008d6906e90ffe1de8e0886eb149c99a8deb1c120ef4859883f1d063bb2165cf11017b02f45f340f78f0e1ed205ec1b7178a0b2c05e8b91170a149c2ae80f7170e39dc34f85bd0aba2da4293837517121b4c28a850111ea2e340288fdd07fe20c21bac6d31ba213dc8038edf1d5e23d47ee883081ef02f45c281b709f22e245c885c7178902f616580f7179609cc0db8bc516ee0dd405e8921080a10342ae88f8881b2f6c5f187c91782062436a440584e62484206855d17b62f8c20281890cc2196434c8deb1d5e054438a440d9cee1b4c27b8daf1ba21ac4299840c817b09cc5e280bd0b42149c5ed87c9178219841a08ec48b432f142a082731cee36bc296851508923d047e840bda45609cc2a08e771b5e3bb428a8405139e490405e4375836e2f1491581b70b4206dc5bb837509f223e627b86b10da6374473b869f178a145448489b111f229664818ac91b92114c36789d2936314cc5dc490984e63bb45e2883d11f3443420f88d7883620be9a2841886eb09cc27c84f70d623bb45e28515105e42cc1de88d7221a3d341ba48d7a482240a417c9b117891c565f188451212242a07bc2cb036e2f1441780f716e210265e38bd10312167470288f881ef2f145bb80f70e2a10242ae8bc117b63fec5f144098e2a248427b86b10dba195c12682530a2a37cc9578901176e2f4c41d8dc9071610244e8471592421c5446b49218a4e148c5f148d78dba195c12682530a2a37cc95788d7120103de5e289210a8248ac07b45418a021a5a07bc6dd0cae39dc6d7852d0a2a03dc7e882070a8205ca490c9211789273e1ef883a9243093412985010d2e24842938bdb26ea2b42490c52d0dba145432b84491be64abc46bc0511fba20ea417c2cb036e2f2c5e285a1245620bc49088d6936313dc35886d31ba214cc41e48d7978a13e427b86b10da6374436e86571cee1a7c1268253255e05740e888d70a662ee475e8ac891af145473b8daf11ae3bdc10381cb00aa2752490cbc5136248ac49049b189f61a5a490c4f909ee1ac43698dd10dba195c5e2824d04a6145495785331592240c41e80c900a23f4c52f49099dbe3f7246bc9b111ae372440a482f96e22f145be84f916ea171e293855d1e7d0b2e0db8bc50596171c5c547c784a649ca2decb83068216f22e3c5c70bc616843e345c78b8e09cc2f18b7316fa2dac2ae859d1bea1b4c70289c51ba23a2c4178dc9003e23cc1c68fc9234a0c5c1de8f0f16dd171e2e38b7691f3373c56247c987be2f6a2e3c5c70e2b15745688f7b17b5171e2f18e770dba36bc32b87150a8309d474c8ac6880b2b4478d8bda85972f140db82cb17162f2c13985e316ee2e742d08df50a2a3a1c2a042cb97162f142f184050d2e0b2c27c8e770dba1b4c6d786570c3e37443e485c716e11f26126825104a60a8c7d992a1037644cc382864f255e3f2c4e9470596de2dd44e2838b1b9241b441742cb96ee13e41658bd1172e2f245e6838b03aa377a165c5e30d2e13dc35886d31ba21b7430f86571cee36bc2f1824d04a2094c16582b902ba0c1496b8271002237742998f8f17351a5e2ab855d17d9171e2f18d6917a22e5c5e4838b03aa37a432685c71c791a463278ac88bc7149c2958ba28b4315745f44541907e108e4828dc913a91016126826b07810fee0648a66878329840648aca836f0f045c08405036e0fec211850104bd0fee5b68ba903122ec41398bc5172614ac1fd8697175d0fee5c98b6d175209cc280854117550f0620281b707f60f045bd8b8f17b215b45ec818904e62f145d0852b0b42))) (q (q (ReplayFast.packedGroup 6 0x17e415d8ac0848f2ddc5d68029266609cc2c98447058e091c2f7832584d610fc1684247858e0c943bb82470d6e2f7a2f7c6bf0d6e1b5434840b988b61154279802913e6086405c9030864b2e6435b8bd281e7057c0798215a6860adc88c92b91c4a001485b821502f618240e44215842a4a7c2f7830e81e71404116815f178a03cc5d48baf172614ac1928ba50aae39dc34f8ac108a63b6c3bb87e710690c962ab87071ced03ce116815f178a1c0428083250a562e645ca8b9f157e0d042298e43083e106c20c909f01e50c9628083250aae2f92192c5010e4e14043c7933304e61af4223841d0832121c20f8de31f9a0c945dd478f80423b4473b86dd09ee4c1c7e686c90cae2edc5de8e39106d1c9e5b9840715762dbc22990dc8e0308b40af8bc50afa1c02059c0b301411c062c9844700524ccc13985010d7b2f543bb8be4848f2e643bb8b9e845b2f2c5d68247045a2f9c5e284f917d2157449088d7083e2eec80b910d0a2a3f343358a591f09091e1238bca8d6f00a435e4247975a057c1168b77178a13e42fc84fb12422f945658bdd17d2179401491ef01921bb453082471cb6077c482407380e60aac0e345cd871a074c6dc81bb0dc2087a116cbcb09f617045bb8bc509f217343e587cd17622f845f5822d0a9e2e822e6cb7709f213ec5e285cd175e155c2a78f028b9b13e42e68bc48cb713e42fcc387178917362a784f9070f0b1c1c38bdc8a9f17dc88c8eab2571135662e830f0a9e13ca211c4f306a60cda1a6c2a30b99057e5c580bd9e0e02f20abc4890f59054600c843d1c2a10648b5845d1ca1044e2918bdc81ef141c22f90eb083210c426a8fae817b03dc5bb834d0a0e2f2c38080bd01ee0c445e2815f24561c9c00786b70312140c2118e4d022616f436986d90cb639f46f58721040e09cc0a885ad049a094412984790546055c2d481d10bf2072c02891cb20fa242a089cbc517c62ee45ef89d30ab20f0c73b8e7d0d3e09cc089832c884706245f48be5173a156475383970845135626a89688d6f2f145ed8bd7176e156473b86b70d3e10f470a8419088e117419584a30676409c8664727978a057c38087268e7703245314727a4561cec39347879bd639f47f083468e772fa45f2883f0ab23aa2393cbdb17ae20ec343c5591d0d057e38080f70a062f745ea815f0ada2e720afcbc50a4606240ea85c10f7e1f0c1c9815e86d70dac27784a2869b02f407b870116ee141c5e58bc508be43ac7ea85ad0832121c13984310d0e25a400284d524d63ebc1a685d726864d242be824f077a094c1bd92010d5a36bc4e747159e521b3a387c61f23511c0627e80f68df30324568855915991afe52a80c9157d1ae690282508bb7032453040f79e0e03da209c425220d0dde2ad84f70d321ae474a8de3064a3f5a07bc0f717590aee9b383768227111c2d640f782262f142098921057603dc5b88bc717920e2c2ed8ff51769176e1c585db1072008c3c3878f0d661c022edc78f1d5d03de15d8113082602f45bb85db04122f1407b838b1fea2f5207bc0f7176d176e5e9818917c62f1449082090d7e2ee4564855906822f7c8c88319083e1064223923904e63c5a15dcbcb0826044c05e82bb16ee176c5e289210df22f741c58bbb09f61c3c38a8559159a21041c580c91bae298c223800b1bb639344eb4715908a2b441c580c91bae299c223800b1bb639344ed470f830e464483646f9978a248479f86bf977213dc74385150cd61ac441e89031b92274c1e18f2b0d9d176e22f91130b5a10648bd8273083e4d2419d8e2d06321a4c34c8daf02e2061c41e884509be210215dc2bb0bb505ae0b5815a85772f1449086bf0df2193c27d82ba8e0b0d0c83446f992421afc5f1855923891b560648a5e81bf0d0c06f46bf9d0e39dc36986d70a2a36bc6e88dbf0d5e14cc5cd883d12064a846e489d28bb72f145ba8b6b19da2df449085db0ab247622edcb6f16ea3bc46f486d30dae0f0c6e886a51b7e1c1438188f28b8f37ac6f94413822602f45bb84f90b8e104c5e545cf9b9227422e3c209179516f65f4855917c916965e0855917790aee5d18559173d082622f841d083245ec7d7868726923ea4275802306d9057e0c481d50da61b5c32d8e7d1bd636fc104815f057646a22d0c40b063115f62958b9c82273c1c08944c981a22b32252c523084a156c88541139796044c5d643778192295a089c37716ee044c2094429a232176c95c441397aa06249be8bba822702f41bb8b770226117c20c90eb0a1a3c8c2be85a70bae093a089c45f21d6044c2d68273206e169c2eb824f04a648047db883a86ef104c5e5422d871608b434c86b10f8a0c5c1bb8611085210ac1f284c90d7d104e27d80bd09f22ddc5ee84a5175a2f1495c84130b4a375a252cbc5175a17045ce8be50f7e1f0c52944138bee38a21c3c64f1739092e5bc8a5e817b2e2c5e2841304962fbc2938b7b017a141c5f5855909fa2f640c486dd0cae3fbc532831306eb166c2e342cb94ca0324567424b88260dd45bb80bd178a0b2c283824b070e12942af852725d239f2252c1891d8d0e1e5f68bc117b6112c2de424b96ee0b2c5e280bd08260dd420084a50a0e092c1c385a10b3a195c37585ce870f141c00c86d50b3a122432b83870dd70d4401183fe870f06ac420883b0b6206240ad87a104a6) (ReplayFast.packedGroup 6 0x7c72b45d7819e2c6a2d7c0cf165516068159063093a43ac22d85ae8a7f418c22d849d21d640ac14585810bee45a429f83c708fd173e139929a8127024c2dbc0cf168516a60678b248127024c27d849d09f213f4831902b0b5223f487585af90a212fc2ef87df0bb116a6815841f26264c8c4898d4319de25946549185072a08fa2b4c0cf15fd131e2929314836b083c2fb85df054606d433486671b5e37ac7f18ef48127109c263814b0ad2024c98c8cc2812728640c4820f089e3fc44be86610cb21974029863b1bd636fc8f88d810a020e9c7de8d89077a3fbc0498159154202a40e8801100fd15a60a58189093a4c8c98990eb0ad228bc4df88bb13da09d40e98fc68ad315a42c7c0cf161115a622784c9819e23aa263c4271a6a4c149919313140e2594654844f83a64a5a213c0cf169910860c483450ace3f8433144078d62447a1ffc3bd23f63f321f1c0c9158d0d3e5c7855717190b1e29581d3071a08fa0afc38d21cd055e4ec855713ad01be2ab851480db2e842ab8b9e801f057c007806d00de0a049a3824d04a21ae4002829f056203c63b2905502f101b6163806f001e057c5e2806d1b86055a036c06f058e01b4078431388a61dda163c2cb00de03c416384070a0e0c4a163c15f01e2003c6e18029058e0f8c1a88fd520f63da426c83b9069d0f8e0af80f100de0b1c3008be7178a141c014922b17963b1c2648e771f561b2438582731eee1ddc0c6844f10290b1e0af80f100de2f1428383750b263eac223827324560b1a1dbc69706272fac2ac8bee82af0c4c9158be917962b2c0ab89d4862738745da42cb89fa03c2116c5bb1e9e0a7c1264113835a36ec1e59187205e412a037c00f02be03cc037407182be4854037c0f1001e2f140378503022501be27e806f00e2141c28184c91d8e0f8c21040718a0e2f3c5e68bc70a060f8a037c5070a06153a007c071001e03c4037815e80e33c1c5e580f1001e057c1409347225e42ec10184fd04a2141c012916d0bae3854138830d201608940bc406f89fa08b2024c2730ebd003e783800f009203c45e5806d91ae10f41e0400f809203c400783130b360b2a007c00f0802131c0af80f1084e003c200806f09fa2f140248029080e3c4403885e31d4a3eac13983b706a23f540368f68876f3b1c36e8657076e210481f8814876f3afc0c6825717bd01c62f18ba317362e7c2f284fd173216c473b86dd0da61b2432b86c70dd60ffc2b98833067638e2037c50701e1003e2138bc50092178c078815f0a0e01bc2b484fd00e23f547d5844704e6003c5e68777178d01c6203858f076e01c22c7cbc50032166c27e8bd117922f345e381d50bca16c4326884b0dba0e2436d86570ae63afc20f8eb5107115a60788b970b361afa213c50301e1101e2838696876f1b7432b83b71072296c5e3818d1fdd0ede01485932666111c13982c788f206de064851c80e32f342cd81b680df03c45b8859b0b1d01b627684f1069e01b41db404981e201245e284210a063c72024c0f102be2f1402480710a0601bc5cb8bcf179243642ab8507179901be2818507058e101c27e842717422f845678bd903aa0324532843d00de106442184470805109e27e855717ae2b3496c84530806210439d806f9c4a10f470a932b0832126c0ce806f08c9100e2138eb8858f140c78c4071809203c45e28bbf172a140c5dc90d90aae141c5de404982be03c4281802900922e5c283840280932f141638070801f00a499985932132003c2048351000e440483d80450092090404c86fb21f501c601485932666111c13984fd0a0e11e4064851d003210f47988ea526561024038916a8a3b299452e877714c511e65678ac70eee2b321fdc02504323c12078cf0701e108ee27d823a81e303c45e5422d85024d1c10182510042147415c40f1975a03c411683fb02be2f14140912f04124d1c10185ad04a2094c0108025088e3b4428e82b90d7216bc14f84790eca14040bc81810ad2056c328869f0d920cac28d8bb68ad32dd45b98b6f1a7e271228ec305060e0bbc0d8817887f708b407883fb02be066e140820304a21ae415885b7061e1d940cd817887f708b4078815f0502080c1289291057216a4177851d02f108b60788bad02be2ddc11683fb01e61ebc140912f268e17e42d68251004214042238ed122da175c20d841f0632390c34c8bb7106e10a45de43fb82be03cc116815f16ee2f149a3857d0f5e17e4280878e845b057c5bb865b01e70a0495c40f197962f9c5d680f301e208b41fd8bc51242235c20f85cf0bde1574886910917710fee11680f301e2057c0148bc512424ccc2c98273088e2f543bb83fb0aba13dc8f78bdc87f72b445f6832507f51506825821d00aa06b4120904d000d03c65d68bc502be08b40798b770a5a15a446b841f0c12150428085cf0bde149c28a8fcd0f1e03c476880511c95173e5ed85270b9d18265e285e30b9e17bc2ae9109177517be5688bc108a64a222e7cac7176e2f6c2298e430aba405c76885150cd6240436785ce8ad32f140af822d01e600a42c99333088e09cc280922b0d7903ce0798be68853063432a86e50ad20b8a1c3c2790b263894995830f0172091e24a8f3281e708b40af80f3048e143415dce251e4a10a2123c0f3045a2f145bb8247070e3c0c2ab8bae848f2f140af824716ee)) (q (ReplayFast.packedGroup 6 0xa2e022876b21660d6c88983cb07a616dc19b845f1ed6125425f828a8b6f15b402385b7001d1dae023800f089a15b402280cf0b522bfc6e486e711c11bee09086668dcf0b1c7a6865a8d673a1c40f444d808e112e2d1800e824b049435d40b58896113458f4043816a010a340c0cf1675196e295924d0d561acc6f5861f1d6d182640d8dc911b915b602383a981a6003a16ec047166d09664a7855b12ad06960688b54808b011c022800e82933be46d8865a8237034459b40e1888e1a048944045808a1f4a047c5571415022e21e8f3107523daa022c04501c2022c0da81870df6052406783c30236023c5824149868a0692047c3c3030e1bec27e8afd030e4e548ca408b808e1b54022849101c206d40c380cf02d204f416e81ab0df6022c21e85030832111c2108cb30c123562045c187064603541b3808f041e4a54330866b16260d0c8ca8785011605ba047c187192232cc1a1814904b21e140478ff085bb061c37d84fd030e32dc2a392950cc219646f58cfb12e20d0c95780110f8d06669a19119056e4ae4755805105ba1daa070c0cf008a1b54023877901c215b40cc46e58692061c7c88e610dca1b9c129922d000649ca2b6cb4d0ada1eb458447bf8aae3a1a37dd1190df64ae23d6c52b08fd0666599856d03321ea2070c779019e1eb4411856d01c2206a3d6c0cf103d1de606784fd0ef2168a3cec16904be2bf45859223160e2944586855708891e4629581bc8ef305a459584f916aa097c58d85230c9e2c222e9c25f104a207440d85d30c9d097e9a1938104bd185629187ac8393117c875867d083213c49768fa8808b1efc36a934300a20724123932b026e0adc09e80450646011c3ce83c304521daa0e4c6d50f7e446495c829304e6094c9a18051000a000c15b8e3703024a1c30a905303911dae3bc876b022a1e423dfc0450f3a0f0c08d858e8f5b0e2c6ed84471bad1e7602385a3819e2cda0d2cdf90e19011602281a522324ae412982731f6e109a1dcc0cf164d06960228047034a033c21392230e762c220d2c0cf16662c040ccd20b0e750386295873a808b032c02240bb8332093a022c6d502d201143d685ae808b011c36a85a302d216bc01184f906b642cc88983bd08aa117c22d87bf048e3f4c279805b0f3a0ee405d81a5001601149958e0303fa038404247bf8236033c51f45a38b461e840b487ad89f2444c22f825e8d5b032c35645a389f21ea406785a316691ea60678b008f43033c59146ad819e290a203c4070e2118e62ad8cfc823b157c86c411b841e1ab431c80950236047470546ad8a5619a435687a11c251c360c486550cc21c323bcc11b021e1de239dc20f0e751e8608f911e8f3b0024859911323ee13648ba473b83121cea3c7c557198d1cee3018ff104a6383a23fc20f08fd1c9e6fb91a88e2314ac0a0470b877a1bc2383c55f0ab628ca380c38f25911bee13982531c6d14be2918e72808f14bc0238b768b03032c536452f808e113e0678ae084ab13ec27c8580808f0954982804684ab113c991804784aa011c5e5444f808e1bec4ea8905089e074c5ea84f90a5d1bee02382550df64c4c5ce452f8a5e14945ee46fba6322e5a375c0d1161118260c386088c2f1eac36e45ef8a4a1b722f0c0d115fd151e0e981871e2a4a5212ac2551e0d11fe70882530c050956200825488e70d0c2394255808e034c56d41418cc219b4950404781a6011c06793231685011e02380d3260a16da07ec34308e6024e32a86611d09011e98c80fd008e024c0a082551166034c45a849d1c2a032c458425583a6034c7ac82550312032c2c88ea70a4a140c50b93111351095650a849d1c2a032c4d3414193c6034c4f3849d1c2a0952049c093064611fc2a381410b4707542f045478a8e03f423f844f01a6032c0678b3f093a3854522454788fe03f40238547089e033c58b447f88fe034c06580cf1606127470a8a3e892f140c28386c288ff011c0678afc86c313f44fb42558196269207ec4fd008e175a033c1d50f51011e98c80670126011c06980cf0fe20d8450c40678126034c0658255030e0d0c1b085a30d4e1a6c1948319062e0ef420f838907060dfc001849700ce4cac099814d01fa03bc01982530c56194495740679192019c53e4361a0c640ac223841f2235095602381b5819e209a023d3190126034c023836104aa17bc24e841d08364bac06580cf088e115c20f9289148a239c4dd8e6303a6083c0da8617074611fa12ac09301a6011c1b086eb093a05a4929841d0836032c0678003000a111c20f928908ea0c8c5228e6508ca380c27582548c2f39ec19682730d3a185c12646eb819e26e41078b3f03124a5c22783411fe21b8c4c086590a021a2c7c8897e86c3011c06980931786418c81580cf088e107c156d2891609011e06980470b1e13e427d86eb093a42ec975841d207240ac9cb84570006001487290a7055a0934388925523660c341b046eb8dc6033c4dc8b410bc31494297d29b0a5e3b9a023c0930daa127483190392056000c00284751e4e0c8c79285e1055a1c4427d822d008d1b5606780d3168511fe1de847e8d8712742fb8f272515011e73280470d86147a049c0d301251afe9ac81ca8d23156c6704255a4aa095232dc20f23e1182629288c28c03004472945f98a4a3aca2f7cf4312fa330c2278a188bc7) (ReplayFast.packedGroup 6 0x2764553834f04be07243d78593088e00a4999827304fa09e44e785ad06de27640a7851c93b3121413387d11d9a275e16682b88b5b424484a830e869f17442d6834e93ab15742978f64939f0dbc0a781c900524ccc1398593088e1ebc0fb800f1167033c4e745ad86de053c1c588b30b5a27465b3855916c5273e5af89c58eee2d724ddc0c9156126c60648aae9353032c5268777149525a64fd877713f1241e0658a4c8a3b0324067851c846b08d45e948398aba28d22e8cb1f0eee2c722d6c777120e15362ae8b64869f2d643bb8b5683e7157455b41c9934e0dbc41c834f264e00149a1845f0b5a09ec20c90eb217625a428185050392003c81b932b086a3e742e8830f26a615340f992930f6107ce1c4838d0a8a07cc224496986de097c1a7857f1f363cb22bfc45f083243ac0e4843512d215fc3e8850c869f0d3c1b78af5019e003c2858b80869f20e41a789a7864a3cb21a7c34f134b0dbc2828830869f26941b791dd069e2bd427b80cf0d321ac42998b88934b0dbc88c8f2d04ce20c2102d11925720adc9a1826904ca496c028830705ea08121a7c3ff069e155c0678af692432bc40678b869073097c1b780f71071211620c927725aa10d42df909312d120e641c89211e5a20e442284871c2a3182422c8731bce0e2418f8c60907321144c08325107215743e2c7c515f1211642185270da6374436b86af0a6621142828af5019e2e22421c84317210ffe5c780cf15f108261ff8de281ef03dc10449219302141c490498192fe32242ae8c8a92ff15642ab8c8c92cb30042ae8bfe927f06348f6492198ce1574632491384020a0a484c38d120f1b4c6e88db522f20c5a481c1d31c791f2e1c687ca92032b7c47482d3160d23f65718b0b05a623b247cc523144d22ce014852e84bf13fc12f44d5871a22ca12fc50f03ee13e412f87af09aa206c47e88f915ca13ec571854f263e2b5247ec4f909fa2c7c27d8b1d0a9e4c7c57e48f9903613543d784f90d6e13ec2a78b0889ab164c22d87af09f200a489a836f103613ec11693331c4a003c13c80cb148e4cac12384d490370dbc165c0cf059505660ea86550cda0564711878c84bf143c0fb84f909fa23e40678af315a6097c40d884a91f30dbc16548f381e60852327c52b0c9d235e14a8c5c80fb005403e46e383661b8a464c2ab21ed191e11b86468277133409d470d89ce1c323b2c21b0ec91c26282870880770ff401d48c388623fca23bc4f108ed2306712935c8f3f134496944618f3e47e2224c52d0891105620a84609167149c8ff48b18976452200fc153003d1c0e2938702828b051496d442388aa108a41cc83915f521ce2938c8690a32b540648a6a83ef07dc4284863819e2c12428c36f084e003a425c0cf15d107de0fb884586de20c2421c0cf15f520e60648a788f8b032453b41f789fa0dbc007836f019e20e483d83bd03ee42bc20d841f0e0236f43558dd116361f1441b4839819e0cec380848f1636378441bc4f916a920d60648a86906703245404831801e20be0678af4903714ac3278f9c902b033c579480d819e2b9a11ac0cf169507ee0fd90270e1a15120fdd03303f207ec11a93628e1b12e48b4841a8e03033c5b046098aae313a2b6cae5019229ba144c2891cb22a9a210c0cf15a50f2e3bb8c2087270f2c78042dd92823724432415f926e372442d411991963724406401f803e011c022c0cf001d007e2b682dd02320114023800f169a057c065839326fe1824524843d0832111c2108827003e2052304d37f16350e4e0c4920b0725057e7278b01019628fc0af860908421c3422386990832107c21e912915f9057e386866b0d321ac40af8afd1c2a140c2438701160d16460658a8e8727074c1c987d285bb0b7408c8b2b0b222d3240acb1b0cde23aa2c8c591008a011c00788eb1d964cf2405cf1f2442116c0504591831201142c88e4f161115b62b68b42900b032c52247e78a5633323efc55f23391f5e49f8dc910c5168634985a11ced164629581d30b223a9a3e9c6d70da636fc6f58eb68f9b062475347cba3ca13da3e4c5231145108e22d84228ef342cc1ad87788f87034441347ad82c217c62f88aa08f3b14ac86f4785819a0344401440f9cee378c34f840f0659102e20584111ba91dae6d78deb2109046627e81188c37032c51f45d383a6202c8a14119823216de02385a98bae003a08cc0451c9e0462145c11500d50466023800f089a16dc08c8045019e0a2c0b588268517033c6e48b090dce23aa0b5c09301c319ac34c80e12299024e0c38092823f09cc128824d0546094c0b58db68233011472780450b5204642e98027222a117c27c828b008e003c226811f0c3647740678b1d0f7e2c7a30dc85b10e621e208fc5d3023e061c27c91dd019e1e743278b548ba7359479b8336823f13e40b480cf0ba504660228e4f0b520a2c023800f089a15b4022811f10de324c0c384f91a060464065894f1d962a3208fc0450ada011c0078895019e032c581811f15423b2c4be45a9808e003c22680450b52393c30d8f528cb7033c594461b995214ac32784f91a8516a62b680470b52003a08fc52b030e186c08f865a851715b4022828b0ed642cc1ad91131a0a1de61e5833708be12fe7b58495097e17662ec91fd0bbd1dae14580471ea6003a145c0451c9e0a2a1e9c5231a85))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3c04480ff0a521cec1119327004611fc41142238a52273a07fc44b14ba1af43728a77151e2c24044c223027a0224294873b019e2f6423f9327004620ea044caaf08be4c9c87584190046124c24c83cd108a4d247d4932115020db41fe808901fe41da557c0cf17412a3e37286bd14ba112c1ff845f21d612644228f2c94ef297453e8a8f161d29660678bda8dcb3d8c35e844b14b2423402c82b10e6e29dc5a68acb019629241928fd316ba1b944134a778e6e1624067827517aa3edc91e825303a2093492f91610505296653b8aaf0aba14a430b8a5d0d7a296457a4aaf94ba1af452c8a77151f36745478a5d244a1cea547c6bd14ba2bea53bca5d0d7a2c2452cca7714fa296439a45fda44e492c2fe4a7d819e2fa253bc58918ae09d46668fb7080b094c1268405049d29c60678b928d7b29742258029268e1af4533cbe714bf033c5af46bd94be00a499982730b26111c35e8b61169a15745849225138a1b4c36e8deb0c3e391c2808b5494bf00a49998279211a1d9482c46bd819e00a499982730b26111c5f48b9d0a521af4064832514c1297629f844a94a7294c59d4a5b95de03245394a598aba09d49b44a57819e2bba529c0c9153929462ab8d72947b033c56c444b817a112a51dc0cf1679277e06789de946f29840088904882f0d4c31f433188be43ac20b8419093241d41988fa91ce128ce2948cb693bf2b6400f8aee93a7291401487090909272e277913f20291d867a38267048e14140d4824d223204dc258820105b6387c3b08fbb050525a61418e328bab10142a7c24d0cf209c418282b88a9b27ec4ef89f504ea25a2102c41d1c1a10620ceca3b003e28f20abc247087a385420c916b026611540a683091c3103de291852b192d02f62a689bf017a141405e8509017a142c1b7819d02d203dc05e854f040a15342ea80cf02ad12c61338017096209322eac4f7019e1a6435889d30a66272a07bc0bd06de03dc2ea4839830239f22eac19d0a9a05a405e8a451c3515fe41c8a370ab228ca2a6c36f017a15342a7c50b0a12141427f857e840b08148ee454d817a14142a685d5017a06740b482051596153c99e48fd819e2f9a2eac0bd0a0a067405e854d02d20814528854f864a17543e84205840a153a2eac2a323c61752388c0cf160d175628585d511fa033c5ac8b1f161a4bdc38848fd97422f8447e8bb08bab142c52985d5041e180c6db82670aae292c52ac0cb159917565838afd0baa2c2a529c2752532033c0368b9b22222e4a2a6c0bd06de153407bc4ff01ed153605e8509017a142c0ce8169017a29147b28169148a0dbc2a68527241a0324559454d82d22914282854c94a303240678a608e4703240f9454d8a9a2d7c21387228a9b15344dd4a4584ce1f4400b824d05da0a0c184900b26c2059c15c801704ce1ec251ccd230ab2349a51ac55719c51ec60f4926e83e7155c0f947238da61b5c6e886af0a662d5205ec19d017a007c39140bd817a0dbc3d880f6941714ac2938c9e9167149c66947b1817a13f44598b1b09d21ec41c58836817b02f489648398aae20e24eaca6d13a3032457049cf961a2b9439d8b50935315745b0481393762d7a05ec8130179241e0648a7091fb1eac3da481386de22cc0078805864a4cf23ddc0cf15c9166e0678906817b166c05e88b315ca0674228c45116c5186e2938dac8b37166c30d444f889e003a2cdc36f1166003c2cd933c8c37186c391c8b315c1186e0ce80bd0e461ebc30d82750f5e109c22286dd03121eac58247af8a56149c66f461b8c36155c6fa8e7d0312333230dccdb0c361cec2ae8da08e47067405e836f1166483458d84270e4511465a88b670312156422847239d0e111428a818911ce4904411461b9bea39f40c48cce817b13f427480bc8c1b156455c454d9362155c27b80c90d321ac45498533155913a627c90ce817b02f458d8b5f084e13dc34c86b10a6620da05ec19d06de05a406780bc88f32744213c5570a990c0e17c8ce30aae339217cc55d0ab2338215dc5271895097e291852716b5072627684e908aa0c0a0cec19d0a12067428081c8842b032440941f7819220420e4c1c9033a141c3d7832506de07dc15d800f116608547b2861b0c9e032c51d42158196291a0fbc36f001e07240ce85070f5e0c9401480cf16be2d544ea81b78196293a0cec1c900524ccc13c827d03ee08547a3819102f61c8c0db800d033a0be20dbc215039200a4999827d06de141413c85ad23ba09cc2c984470f5e097c2428427036e26a423c41b7839208540148485266609f428282790b5a09cc2c984470f5e097c067836f23ba06da213c1c9042a00a4242933304fa0dbc28282790b5a47741398593088e1ebc12f851d100a11e211ac27904fa23043dd830e833b00a4999827d0b26116c22a932b048e067430684f2842b07240fb82350f5e0854014933304e6164c223842711662d7c91189c491670dbc022442786de003c12f8426846b07dc0e4836f001e00a499982730b26111c3d7854f23ba22cc0e481f70f5e153c1b7800f04be08d443180cf16a24c7c5a7434fa66609cc47e877715ca23bc3738b0c83ef0d3c28281c900524ccc1398593088e1ebc1b781f7001e273c45949098ab224224e7c5270e010d3e0e48029266609e413e82730b26111c3d7825f06de053c4e785ad0a16) (ReplayFast.packedGroup 6 0x6345798fc50a022bda1b6c067004e164c05b82dd2666111c905804f04e613a4373836d0fa513a6473877711d9113e033804f004e115422d89f3016613ca206c067004e202a19bc7eb0eee1f9216ec067004e4ccc13c859308b6389409f845505962304187824905ae177424a8f2125060cda165c0270432191c318423f80ce009c0ab8045162e2bac2c980b72666111c13985d0816f019c0139333016e164a0abc52b19f502e6033815701710676033802721560f3c2c990a109de23da0abcaa518ad02e60228b08816f359405c8ed2809302dc26a844f2226019c3bc84d5258600b40ab847f033a01242ae82cb16c1012626a8067010e08fc2e6804909f2358a11fc6a30c9e25c20cec19d0aba34820cec4d502ae11fc4aa81d30dbe13e468b415789aa32644a18cb709d214542ae82cb161d02de05b819d047e0d640ab844e858f14ac617421f808a2b520abc35900ce4b0c00f8157080a0b742ae85570d7a074c20682c7071a107c10f841b04a6121c12782a324211af6478899f064a032446a4405803e14a4295897703a6103216ec3590dba195c16e88eb2376145459942dd8dba381413a83df130e14546ad4157803e055c2ae8557161e338c192883482af007c1ac8067258600b416e8157080a112e90f8b00880b007c0b4840526e90b7636e8e0505ba14545808f1b19650d661ac806685bb237478d87d6847f02dc03392c3047e326460f844b0d5a157416e46ad964234544ad82752551112e2948d2085bb1b7432b8e0505ba46ec68742dd91be3c6c4a8423f816e14fc11dc01f008a2b5a0cec0b7005a019c043823b05ba06742258da7047e3114024855d0aae2b9c6278325120d01260eb8395098e1b5c27b841f0c6636fc365869908323de48d4853b062e111c151864104a21444024423f9b4e019c01381d30d7a0e5432786df047e157420f84190836115422d840d00ae0f3c356863e881b35842068b3c8d7b074c6d386bd0aba36642068b5a8d7b3a9c0c48d948897303c66a81df0b6e112c2ae8cd3081a2c3a2dbc52119bd112e8038515091a32ca0cec1690a7e007c00792d11f62075c225855713be0e5400f81690f6a18dc0678dcb15c60c940ce444b82d243644ef42dd847602dc2db82dd183e074c35e855d0a521b7c22546bd9642103468a444b9a1a346c0c4855d1d4d0b7664a8c9f15fa300c64b81890aba112a11dc0b700ce4b0c016823b0d7a0b7448d8735132a14a437247358c9e1cd42ae848d12ed1cd62fc8189130d1b964c2879513290b763eb894905ba243c0c4855d0a42111235ec53f003e003c06788d88477237c4a9895102be244413a81890a4a007c73e855d12b502de05b84d509f208ea1aac35b2166444c03392c3017b009c999819f20c248a473480bc847742cc1de806722261de4961823b23ba13ec4c0835518da249c63a926318e220ec6ef435586aa403c1aa8c5118be2fcc77486f086ab1af449240b780ce02dc1aa835980ae0d621aac0b703f60d5463745558196003a1aac0b703f60d542aa86e50a561b9c28a85570a022ff2372c0b703f6315a2aacc5117e614ac29687d30aae318a1aac067016e07ec961892e83f7019c0138593266649f476c845f08b609e413e84ef03f502de3728439091a019c961802718a6249c6368bf518b631ac93181d70a4a08fc20f90070832106c2ae855708aa31d463884951eea3c84192902f13e602dc1aa8e690aaa027a372c43900ce4b0c372836f001e318435e838d0e6a1ed431b883b1b9629d241dc1d703be2fc239acc550dce2fe221cc067004e164c999927d08be09f4277870d0a1a0a669a0843905311b96192850c8d7b248c496864f12191a163428e8a8adf019c02a856f004e0f3c83c901d0f7a12641dd86ad816e028215dc2bb185d0d660338027079e0d6233ec87318dd197e63e8521190d174e96f809c8adf37f403344d580ce009c0e483cf1d620cd422d891c82af22cc659408b8032022c0ab4359870640747de839b093218fc3f6845506b1117e033802708bd12360a5806688ff14ac12a445f88be44521c9c0270725117e22d845500ce264419b43cd871a1e7466b85d2866330ac62184d5123102f604d804a80cf0f34198847f00ce2b2c05e8a450bb502f61e6833108fe02f40338029122a274c2ed43cd80ce11fc19883cd148a12421e6c33108fe02f40338029122a274c248433188fe02f407f806708be0cc487584190a12124c24c83cd108a3ea433e447f8a7e02f2150c2a11c31112e13a848c882f1ab45e243fd8aba29421e3cb3d0a422cd205ec0bd0b462f121b6c55716710d4e40f924111c509565198d6e8293033c5e2406780ce112c07fd0d70cbe15bc20e4067a25a019c7b7408995ca033c5bd40678896022412a84f900ce42349cc84fb0546121c07f8b61106e1c7c5ae40ff819e2fa45f2871f17b9019e225808904aa0cc407f806716be13e45848da70f5626a436e406789f205245578da706a6033c5f080c900ce29942ac860517d50d4e0678bee829313e413a822302924dac0678be28447033c5ce40ff889602241118af50b2644d407f845b09e618fc799933e8663095422f90eb0832124c1e693491f52105a111c7350b2644d4067845b01fe13cc31f8f330bb503fe1e3835320f5022622586e501120cc453340898896297435e86e514ee)) (q (ReplayFast.packedGroup 6 0x1246e287090086274c796433580ce107420c8205092641e489f835907750cbe284820485bf019c01380491b8a0b7c4e98f6485bf019c01380491b8a3d9415dc0170ec1096e13a851c8087019c00680271b8a1d847a385092182445422f850508aa12542fb810b0bba0acc489824d04b60c3c0d0804284774a3413e85ac843f123c15390c882af3d1c9468e251d860c3a024c0670092393c03a81ab02ae13e40a7800f04760b7c10f82bb185e28ec2ae8e8711110aee727814f00aa178c51e802d1476157436e8637019e0d4c59a832f1485087e0338e4f09f2087c406855d091e37a47d8421f80ce015472784f900ea053c10f80270576157440d852f1d0e209215dc0cf105a1efc5b280cb064a293a10fc0672586178c85983bd043e20342ae8ef11f61087e10f8067004e033c5278b5b057623c216fc23b009201d40d5815700ce108c0078e4f09f213bc22d805505be0cd40398a56866b053c03392c30bc60d544938bf518ea29cc63681230aba1b7431b91c085bf01d400780671c9e13e40a7805505be01cc41742df80ce009c96185e321660d541de8bfb043e0b7a197c12323810b7e49a8a7919020aee6e686371dad08ee02480750356055c033800f1c9e13e40a782bb05be3db4067823b10390b7e15d804900ea06ac0338157084613bc22d800f1f3a01ce033802700aa001c10e8fab035a499c04e827d11ae01cc8c342bb809201d40d5815709f2019c72790b3077a003c0a78cfb0f02087e2ae8e7e8357019c0138e4f083a106425a90ac82af012403a85a900ce01540ab8169001e0b7c0d5821f066a30bc0338e4f00ea0aec007802700aa0cbc7228580866b01d40338e4f066a28ec2ae80cf241a1aca19ac3350aba149c74381b4866b17f4067920d105a2d4c0c38e8706921e6c2cb858b1fc90b7e0248075001e0b7c2d4432f901a1574067851511b10b7e03a85a300ce4b0c16f855d0a4e145426442df80ce01542f18e4f0531055e0248075016e055c637421f865e10320abc04900ea019c0138e4f0b52055c05b800f0cfa0154421855d091e378c1de840d0669055e03a80b7001e01d463780671c9e01d433e92c302ae15740dbc515125d055e0338e4f00aa178c0658a7880eb019c0138055000e0f3c83a86d106b2423424c80c3014241cc03a83f90ade3e8a05bc067004e3eac817854080930b7c0ab821f00ce009c88a8423016e05a4024822113aa135423f81f70f7e3a1c2ae8337036e2b4219bc0c909f62ada16fc157043e019c01391150846135405b804900ce009c88a8169044221444338cb7030e1ebc222855d150e0324587415780ce009c0ab821e84772c842ae8e86843f012410f80b7069e12341e6823b08fe0fd419b82df15ce157421042df84ea0b7c536855d1c02310a1fac0b7043e0d3c246823b08fe0fd4743855d06610fd6024821f03ef07dc413423b809202dc10f834f091a0f3411d8cb70f5e219c743855d150e334c2c28b0e879b087c7b243cb8aba34921a7c0b7043e007c29f8581001d0cde40b8806847729ac4248c0b0b0a2b5210fc0b702d2012410f84e709da13bc1238f33047e18fc110917a843f019c7658325016e009c19b841d08321e7c21a91e909e60ccc1fa90790946007c11d834f043d0cde0338027088e115422d89f309e60cdc02b907906730fe405043378092019c7658325016e0f2c19c834f08fe0cdc1e6840508430b7c57044058aba182216fc27505be39f21e6c7bf1d0e15746d54337869e21344138275066e22240e985cd247a15742ab8da0869f007c007834f0aae246c0678ad92416145219cc16906720f3400f86ad080a15747538954879b306c56b8ed518410f2e64c821f003e250c65b87af0a2a157451a423f89de019c0138ecb08763ccc3f684bb000645aa05bc3cb016e012411f8067004e44542118f2d044313bc03380271d9610ec79984bb22d6000c075867904a2030c11082b9013a0c1c06340eb858640bc075825d05060c1c17a80c701390f2e02480b700ce009c88a842309aa072499982a104fa02e4097836d8922003a198cab301922d82163c723084d0a6606781b6847f019c0138157a22a108c27784be8173009c999827911ae0c3c10c8630816f01240338027010e02e411f80b702ae211c6008bf317ee2594569852909ee1a648408389053241e45fa42998a2a033c064890d138e39145344157816e08fc05c804900ce009c2c9819d2666111c23f8273053214340ab8067004e4ccc1398593088e067400783ab069e155c3bb84f70d620cc214cc32513a902de11f853f001e108429f80b9001e08fc03380270b2602dc999844704e6055c1a78557058e0a621a7c0cf15c50a6603382dd009e164c22380b70a7e009c9998273001e1b743af80cf12620d3c56e41579836055c1e5423f891a08fa144c5d50aed08fe05c823f0b5220c403380270b264ccc223847f04e6011414489c516990a26022806708fe164c22a80272666012414c836d051206341e6855d11e21e7459e43cd8dba3a9c2fc844912010eae0338027266609f413c859308b611540278e45089e0eac0fc82cb13963b64386854486db019c01383251022003c14c87e905a60f3436e855d111d0a660338027266609f42c9804f089e0b2c277870d053108fe05c8049047e01141b68aef15e22064295864f0692) (ReplayFast.packedGroup 6 0x4c320fdc025268d000e223841f1c850006001800109a60bc405341c98b6a481200ac053002906de2a782508357062c74e419da4d210d412e871682af3ef47e883a703da24e2098cc4b0a52303a097c2a30af1048e7da8938822741d40999269073d042621a896280fb0d0403e40ff89ee19ac34c90e680fb03fc86e40158742005403e81091ffd03fe3418fcc81d7015c1e883a30705038e00d894f0d6e25ea063c01b151a1adc54f408981120562060c395041e075c22c83af0a26186205ec38d1dc101d61c6852b00e902e61c786cc816f0e3429584f71f921a641de8f0f210d02660e981ba80e71b74753861f030201ca037c35100363fe483d84d908ee118a01ec06f0079022e6188525180e142465c40898d621bc201ece4d004606b46dd8541007a40bc7fc40758f3a47940c0866d00e7479c318406f86b6067c922911306b602f485940678a4e3632024c73118ed010e2c88ba88037019c013932700ce009c02180ff00de13f403980551c9e001c283801b0112003c0248d6d07fa033c9068074809301bc02184fd00e6019c0138055000e006c0448e4f0a0e012430d808b15f22b944158b670d0e2d8a024c04301fe019c013807300aa001c00d84fd00de02240248e4f0a0e15dc15582b112d20c34061808b084e483403380270cde42641c992c7018e121c80d809e8117010c07f8067004e01cc02a800700360112044c0b70b2501ce02184fd0a1601cc024881280eb2b643598aee80e701cc024804301fe105a039c07500e6012402180ff001e022400f8580811301240218507051101d60248f2d00e701240338027008619bc2c993332132141c1c9844708b609cc96384f3090e12543d782c70a062a9c4e287771bce055c1c78da280df01240338027008619bc07f88c506a210dc218932123d2234c46183328093019c01380430cde03fc204831f1c2a140c04585fa8087012427f804909aa003c021859b009201bc0338055004e445421184ef08b6396c21d8f330bc612ec03980eb049a094412e82b101c60304270406f80862d7c02189bb0092019c013911508460724123806f04424ccc13e82a1025e02e2037c04900ce009c88a84231e66121c26a825b001e010c859835b06aa178c00583bd0132380c8fb8253030235b4098911f0d5637ac0ad87ba8093010c4098067004e012402a8075008637fc0078681008601bc03380491c9e01d401380551bfe06ac05b800f190a033c2288ae48093010c024825b10250126037804302260124044819d03f606dc10a848d111a357c59d8d7102462a7210ac01f08a214ac10a801f1d0e0324104c60d156906de6208ae514de213c9368c4c833b012403380271d96067402b83cf06b242ac11f907906720eea0cec0430092019c7658089022601bc0db8209033a22346198d5f1ae235d40c685591cd506760338ecb008601bc0898089036e067400742099976251c67282f90a4e1452044c48d0092044c037804301121f140fd82090ada0bfc3738a528413019c037804f05ba0eac28641fb99a22a144358b0d19c2304c091c42d23050226089806f0086019c76581230112003c3408cdd0a56033c5b188ef12122d9a044c067004e0e1c999404980de019c024808900ae4c142f18288836f007c3dd800e8113010c037811300ce4b0c0248123001e0224340819d826214ac0678b6311de2d9c2ac85148113010c00f80888263033c586412380ce2ffc62c8c7b126632243738c73260a0d644bf8da7200e31fa089c0431a3d01be0218325102501260fd84388087012427f8067004e012402180551bfe42546e2813100ea06ac22d8455088e393c16f85090b72272c279870d0a0a053c089806f033a11ec5e28a431262048c3c1411380ce010c72780750092044c2848505029e430413a81b707fa222473e818b1ab506de03380431c9e01d40d58027009201546ff85090a0a053c22381b68087012427f8042836f0b7c033802700923714089827502ae03240f985148087044c16f8067004e01246e2850904b6010c19a844704aa105c28481b68087010c16f804904b6044c284853f04122f14067881f1666290c85a8b388413012412d850905be019c0138dc50576488c033802700de111c20e8419090e107c10482f70aae23b2037c19d05b2032c0378acc85b301bc52542bb80ce009c024804305be096c089850904ea0b64223841d083244dc243841f1e3e0ccc1de832f0a561f9c15d906f10cd0cbe1bd80cf01921abc3d38a6285b309d428e852b01920aee4048a830a6a29fa0abc0c902ad096e03380271b8a0aec4e94043822605a416f8067004e01246e284ff001a010c284924313a60cd42238417036f019c0138dc513a61ebc12d84270a2a067647388bf11da13a42168fe105b1055e465877711a1044e16f8067004e01246e2815700ea43040d5811309fe393c33e8509130213dc2828699036e31ac42992632101044e22d80672182009c6e2821d1f56044c9338e9682af012427f8067004e01246e2833702ae274c197819d0a120cd452d825588b61154033802700ae0f3c921838101420fe4965419d8b2606742238255069d0cbe0248067004e37140ab89d306de1ebc19784471e5a0d3e0248067004e37144e9933304e614245538777136227120abc067004e01246e2815705763cb219bc067004e))) (q (q (ReplayFast.packedGroup 6 0xc1c0801b025e08a4007813916c22cdc5af920d044504e6584819907862cda097c3bb00060e0409c812f16362c24846805924ca2d7c5b08acb055606c480b852116aa1d4418780cb04f249d452441b188e6032c41392bf149104be5848503273242342838b6116ba04bc5aa4139a0564c648318497083e111c2188afd09f20ab2001c3bb0272000c022828104a20a8c897821704a6497410181b320721ae415c829f060e0bbc0bc818103620d1c27c80cf17b9088e2ae861c827301140018381077604e4111845311f9088e11180cf17d22f9c29491210aba03241a18337146e20fc48280211ca5088e00d849d08624a141bf84f907124be40678bd48273000c1dd813d0272033c5f38bad17d2140c2ae85291e5e2f7209cc01b093a40ac9919063092e10c42ec928506fe13e428085430af6347c5d68d0f12aa347409c85b103a61e2a078c2810b2a0942001c0450776000c8978217207203c4111400391fa10dc02283810776000c1c98223211a016493282ab019e2f743a8830f04f2093412e85da8727114c53e855d0a42085486e80cf173a2f5441f908d20c20e4c89e4003a63210c400184f90682033c5cc4437808a0eec7b0801b019e2e74064811314c110c600d849d20564c8c831849720fe4a1423a84e709d61542213c01b0b5d0e061c083bb0847006c5954421803632a21c0c381077510360678b948703033c00d8bba805300a49a392b9056e093c7ae8583070103ce0798b08879b09441e6824c881315645a2440583660c7a1fcc34310d50fd60698aca81e30a0402c92650d720934128829f01e10f5e1ab83010a52448443843d3888e46021e6c253054627320d6c1ad19850eee9a783af81a64b8a1d5c0d1075614a42928b5a87572c3c2908b06872709e43b243878a422d821c0c8f3056e3d4495c437b90c62e621adcecf19d10d6634d937a86730ce429485251a350ce664b8521193d0b4e16989410a422522169c5290a4a2652165c9ed0a5228c2145c3951bbd03de07b8c910a4a33e212bc1d3267508761a182fa82b314a4454414b8c6a0a2a039c34500e5000e815800320c504766558507191d038e1c68120818f1074001841a80eb20cc584407199b614a46d5406fa60a00f6012803d043a052c809806f0a5a01c490a84f91f56140c1398235043218c40c08241214a0ef46a8921b018e038c08e81590d4601d43c7900e82b300f410e8fab242a08d402782ca823b342412b8d0081c730f412b8c34818f08740a5901300de14040388d510a0614b40128c3b198a341c5a2807501921a8c55e8aa280e706347c8406f80de08740a59013004a01c4039811d1982353c681807501c6013c7228b410192031a08ec071043a404c661807300e201bc10e814b1aa21adc6824073987201c610e814b075101be10e921500e208748098cc3043a01c427e814b023a01cc80991dd00de02269a68b4080df08740a5806f112a08740a5806f1f8200940ea8e6f0726056475f86531b7e1e341038631230e42941de808912f905666be931f0a0e35ea08ec071043a052c6a8407380e20874809814b181230a461b92150a0e30f498f8c3a80e3087490a8fc1043a404c08e814b00de13f4039855f19ba08740a59013067247741698519007a08740a5802502b201c2039c21d0296404c08e8fc100de13f419c91dd0dd63cbc03993708673477419c855f0dba195c1ac8f2f0fa625ba1acccb5127632cc962885e823b087490a821d029631146178c0f023a31221aac3d31a590a6e3e48888843b0a6c10e80551c2e00f214dc29b269a2d0c14dc29b1dfd0d3e2af869085ef14ac2928d6685371bac14d8025268e00f428082f706b6140c1aa80d1169a0d3c58d435581a22d721a7c3410b3d0a6e7b7829b004a4d1c1aa834f0ab6034c5f5435586b203441aa80d315910d6e012934707f608d4999435981a6064a14dc29b07510d1e0ea8727068d0d562af8f2e869f0b1c169c0d116b10b1e2928f2e853700f4769805704320094323817a82b30e3c0ac86b11d7506b62928d8083272f742928b9c80cf075438785ee807b00943d68f0905363b2c1638f3500ce015401e8dbb032606b2033ccc300ce36346a8897d00ea01cc2ac8d050a0e3622163caa50537370c14d419383260b1a14dcf0905a62f2c79a87ad19860a6c0129219157a0d3a1a9c2b906a30b3c70f434f854e4d1c1a7897d0132187c2ce8d8a869f4d1c4b68d5512050b4e78487ad1e6a370c394800b0032009455e921905a64d1c1a78bcb06a2328c4308cc7068644845814351804a4d1c1a880cf08c10d4619b84c4869f2e9c649894f1a120a9c04c855d1b710b4e394800b0032009455e8d3b1a164d1c16942c780aa087401284e125be461c1638e5c8673034459d42d3804a33245a4889b1306364c1a1845306561a9c90c82d2866f14a43e9406780ce354219ac0cd01a2293a199c0d116790cbe66685291b390be66d382f919a90c7e06882f085ff34842948c9885f3369c2db42f781a22d7a178d22516110b7e5888a88826b04d420d42dd9d5e0e2c34a86af0c210b660108090858f13ac09f42bb82a20dd2150c55904290a261ce87d88227016400c843d1d4a256470a83d709323ffc089425b884a4c520f6c1ed074e3f449ac808084ab0fbc025423fa4b21b42110c7ab080e1a9c38a42158686) (ReplayFast.packedGroup 6 0x19c126827309fe054c04583a100ee17fc94e8ff7075a0bdc27280f080ef088c745404d834a099c12682730fa20a8c00b86dd0c3e013415d9119084101360d283971cee36bc36e861f07760174133824d04e61f4415982a3223213fc282801702a600dc0b981710c3a081c0c0816703a242a40dd93610186039c03b84451d16057c0d68fdb0099057e0af89e2888b46bc10a844e8777099c12682730fa20a8c88c84ff00360eec6508d291c263a2c4ff8dc910f90eee133824d04e61f4415982a3223213fc00b8509006e05c40c0816703a242a40dd8ff7197232cc64883ad9602139465d439784ce446428291dd072d0e86659852523a90e5e0d287d104ce44641518505003600dc27b86990d620e5c1d0837919dd0e86650895d260634aa1cbc1a509ee1a6436e861f1cee36bc123932b026e370420f801704ce446412682730fa20a8c27f8505006e05c40c0816703a206ec1cb83a102a20c6a1d0c26722320e6601b8c98872f32d4659893b235632421bcc1511e7506b64f589e9071603fa0d2c7d1056e0a8c0d281ac86d7139466341ad84ce09341398505002e06b473b86dd1b5e187c66181710302059c0e891a91b010d7e4f3921d1b6d06960d2825b856e1f420c9ccb51972096c49d411d823a033c0c9435da4ee4a720d2c5050fa20a8c37583210a4a0692190c267049a09cc00b86dd1cfa187c0c08f8702cd0c1e0698b99221e2afa15dc1bb03a220e40b3429d849a09cc01b825782d21b747028fa502e507f600b891283df005c70f81710302059c0f7923b24dd05461c5838d0d450476584852516a9043670a849b0a06091c21e84192622006c00c8dc906be0e62077c52b181d03a600f8f6e806f00dc00f83fc80cf466c65385231941016e22389928083033c90540378a160eec21e841b083213440868037008237247cb84a280830eec08682bb1ede00641dd843d021a140c20d80370bf60c8420c84d1094612ec0778253067611dc28384fd06ea49dc2df8067001e0f6422384870036010402d80e909a64a941538113819e2cba074c32b0d3a1a843538deb1b7e381475b86a303aa12d43a9898c80b70f6436b835d1b7e095c3a9845e80830eec21e80190836043420c84d1006e128c25d80ef04a6140c2fd8321067611dc28384fd06ea49dc2df8067005a0f64223848700360c44020811300b604742ac8cae80b70cac35086a70d5e38141bc84b50fae0e3c66540419cee0d7434f832b194100de08683bb09fa10f420c841b09a2006c01b805b1e3e0dac1dd843d0836106408680370082016e26883ad0945010601b8f6f0776140c033810d07b210f420c844709fa106c26884870a0e006c00c833b20ba0d7c25d812d01d2098c020808500b607440fe83070572094413981512536281c21e8419088e13f48ae866282a30f6408981510312198c654405b9cee1a7c195805b0c2e0e5c50181890889016e6528ca708a232ba01bc10d0776019c0b4805b021a0eec033803682a327a46168ca4822732f42ac8cb8806f140c21e8419083613441ba84a309de00da086c3bb021a256414e410d8776256421e84190836134400c813302a249a431f839f0226043419043998642397c733914e86bb3bcc231429d8742247c7ff4151861204cc09b829d01dd016e00d802b00b63a9201bc43d0032106470a845708ba432c27983210976016c07480371d49044e1ae83990641019e1dd843d0032106c20c84d100ce39348b584bb0946423400a82ab026d019e1dd843d08361064268844709fa140c2438507003600647b7811306ea128c007927708ae054425d84b70b7e245c074832104a600dc19d8e5b00ce123425f84c503121354269846289ab056c32a86b106f20e3c32d44d392d615644b344c580360ee2231c6d30b8e118a25fc0cf25f5123619586a10d4e1a7c3578e051cee12d42468c2d06f228841c788b6896b0f7c13986b8891b35742ac8d6080cf033c033447f8056395223dd22d158d10262048b4888b7062422d44639a7a37b44b0446181a220b222fc9770f9a358222dc15b1fc2170a22cc43908ab36242ac8d8c872f34f41cb8a04845b08b428f445199561c7c1518ee30b85113e3eb89e8888b1e1c36944398ab615840688b64886f286c2ac8a1e87fb142c7b742098ab6096a08ec01b02390676184819c81e70ff407941f383e6082200ac01b002910c600d907e880f4a342d643c7808e003a1c9ce3103350e0684d819a8007054c001403d807a066a1a6c5251d910d1e02886be85df4e648468487069903762d88f8b01ba15ca156d0ef0dd2474a12fc489080d097621a8132844738141ac42218a4e187210bc52b07860882101c559260506c698e84531e15066e0018f6e8273156450440038272000c89541998c5e24fa09ec55d066d04e600189be825f006c50340f39ae215646ba40f18a56149459a406784be0f1a001c00307020eec033912f050249740788253088e03cc4138567079a20dc5a640f38776019c0788447225e094c92e8003070203cc58488270336159c5a640678702019c007812f0776000c9058b3716be04e44028b5c8273155c30e4067825e0eec0018381027248945b08acb16be0a9c2ae806716aa140c58d8215066e209c16c88ea8273006c8159063092e11d4223846508621f6c27c8389261e2c6a097c3bb027a)) (q (ReplayFast.packedGroup 6 0x13fc03b807f0112099c1268273003603c41dc8bb68243022400d807f00ee141402684f5002e099c99587d10352093493782a304020c3c090818b0342059c0e881a3034a06ec33686990d620de20d2c5691729068e3d08bc48317006c43e87e1110221741618f132191048628284ff00ee01fc0448267049a09cc00b932b24de006c01680f10586062c6eb8d3c811301dc2848505009a13d400b80370112099c99587d10566048407b8163253a09b49b081a306d2039c2608fad088611f4025416390c221fc3018ddd0ff103de0268267049a09cc3e882b32656142427a80170ab6058c6e4929d04da49dc0e880f682c721a444286031bba1ffa090c017009a13fc03b807f0112099c126827309ea054c0788121197e34c43018ddd142904862ad82ba81ef0d3c94d8706811301fc03b804d002e099c3e8824d054609cc04480f101ee054400b826726561f44159804d049a08041878675054614242828153024206840b381d10c26058c2ad83a10c8a122c5f2416384e60d5c970876d243a0ef48528d34824304842ad80d31081048644988610fc6045e0eb86fb23a103de02685091aa2156c6b540f19d164ab4330408989fe1424282815301120544090855b1312365c66791d709164322044cd4d0ab6311a03fc0770a12141402684f5002e054c01b8089003633c46478c1519ce155c133932b0fa206a4679927700fe0c3c937926903f9022603b8509009a005c01b816304ce4cac3e882b301ee0224078855b1a120d7443740f184ce142400b815318460d7443b4089806e01342848267049a09cc3e882a309fe022427a80171d1603c432e855b1b7e326c6788e131bba120a07bc037009a142407b87d10546054c12c80f10ab64b7464d90c9183903de31c8cf6811333ac688801b0ab6340203bc25b0a12141402684f5002e022408b80f7034a073c1a082670fa24cac0d4824d054609cc03b82f7042e07bc18a8237253a0b6c136431584ce093413987d1054614140d4932b009a13d400b81690962030c14181d126c24b840dd80e7040e19a47d69193014508de3ff8557100107be04480f7009a045c0d281cf265614140d48267049a09cc03b82f7042e1f441a0801724ee030c187929d215219d40f781670cc208dc3358329077a028c3fe42f784ce142428284f5002e0bdc18a8dc9253a0da420f8e9f078627b218ad10510d50bde3e882670682005c93b80c3061e4a74854867510ca059c1c58d3f046e381c7ed87f2839f13fc284804d02a6073c17b855723ae033c5a742f7a3ea033c5a841cf81ee045c0d2932b0a0a06a4133824d04e613fc00b9277061e4a740f786610d3222747a48d94834b03dc08b8089048e013427a8151034a4cac09b8dc1083e022c74984470d2a3dfc20e41a589fe0dec026850509fe0224123811701ee085c99581a9002e099c1268201061e04dc3e882a302a213d470f802d0342059c0e881bb1b2a073c4c340f7822e0224284804d09ea0bdc0c583150aae069465c82671116180c07b431583160bdc08b80890a0a013427a8267265606a4126827300ee0c543018323111a37245094323a656099c00b9277253a222218ac267002e32ec1ae885e85ef045c026808903160d0427a801704ce093410081ad265614140d4830f048e04dc3e882a304ce005c70f81a102ce0b6e0e881bb260e19b20d6c7a91789062e27f81491665045e044832309fe14240a98037022e326c60b8d11042e27e417b807f1b92308c8df901910ed045e1cc804d0aae0224133824d04e6141428485f703524cac0d682f7022e0c8c27f8037042e01fc4fd8dc905b621e41b3834503163f942b2879880ff099c12682730fa20a8c28281a92656013427a8017006e05a493b80c3061e4a74854867503de059c32e82371b7e06f47d2804f014601fc83283ed07a90bde28280371a2e00dc02685050112045c99581a9002e099c1268201061e49bc93487d109ea32640fec675049a080413982a302d2030c70c81a102ce074430981bb25c219b47d286b112aa1c2c05141ad89fe00dc6874117806e33ea044c5090a0a0134111808903fa045c17b8267049a09cc6d183410a120e2c69f8685035a286c6e48896835b0c540d642f789fe1424282804d002e35ec6cb8ccf04ce4cac3e8855f07160c5412682b31b3e0d0c13d929d113d045e0fe808904461424282804d02a60bdc08b8bdf01a6360a08bc34102a213d41d08315239a2f340eb8dd3022e14f21d0d1cf072f034c5cf42f789fe14240a98d7b0577034c8eb41fd8112142408d8d528113088c27f8505009a05a42ad8557057602246c28d7d04ce1f441c58d3f049a0acc50e82730d0a22646e481fc81130aec026855b0446141417b808909fe3d1400b838b04ce4cac38d9277217609cc94e868511290bde026855b0a0a022411182bb02a2013428284ff0ab604841ab8def0d2a36fc3e882a323a225f2090c4f5002e32fc4bc8d7704ce1f440eb81210546199c0dd42bb809a156c6a84223809a054c01b80f10ab634620d6c50919b506961a08077098616648a6415f871a0d0497c8f291ba503de6e48a1081e300dc682408b9d2240f2026c1a5009a127483181692646019e81c8e63048e099c79385eb0a0a3d5c12693610e5d01360d28017006e099c3e8932b0a0a44641598397009a03dc8f1801b0a0a) (ReplayFast.packedGroup 6 0x36bc6df8e77037a041a03fc24d04e6006c03f8e7d01ce180c082407f9326022c61f405b80461f44151804d0a12006c01b815300fe045c01b804d0046141403f8339004e1f44133824d05da09cc1518509002e0214083860302424b042f185eb05720b340618167030200fc0b8865d1b7e06f4103805a824327f42ac89f8810b00dc026850500fe0ce43e88267049a0bb413980171cfa06044eb816680ff009c011850504ce0134284801b00fe021427a84d301ce180c08292c10b4a044c2ac8d2f043e3512082c1391419039e65785591955021603f80230fa2099c12682ed04e6141400d804d002e0ae416782cd1b82059c20f81811cfa48d41698caf098e351a03fc02700461f44133824d05da09cc27f850505460134284801702a60ae416782cd01ce059c0c0803f018605c4330865d1c0a1a646df82f91cfa021430181bd00fe081c960805b81460ef402d917a80ff01fc2ac915a810b02142ac835919a502166068945235611aa03fc9dd144a46ac45e40278fa2099c1268017004e01fc04240278fa2099c12682ed09fe01340b48105004e0ae208bccf519e2305464782031295041e64f85591935041602687d104ce09341768169002e13fc10082b906160b348d340f780a60e748a940f19e1a0fdc83a40c1965e149c59140b995a2149c5e240b7820e13b412e40b5870e2d52052cb210a522bf2047cbc10a422ee2044d22b1789008e011816904ce02240f08067049e093415888c90505022600b802304ce01fc127824d010b0aac937829700ed01fe0f4805124f213fc0b390290396093414a929d09c501de0c5926e80cf005c18481050f6209b2011c04d0046142421c8023009a142422a4023804601dc0338017248600dc02682ff04ce0a72033c077006e341403b82670046013400b803700fe022427f8719010a02d40b280670a0a0ce2044c077006e33bc011807700fe14240268037073213fc04485291a4a21ec68a81ab1a4d022601b80b5011205a473b876f0fbe207487f8b16811321e497a8d1280cf14240b4860300cd02166478cf5011227ba03fc04d002e00dc38d850504e60ce403f871904ad01de03b801700460214921804d2432099c12782a306be180c661408580ee005c28482670046013404284ff0e32029405b80b9011e34ec0448a00811f023c06085291b2613946bf40c19cee180c34f8a1520b6287205cc9b901122d2205bcca3198a2c0c1b58cbe814b005c03b808509fe008c38c8267009a093c38d92770a0a0a8c139827f0d8239dc27b8daf0d32029494c8a18814b328c65f8cc102e246ac0c0893d2152059a042c077002e14241338023009a02dc27f80a5010a02e4060887f1a7234c4592827501e1030606088991122139441040c1802e099c02680c101ee14a46c990191afd03de1a18e7709ee1a7c95690f51af9030600b8267009a2d245a38b3f0a524ab480b40b99a6e225c5a28d8f203235ea052c07709fe02dc133804d00fe02e44af80a48173180c294889b1a762d241a183d680ff099c00b807e814b28043fc8a1d014a26e205bc01704ce218427f8cbf0e3a03c2047c50914363644044c5290c0501de026831f0046005c03b924304ce1bac3018efa810b005c38c826700ff093c38d927704fe0d4a03bc077009a101403b8267049e0a8c190407780ee013428283aa80ef178427f8306804f005c185830904de07d48d340238a12013400b803702d2008c27f8267049a093c17682b906160c240fa812b205a059c6e08481035e110c01f84bd0109008e02680370a0a0f6403b807f0112054401186a312fa1b34252899e804713fc282804d017a009c36b84f71bce36fc36586990e06421c6bb8341069234cc4498023016d009e6c38d7f0182462450f8d3b004e02da044c6710a0a013408d8d571aa6353c0eb828a80ff00dc02680770a0a054c044807f1a1630644a787931a0501fe0268037011e255c351895b091201fc38f408f809a00dc6908153006e1b341c7935a8113054c01b894d0d6a4c0c03fc2a30fa101de28283d909fe01dc03f893d1962330465f838d231213dc65186990f96420495b407f8a0a0f640c9815100fe1a8c4a28413129101fe28286cd19c6082466c4077992e324464989370172327a033c54d136501360b48077009a1274991806720c5013603b931900ee013427a801702a6099c12682730446022408b807f1bba4b040478c2501e2058a047c04d04ce093413984ff0a12005c2ad80f701e2350203fc117002e013428484ff04ce13d404786030446093413987d105664cac03f80f10345045e00b807704ce0934995926f0402068400b804d0a0a142413384f5011e180c11187d1054628b42ad88b5142e0e5408b40898446013428480770fa20acc1518267049a4cac27a8089011e180c09081a3258222942ad88948347099c00b81a30ff2286c94e855724ee28720d1c267002e156c383835d0ffd048627f85090a0a005c937820102420686960818ba476387a090c07f024222d450b91ab1fd64742090c55b1381023e02685091986156c1cb40898446005c026850909fe099c126827301e2366c2ad8d7880ff28542ad8a2480ef096c03b85090a0a013427a80170112006c0908267265606a403f818b0c06220c6e4929d14123fdc047418b80362174655929d0aae3fdc656407f802e)))) (q (q (q (ReplayFast.packedGroup 6 0x8c0238a190ac228c2071c023008e039406680e281cb008c023847301f22252070c325022a0384011804701ca05040de40e58046011c0728479019e0eda072c699022a0384008860100a6008c0238169005606f430182530f82074407b8963083e039480440e180a6008c02385e3064a0384049811e822b04541928023008e06f401180470c06094c3e081d3039d04560118047064a045402b83250bc6008c02380e181c2047e09680cf0b79045606681ce81f3158423040e783de0462071c99b0ac225f206fc16112f9033633686551d6d02f62ae8998812b12445304069819203345a1404d808606ac026809500d21b4c6f584f701be004405e8617023e222410f8a0e81bf037c034c01f00d21584199406980d20c946a84069803e052403440df803e25c419b8d6e812b013420b40699672156459e404d808606ac06f80950a0202544438273044e0a8c02682070c0a035419280e31d0e01a479780e701a2103c1de89bd11d2379441240e7803e03e450b821f1125038e04a8325044e0a8c44382730c0a007c07181af03aa0e2c1a686450822062a071c095110e09cc135801f01c615840738115026a00440a28dc90ac213ec450413589f6263208ac34103420f7a071c095064a221c1398227054609ac0718011009e04d40a28dc7022905160c3834324e64aaa09ac325110e09cc11382a3069a3602071c0230dc606ec91e8fc70cce061c08a800b01c604d208ac4fb112102f60c383430f8e4aba04ac095017a045430b9126822b008c10b8045137d02f604a81e1017902be0c3821c80d31b4c6f586d71b7e13dc358863503a63a9c807838d00d201ac92680991dfa05740c183bf015e045425482c50c4604a205ece771b5e035400f8e87023e05c40b981850306083405e821f112a103c0f888a4817b051405e840f132e07c6212837706e23a020a2c6d31bd61b5c6df84f70d6218d44be81d3071a0cdc035924d013205743ea811509520b140a241e180461b9c10a81e11b92011441341e18046132400740f99b0e0cdc4bd4095812a007c21c40e7871a102a04ac01f01ce078421b820f07861eac0a086a70c761b3c04a80f90811078600f8217037b28c42ac8a2c81cf007c22a801f0dce073c55e8dc9003e008c07388a9030e0d0c17d869d0cb245340b880fb16c1039e2ac804516b9037e02181ab01be078436e87ab023e039c55080d113563a1c00f81bd043e200a073c6d31bd61b743d584f70c6a037c06680c901ce2864472811f1d0e087c2fa411f8da637ac08f41e1808606ac06f801f03c22a842b08ab283c3010c0d580cd01be17c20d7ca170ac228aa0c5c4fb142904d627d897881bf05ac373821701be233c4d58dc91021037e06f80c9042e26fa06fc0df026a3724064882681bf061c1a180df23221a7418c8683229904d63738f8081cf074c1c6806b01b20572026cdb30f21010e0fa804d1eb6185c0fa804d1eb6039c0118f6f026a13e4021413580463dbc00f86050269010e39d804281cf008c7b782091a2d013602681f501ce008c7b786170c0600dc00f81b30046141c0db827305264a6c94c827103a207540e982d50a06062c6fd8994831706cc2ac82a725b1039e07384fd035e062c0118f6f0da637ac22d8503144106be0118f71031700dc0118f6f003e062c2b081af0a06285a0d7d21d00463dbc0ea8df109fa2852073c0e7004600dc7b7801f1385039e0738503035e008c7b78015066e22e20d7c0231ee1039e2ac850301ce141c51440e781ce06a627d8a2c81cf008c7b781d5035e141c512404d83ea078402689f100463dbc00f8b1301922a2c30280e70c2d01360118f6f13ee07c41ad80231ede27dc0f8801f009a18140d48616809b01340f8c01f0786085c1118d0b019a2a5430281f1081d088e10b8d050786097a0c5c18b143d08260ea85cf079907d60fa82091db9087e73b8e7d0d3e36bc0c08173248a081c19d9020841307d4104803702c1082601b85f08403015c075849321a102167438084820b28e408283ca83fb032c4678337156506f645f8337149d02160de87e880cf019c04241f583ea0c941048f6483eb080410481f50356008c6e4804703f907d6100820900463dbc011804703e9082601b820589220f02101c01f035508060f080230b5107f609a8d21066e25520fac1351d0e21d20f7c0c9104507a62ac8b6083c3008c01b836c839f0c744cd41bd9d0e0cdc45441af831248f47728e6c8357008c7b741a999e2156467a41a58a422aca0d1c52117d106866d785a083272a640648b32831703344d7416d81922c2a06ec5e501b904162b1810482cb18dc30f816380d604548e841518ab2179429090ec807f032c0678a4a804700fc01183c0807f033c065803e827314a415041359a42156468e40e781ce33fa096c82d0ab220a2095d0e30269045e083801b268a0812083c41b228210c2082c5571471039e2ac8cfc8117006c9404085915a1574455407f80b607ca033c5570ab222ba02dc0c908f1013600d82de807f008c52440358a522aca013c47309ed008e3e88267049a0bb4013802303c2019c3894023804e008c3e88267049a0bb413984ff0a0a0a8c0268509002e00dc0b4805b1b9204b415c902d03ea04ac0b38dc1030200d401f841f1ca630141ec8389076213ac251841d088e01fc7d2816d0cba) (ReplayFast.packedGroup 6 0x5ac01c4033800e0d0c01681ab030e01a4293852916021ee48e1866b0c5a1a648ca914d006200cc8948317099611bc1f4864302020a1c1469200806b00b40d5801f00d22c4c29380f8805b001c0d5802d00b2470c01a8473008e2c6c0348047006e2922023c005019e140c01680b5008d00d605a8035152e00dc7aa4035862200b402c81ab000e470c05a8b2b019e023a016c1ab003e00d40348a81016a06ac00f8d4b005a06ac00f82cb006e06ac00f82ff00ae001c0d5818701f900b605a81ab003e01a40b48007005a021c0158049245e02443e78a3f0c02001c0d5801f00d228fc01b80a506861edc0c388dd01564acc0b7803105ce082c31586290ca21a4c34e8efd255e44a418b9195229a076c142846709560e441e2868c812305a4003802d016a021c01581ab003e01a42948547149e1804478404982d2001c01680b5010e00ac0d5801f017e14a410780d106620124300803703a6044c4c1816b012102fe03a8169000e00b405a80870056180401b80b50356007c08f80fb01a202fa07dc1310882001c05581ab030e0d0c958803101f618a434e914c8263034449e411f816a103401b8a71000e05ac0d540b5803602d406792e2816b006c1fa8b4280d3008c4e88069016a04760118554816b006c003811d00b2470c05a80cb011d047600f80d50662035429480748227001c29489fd0a8e256a05fcca30a5234ea05ac5030009011e0238059000e2e2c047802323863dba047c007177611cc5d640499f4e001a023c0050a0a0422002c11d000a023c08e80050092011c08e80050cbe023e0849091212a4a344664047811e00dc08980b50a42001401180470531023e08980b50a42001c08e800500b202fc8e1808f08e6008c0238780822700140118047023d02d60028023008e047c002811d000e016405f91c3011e11cc05a80cb006e001401180470261023e0a2801b00460014023808f028a006c32d81450036008c00280470a42044c5e04145800a008c023902501a6047a098c1a5155902fe0118005008e466203bc50b00e34c140cd406fa51a121400b871b04ce05dc03b402982a601bc0014005a3ba053c9a18029178a0014098807102ae001c01680cb090a2a6a014c157029e0514848815909fe015402888f90052148c4c78d9506aa001c1a2802d010e0f0c0558229017e1d5c285836682b3055c0a28159251a079a0acc2b7029d055e084814580e204c6101814e811318b40494007800e0222048c96b0036260a003c505000e02440a74007828a0244003908d056204c420385050cbd05160118088826b012c31f40b58c1e2c62025c8db1e3e49a4025409d819e2f02044c09d019e022404880b4811302740da809d000e022409a8145084e016469a80cb1fa62a820a2c09d0a06175c003808900b204c47b791a1013a050606784f9169904d6069809c8263001c084882f013b04c404e8091023d02767b792e300362eec04e937f01dd04c6003810917150226048920d019e022208fc1a317b903be27c8bd4807701543de83cf203a45c4250892909ae00ec7f340eb81d207940f590bf200103a692f84a7200502760488be9175a14842818bdc8123001c04e80911c9e066a048c09d000e0244946909101d6498204ec091000e012604d93130091026e01180468123024404d8007012202740748505053503ae15782b481d342449c2805107020e4c7df821b038207141878ecd05ae09bc24f85de813b001c6e180910137008c28280708123001c0748e4f033620c2038d1eb18f9001e0038023001a007c077800700461134006c035001a2e7201cc03901a20c0201cc98b15a100d62948be9001b033c1784007800e0be408f800d000e04d401a819b270a014c384400d800e04d408f8035260a00f40068728806b219c29288a2800f04d408f8505007a066c9828135023e141401e819b0a06009402b801b0282352c17f81310bc64974048800707060e24296850109f21a8c03882f1065e468c97c865708a633747f68034800f00f40cd805724a6124c24c80eb24d23c7c01280072666499c04e8039013605ea04ec025013a05d4025414182b2219a09ac04123ba1414949800e808306b40208bc4825b066c010933324fa08d208fcc57009214ac637852518fa14a4643801b0a0612746348c61083a106c223841f251213e463c4115a60a321a084cdc3033503e65278037164103164b18109087613cc31f92ea8163459c1c240819fa2055c1d390e91f7a12e404081ed01620312076c45711fd0396072801100360eba072c01100364d3a026c1610099038640e80371005037e3c08bb2815f008c1d4404d803617c2008c0111ecd010e325842e8023010c02681ab01c2004406f4085904e033c41f40118022185c8964011810a1b4c30080af00ae178c00887c3112900463698deb0c0202bc00880570bc613dc335828924a618fc934843501da1064129844702ba0cb40ea83bd1f7a038e41280cf1079021602b85e30046011c04240df81c2039402181ab01c201340718e8701be37243c28dc91129037e011804701be0cdc19a8d8c81c708540718023008e07f4482833717d1039630b8f3881c737240fb40e18356008c0268047008606cc10280e101f2221c11382ed05720c2416780e504d6015c2f180e30022387a07cc0e10046011c22c40e58c0a)) (q (ReplayFast.packedGroup 6 0x13436881350f5901360268059033a007408583dd265e1eb2085c4f1073641d446d810b07e6095200ec109033a013428181690102008c00e847e833b01340ce8a96834b02d43b5803882ff15640bf41a38046143203cc059021205a41a38079213a41d20d0c10901360f7411f419d817e025408480231ede06743d684fb01963e24084937f07c5067605f810900463dbc04d809501962f745f28be90a6e2eb205fc507012a04240118f6f00b2026c06584fd0df202fc064847a821f1e240878770833305540a289ab1b92233a0cbc0b51bd6077c1ca814902ba15c407d416f89d613c4045410982121cdc203827d05620942084c1090e6d001e00d80068267163428d40ab8156157464240278aba009a07bc1e301ee18fc9cc4123a1f241d402c81cb0246073200cc01912b2385421e8499026649a41cf891f070502de0b790748017002c05b40f7801203da0c5c023078d061e0118c6e80d3372403441858a120c9401e41838a0e2a0a0bac17518a105fe95a80b482f3404405a41758a0e320a0b9c0250335027e844809e82e3195c05f416f984e497a0b0c4250ab603020afc17f033503a68709399051218fc0ce830f03c603a20acc1d508060d142c6930881cb0d0c0634005800a0392066c0050199009e002802682af00140af4155800a187204cc0050131053e002912081ff001407f4149800a4c520a2c0050a2904c60028e86825f00143474121800a405a08fc0052639046e0028e3c822700146db4101800a477a07ec005234903ee002864c8183001474040bf800a1b7205cc0050db102d600286d2815b001436b40ab800a38ba052c0050a7502760cc835881231574047c0050429022600281d723be0c6c34a86331b7e3de476081b923a202b431e82e10e5901f60048267253901460028e78806b0984134803522da01441284071800a06c2023d28d049a3b34384827d2151010600284f68073001473b402d84fe07e2008c047035201f40028047007201c44f080e5005a00444e4402d8022011c01c807113c2008c01684fd0082093c151800f0b56276a008c04709fa011c01c801100e3066c01ac1970069004600280470a1e2784020802301ca093c1268f6f054609cc03885590bca004436986d71cee39f435286c51b5e060c0aa85cb02e6377c29c82e907ce3ab48794071805a456201cc02d146200e41b7804700d22784011800f011201c4516848f0e3e13f41518041049d0226002804700d2278407289ed000a00e401680710afe011c03489e11cee36bc0448515145e289c45d8fd1040e3bdc4df408986c2011a01cc00500e228b4023806913c200b42bf86d70d8a039401c8a0f13da0bbc03ec04709f2289a038c4fb008d01a627f819a80933bbc88b85ba808f01244f08047006e3ce2024c19b0a16011e016807d13c2066c0388a2d025e011c12682510cf2407c1338049226201a42bf8005042a3f3421687ee8093001403e89e1008e066c80f812f00e240d4016812113ea1fd497a83d30091011e002812f00fa27840388a2d04e60a0402389f513660c4c4fd40479446001403e89e1003601c401682810afe39dc34f812f042a011c0cd80210da6374413e8407145a0d0499b808921ea27644d64089800a01f44f0819b04fa006c038802d050215fc73b869f025e08540238021080e27644d14071833601c411d8f7c80fb006c4da8f5b00463dbc9bf8a2280e3001400d807b13c203944f284fb0a0e01c203dc509033501c600280231ede03944f1937f13d101a68b6805180f60bcc0c88178809327ec002802d13fa27d41a291211365011e3f888010fee416c3fd404184a6004401cc02d14610046002801b13c200440118f6f0ab2179426f81510da61b7436b8e870cd6107c3638e050d8a106c20c8575090e111c236871f0b920a8c172825104e600e44f7832b02e205cc1ef832d07ca0d2c0c182110d5100e60028151083e106420d84870e3e0a8c12882730bca156436b86c50b920b9436986c70aea11b430584470dba38146f584df0cd6006c00880231ede457c215815d02b607440ee81d9030a00e4177804113fe0e2c928800e80830cac0b9832d07ca081c26781c70d1a01443d940398f9e2794148832b0c0e0cb2016c02d033600cc79c4035a25e05e4284807b09fe45b2019cf47251a389400b826700de4a74384402d84062782006c00500f9001e57680cf170500160028007019e00d42be4007800a00d49114005806a00340028033005a001a01ac0050212001e00387368067010400380050212052457740058a0a0012016c0710079001e0348007006e00b40198149148500ce0348007062206ac00f8527006a03e2003c033000e00d606781ab003e48aa019c02d0356007c9064007805a06ac00f8007006a030400d811b1661001e019802d000e05245894007805a001c0d58187003e0d0c01a8b3d0a52112c028805511c626dc0558089006100ce0238039006600b400381ab003e012467f801f02d6023a024c039006606ac00f80070092470c3358699019e2ecc003834306e5012601c8033005a06ac00f8007141605ac02440398066011c0d5801f00720272047c0d11aad01260689216808f149c0198035805a0522019c02d0356007c01a80330182006c01c85271662034c05c4039803606ac00f8038806706ac00f80070066) (ReplayFast.packedGroup 6 0x33c00580350b8211e4003802b00821a640168b07161646ac0cb8b0509fe3dba016c2a700ba001c047833702363dbc0eb87091049002e01a800700560c940658a3f149a291c153855d2605001e28080e1000a00bc015800b006a001c03f8c6f00a643a41d38fbd0a0a039c24c849300be00b40db827f03f2151481b83f120e203b42d3402d801600d4070800500fe31bc00390e90926017c015802f01ce3ef427c80c509e20fc42df81c3005a1ae203fc0e1000a002c01a89a480c7001457a4007801600d401780e1000a14147b78c871906156419b850301c20014005803509f200bc6438c830ab2001c05b892480171414017806300fe002c2ae855717da033c23c407f805e03840028063130205cc0cd8abd00fd002e01780630016140c082400b800e3dbc01780e1000a018c4c0819b0126268437380cd01e6015c0058bee8127001c7b7802f01c200140318981033615644ce86e7019a03cc02b8beb0017494c239809300ce032c00581f281334824370809881cf0c1418482b92179037e0c08178810f3f040cd406381be140c03185170a06038400280871f3d037e0708063005e140c2828f6f066e037a031c007001a13e403180e7130e021e282808681cf018c07380e1000a001c6418c7b1256047c7de866b077a3a3c5784063805e03ac070833700c5039e6ad80e1000a001c017814501ce321c495808f0442014442a40e7828a001c282808f130e05cc0cd8abd1b92039a078c02b01e2315a07bc08f10cd03d60158c5681e300d466e40ef993e157464e40e999be157466e40e1805603562c78b9c818700ac4a140c1805601d2003c007000a006c0158ca8810f066c0b98abd1f82013c01a802f0056021c0db8107074e3ef413c827d092607e402f8545127213e412284e080bf00bc2f98fb5049d001e282800700be066c00d8173157a2a5a02fc05f000d021e017811680cb13748068430806b4d1c140912f006a05ca02fc02f0056006c02f8b95178223ec282819b16de07ec09e8bbe80bf006c015856900be018e2828f6e80bf00bc00d800303f6033c5968b2f0aba0cdc470404b9d72195c1ac402f8a0614147b7806500be00bc025801f00c60304043406380361274831902b08ea107c23284db0fb617b41c480631905012e032805f003e00bc00d84f901861274831902b25d6111c22b841f07460dfc1de804b1706434c5c3404b80360354066804a81ab19ac067832d15d9030e00780c198de00ac373884a810f007c5c54065805e007c7cf405f80be3dba031c0c10aae0ffa02fc02f003e017c030c00f264623d202fc01f105e00be0cd81fb1c4a3c940b9819b266600bc10c8234805f05cc9998279206e1404712819b260a003c04384f90b8214b400d817b025a08d41b3822b0616191c11e82430482013c0708449027e10c406180a3092a05341ea83b307c213c40b78b150a8a386406a8fb505d6017c3a080630e9e00bc03081110e9500be3b987670eea1d7439e80f5005e040a031c06500c61ccc39f87450e8e051c14782bd0a221a2202fc2eb0f46017c3b487430efa1dec266854880bf049c02f87390eb21d3409d875481c3137483280a281874c1409f8431014612540a683b30e921e943bf805f0eb502fe2e980a6816f0034495409389320802040c02b161101e608a8c6e804b00946e2405b805600dc0c1405580962dfa026c0cf000a2bac3278af2809700ac425403989ba04fa015c04d0a0e00ac0258b1a8057042401c802b06de0472026c05b00962d7201cc0790102004402d804b1496015402d804d009600e4084816b0bc620a2040c109009a00e49bf805b009600ac30a807918222d5a03cc3250129016e015810900460dbc0078039009a012c02d8079026205540088055019603846fe85e31481016e015810900460dbc007804d009600e400f937f010215645a984f916b6016c30a80110196024c02a8a4f0bc620b2040c109009a00e4015802306de003c025813102aa032c008882700aa00ac02685e3033101e608480390096007c0f4405b8d621a64299802a809b108c025c02b06de016a015c10900463dbc05b80810212026c00080d5006e030c192802b01de02fc02580cf16b62d940cb88f08097242c5f6819717c500ae0008109064a4234158805924a6126424988db006e05a400d80e900f2396c015804b009a0e9407b907501e223241f7822d034503be05b81090102000401b80c3064a02e439080ef019e2d741778b5481df2eb44828be5032e2f72075ca5916a5030e05b803b018600340a080ee818702040848001006e3d8a05bc1090102026c05b80c30ab21c042de40c38212020404d80b70b7a02dc0678b5c817f042404d8bb3019e03e205bc081064a0002040cb3700b70424011804480a33724008403b80363d9a01cc1ab021100760d2810880030254084802313a204240ce8095003a00ec040809b017e1eb42809399211a030c02d803903a206fc02883bd000202da01cc1090136016c92f8123040e0e2401c405181d6042c52a80410cd63a3c6a4403980a200e49a882750a6100e60608039085a36bc0858ef714a9042e0658bea816f393405b40eb82e238aa040c19d003a042404d80eb211a09ec126829f240900ee08481690102026c00d803b2485013609a9398803b00740848169033a020402c810b1c4e))) (q (q (ReplayFast.packedGroup 6 0xac66d40278056141c64c40138056004c0138c990056141c0b6805a804f00ac0ba40138056326462b8189006e007c540817f19bd00260158ccc800700ac0018ccd000a000c4908009000600c402180131ede05cc0cd8abd009e372401a8029264600cc06481191556009c554403396a62d4401388228053193c0c940138012004c012d28d04ce011c126848504fa05da009c003154d00369468509006a004c0038e25264617dc7a390a9032200cc0b3812b02de041c24a8eab1c42020c99940098006010c4c34003808600c400180c3000a0024006838b0c9e03fc7b7892f004a23ac0198f5e801b0014637803512ea2f14006855712e60c9406588c68013010c00180c3000a0024982800d004b24bc4cd8035017900260618005125e002403d899b132e04e4010c0970fd1002601a807e8007000c010850900123dbc991802b001a009401a80e8804b4dfc07a4009800614247b7937f0042014c01280091d12269a012c031000614247b781d500964dfc42c80030a123dbc01881d500420d040638493093214240b9819b1ede014c0128419086618fc1e880b2804b006c20a83590cae057412982d08043000c0188021005614247b7937f18ae14247b7937f00560d040cd8dc9004a0e2c8c48def0d2603c443386c91c7e06340994025864a00ac42f8a7b013a2c02010c003006214240028f6f03aa193c0258c6f03363724022881e800700c400180210046320c0128a2d001a00d4014932308f2033c34b8bea80530d0417e8d6a80433dbc010819b1b9200340108035005601540148cdb03aa193c025888a80ab00ac181806703aa012a010d37f1905000e01880211ede000c02a937f00be31ba02ac02b02e6066c01a8abd1b9200342ab8055031a012c71a81d51509015603380291119000e1a0838b05fa46246f785570d3210a49bf80031b92216401a88a68007000c4f04021806201541a0806b0062018c0108079166e01c401a8d6c80f34c8c00685570ab200d46d64021806201541a0802100d70bf400840218062018c02a802111124c8c006855911510086009802b004206547dd817d05ea4bc41128239061a01f48c5406380aa008c1a089e105fa061c02fd32300be210a02ac0251b92008c02a885880bf15640064055868200ac0478559018e01e424382dd00a900c600380310046018c63e8035000e3694284805f1b4500c60038043011236547b7803126fe01aa018c34102e6066c02b80930c020b64046818d00960d6407281d10c5e195c24c803105c602a4129824f11620df40504093800e4dda046c00701c5022600780cf000e2d52035c00718f9018e0038d948087001c015800b005e010c031819b1ede00d403580891ab21b9c6654089805e001c015834119aa01b60178007019a1b9c3358d6721ea2cd2035c00700564c145f18b9b027a2f82031c043005e002c0038bd30682018c5f180330495018e003803517c2053c564405f8aae0032021c043000e00bc63e4043805e001c0158023000a3dbc9bf8cca805f010c00281d7005e0e540058ddf00c6017c18d81010d2a18cc6df86cb1ef201ac87791d123a608bc16482e1055219fc339866504260fac0468e9b21e5017e0eb83950ad610ac21682ad23a61bb437786350c3e01ac8e882bf00bd018e02181d7072a00bc6ef800b0bde046c0a480fb0c6e187c215842d0bce01ac877805f82520b843124043805e158c1ca800b00ba00ac0218b7f006a01b407e8b99032e13fc5b54043800e00ac011818b2266377c5d1402f805600bc66d8043005e10fc0604043872a010c18b86930d3e1064223832a808700bc0158cdb068200ac27d8ccc805f0e540eb802f008614f4035833d068218cc31a866d0dda43bc8e891d3014a0b0425682310a961bd439285e90b8a02b2021c02f072a002c200805f23a61bb437786990c3e0c5c8e8833f057e010a02fc05f01b61caa02fc2c903ae0e540448f7900be018c097408985920e5431986950111017e164839500be022618b8063867e010e06d84af0085017e16484af072a1a546df91d10b8a03f431e86fd0c92036c094402f83ae0e54005831b02021a4c34a869b0d321a7c3198dbf0d96195c7bc90db00d643bc8e891d304660fac16484b305c2017c01785c5000a03f431e80890d121bcc37e86ff0dee190433b86490c4e188404681290192036406b82772412063c0a185b308d211c4193402f859200ba02fc2c9024200be33d90b8801700b402f81d7072a002c18d86950c6636fc0b1400b805a00bc02f83950016100420f8419088e018c750831680c7018c1ca81d7067e024c37791d3016e18d433691d1054a032c35d40b79b960494035409383ae0592031c39503ae155c08f814b0235017e0168005000e2054049805f00c5024e01785890016001c03f80cf16b501fe003930500f61b0a031c007019e2cd202fc02d0dce033c0ab91b0805f00bc005805f006a033c5b3405f805e00d4017802d00ba0c44003802b019e032c5ac8a4d1c4a075c1ca8185048e00cc99580390d8604dc0ff83b5021d00be01680cf00c500b6015858e8017002c015802d005e008c425402f801600b401783950056017c96881df1bbe033c585405f801600b4015832500e900be003802b0e2100b61538005005a474433386a523a617944d38c82805b001400388148017) (ReplayFast.packedGroup 5 0x4c8c27e800a802b00ac62b800718fa0024126825304a2000c283826900163dbc99181d5190e0724055400980120014070400980121cda007c0050006005427d800e802b00ec01580f6801f007c002803b005605ac007401380a2250a007d2e510d9002e01d800718fa3184017892e8013000c27d8003006a00a41278065054609f413c801303360fec460817300763dbc00d8049006600240c0819f034e005400c83bd20ca0f5402b80bf157a002c0078067020a1d8c013400f8076000c2878007016a17e46f585871fde2a44047880e801700ec0158303008202043358e8f06520fe464e40098006066c1fd8173006a002c00484ef09d605bc21884a3157a0082005c00302e605ec103819b07f600ec01a8031004a003c0058105022600b2012c003000e015c960925302de009431f402d805a003a014c27d04f2000c01a801303360fec1878f6f1e4a001c015825304ca092413180490066041c0b780290aa602ec18181790302002428f83630116134489b403389fa000a014c03504f209f4001801303360fec18782650092098c12482531ede3c94003816f017600a408280b51bd6482401880df001100c603480968053001c001803502de154c083803b0052002428f806906760d8c04b863f00d900a60c0819f02b619446f5862b016a009e0f984790e0a019a012c5531e3e147a010c0570792027c3ec40098006001c00d85530012147a00cc0a3014e013c8c3401589de13ac21884a300720f24839401389fe000a006c4ff02bd002678f8364800700ec00480030a0e003400980051905004e00183fd000e0024001800d0032004c0568dbf016a37ac0ea8021006e31e475f8859013224bc00a8dc918de05544f040219c56001453a4019800a31f2006c0030a16000c283801300123dbc0438035016a02b46f5868b1b7e02644cc8997130e01cc01040038026002400180071a1e345c00682c71edd003600c80351a3e001c68b80b90db6009c4aa8509001a009468e8d2101ba2a4a013c0071a2e4c0c15187d11ec900660028c608027004c0048005006a1cda009c0030032004c28380271b5215646d6849714be003a013c0130a0e000c00480191ede001c2ab855d1b36368c0028dab02b2320c03b88a5001e066c086803e8027000c0048d1f0aae3474002801318c10066011850b18c2347c2ab8d1d002706147b2400980123dbc285802b00063262004c02b0006326400180090026009c0b480190aae03c200cc003005600240098153010e009c0cd803502d2001c05a8deb0d163354078894300e646d44338019150204341ba40198056491c02b80190fba46d44044027804e)) (q (ReplayFast.packedGroup 4 0x8c63b400181aa002408480370002025408e81088013000c00483db01a62eb4004c0d5001a002c0848023010a3dbc0078f6700b2468400484fb1cea000c7a2400980061b540018085021200240078059040600440688acd02c20e2405884e709de0682008c0031795003e02c8fd30001002602c8008801b0354006800b821202bc005400d8212080c005802300b23dbc00e85610f2d002e001934e8013178c0004007808e01bc00b83508007000c0048251049a003400184fd000e003c101801518de000c07a800b00ba13fc030804d1edd002e00782030015003e00482510006003c0e484fd0025003e008802b0012093400c850704d23dbc00d80050042003c42d401b80760024126801904d23dbc2838011000e321c07a83cd18fe317c04888568033001c00c8c871906006c63e4011800613f40048251000600440e4801389fe00647b78007002a00ac6378c7d18ae193c6304011802a00ec0098c6f190e002c6428dc90aba05540084013802a0014015803b196e3264074814502aa004a00ac00900560054002801f110e01d2010c023000a00ac2838003001209440e4803b1ede05ac0778130803f005404d8019800a001c0158cd519be006c66d4015800e31f400a8c830032006e004824d04a6094415181511e9a1c7a00cc003190e) (ReplayFast.packedGroup 1 0xc002800080071cdc00380030079001e0a98f6f00120814133928d049a093c13e800680133dbc00580030011002e01187308013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28891 : (runProg 6 (evenMask 217) (s28891,get4 s28891 0) p28891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h75 h77 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have good : Claims4 f s28891 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z6746,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1145,Z7138,Z1145,Z1145⟩,⟨Z2083,Z7500,Z2083,Z2083⟩,Z3260⟩,⟨⟨Z297,Z6851,Z297,Z297⟩,⟨(R u89 Z1401 89),(R (R Z7234 u55 55) u119 119),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2281 112),Z7626,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3595⟩,⟨⟨Z588,(R Z6940 u77 77),Z588,Z588⟩,⟨(R u32 Z1642 32),(R Z7335 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u114 (R u113 Z2553 113) 114),Z7748,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,Z3842⟩,⟨⟨Z989,Z7020,Z989,Z989⟩,⟨(R Z1919 u97 97),(R Z7413 u77 77),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u114 Z2989 114),(R (R Z7823 u55 55) u119 119),(R u114 Z2989 114),(R u114 Z2989 114)⟩,Z5170⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6772 u75 75),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u119 119),Z7158,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2138,Z7528,Z2138,Z2138⟩,Z3333⟩,⟨⟨Z349,Z6873,Z349,Z349⟩,⟨(R u96 Z1456 96),(R (R Z7274 u55 55) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2344 u77 77),Z7652,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3645⟩,⟨⟨Z671,Z6958,Z671,Z671⟩,⟨(R Z1760 u97 97),(R Z7361 u75 75),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2686 49),(R (R Z7765 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3870⟩,⟨⟨Z1027,Z7036,Z1027,Z1027⟩,⟨Z1957,(R Z7432 u77 77),Z1957,Z1957⟩,⟨(R Z3025 u51 51),Z7841,(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z5409⟩⟩,⟨⟨⟨Z185,(R Z6790 u77 77),Z185,Z185⟩,⟨(R u96 Z1244 96),(R Z7178 u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2180,Z7555,Z2180,Z2180⟩,Z3397⟩,⟨⟨Z401,(R Z6902 u77 77),Z401,Z401⟩,⟨(R u32 Z1523 32),(R (R Z7297 u75 75) u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2387 112),Z7668,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3739⟩,⟨⟨(R Z774 u77 77),Z6977,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1821,(R Z7378 u75 75),Z1821,Z1821⟩,⟨(R u114 Z2778 114),Z7784,(R u114 Z2778 114),(R u114 Z2778 114)⟩,Z4758⟩,⟨⟨Z1071,(R Z7065 u75 75),Z1071,Z1071⟩,⟨Z1988,(R Z7460 u77 77),Z1988,Z1988⟩,Z3105,(R (R (R Z6334 u55 55) u77 77) u119 119)⟩⟩,⟨⟨⟨Z262,Z6822,Z262,Z262⟩,⟨(R u89 Z1338 89),(R (R (R Z7198 u55 55) u77 77) u119 119),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2237 u75 75),(R (R Z7593 u55 55) u119 119),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3505⟩,⟨⟨Z497,(R Z6923 u75 75),Z497,Z497⟩,⟨(R u32 Z1574 32),(R (R (R Z7316 u55 55) u75 75) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2436 112),Z7685,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3794⟩,⟨⟨(R u114 Z924 114),Z7003,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1863,(R (R (R Z7394 u55 55) u75 75) u119 119),Z1863,Z1863⟩,⟨(R u49 Z2910 49),Z7807,(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z4929⟩,⟨⟨Z1122,(R (R Z7103 u55 55) u119 119),Z1122,Z1122⟩,⟨Z2030,(R Z7481 u77 77),Z2030,Z2030⟩,(R (R Z3157 u117 117) u121 121),Z6722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6752,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1149,Z7142,Z1149,Z1149⟩,⟨(R u9 Z2090 9),Z7505,(R u9 Z2090 9),(R u9 Z2090 9)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z308,(R (R Z6859 u55 55) u119 119),Z308,Z308⟩,⟨(R u32 Z1420 32),Z7248,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2312,Z7630,Z2312,Z2312⟩,Z3617⟩,⟨⟨(R Z612 u75 75),(R Z6944 u77 77),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1648 96),(R (R (R Z7339 u55 55) u75 75) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u114 (R u113 Z2557 113) 114),Z7752,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,Z3850⟩,⟨⟨Z993,Z7024,Z993,Z993⟩,⟨Z1924,(R Z7418 u77 77),Z1924,Z1924⟩,⟨Z2999,(R (R Z7827 u55 55) u119 119),Z2999,Z2999⟩,Z5213⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6776 u75 75),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1200 u119 119),Z7164,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2150,Z7539,Z2150,Z2150⟩,Z3351⟩,⟨⟨Z353,(R (R Z6880 u55 55) u119 119),Z353,Z353⟩,⟨(R Z1489 u25 25),Z7281,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2352 48),(R (R Z7656 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3652⟩,⟨⟨Z694,Z6964,Z694,Z694⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7365 u75 75),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2699 49),Z7770,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3876⟩,⟨⟨Z1037,Z7048,Z1037,Z1037⟩,⟨Z1963,(R Z7447 u77 77),Z1963,Z1963⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7849 u55 55) u119 119),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5706⟩⟩,⟨⟨⟨Z191,Z6794,Z191,Z191⟩,⟨(R u89 Z1281 89),(R (R (R Z7184 u55 55) u75 75) u119 119),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2199,(R (R Z7562 u55 55) u119 119),Z2199,Z2199⟩,Z3456⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z6910,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1535 32),(R (R Z7302 u75 75) u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),Z7672,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6981,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1834,(R Z7382 u75 75),Z1834,Z1834⟩,⟨(R Z2864 u55 55),(R (R Z7791 u55 55) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4767⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z7070 u77 77),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z2007,(R Z7469 u77 77),Z2007,Z2007⟩,Z3126,(R Z6339 u77 77)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6826,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 Z1342 89),Z7202,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2248 48),(R (R Z7601 u55 55) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3519⟩,⟨⟨(R Z507 u73 73),(R Z6927 u75 75),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1581 32),(R Z7320 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2473 112),Z7734,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3810⟩,⟨⟨Z936,Z7007,Z936,Z936⟩,⟨Z1868,(R Z7398 u77 77),Z1868,Z1868⟩,⟨Z2950,Z7811,Z2950,Z2950⟩,Z5064⟩,⟨⟨Z1127,Z7112,Z1127,Z1127⟩,⟨(R u48 Z2045 48),(R (R (R Z7485 u55 55) u77 77) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3181,(R (R Z6727 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z6760 u55 55) u119 119),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1172 u55 55),Z7149,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u9 Z2102 9),Z7509,(R u9 Z2102 9),(R u9 Z2102 9)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z6863,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1437,Z7252,Z1437,Z1437⟩,⟨Z2318,Z7644,Z2318,Z2318⟩,Z3632⟩,⟨⟨Z621,Z6949,Z621,Z621⟩,⟨Z1712,(R Z7353 u75 75),Z1712,Z1712⟩,⟨Z2645,Z7756,Z2645,Z2645⟩,Z3855⟩,⟨⟨Z1016,Z7028,Z1016,Z1016⟩,⟨Z1937,(R Z7422 u77 77),Z1937,Z1937⟩,⟨Z3006,Z7831,Z3006,Z3006⟩,Z5260⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6780 u77 77),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1210 32),(R (R Z7169 u55 55) u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2164,Z7543,Z2164,Z2164⟩,Z3372⟩,⟨⟨Z380,Z6884,Z380,Z380⟩,⟨(R u89 Z1503 89),(R (R Z7288 u55 55) u119 119),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2362 48),Z7660,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3668⟩,⟨⟨(R Z718 u77 77),Z6968,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7370 u75 75),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2743,Z7776,Z2743,Z2743⟩,Z3885⟩,⟨⟨Z1041,(R (R Z7053 u75 75) u77 77),Z1041,Z1041⟩,⟨Z1971,(R Z7451 u77 77),Z1971,Z1971⟩,Z3054,Z6075⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6808,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z7188 u77 77),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2208,Z7568,Z2208,Z2208⟩,Z3489⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z6914,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1549 96),(R (R Z7306 u75 75) u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2428 112),Z7676,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3764⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6995,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1848,(R Z7386 u75 75),Z1848,Z1848⟩,⟨(R Z2887 u119 119),(R (R Z7799 u55 55) u119 119),(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z4803⟩,⟨⟨Z1095,(R Z7076 u77 77),Z1095,Z1095⟩,⟨Z2018,(R Z7473 u77 77),Z2018,Z2018⟩,Z3134,(R (R Z6554 u55 55) u119 119)⟩⟩,⟨⟨⟨Z282,Z6842,Z282,Z282⟩,⟨Z1359,Z7214,Z1359,Z1359⟩,⟨(R u48 Z2259 48),Z7609,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3536⟩,⟨⟨(R u9 Z515 9),(R Z6931 u75 75),(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1601 96),(R Z7326 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2481 112),Z7738,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3823⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7012 u55 55) u119 119),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1873,(R Z7404 u77 77),Z1873,Z1873⟩,⟨Z2965,Z7815,Z2965,Z2965⟩,Z5093⟩,⟨⟨Z1134,Z7129,Z1134,Z1134⟩,⟨(R u112 Z2064 112),Z7489,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3206,(R Z6732 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z6766 u75 75),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1180,(R (R Z7154 u55 55) u119 119),Z1180,Z1180⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7524,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3320⟩,⟨⟨Z330,Z6867,Z330,Z330⟩,⟨(R u96 Z1446 96),Z7266,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2332,(R (R Z7648 u55 55) u119 119),Z2332,Z2332⟩,Z3639⟩,⟨⟨Z628,Z6953,Z628,Z628⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7357 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7760,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3861⟩,⟨⟨Z1021,(R (R Z7032 u55 55) u119 119),Z1021,Z1021⟩,⟨Z1951,(R Z7428 u77 77),Z1951,Z1951⟩,⟨Z3015,Z7836,Z3015,Z3015⟩,Z5380⟩⟩,⟨⟨⟨Z179,(R Z6786 u77 77),Z179,Z179⟩,⟨(R u96 Z1235 96),(R (R Z7173 u75 75) u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2168,(R (R Z7548 u55 55) u119 119),Z2168,Z2168⟩,Z3384⟩,⟨⟨Z389,Z6896,Z389,Z389⟩,⟨(R Z1516 u77 77),Z7292,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2377 112),Z7664,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3704⟩,⟨⟨Z735,Z6973,Z735,Z735⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7374 u75 75),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R Z2756 u50 50),Z7780,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z4742⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7061 u75 75),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1975,(R Z7456 u77 77),Z1975,Z1975⟩,Z3099,(R Z6263 u75 75)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6814 u55 55) u119 119),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1330 u25 25),(R Z7193 u77 77),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2223,Z7576,Z2223,Z2223⟩,Z3498⟩,⟨⟨(R u9 Z465 9),(R Z6918 u75 75),(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1559 96),(R Z7312 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2432 112),Z7681,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3771⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6999,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1853,(R Z7390 u75 75),Z1853,Z1853⟩,⟨(R u49 Z2898 49),Z7803,(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z4870⟩,⟨⟨Z1108,(R Z7080 u77 77),Z1108,Z1108⟩,⟨(R Z2026 u119 119),(R Z7477 u77 77),(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R (R Z3152 u117 117) u121 121),(R Z6716 u77 77)⟩⟩,⟨⟨⟨Z289,Z6846,Z289,Z289⟩,⟨(R u89 Z1388 89),Z7226,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2274 112),(R (R Z7619 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3586⟩,⟨⟨(R u9 Z525 9),(R Z6936 u77 77),(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1605 96),(R Z7330 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u114 (R u113 Z2549 113) 114),Z7743,(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,Z3829⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z7016,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7408 u77 77),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2971 u50 50),(R (R Z7819 u55 55) u119 119),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z5140⟩,⟨⟨Z1141,Z7134,Z1141,Z1141⟩,⟨(R u112 Z2071 112),Z7496,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3211,Z6741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6748 u75 75),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,Z7139,Z1146,Z1146⟩,⟨Z2084,Z7502,Z2084,Z2084⟩,(R Z3261 u119 119)⟩,⟨⟨Z298,(R (R Z6852 u55 55) u119 119),Z298,Z298⟩,⟨(R Z1411 u75 75),Z7235,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2286 112),(R (R Z7627 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3613⟩,⟨⟨Z590,(R Z6941 u77 77),Z590,Z590⟩,⟨(R u96 Z1643 96),(R Z7336 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u114 (R u113 Z2554 113) 114),Z7749,(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,Z3847⟩,⟨⟨Z990,Z7021,Z990,Z990⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7414 u77 77),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u114 Z2990 114),Z7824,(R u114 Z2990 114),(R u114 Z2990 114)⟩,Z5190⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6773 u75 75),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u119 119),(R (R Z7159 u55 55) u119 119),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2141,Z7529,Z2141,Z2141⟩,Z3335⟩,⟨⟨Z350,(R (R Z6874 u55 55) u119 119),Z350,Z350⟩,⟨Z1466,Z7275,Z1466,Z1466⟩,⟨(R Z2345 u77 77),Z7653,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3647⟩,⟨⟨Z676,Z6959,Z676,Z676⟩,⟨Z1765,(R Z7362 u75 75),Z1765,Z1765⟩,⟨(R u49 Z2687 49),Z7766,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3873⟩,⟨⟨Z1029,(R Z7037 u75 75),Z1029,Z1029⟩,⟨Z1958,(R Z7433 u77 77),Z1958,Z1958⟩,⟨Z3035,(R (R Z7843 u55 55) u119 119),Z3035,Z3035⟩,Z5455⟩⟩,⟨⟨⟨Z188,(R Z6791 u77 77),Z188,Z188⟩,⟨(R u96 Z1245 96),(R Z7180 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2183,Z7556,Z2183,Z2183⟩,Z3434⟩,⟨⟨Z403,Z6904,Z403,Z403⟩,⟨(R u32 Z1530 32),(R (R Z7298 u75 75) u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2389 112),(R (R Z7669 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3756⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6978 u55 55) u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,(R (R (R Z7379 u55 55) u75 75) u119 119),Z1822,Z1822⟩,⟨Z2780,(R (R Z7787 u55 55) u119 119),Z2780,Z2780⟩,Z4759⟩,⟨⟨Z1076,(R Z7067 u75 75),Z1076,Z1076⟩,⟨Z1990,(R Z7461 u77 77),Z1990,Z1990⟩,Z3107,(R (R (R Z6335 u55 55) u77 77) u119 119)⟩⟩,⟨⟨⟨Z263,Z6823,Z263,Z263⟩,⟨(R u89 Z1339 89),(R Z7199 u77 77),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R Z2238 u75 75),Z7594,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3506⟩,⟨⟨Z501,(R Z6924 u75 75),Z501,Z501⟩,⟨(R u32 Z1575 32),(R Z7317 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2437 112),Z7686,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3797⟩,⟨⟨(R u114 Z927 114),Z7004,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1864,(R Z7395 u75 75),Z1864,Z1864⟩,⟨Z2946,(R (R Z7808 u55 55) u119 119),Z2946,Z2946⟩,Z4971⟩,⟨⟨Z1124,Z7108,Z1124,Z1124⟩,⟨(R u48 Z2032 48),(R Z7482 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3158,Z6724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6757,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,Z7143,Z1154,Z1154⟩,⟨(R u9 Z2093 9),Z7506,(R u9 Z2093 9),(R u9 Z2093 9)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z309,Z6860,Z309,Z309⟩,⟨(R u32 Z1424 32),Z7249,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2313,Z7631,Z2313,Z2313⟩,Z3618⟩,⟨⟨(R Z614 u75 75),(R Z6945 u77 77),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1649 96),(R Z7340 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u114 (R u113 Z2558 113) 114),Z7753,(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,Z3852⟩,⟨⟨Z999,Z7025,Z999,Z999⟩,⟨Z1930,(R (R (R Z7419 u55 55) u77 77) u119 119),Z1930,Z1930⟩,⟨Z3000,(R (R Z7828 u55 55) u119 119),Z3000,Z3000⟩,Z5219⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z6777 u75 75),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1201,Z7166,Z1201,Z1201⟩,⟨Z2153,Z7540,Z2153,Z2153⟩,Z3352⟩,⟨⟨Z354,Z6881,Z354,Z354⟩,⟨(R u89 Z1497 89),Z7282,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2359 48),Z7657,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3661⟩,⟨⟨Z714,Z6965,Z714,Z714⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z7366 u55 55) u75 75) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2700 49),Z7771,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3878⟩,⟨⟨Z1038,(R (R Z7049 u55 55) u119 119),Z1038,Z1038⟩,⟨Z1966,(R Z7448 u77 77),Z1966,Z1966⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7850 u55 55) u119 119),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5953⟩⟩,⟨⟨⟨Z192,Z6796,Z192,Z192⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z7185 u75 75),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2203,(R (R Z7563 u55 55) u119 119),Z2203,Z2203⟩,Z3458⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z6911,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1546 96),(R (R (R (R Z7303 u55 55) u75 75) u77 77) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2406 48),Z7673,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6992,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1844,(R Z7383 u75 75),Z1844,Z1844⟩,⟨(R Z2865 u55 55),(R (R Z7793 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4769⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z7072 u77 77),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z2010,(R (R (R Z7470 u55 55) u77 77) u119 119),Z2010,Z2010⟩,Z3127,(R Z6341 u77 77)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6827,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1343 89),Z7203,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u48 Z2249 48),Z7606,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3521⟩,⟨⟨(R Z508 u73 73),(R (R (R Z6928 u55 55) u75 75) u119 119),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1582 32),(R Z7322 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2474 112),Z7735,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3813⟩,⟨⟨Z941,Z7008,Z941,Z941⟩,⟨Z1869,(R Z7399 u77 77),Z1869,Z1869⟩,⟨Z2952,(R (R Z7812 u55 55) u119 119),Z2952,Z2952⟩,Z5065⟩,⟨⟨Z1130,Z7113,Z1130,Z1130⟩,⟨(R u48 Z2050 48),(R Z7486 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3182,Z6728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1173 u55 55),Z7150,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2104 u33 33),Z7510,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z6864,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),(R (R Z7253 u55 55) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2326,Z7645,Z2326,Z2326⟩,Z3633⟩,⟨⟨Z622,Z6950,Z622,Z622⟩,⟨Z1723,(R Z7354 u75 75),Z1723,Z1723⟩,⟨Z2647,Z7757,Z2647,Z2647⟩,Z3856⟩,⟨⟨Z1017,Z7029,Z1017,Z1017⟩,⟨Z1941,(R Z7424 u77 77),Z1941,Z1941⟩,⟨Z3009,Z7832,Z3009,Z3009⟩,Z5271⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6781 u77 77),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1221 32),Z7170,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2165,Z7544,Z2165,Z2165⟩,Z3375⟩,⟨⟨Z383,Z6891,Z383,Z383⟩,⟨(R u89 Z1505 89),(R (R Z7289 u55 55) u119 119),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2364 48),Z7661,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3670⟩,⟨⟨(R Z719 u77 77),Z6969,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R Z1813 u97 97),(R Z7371 u75 75),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2744,Z7777,Z2744,Z2744⟩,Z4733⟩,⟨⟨Z1042,(R Z7058 u75 75),Z1042,Z1042⟩,⟨Z1972,(R Z7452 u77 77),Z1972,Z1972⟩,Z3073,(R (R Z6085 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R Z7189 u77 77),Z1307,Z1307⟩,⟨Z2209,Z7570,Z2209,Z2209⟩,Z3491⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z6915,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1556 96),(R Z7307 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2429 112),Z7677,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3765⟩,⟨⟨Z883,Z6996,Z883,Z883⟩,⟨Z1850,(R Z7387 u75 75),Z1850,Z1850⟩,⟨(R Z2890 u119 119),Z7800,(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z4812⟩,⟨⟨Z1101,(R Z7077 u77 77),Z1101,Z1101⟩,⟨Z2021,(R Z7474 u77 77),Z2021,Z2021⟩,Z3135,(R (R Z6556 u55 55) u119 119)⟩⟩,⟨⟨⟨Z285,Z6843,Z285,Z285⟩,⟨Z1360,Z7219,Z1360,Z1360⟩,⟨(R u48 Z2261 48),Z7610,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3540⟩,⟨⟨Z518,(R Z6932 u77 77),Z518,Z518⟩,⟨(R u96 Z1602 96),(R Z7327 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2487 112),Z7739,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3826⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7013,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1874,(R Z7405 u77 77),Z1874,Z1874⟩,⟨(R Z2967 u50 50),Z7816,(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z5096⟩,⟨⟨Z1137,Z7130,Z1137,Z1137⟩,⟨(R u112 Z2065 112),Z7491,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3207,Z6736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6767 u75 75),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1185,Z7155,Z1185,Z1185⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7525,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3322⟩,⟨⟨Z336,Z6868,Z336,Z336⟩,⟨(R u96 Z1450 96),(R (R Z7268 u55 55) u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2333,Z7649,Z2333,Z2333⟩,Z3641⟩,⟨⟨(R u9 Z630 9),(R (R Z6955 u55 55) u119 119),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z7358 u55 55) u75 75) u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7762,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3866⟩,⟨⟨Z1022,(R (R Z7033 u55 55) u119 119),Z1022,Z1022⟩,⟨Z1953,(R Z7429 u77 77),Z1953,Z1953⟩,⟨Z3018,(R (R Z7837 u55 55) u119 119),Z3018,Z3018⟩,Z5381⟩⟩,⟨⟨⟨Z180,(R Z6787 u77 77),Z180,Z180⟩,⟨(R u96 Z1236 96),(R Z7174 u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2169,Z7549,Z2169,Z2169⟩,Z3388⟩,⟨⟨Z392,(R (R Z6897 u55 55) u119 119),Z392,Z392⟩,⟨(R u32 Z1520 32),(R (R Z7293 u75 75) u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2378 112),Z7665,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3710⟩,⟨⟨Z747,Z6974,Z747,Z747⟩,⟨Z1818,(R Z7375 u75 75),Z1818,Z1818⟩,⟨(R Z2757 u50 50),Z7781,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z4743⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7062 u75 75),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1976,(R (R (R Z7457 u55 55) u77 77) u119 119),Z1976,Z1976⟩,Z3101,(R (R (R Z6278 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z6819,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u89 Z1335 89),(R Z7195 u77 77),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2226,Z7589,Z2226,Z2226⟩,Z3500⟩,⟨⟨(R u9 Z466 9),(R Z6919 u75 75),(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1560 96),(R Z7313 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2433 112),(R (R Z7682 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3773⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7000,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1854,(R Z7391 u75 75),Z1854,Z1854⟩,⟨(R u49 Z2901 49),(R (R Z7804 u55 55) u119 119),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z4875⟩,⟨⟨Z1112,(R Z7081 u77 77),Z1112,Z1112⟩,⟨(R Z2027 u119 119),(R Z7478 u77 77),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R (R Z3153 u117 117) u121 121),Z6718⟩⟩,⟨⟨⟨Z294,Z6847,Z294,Z294⟩,⟨(R u89 Z1390 89),Z7230,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2275 112),Z7621,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3589⟩,⟨⟨(R u9 Z528 9),(R Z6937 u77 77),(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1606 96),(R Z7331 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u114 (R u113 Z2550 113) 114),(R (R Z7744 u55 55) u119 119),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,Z3830⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z7017,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7409 u77 77),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2984,Z7820,Z2984,Z2984⟩,Z5159⟩,⟨⟨Z1142,Z7135,Z1142,Z1142⟩,⟨(R u112 Z2073 112),(R (R Z7497 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3235 u55 55),Z6742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z6749 u77 77),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1147,Z7140,Z1147,Z1147⟩,⟨Z2086,Z7503,Z2086,Z2086⟩,(R Z3262 u119 119)⟩,⟨⟨Z299,Z6853,Z299,Z299⟩,⟨(R u32 Z1414 32),Z7236,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2287 112),(R (R Z7628 u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3614⟩,⟨⟨Z605,(R (R (R Z6942 u55 55) u77 77) u119 119),Z605,Z605⟩,⟨(R u96 Z1644 96),(R Z7337 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u114 (R u113 Z2555 113) 114),(R (R Z7750 u55 55) u119 119),(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,Z3848⟩,⟨⟨Z991,Z7022,Z991,Z991⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7416 u77 77),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u114 Z2992 114),Z7825,(R u114 Z2992 114),(R u114 Z2992 114)⟩,Z5198⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6774 u75 75),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u119 119),Z7160,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2144,Z7532,Z2144,Z2144⟩,Z3337⟩,⟨⟨Z351,(R (R Z6878 u55 55) u119 119),Z351,Z351⟩,⟨Z1474,Z7278,Z1474,Z1474⟩,⟨(R Z2346 u77 77),Z7654,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3649⟩,⟨⟨Z679,Z6961,Z679,Z679⟩,⟨Z1770,(R Z7363 u75 75),Z1770,Z1770⟩,⟨(R u49 Z2688 49),Z7767,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3874⟩,⟨⟨Z1034,Z7041,Z1034,Z1034⟩,⟨Z1959,(R Z7444 u77 77),Z1959,Z1959⟩,⟨Z3044,(R (R Z7844 u55 55) u119 119),Z3044,Z3044⟩,Z5480⟩⟩,⟨⟨⟨Z189,(R Z6792 u77 77),Z189,Z189⟩,⟨(R u96 Z1247 96),(R Z7182 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2188,(R (R Z7557 u55 55) u119 119),Z2188,Z2188⟩,Z3451⟩,⟨⟨Z404,Z6907,Z404,Z404⟩,⟨(R u32 Z1531 32),(R (R Z7300 u75 75) u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2390 112),Z7670,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3758⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6979,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1828,(R Z7380 u75 75),Z1828,Z1828⟩,⟨(R Z2784 u117 117),Z7788,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z4764⟩,⟨⟨Z1082,(R Z7068 u77 77),Z1082,Z1082⟩,⟨Z1995,(R (R (R Z7464 u55 55) u77 77) u119 119),Z1995,Z1995⟩,Z3112,(R (R (R Z6336 u55 55) u77 77) u119 119)⟩⟩,⟨⟨⟨Z267,Z6824,Z267,Z267⟩,⟨(R u89 Z1340 89),(R Z7200 u77 77),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2240 u75 75),Z7595,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3515⟩,⟨⟨Z504,(R Z6925 u75 75),Z504,Z504⟩,⟨(R u32 Z1576 32),(R Z7318 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2471 48),Z7687,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3799⟩,⟨⟨(R u114 Z929 114),(R (R Z7005 u55 55) u119 119),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1866,(R Z7396 u75 75),Z1866,Z1866⟩,⟨Z2947,Z7809,Z2947,Z2947⟩,Z5018⟩,⟨⟨Z1125,Z7109,Z1125,Z1125⟩,⟨(R u48 Z2035 48),(R (R (R Z7483 u55 55) u77 77) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3163,Z6725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1159,Z7144,Z1159,Z1159⟩,⟨Z2095,Z7507,Z2095,Z2095⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z310,Z6861,Z310,Z310⟩,⟨(R u32 Z1425 32),Z7250,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2314,Z7632,Z2314,Z2314⟩,Z3619⟩,⟨⟨(R Z616 u75 75),Z6946,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1652 96),(R Z7341 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u114 Z2574 114),Z7754,(R u114 Z2574 114),(R u114 Z2574 114)⟩,Z3853⟩,⟨⟨Z1005,Z7026,Z1005,Z1005⟩,⟨Z1931,(R Z7420 u77 77),Z1931,Z1931⟩,⟨Z3002,(R (R Z7829 u55 55) u119 119),Z3002,Z3002⟩,Z5224⟩⟩,⟨⟨⟨Z141,(R Z6778 u75 75),Z141,Z141⟩,⟨(R u32 Z1206 32),(R (R Z7167 u55 55) u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2156,Z7541,Z2156,Z2156⟩,Z3357⟩,⟨⟨Z365,Z6882,Z365,Z365⟩,⟨(R u89 Z1499 89),(R (R Z7283 u55 55) u119 119),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2360 48),Z7658,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3663⟩,⟨⟨Z715,Z6966,Z715,Z715⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7368 u75 75),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2734,(R (R Z7772 u55 55) u119 119),Z2734,Z2734⟩,Z3881⟩,⟨⟨Z1039,Z7051,Z1039,Z1039⟩,⟨Z1968,(R (R (R Z7449 u55 55) u77 77) u119 119),Z1968,Z1968⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7851 u55 55) u119 119),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5955⟩⟩,⟨⟨⟨Z193,(R (R Z6802 u55 55) u119 119),Z193,Z193⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z7186 u75 75),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2204,Z7564,Z2204,Z2204⟩,Z3460⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z6912,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1547 96),(R (R Z7304 u75 75) u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),(R (R Z7674 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3762⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6993,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1845,(R (R (R Z7384 u55 55) u75 75) u119 119),Z1845,Z1845⟩,⟨Z2882,Z7797,Z2882,Z2882⟩,Z4775⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R Z7073 u77 77),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z2014,(R Z7471 u77 77),Z2014,Z2014⟩,Z3130,(R Z6343 u77 77)⟩⟩,⟨⟨⟨Z275,Z6828,Z275,Z275⟩,⟨Z1347,(R (R Z7211 u55 55) u119 119),Z1347,Z1347⟩,⟨(R u48 Z2254 48),Z7607,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3524⟩,⟨⟨(R Z509 u73 73),(R Z6929 u75 75),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1599 96),(R Z7323 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2477 112),Z7736,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3816⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7009,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1870,(R Z7401 u77 77),Z1870,Z1870⟩,⟨Z2956,(R (R Z7813 u55 55) u119 119),Z2956,Z2956⟩,Z5091⟩,⟨⟨Z1131,(R (R Z7114 u55 55) u119 119),Z1131,Z1131⟩,⟨(R u112 Z2058 112),(R Z7487 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3189,Z6729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z6764 u75 75) u77 77),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1175,Z7152,Z1175,Z1175⟩,⟨Z2110,Z7522,Z2110,Z2110⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6865 u55 55) u119 119),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),Z7256,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2327,Z7646,Z2327,Z2327⟩,Z3635⟩,⟨⟨(R u9 Z624 9),Z6951,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7355 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2648,Z7758,Z2648,Z2648⟩,Z3857⟩,⟨⟨Z1018,Z7030,Z1018,Z1018⟩,⟨Z1943,(R Z7425 u77 77),Z1943,Z1943⟩,⟨Z3011,(R (R Z7833 u55 55) u119 119),Z3011,Z3011⟩,Z5274⟩⟩,⟨⟨⟨Z175,(R Z6783 u77 77),Z175,Z175⟩,⟨(R u96 Z1229 96),Z7171,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2166,Z7546,Z2166,Z2166⟩,Z3378⟩,⟨⟨Z385,Z6894,Z385,Z385⟩,⟨Z1507,Z7290,Z1507,Z1507⟩,⟨(R u112 Z2375 112),Z7662,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3675⟩,⟨⟨(R Z720 u77 77),Z6970,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z7372 u75 75),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2750,(R (R Z7778 u55 55) u119 119),Z2750,Z2750⟩,Z4734⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z7059 u75 75),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1973,(R Z7454 u77 77),Z1973,Z1973⟩,Z3080,Z6089⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6812,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1325,(R Z7190 u77 77),Z1325,Z1325⟩,⟨Z2217,Z7573,Z2217,Z2217⟩,Z3495⟩,⟨⟨Z459,Z6916,Z459,Z459⟩,⟨(R u96 Z1557 96),(R Z7308 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2430 112),(R (R Z7678 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3767⟩,⟨⟨Z894,(R (R Z6997 u55 55) u119 119),Z894,Z894⟩,⟨Z1851,(R (R (R Z7388 u55 55) u75 75) u119 119),Z1851,Z1851⟩,⟨(R Z2891 u119 119),Z7801,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z4850⟩,⟨⟨Z1102,(R (R (R Z7078 u55 55) u77 77) u119 119),Z1102,Z1102⟩,⟨(R Z2024 u119 119),(R (R (R Z7475 u55 55) u77 77) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3141,Z6651⟩⟩,⟨⟨⟨Z286,(R (R Z6844 u55 55) u119 119),Z286,Z286⟩,⟨Z1380,(R (R Z7223 u55 55) u119 119),Z1380,Z1380⟩,⟨(R u112 Z2269 112),Z7611,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3568⟩,⟨⟨Z519,(R Z6933 u77 77),Z519,Z519⟩,⟨(R u96 Z1603 96),(R (R (R Z7328 u55 55) u75 75) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2499 49),Z7740,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3827⟩,⟨⟨Z967,Z7014,Z967,Z967⟩,⟨(R Z1892 u33 33),(R Z7406 u77 77),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2968 u50 50),Z7817,(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z5099⟩,⟨⟨Z1138,Z7131,Z1138,Z1138⟩,⟨(R u112 Z2067 112),Z7493,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3208,Z6738⟩⟩⟩,⟨⟨⟨⟨Z87,(R Z6769 u75 75),Z87,Z87⟩,⟨Z1186,Z7156,Z1186,Z1186⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7526,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3326⟩,⟨⟨Z347,(R (R Z6870 u55 55) u119 119),Z347,Z347⟩,⟨(R u96 Z1451 96),Z7270,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2338,Z7650,Z2338,Z2338⟩,Z3642⟩,⟨⟨(R u9 Z631 9),Z6956,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u114 Z1752 114),(R Z7359 u75 75),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u114 Z2669 114),(R (R Z7763 u55 55) u119 119),(R u114 Z2669 114),(R u114 Z2669 114)⟩,Z3868⟩,⟨⟨Z1023,Z7034,Z1023,Z1023⟩,⟨Z1954,(R (R (R Z7430 u55 55) u77 77) u119 119),Z1954,Z1954⟩,⟨(R Z3021 u51 51),(R (R Z7839 u55 55) u119 119),(R Z3021 u51 51),(R Z3021 u51 51)⟩,Z5403⟩⟩,⟨⟨⟨Z183,(R Z6788 u77 77),Z183,Z183⟩,⟨(R u96 Z1238 96),(R Z7175 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2171,Z7550,Z2171,Z2171⟩,Z3394⟩,⟨⟨Z398,Z6898,Z398,Z398⟩,⟨(R u32 Z1521 32),(R (R Z7294 u75 75) u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2385 112),Z7666,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3715⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z6975,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1819,(R Z7376 u75 75),Z1819,Z1819⟩,⟨(R Z2759 u50 50),Z7782,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z4753⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z7063 u75 75),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1977,(R Z7458 u77 77),Z1977,Z1977⟩,Z3103,(R (R (R Z6280 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨Z247,Z6820,Z247,Z247⟩,⟨(R u89 Z1336 89),(R Z7196 u77 77),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2227,Z7591,Z2227,Z2227⟩,Z3501⟩,⟨⟨(R u9 Z469 9),(R Z6920 u75 75),(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1561 96),(R Z7314 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2434 112),(R (R Z7683 u55 55) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3774⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7001,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1857,(R (R (R Z7392 u55 55) u75 75) u119 119),Z1857,Z1857⟩,⟨(R u49 Z2904 49),Z7805,(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z4906⟩,⟨⟨Z1113,Z7090,Z1113,Z1113⟩,⟨(R Z2028 u119 119),(R (R (R Z7479 u55 55) u77 77) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z3154 u121 121),Z6719⟩⟩,⟨⟨⟨Z295,Z6848,Z295,Z295⟩,⟨(R u89 Z1397 89),Z7231,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2279 112),(R (R Z7623 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3591⟩,⟨⟨Z565,(R Z6938 u77 77),Z565,Z565⟩,⟨(R u96 Z1607 96),(R Z7333 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u114 (R u113 Z2551 113) 114),Z7745,(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,Z3831⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R Z7018 u55 55) u119 119),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1899,(R Z7410 u77 77),Z1899,Z1899⟩,⟨(R u114 Z2986 114),Z7821,(R u114 Z2986 114),(R u114 Z2986 114)⟩,Z5161⟩,⟨⟨Z1143,Z7136,Z1143,Z1143⟩,⟨(R u112 Z2074 112),Z7498,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3258 u119 119),(R (R Z6744 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z6750,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1148,(R (R Z7141 u55 55) u119 119),Z1148,Z1148⟩,⟨Z2089,Z7504,Z2089,Z2089⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z300,Z6858,Z300,Z300⟩,⟨(R u32 Z1419 32),Z7237,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,(R (R Z7629 u55 55) u119 119),Z2295,Z2295⟩,Z3615⟩,⟨⟨Z606,(R Z6943 u77 77),Z606,Z606⟩,⟨(R u96 Z1645 96),(R Z7338 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u114 (R u113 Z2556 113) 114),Z7751,(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,Z3849⟩,⟨⟨Z992,(R (R Z7023 u55 55) u119 119),Z992,Z992⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7417 u77 77),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2995 u121 121),Z7826,(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z5205⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z6775 u55 55) u75 75) u119 119),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u119 119),(R (R Z7163 u55 55) u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2145,Z7534,Z2145,Z2145⟩,Z3339⟩,⟨⟨Z352,(R (R Z6879 u55 55) u119 119),Z352,Z352⟩,⟨Z1486,(R (R Z7279 u55 55) u119 119),Z1486,Z1486⟩,⟨(R Z2347 u77 77),Z7655,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3651⟩,⟨⟨Z680,Z6963,Z680,Z680⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7364 u75 75),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u49 Z2698 49),Z7768,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3875⟩,⟨⟨Z1036,Z7047,Z1036,Z1036⟩,⟨Z1960,(R Z7446 u77 77),Z1960,Z1960⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7845 u55 55) u119 119),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5666⟩⟩,⟨⟨⟨Z190,Z6793,Z190,Z190⟩,⟨Z1250,(R Z7183 u75 75),Z1250,Z1250⟩,⟨Z2189,Z7558,Z2189,Z2189⟩,Z3455⟩,⟨⟨Z405,Z6909,Z405,Z405⟩,⟨(R u32 Z1532 32),(R (R Z7301 u75 75) u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2399,Z7671,Z2399,Z2399⟩,Z3759⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6980,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1830,(R Z7381 u75 75),Z1830,Z1830⟩,⟨Z2840,Z7790,Z2840,Z2840⟩,Z4765⟩,⟨⟨(R Z1089 u81 81),(R Z7069 u77 77),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2004,(R Z7468 u77 77),Z2004,Z2004⟩,Z3115,(R Z6337 u77 77)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R Z6825 u55 55) u119 119),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 Z1341 89),(R Z7201 u77 77),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u48 Z2243 48),Z7596,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3517⟩,⟨⟨(R Z506 u73 73),(R Z6926 u75 75),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1577 32),(R Z7319 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2472 112),Z7733,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3800⟩,⟨⟨(R Z930 u81 81),Z7006,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1867,(R Z7397 u75 75),Z1867,Z1867⟩,⟨Z2949,Z7810,Z2949,Z2949⟩,Z5058⟩,⟨⟨Z1126,Z7111,Z1126,Z1126⟩,⟨(R u48 Z2044 48),(R (R (R Z7484 u55 55) u77 77) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3176,Z6726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,(R (R Z7148 u55 55) u119 119),Z1160,Z1160⟩,⟨(R u9 Z2096 9),(R (R Z7508 u55 55) u119 119),(R u9 Z2096 9),(R u9 Z2096 9)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z320,Z6862,Z320,Z320⟩,⟨(R u32 Z1432 32),Z7251,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2315,Z7643,Z2315,Z2315⟩,Z3620⟩,⟨⟨(R u9 Z619 9),Z6947,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1658 96),(R Z7342 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2628,(R (R Z7755 u55 55) u119 119),Z2628,Z2628⟩,Z3854⟩,⟨⟨Z1012,(R (R Z7027 u55 55) u119 119),Z1012,Z1012⟩,⟨Z1934,(R Z7421 u77 77),Z1934,Z1934⟩,⟨Z3003,Z7830,Z3003,Z3003⟩,Z5248⟩⟩,⟨⟨⟨Z159,(R Z6779 u77 77),Z159,Z159⟩,⟨(R u32 Z1209 32),(R (R Z7168 u55 55) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2159,(R (R Z7542 u55 55) u119 119),Z2159,Z2159⟩,Z3359⟩,⟨⟨Z378,Z6883,Z378,Z378⟩,⟨Z1501,(R (R Z7287 u55 55) u119 119),Z1501,Z1501⟩,⟨(R u48 Z2361 48),Z7659,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3665⟩,⟨⟨Z716,(R (R Z6967 u55 55) u119 119),Z716,Z716⟩,⟨Z1796,(R Z7369 u75 75),Z1796,Z1796⟩,⟨Z2742,Z7773,Z2742,Z2742⟩,Z3884⟩,⟨⟨Z1040,Z7052,Z1040,Z1040⟩,⟨Z1970,(R Z7450 u77 77),Z1970,Z1970⟩,Z3052,Z6073⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6804,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7187 u75 75),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2205,Z7565,Z2205,Z2205⟩,Z3488⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R (R Z6913 u55 55) u119 119),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1548 96),(R (R Z7305 u75 75) u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),Z7675,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3763⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6994,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1846,(R Z7385 u75 75),Z1846,Z1846⟩,⟨Z2885,Z7798,Z2885,Z2885⟩,Z4802⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R Z7075 u77 77),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z2016,(R Z7472 u77 77),Z2016,Z2016⟩,Z3131,(R (R Z6477 u55 55) u119 119)⟩⟩,⟨⟨⟨Z277,Z6841,Z277,Z277⟩,⟨Z1350,Z7213,Z1350,Z1350⟩,⟨(R u48 Z2255 48),(R (R Z7608 u55 55) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3525⟩,⟨⟨(R Z510 u73 73),(R Z6930 u75 75),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1600 96),(R Z7324 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2478 112),(R (R Z7737 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3817⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7011,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1871,(R Z7402 u77 77),Z1871,Z1871⟩,⟨Z2962,(R (R Z7814 u55 55) u119 119),Z2962,Z2962⟩,Z5092⟩,⟨⟨Z1133,Z7128,Z1133,Z1133⟩,⟨(R u112 Z2061 112),(R Z7488 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3193,Z6731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z6765 u75 75),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1177,Z7153,Z1177,Z1177⟩,⟨(R (R Z2130 u97 97) u121 121),Z7523,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3318⟩,⟨⟨Z329,Z6866,Z329,Z329⟩,⟨(R u96 Z1445 96),(R (R Z7261 u55 55) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2329,Z7647,Z2329,Z2329⟩,Z3637⟩,⟨⟨(R u9 Z625 9),Z6952,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7356 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7759 u55 55) u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3860⟩,⟨⟨Z1019,(R (R Z7031 u55 55) u119 119),Z1019,Z1019⟩,⟨Z1948,(R Z7427 u77 77),Z1948,Z1948⟩,⟨Z3012,Z7834,Z3012,Z3012⟩,Z5290⟩⟩,⟨⟨⟨Z176,(R Z6784 u77 77),Z176,Z176⟩,⟨(R u96 Z1232 96),Z7172,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2167,Z7547,Z2167,Z2167⟩,Z3380⟩,⟨⟨Z386,Z6895,Z386,Z386⟩,⟨(R u89 Z1510 89),Z7291,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2376 112),(R (R Z7663 u55 55) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3703⟩,⟨⟨(R Z721 u77 77),Z6972,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R (R Z7373 u55 55) u75 75) u119 119),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2754,Z7779,Z2754,Z2754⟩,Z4737⟩,⟨⟨(R Z1064 u17 17),(R Z7060 u75 75),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1974,(R Z7455 u77 77),Z1974,Z1974⟩,Z3087,(R Z6247 u75 75)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6813,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R Z7192 u77 77),Z1327,Z1327⟩,⟨Z2218,(R (R Z7574 u55 55) u119 119),Z2218,Z2218⟩,Z3496⟩,⟨⟨(R u9 Z460 9),(R (R Z6917 u75 75) u77 77),(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1558 96),(R Z7310 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2431 112),Z7679,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3769⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6998,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1852,(R Z7389 u75 75),Z1852,Z1852⟩,⟨(R u49 Z2895 49),Z7802,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4860⟩,⟨⟨Z1105,(R Z7079 u77 77),Z1105,Z1105⟩,⟨Z2025,(R Z7476 u77 77),Z2025,Z2025⟩,Z3147,(R Z6715 u75 75)⟩⟩,⟨⟨⟨Z287,Z6845,Z287,Z287⟩,⟨(R Z1386 u25 25),Z7225,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R u112 Z2273 112),(R (R Z7614 u55 55) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3572⟩,⟨⟨Z522,(R Z6934 u77 77),Z522,Z522⟩,⟨(R u96 Z1604 96),(R Z7329 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7741,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3828⟩,⟨⟨Z970,Z7015,Z970,Z970⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7407 u55 55) u77 77) u119 119),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2970 u50 50),Z7818,(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z5101⟩,⟨⟨Z1139,(R (R Z7133 u55 55) u119 119),Z1139,Z1139⟩,⟨(R u112 Z2070 112),Z7495,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3210,Z6739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z6771 u75 75),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1188,Z7157,Z1188,Z1188⟩,⟨Z2136,(R (R Z7527 u55 55) u119 119),Z2136,Z2136⟩,Z3328⟩,⟨⟨Z348,Z6871,Z348,Z348⟩,⟨(R u96 Z1452 96),Z7273,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2343 u77 77),Z7651,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3644⟩,⟨⟨(R u9 Z637 9),Z6957,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u114 Z1755 114),(R Z7360 u75 75),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2679 u115 115),(R (R Z7764 u55 55) u119 119),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3869⟩,⟨⟨Z1025,Z7035,Z1025,Z1025⟩,⟨Z1955,(R Z7431 u77 77),Z1955,Z1955⟩,⟨(R Z3023 u51 51),Z7840,(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z5405⟩⟩,⟨⟨⟨Z184,(R (R (R Z6789 u55 55) u77 77) u119 119),Z184,Z184⟩,⟨(R u96 Z1241 96),(R Z7176 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2172,(R (R Z7553 u55 55) u119 119),Z2172,Z2172⟩,Z3395⟩,⟨⟨Z400,(R Z6901 u75 75),Z400,Z400⟩,⟨(R u32 Z1522 32),(R (R Z7295 u75 75) u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2386 112),Z7667,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3733⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z6976,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1820,(R Z7377 u75 75),Z1820,Z1820⟩,⟨(R u114 Z2777 114),(R (R Z7783 u55 55) u119 119),(R u114 Z2777 114),(R u114 Z2777 114)⟩,Z4757⟩,⟨⟨Z1070,(R (R (R Z7064 u55 55) u75 75) u119 119),Z1070,Z1070⟩,⟨Z1978,(R Z7459 u77 77),Z1978,Z1978⟩,Z3104,(R (R (R Z6333 u55 55) u77 77) u119 119)⟩⟩,⟨⟨⟨Z261,Z6821,Z261,Z261⟩,⟨(R u89 Z1337 89),(R Z7197 u77 77),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2229,Z7592,Z2229,Z2229⟩,Z3503⟩,⟨⟨Z475,(R Z6922 u75 75),Z475,Z475⟩,⟨(R u32 Z1573 32),(R Z7315 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2435 112),(R (R Z7684 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3793⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z7002,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1859,(R (R (R Z7393 u55 55) u75 75) u119 119),Z1859,Z1859⟩,⟨(R u49 Z2907 49),Z7806,(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z4923⟩,⟨⟨Z1114,Z7097,Z1114,Z1114⟩,⟨(R Z2029 u119 119),(R Z7480 u77 77),(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R (R Z3156 u117 117) u121 121),Z6721⟩⟩,⟨⟨⟨Z296,Z6849,Z296,Z296⟩,⟨(R u89 Z1399 89),Z7232,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2280 112),Z7625,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3594⟩,⟨⟨Z567,(R Z6939 u77 77),Z567,Z567⟩,⟨(R u96 Z1608 96),(R Z7334 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u114 (R u113 Z2552 113) 114),Z7747,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,Z3832⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z7019,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7411 u77 77),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2988,Z7822,Z2988,Z2988⟩,Z5164⟩,⟨⟨Z1144,Z7137,Z1144,Z1144⟩,⟨(R u112 Z2076 112),Z7499,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3259 u119 119),Z6745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28891 ok28891)
