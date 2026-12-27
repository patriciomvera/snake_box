import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s15098 : Store4 := (node (node (node (node (node (lf 1204357) (lf 12685058221) (lf 3326251) (lf 891797394118197274)) (node (lf 86321931657363) (lf 120960239378572) (lf 7379535397975390371892) (lf 93465468354602)) (node (lf 160532187676709) (lf 50033349713947) (lf 74772294172680) (lf 160532187676709)) (node (lf 131403384938639) (lf 679987) (lf 891790796242960398) (lf 131403384938639))) (node (node (lf 92918464454789) (lf 1548465) (lf 3260741) (lf 111055640870948)) (node (lf 117659959279768) (lf 131406606491847) (lf 91268122820646) (lf 1126008766681628722)) (node (lf 97318121824393) (lf 14967070935) (lf 666609714020384780) (lf 97318121824393)) (node (lf 16174686377) (lf 139654890217658) (lf 1125977980356149262) (lf 16174686377))) (node (node (lf 112710479093893) (lf 14362935495) (lf 3178857) (lf 765703201621360678)) (node (lf 837756402579759250) (lf 16174948553) (lf 111061479604298) (lf 108858631045188)) (node (lf 24741897609229) (lf 1777825) (lf 909804095509250060) (lf 24741897609229)) (node (lf 12819292327) (lf 3350935) (lf 81370840186900) (lf 12819292327))) (node (node (lf 113261375897743) (lf 181425459003467) (lf 3408249) (lf 1071947978161930278)) (node (lf 8117414157133615890572) (lf 14967038151) (lf 74772293910536) (lf 1071967769371230282)) (node (lf 61026049777679) (lf 139654084812974) (lf 666610813532012558) (lf 61026049777679)) (node (lf 94905178124558541550665770) (lf 3490077) (lf 84667898560538) (lf 94905178124558541550665770)))) (node (node (node (lf 10000375941) (lf 16980091037) (lf 3309875) (lf 84669643767834)) (node (lf 7822122132367603810436) (lf 61028197556239) (lf 78070828769294) (lf 108856349327410)) (node (lf 1324087980348211239) (lf 138003542139035) (lf 8781541966586139164680) (lf 1324087980348211239)) (node (lf 8781505959233624260750) (lf 17047683254) (lf 78072573739022) (lf 8781505959233624260750))) (node (node (lf 110512261111941) (lf 9445588753034933305504) (lf 3490121) (lf 130849266090020)) (node (lf 10268876937) (lf 8781650092566125297806) (lf 108856349179937) (lf 1071967769371164722)) (node (lf 101166412513416) (lf 14967038159) (lf 76969169682444) (lf 101166412513416)) (node (lf 1378133375436881971) (lf 14020102025499227422780) (lf 81367216193556) (lf 1378133375436881971))) (node (node (lf 918828891648401540) (lf 40136939708425) (lf 3178861) (lf 891803990382493734)) (node (lf 981886983952621714) (lf 6107619411) (lf 130852689133650) (lf 130849266352196)) (node (lf 97318390292621) (lf 1621361844068098120) (lf 1071933684510507020) (lf 97318390292621)) (node (lf 3825639449) (lf 3178765) (lf 891794094777991188) (lf 3825639449))) (node (node (lf 97316511015053) (lf 14631403723) (lf 3391869) (lf 909820588183666730)) (node (lf 14966579343) (lf 5973385289) (lf 765686706799460360) (lf 130849266565202)) (node (lf 131403519221931) (lf 1974385) (lf 666610817424326670) (lf 131403519221931)) (node (lf 138001528610987) (lf 3260709) (lf 7305676349792728727578) (lf 138001528610987)))) (node (node (node (lf 581641) (lf 12819325111) (lf 3350935) (lf 91262820859940)) (node (lf 14429659283) (lf 114912858300559) (lf 10804936740) (lf 7248314418)) (node (lf 12215238823) (lf 1126021967399051418) (lf 1071931485487513608) (lf 12215238823)) (node (lf 7583703081) (lf 1693423836756377656) (lf 78070829056014) (lf 7583703081))) (node (node (lf 756688309946753156) (lf 178126521434181) (lf 3260747) (lf 108857154650148)) (node (lf 7969822190145161560200) (lf 5436416017) (lf 10805198898) (lf 130849266352178)) (node (lf 163831125213227) (lf 17114587295) (lf 747674507313201164) (lf 163831125213227)) (node (lf 11363464596172608782356) (lf 1056893) (lf 747678908983590932) (lf 11363464596172608782356))) (node (node (lf 3154370575) (lf 114912455614601) (lf 3162479) (lf 91266713272358)) (node (lf 85837127663781805736280084) (lf 51132995625029) (lf 639585917232857096) (lf 108858631143494)) (node (lf 103365704237196) (lf 1639378441600868396) (lf 891789697536802828) (lf 103365704237196)) (node (lf 12416622761) (lf 3440913) (lf 8781541973183208931348) (lf 12416622761))) (node (node (lf 1220755) (lf 42336231399437) (lf 3383707) (lf 1071950177184923690)) (node (lf 270353) (lf 14564368585) (lf 891787497708077064) (lf 270353)) (node (lf 105015105904807) (lf 111225898279995991730552880) (lf 693632413443768334) (lf 105015105904807)) (node (lf 8389107771) (lf 3309863) (lf 909811792090644506) (lf 8389107771)))) (node (node (node (lf 1122313) (lf 17114325151) (lf 3473729) (lf 891806189405683748)) (node (lf 14429905055) (lf 131405532717255) (lf 91268122558502) (lf 108857154650162)) (node (lf 57727649128485) (lf 14832803997) (lf 639588117464072204) (lf 57727649128485)) (node (lf 16174686383) (lf 8389615675) (lf 909805195557945358) (lf 16174686383))) (node (node (lf 1206988891270283277) (lf 5839118407) (lf 3277139) (lf 7248429092)) (node (lf 1270064576834273307) (lf 14027448465) (lf 130850541649970) (lf 130849266565170)) (node (lf 12483674283) (lf 1810649) (lf 7305676342096147333132) (lf 12483674283)) (node (lf 12416639143) (lf 2105593) (lf 81368424267796) (lf 12416639143))) (node (node (lf 95668115996815) (lf 118760746303624) (lf 3342703) (lf 891803991187963942)) (node (lf 121508719730837) (lf 48934106587207) (lf 666607517144612872) (lf 108858899759174)) (node (lf 25841409253391) (lf 1648386740367253582) (lf 909804096046317580) (lf 25841409253391)) (node (lf 32439015923739) (lf 3375385) (lf 1071938082557280276) (lf 32439015923739))) (node (node (lf 46732801187861) (lf 121509793849485) (lf 8855247890182446678046) (lf 891806190211219498)) (node (lf 1319057) (lf 51133398278219) (lf 74774038855688) (lf 1319057)) (node (lf 131404458746027) (lf 1153054011731607728) (lf 747675608972312590) (lf 131404458746027)) (node (lf 12685107381) (lf 3162411) (lf 1071941381091901466) (lf 12685107381))))) (node (node (node (node (lf 1196164) (lf 12685058205) (lf 3457327) (lf 9224263834251578359834)) (node (lf 99516339626131) (lf 1695823) (lf 8855419056655101018196) (lf 93465736790058)) (node (lf 1368103) (lf 67626072694811) (lf 891787498513547272) (lf 1368103)) (node (lf 8781442908838841073806) (lf 138555109834932) (lf 909805195020877838) (lf 8781442908838841073806))) (node (node (lf 110510650499205) (lf 1548449) (lf 3293509) (lf 5503336484)) (node (lf 117659959279762) (lf 122609439662223) (lf 141298384912422) (lf 111056177938482)) (node (lf 101716168335497) (lf 14967070927) (lf 666609716167868428) (lf 101716168335497)) (node (lf 3691421747) (lf 138555311210682) (lf 78072574181390) (lf 3691421747))) (node (node (lf 112711552966797) (lf 14362984647) (lf 3211625) (lf 765703203097755686)) (node (lf 981871590655615122) (lf 14027399313) (lf 10805379154) (lf 1071965570347876420)) (node (lf 59926403964965) (lf 1712289) (lf 76971317280780) (lf 59926403964965)) (node (lf 1564855) (lf 3416479) (lf 81371108622356) (lf 1564855))) (node (node (lf 1187857) (lf 181425459019851) (lf 3449251) (lf 1125991174495682598)) (node (lf 1302559) (lf 1827031) (lf 747672308289945608) (lf 1126010965704982602)) (node (lf 91277957943850287122137102) (lf 131957436039342) (lf 666610814739972110) (lf 91277957943850287122137102)) (node (lf 94905178124558541550665754) (lf 3178789) (lf 747682203894595610) (lf 94905178124558541550665754)))) (node (node (node (lf 81373256810629) (lf 4228341807) (lf 3326259) (lf 1071941381092163610)) (node (lf 7822230218758660702340) (lf 61028197523471) (lf 88520216166414) (lf 111055641018418)) (node (lf 100617059377319) (lf 138003676356811) (lf 909801897023062024) (lf 100617059377319)) (node (lf 3288719401) (lf 16644751542) (lf 1071934784022134798) (lf 3288719401))) (node (node (lf 92919001391241) (lf 46734412161093) (lf 3162443) (lf 137447141163044)) (node (lf 14563877013) (lf 8781650092566125265038) (lf 108862456250418) (lf 1126010965704917042)) (node (lf 101166882300040) (lf 14967038111) (lf 891789696731217932) (lf 101166882300040)) (node (lf 1482805) (lf 16980598973) (lf 81369363677204) (lf 1482805))) (node (node (lf 918828892453707908) (lf 57729259986953) (lf 3244397) (lf 909818389160411174)) (node (lf 1286173) (lf 1522266157846528083) (lf 630578717978099720) (lf 137447141425220)) (node (lf 103915460059277) (lf 1621357445551554600) (lf 1125976880844259340) (lf 103915460059277)) (node (lf 8120639513) (lf 3244301) (lf 81369363939348) (lf 8120639513))) (node (node (lf 97316511015049) (lf 14631420107) (lf 3416479) (lf 93463991697450)) (node (lf 8191210140627843104910) (lf 8120901657) (lf 7305676339897124077576) (lf 137447141638226)) (node (lf 97318524477583) (lf 62129856946281) (lf 8781316789903305113614) (lf 97318524477583)) (node (lf 138001528610971) (lf 3309861) (lf 765696604551594010) (lf 138001528610971)))) (node (node (node (lf 319503) (lf 12819292335) (lf 3375425) (lf 891803990382395428)) (node (lf 12282224787) (lf 131405666967751) (lf 10805198884) (lf 130849266237490)) (node (lf 1384489) (lf 8389369885) (lf 1125974681821265928) (lf 1384489)) (node (lf 11879702701) (lf 2040025) (lf 78072573886478) (lf 11879702701))) (node (node (lf 900803498022609028) (lf 178126521466949) (lf 3293515) (lf 108858899480612)) (node (lf 1269787) (lf 14027448525) (lf 10805411890) (lf 137447141425202)) (node (lf 163831125229611) (lf 106390194915959185433296928) (lf 747674509460684812) (lf 163831125229611)) (node (lf 12685058197) (lf 1056889) (lf 765693303869227028) (lf 12685058197))) (node (node (lf 5301854223) (lf 119310502125705) (lf 3211631) (lf 1071947978161668134)) (node (lf 103914386186389) (lf 46734814781461) (lf 639585918440816648) (lf 108858899578950)) (node (lf 103365905588364) (lf 1639371844329504812) (lf 891789699013197836) (lf 103365905588364)) (node (lf 12416524441) (lf 3457297) (lf 909808494092828692) (lf 12416524441))) (node (node (lf 10403094675) (lf 59928551710733) (lf 8043735258429244735504) (lf 1125993373518676010)) (node (lf 1319071) (lf 16711885001) (lf 909801896485994504) (lf 1319071)) (node (lf 96218744414351) (lf 132507191877809) (lf 78068681310222) (lf 96218744414351)) (node (lf 4094074909) (lf 3424553) (lf 84667898675226) (lf 4094074909)))) (node (node (node (lf 4899086345) (lf 96718788214909369626001440) (lf 3178821) (lf 93463991631908)) (node (lf 100066162573458) (lf 113813078204559) (lf 141298384650278) (lf 108858631045170)) (node (lf 57728185999397) (lf 16980353229) (lf 7305550241306580729868) (lf 57728185999397)) (node (lf 11879686313) (lf 140204713140443) (lf 78072305565710) (lf 11879686313))) (node (node (lf 1207006484530069517) (lf 1468220762757857351) (lf 3318163) (lf 130849266352164)) (node (lf 1270064576834289691) (lf 14027432137) (lf 10805198916) (lf 137447141638194)) (node (lf 1417261) (lf 1810641) (lf 765688907970199564) (lf 1417261)) (node (lf 12416639143) (lf 2105585) (lf 891794094777843732) (lf 12416639143))) (node (node (lf 113260302041231) (lf 118761216090248) (lf 3482023) (lf 909818389697478694)) (node (lf 8117288054694580748428) (lf 14564384967) (lf 693629112761401352) (lf 1071965570348187718)) (node (lf 61026049810471) (lf 1648386740367253550) (lf 76972793937932) (lf 61026049810471)) (node (lf 67623924949035) (lf 3424537) (lf 1125981278891032596) (lf 67623924949035))) (node (node (lf 1243022086335823893) (lf 120960239378634) (lf 8855337967672552390696) (lf 891806191956049962)) (node (lf 29140078370853) (lf 51133398212635) (lf 1071931485487251464) (lf 29140078370853)) (node (lf 131403384971407) (lf 140753663295664) (lf 765690005334343694) (lf 131403384971407)) (node (lf 12685107373) (lf 3195179) (lf 1125984577425653786) (lf 12685107373))))) (node (node (node (node (lf 9463472261) (lf 12684992669) (lf 3162419) (lf 909811792627712026)) (node (lf 117108525670547) (lf 61028197556295) (lf 9150566961834990714964) (lf 1071950177185185834)) (node (lf 3154452519) (lf 67626072629275) (lf 891787499989942280) (lf 3154452519)) (node (lf 8781505959783715651726) (lf 17114521783) (lf 78070828908558) (lf 8781505959783715651726))) (node (node (lf 92919001325701) (lf 1515697) (lf 3342661) (lf 6979731492)) (node (lf 1253401) (lf 131405532684431) (lf 93469293559850) (lf 111057654333490)) (node (lf 101166882300070) (lf 17114587355) (lf 693631311784656908) (lf 101166882300070)) (node (lf 3959857203) (lf 139654822838458) (lf 693635709831168020) (lf 3959857203))) (node (node (lf 774704907479523460) (lf 1646665) (lf 3309929) (lf 765703203366191142)) (node (lf 981886983952629915) (lf 5839167571) (lf 10805411922) (lf 6979993668)) (node (lf 59926403964941) (lf 9445732885817342951584) (lf 76972793675788) (lf 59926403964941)) (node (lf 1499303) (lf 3482023) (lf 1071938082557018132) (lf 1499303))) (node (node (lf 82209907429036952849072136) (lf 120410416455883) (lf 3187075) (lf 93463052173354)) (node (lf 10671579279) (lf 1761479) (lf 747672310437429256) (lf 7248609362)) (node (lf 97318524510375) (lf 1144046262788145326) (lf 666610815679496206) (lf 97318524510375)) (node (lf 138001394393259) (lf 3195173) (lf 747682206042079258) (lf 138001394393259)))) (node (node (node (lf 122889) (lf 4228341791) (lf 3391797) (lf 1125984577425915930)) (node (lf 7822230220957683957892) (lf 114912858300615) (lf 78073983287310) (lf 5503483954)) (node (lf 11678318759) (lf 138003407790235) (lf 74773770682376) (lf 11678318759)) (node (lf 3288719377) (lf 17047404726) (lf 1125977980355887118) (lf 3288719377))) (node (node (lf 110512261177481) (lf 1459212463857270853) (lf 3195211) (lf 5503483940)) (node (lf 12416393353) (lf 7583965263) (lf 108860308766770) (lf 6979993650)) (node (lf 1400875) (lf 17114587343) (lf 76971317166092) (lf 1400875)) (node (lf 29140480991253) (lf 2089087) (lf 747678905359712276) (lf 29140480991253))) (node (node (lf 1171471) (lf 57729259970569) (lf 3309933) (lf 91264968441894)) (node (lf 15944730714125) (lf 1744981) (lf 630578720125583368) (lf 909835981883523142)) (node (lf 103365905588394) (lf 1621361843598065704) (lf 891789696731480076) (lf 103365905588394)) (node (lf 12416639157) (lf 3293453) (lf 891794095583313940) (lf 12416639157))) (node (node (lf 7674638256168252850316) (lf 1679437) (lf 3473789) (lf 93465468092458)) (node (lf 270365) (lf 14564384969) (lf 765686708946944008) (lf 1126030756914511954)) (node (lf 131403519221927) (lf 62129856946257) (lf 693632411296284686) (lf 131403519221927)) (node (lf 138001260044443) (lf 3326245) (lf 84666959151130) (lf 138001260044443)))) (node (node (node (lf 581647) (lf 12819292319) (lf 3408193) (lf 91264968343588)) (node (lf 14429708435) (lf 114912858267791) (lf 91262820859937) (lf 137447141310514)) (node (lf 22542605918217) (lf 14832853197) (lf 5460875833932270125068) (lf 22542605918217)) (node (lf 11879702697) (lf 2039993) (lf 7453376396575170412558) (lf 11879702697))) (node (node (lf 900812294652502148) (lf 1630279) (lf 3342667) (lf 111056177938468)) (node (lf 1270046982769180699) (lf 14027448521) (lf 130849266090017) (lf 7248609330)) (node (lf 11678351531) (lf 1827037) (lf 747674511205515276) (lf 11678351531)) (node (lf 103366442524820) (lf 1056881) (lf 7305676346494193844244) (lf 103366442524820))) (node (node (lf 113811198713999) (lf 118761216090310) (lf 3285391) (lf 1125991174495420454)) (node (lf 121506572230805) (lf 48933972254741) (lf 639585919380340744) (lf 1071965570347974726)) (node (lf 1433647) (lf 1639378441399271468) (lf 891789699281633292) (lf 1433647)) (node (lf 1531963) (lf 3293461) (lf 81370840449044) (lf 1531963))) (node (node (lf 1269907) (lf 59928551661581) (lf 8043735262827291246616) (lf 891806189405896746)) (node (lf 1319069) (lf 14564270233) (lf 74772294025224) (lf 1319069)) (node (lf 131403384971431) (lf 140753663541456) (lf 78070828793870) (lf 131403384971431)) (node (lf 8389107757) (lf 3506473) (lf 84669375070234) (lf 8389107757)))) (node (node (node (lf 4899282953) (lf 1564849) (lf 3195205) (lf 4563812388)) (node (lf 117658348617874) (lf 122609439694991) (lf 91264968343585) (lf 108858899480626)) (node (lf 57727112224777) (lf 14832738461) (lf 639588118403596300) (lf 57727112224777)) (node (lf 16174686381) (lf 140204578660539) (lf 78072574001166) (lf 16174686381))) (node (node (lf 1207006484530167821) (lf 118211393167559) (lf 3408225) (lf 137447141425188)) (node (lf 120407060603027) (lf 16174948557) (lf 108862456348742) (lf 1126030756914511922)) (node (lf 26941055131685) (lf 1810593) (lf 76970377756684) (lf 26941055131685)) (node (lf 1515703) (lf 3187075) (lf 909808493555761172) (lf 1515703))) (node (node (lf 113261375783055) (lf 1663051) (lf 3539313) (lf 91266445099046)) (node (lf 8117414157133615939732) (lf 14564384967) (lf 693629114908885000) (lf 111057654399050)) (node (lf 34637770743823) (lf 1648379043718479918) (lf 76973062373388) (lf 34637770743823)) (node (lf 67623924949019) (lf 3244315) (lf 84665751076890) (lf 67623924949019))) (node (node (lf 1243039678521868309) (lf 114362968260748) (lf 9297942734051098345516) (lf 9224263843047671382058)) (node (lf 160531650773029) (lf 52232909840411) (lf 1125974681821003784) (lf 160531650773029)) (node (lf 105015105872015) (lf 1007699) (lf 765690007481827342) (lf 105015105872015)) (node (lf 12685107357) (lf 3244331) (lf 84667898822682) (lf 12685107357))))) (node (node (node (node (lf 10000343173) (lf 16980091053) (lf 3277107) (lf 84669375332378)) (node (lf 6641530511650192507012) (lf 43435743043599) (lf 88520215904270) (lf 1125993373518938154)) (node (lf 3691372583) (lf 138003542139083) (lf 891787500258377736) (lf 3691372583)) (node (lf 8781505959783715618958) (lf 17047683286) (lf 78072305303566) (lf 8781505959783715618958))) (node (node (lf 110511187370117) (lf 1450145) (lf 3211591) (lf 7248166948)) (node (lf 10330573028833030774792) (lf 8781650092566125297862) (lf 10805084210) (lf 111057922768946)) (node (lf 96768366002312) (lf 14967070879) (lf 693631313932140556) (lf 96768366002312)) (node (lf 3959873587) (lf 2072701) (lf 693635711978651668) (lf 3959873587))) (node (node (lf 918820095555379332) (lf 57729259987013) (lf 3342697) (lf 91264028917798)) (node (lf 981886983818403986) (lf 6107603027) (lf 8657928274) (lf 7248429124)) (node (lf 59926403915789) (lf 62129453998121) (lf 76973062111244) (lf 59926403915789)) (node (lf 3825639465) (lf 3547567) (lf 1125981278890770452) (lf 3825639465))) (node (node (lf 79724190736521) (lf 13826097355) (lf 3219847) (lf 891806189405749290)) (node (lf 105014032031887) (lf 1777753) (lf 747672311913824264) (lf 137447141605458)) (node (lf 97318524510351) (lf 139654017433774) (lf 666610817155891214) (lf 97318524510351)) (node (lf 138001394393243) (lf 3227941) (lf 765696602404110362) (lf 138001394393243)))) (node (node (node (lf 319497) (lf 4228309023) (lf 3359035) (lf 765703198936973348)) (node (lf 10671562899) (lf 131405666967755) (lf 88521021472794) (lf 6979878962)) (node (lf 12215189671) (lf 1126021967399051466) (lf 74774039117832) (lf 12215189671)) (node (lf 3288670225) (lf 2039929) (lf 909805195021025294) (lf 3288670225))) (node (node (lf 110512261243017) (lf 178125984563269) (lf 3244363) (lf 909835981346619428)) (node (lf 14563877001) (lf 7583965257) (lf 141300532297778) (lf 7248429106)) (node (lf 163830319906859) (lf 14966972575) (lf 6272640659568023879692) (lf 163830319906859)) (node (lf 33538661720085) (lf 17114816751) (lf 747678907507195924) (lf 33538661720085))) (node (node (lf 3154255887) (lf 99135754527527676485877768) (lf 3342701) (lf 91266444836902)) (node (lf 51129237069837) (lf 48933972369477) (lf 5682236760618164142088) (lf 9224281872839343685702)) (node (lf 96768634470540) (lf 1639378441600868428) (lf 76971317428236) (lf 96768634470540)) (node (lf 12416639145) (lf 3326221) (lf 891794097059708948) (lf 12416639145))) (node (node (lf 7674638256168252833928) (lf 59928551710789) (lf 3506557) (lf 93465736527914)) (node (lf 270361) (lf 14564384921) (lf 74771354501128) (lf 270361)) (node (lf 131403519221903) (lf 62129856946225) (lf 693632412504244238) (lf 131403519221903)) (node (lf 4094124085) (lf 3211559) (lf 891797393312727066) (lf 4094124085)))) (node (node (node (lf 581671) (lf 12819226783) (lf 3440961) (lf 93461844148260)) (node (lf 14429905043) (lf 122609439695047) (lf 91270270042150) (lf 909835981346619442)) (node (lf 57727112241189) (lf 14832853149) (lf 639588116256112652) (lf 57727112241189)) (node (lf 11879702673) (lf 2056315) (lf 891790797048430606) (lf 11879702673))) (node (node (lf 1155085) (lf 5302198343) (lf 3162451) (lf 6979993636)) (node (lf 1270064574955225115) (lf 16174948559) (lf 130852689133618) (lf 137447141605426)) (node (lf 12483657899) (lf 1827033) (lf 765688905822715916) (lf 12483657899)) (node (lf 1499191) (lf 2105599) (lf 765693306016710676) (lf 1499191))) (node (node (lf 113811198828687) (lf 114362699792520) (lf 3309935) (lf 91264968589350)) (node (lf 121506572181645) (lf 1761367) (lf 666607514997129224) (lf 1126008766681727046)) (node (lf 26941189349391) (lf 1957999) (lf 8781541968785162420236) (lf 26941189349391)) (node (lf 34638576050203) (lf 3326229) (lf 81371108884500) (lf 34638576050203))) (node (node (lf 1220629) (lf 114912724082829) (lf 6420241642551826022428) (lf 93463991844906)) (node (lf 1319065) (lf 1794139) (lf 74773770420232) (lf 1319065)) (node (lf 105015105904783) (lf 140753663541424) (lf 747675606824828942) (lf 105015105904783)) (node (lf 8389107741) (lf 3522857) (lf 84669643505690) (lf 8389107741)))) (node (node (node (lf 40134926016521) (lf 1548473) (lf 3227973) (lf 108856349179940)) (node (lf 117659959230610) (lf 131405532717199) (lf 91270270304294) (lf 1071965570347876402)) (node (lf 89464347826477860678582280) (lf 16980353181) (lf 639588119879991308) (lf 89464347826477860678582280)) (node (lf 11879653521) (lf 139654890217690) (lf 1071934784022396942) (lf 11879653521))) (node (node (lf 112709673787525) (lf 13826064583) (lf 3514795) (lf 765703199473877030)) (node (lf 120407194820755) (lf 14027432081) (lf 141300532396102) (lf 108857154650180)) (node (lf 33538124898341) (lf 1777873) (lf 891789696731332620) (lf 33538124898341)) (node (lf 12819292327) (lf 3252619) (lf 81369363791892) (lf 12819292327))) (node (node (lf 927837191354318991) (lf 181424653697099) (lf 3252619) (lf 91266713534502)) (node (lf 8117414157133615939724) (lf 1777879) (lf 74770146426888) (lf 111057922834506)) (node (lf 61026049810447) (lf 139654084813006) (lf 1125976880844521484) (lf 61026049810447)) (node (lf 67623924883483) (lf 3293467) (lf 891797393312612378) (lf 67623924883483))) (node (node (lf 1243039680132513813) (lf 120960038027404) (lf 8855355984270085161004) (lf 909820588720734250)) (node (lf 160532187643941) (lf 67626072694859) (lf 891787497708224520) (lf 160532187643941)) (node (lf 131404458746023) (lf 1007667) (lf 78069889384462) (lf 131404458746023)) (node (lf 16980091067) (lf 3309867) (lf 7453376403172240179226) (lf 16980091067))))))
set_option maxRecDepth 524288 in
private def p15098 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd723ecc17b02711f5e0e287ac856b090415a82428e1b1c34098446384d20acc135434b849a0474231834b0fab0eec1f2471d859a02320bbc0010e39059e0bb816704511f4e09d81d5026d1f460a380fc8f9f03cc07b82e501391f361d7835e8f9705d41b147c981f203dc00280328f8f03e4079805a8f8b03e4079829b00b5088607c80f301ea000411080468ec30e641aa422184ca016a0e6c1f7075101b615c806c82a307440e6810e829f053c110815087a3072c17580a707a201921c2c42308890de614d826686cb090c1c2836485830b043b083788f870dec3b087188f830a7c13347bf837e0442198c3d708490a2e15b8374850f096c120421984320a24145869684331aa4143869e832f086419880ea80db065c02a806c8f7b0d7c3ddc3670333066438c47b984ce1cc6135823f04860c8439847b786d60d4a3dac271045d0cae19587748f67055409a46f584e21bd411947b183da031a3d7c31d01c10f3e1e7844e85830b041bc47ad830204423d5c69b04921a3a13fc2e5013d09f613f833b04f91ea6124822e83a7074c04d479f848e08c2397c79f0e5d07ee09c81fb02691e9e0b281a102191cc617687308f4b079409b47a382721e7e08681350422073c3cf47a1827204d43cfc19b03f608a23cec17300b11e6e16083748f330ebc1c3476b84de097a235c067000a0ee4023820501b9103617682f5013d06c6206846b036207741d44187838a061a22fc1450eba117c09743b7876e1daa0f5c3b703d51cc61db873086530edc194471b876e1c6a1a2c3b7068908a61db82288f2f001405787908f2b0714087479385ca090a3c8c06700651e3e0f681368f1b0254001478b828609bc39243b9800a0ee23c4c0090e111e1e20b83528f0b0534022442f885e097a3c1c2450f030b94120408f811e016a3bfc22f08360fe23bec721045d1cb61df8130866710cc13042ad855a11ac19943b78e5a0eda3bdc1ed0271017e04c805e8ef3071408840db81b6037c101808a8eef015c3bac21701d502c601781d301611dce00785028ee30a1412f476f879e10d2177c2ef01611db623584148ed708040c982288ed30bdc1304767801e13c215ec2bd0e311d9619e834301ea03e413d80468ec709cc137853c8ec30adc11f44bf849a12fa3afc3fd04c11d760a2803a8eb7091416b82408eb30014001475782aa04ca3aac3e707de04c21d3c3a7075a0e7a21dc24508751d4e1b5834a8ea30f3c212474f8486090414182450e9b1bfc12f474b822a03f23a4c15f025d1d1e13683528e8b02a400380348deb1bd412f47438286040239bc3a7069d0c7e0db8113021d07ae0f381eb0451082618f820901c11186230846b075112fe137822e88cf050c231443b887608fa232c26f05a608ca231c11d01f9117e1e683fe88b70604086444b8222043c0aa81130881110e1228283047d11061df812e887f0da41b1443d87d60ffc201c0fd025e086e08981550219058e0b18403043510ee141825e885309cc12f441986ce0f0e17b8736876706ac08043b187620f0a068c0ed01a10e461d98390814f03bc05343a987620ea2208c43f0851102e208840a87af10441eb43cf88220f3a1efc43b07bd0f5621d83d4879b10ec1e6440388b6100a20bc45f08950f2e22f83ca8777119c22143b588ca1102199c43d0665086e20c821a80cb03c4032406f81f201ba06ec0f501b901b607c806c81b703d406d40df81ea037a1bcc3bb06f10dde1dd837686eb0eec1ba42af876a0aba058c0f7016103ae07980ea87e7047c10d841708c60fca209c4130435128e072805a89370a9412143b980ce01220c4c0750e75060e0c1821d03110ede25183b9076e0e240e2849a895f05cc08844a3802e12fc1c084ae8937126c1c084a28e830c14131473f828204c239ec07501ca028a39dc0e501911ce6072806088a7119c22947378506098a39ac14508fd1cce123822e88031004098433f86ba097c12cc43308ad095e12b833f04b11cc615d83150689038607a80e086530bb419482b506891cbe0b9813887ef0fdc118446f8012000a234c0050e450f86237843f07c10f8e0ef813087b7001c00143c383ee0c4c1d483c308d10f4e10d80a7082e118c1ed43d187b6118c1e843c5878a0f4a1dec3bd07c603f2396c3b9076e0b941c3472b800e1c22394c3f704651c7e38f822e8e4f08cc38fc71f01fd1c9611783f78e3e03f21e3c3c707ed1c8e03a800288d711ac2344721884a0fb4080471f87d6108e21d84228e3b0394061471b81ea0c5c191834486f70eec160837a8e330eec1bd471780e6021a20ac41504351c561b5835c881b11ac20643c3878611841c843dd88be0f72389c25f0dfa04c2238c3af0719103e238840e86a30ec41da83508e230fe4224c4650891100637e826087830f04200470f84c610be37e813287fb117c21743bf87fa03f41df83e687db0f041f6470d82021c141fc4437883610da22ac0cd017110e622a84388e17056c097470980e2000a383c0cd00fd1016202870588ca0f8a1e4c4650791101e22a84068e07019c02e470184de098437fc6f5045d1bf61ff8433887610ca37dc26f04c11be613786f784c208cc37ac42b0837119420d46f3828e09cc378c0cd00791bbe1378232884f119c21343ef88be0ff21b8c46707dd0abe1578191068e0dc2085c10b0249) (q (ReplayFast.packedGroup 6 0x1ab437282790d02050c0ec870d035a0c9603885d484f301fc15c835f002e1972132c26504ee09e41368067011e016c0388255064e0c940a58310864b019c00087f30f2e02bc09d87e2857308d415c428f80ea08d400a880b051e0a7c1358325010209e407d8310873b07641cdc1430e190d0600b86148397188c1bf863c81f3072c000819902ea03dc07c83410f0a06e21c9c0170cad0e46346838386fe1b2a1b7c6ad06fe1b9a1a7c143087901fe1a7838100fe08d430e868f0d2219940a183830d260dac00a808104da0d4c22783c1002e0dbc0974383870201fc1be8695046a0a3c07d829f05710d3e1c0807f046a0054405835f069d0dbe32381550ef10ae600a82b8869f005c32342f3853e1f640bd826b073a0d9a173c1ad0e8501fe11a801500fd0b5e03885a885a30e042fa422180ea1692108c1d9026108060e28200833308440ba80bf83760442049c0750bb9021603a85f880ff02044058093010a02fc1c0826b044209b40cc807f04260c9c185805b00ce0df4162c01109f901fe13582f700fe1c6c169843705ae0e4c1c581c5002e194203fc2e7045e107421283d7083e105c1dd826b05ee0df4179816f086e005c03f41f5822e1d4a0b7c22f083e105c20e83bb05a60b440b780710b8105be1b5875306920d3c1a9811b072207d4230407f86fa0b9c16b82c502de1d4c03f836d82261e541b1c0710b5905be0b7864e85e70b7c00b839a83330914124824709ee023e033808f039902fe042826d0506099405f8383045e107420f8453082e00441c0837d09f613dc27c839f09f902fe042829d050609b41b1822f083a107c2138453082e08ec16b801707020df416482c5017e12cc0cc8650817f019c00c8265053a0a0c13b8375000202fc07a821307361e5c05782f105e611d42418473090a0dbc1b683d0873705bc32940bf817e0d7c327839f0ca902fe25b80bf0ca50d8e14e82450f921e5c10940bf82e61cbc257408584ee09b414f8363010a0e0c117842507da0e041be839b0f8e02fc07d86ba817f119c0a1874b017d1f1e07d84fc8e3701c42e1439b81f619ca1c1c249048e0e0427b40bf8fae193a049c0811016020c03380bf04d61f1c02d832704260254049879706530bcc1c540bf84da0a0c14e80bf002e08bc20e842704760b5c1c0832886bf05cc3bc4329892218440ccc21302df0e4c40640dd822600c205fc24707021892042c06704ee09e4000829f04d61f1c3818325017e06640c0816f04260c441af8797015e0e6c17882f300620e0c0e881248103202c042806981020044133801709ca01c406e805500d206e60868111037204aa06bc01109c102f600884ee810b202c0408381002201c413380dd00aa1de400b84e281070e0400884de8103099c1488269064608840008067017a011c06e80830102035c042871b039a0c4419482f307060e6c1c3480d838a0e2a405c2b90b2e0ae4404c3810b011fb6126811d0e491f8e018824502261c92208c7ed06a50ae603882b90822164413685750b3616143f18733084a0fb407f8113022e1fd63ca8578826f04dc08781d5036e06a23f1c1ad0ac9104613b827904da1f8c13582830702200c2c385890ac215fc3fa824705a6107400b83a7084e15dc2c5823b038a10423fac7330fea08ca3f1c26d04ca0df41c088030ae6121c2c385890ac215fc18580fb068a091c39982d30b160b9c20e841f084a0eec20b83d700fd0ae603882b88f330c1c1a242b98fc6099c134832301ba0ae415580f910120d142c2837f0b420e4c16f879890130c1c403c585100b0dfc2d047e384ce09a419180dd05720aac402880307261f8c04b8798900b09a413380dd057203e4191880481bb000405e8049008e081406e4805868a0c1c401c37d0702163219dc3810c3d02fe13280bf00b502f60008269017a011a18bc067000209a418b846a866b0cd419d82a6900304ec1a54325864e0c94030819906bd1e1e3c3841e8fff045c08e84e4862f0c5c02343a786d60e9a3ddc36b02860d2a39bc353068e03f21d8c36b02860d4a07dc3af0f761f3203fc36b0ea60d4c1a78349023603ec1d8807e886f08cc21b82ca873f0dac1ac83ad04d20e7c136873686c705ec0e5871906c511c61368470874f09a41368233083a107c229841706b20e9c1a747fd82f61c0a3fdc3010ebf1194137875f083d1fde14187f68ff3106c39947f784d60bdc16547f585a6159a06ec0dd00860c5c13447f3808a012418e80dc8fe3084c1a2828d04cd0c86135826706420c5418847ef852e084a100c143089507e610081f9026d1fb620b83e682ff07040bf8110842307ec0ba81cb022204e41088228842709dc10941d38372074c08747eb84521fa60dd8123021d1f9e0238205009107ee0ba81fa8fcb052411447e3875e0e223f0c30104c11f7e14c87b88f47056c2be47918012022a147c28f04ee099a238c4230465104616b84708297052c3d2421384f20d120e5c14902d204d20d8c1f1036103be07781ca830f084c0c343f58f4604420e6c0050f2104a618981cc824f04a4112812687a7051409740b185ea02c2175c41107e9072e17581cb07a51e1612a8032874b0a7c1354287875e0e92111c079046503d6113822301ea03e43c241938326054a078c14101f903b615a8286807303b407880388fbb05cc08647db82be) (ReplayFast.packedGroup 6 0x29e022812d014e0db4157c0450602098400a801708561fe4157447580ea17d2053c12d008a005400b80a688c3011401c80710d4616f435282d3048e08c420f83ef002a160c2308669028604bc1fb801702aa044c086864a88c3011401c8017084f0d7c32543938dc2130406e865a808b01141c9841d870218b220ac1e90271101613683b886f71f3407d837306f50e4e022839307021b1a1eec0710b5d0e4e1c083dd008a0e4a1eec3dd035a0114202838100ea17f41ce8676880b01141af8381002a16421eec04507b30e0423041998f4e0dda06ec19902a5011606e804507630e0431c40dd87ba091c06e83b103b2011401c83810c6a09bc00a822f07b2004420f814507de0ff4099876b02aa0a0c29685750e0613821eec045070218da1d8c045070209ee03a85e084070e04202404581ba0f740d6803907020ec420a81d90dca1c3409d8247084e076405980770002157400a80110b3a143c03383b9008a1fcc18e820303fa09ec15d8480882b037401c838107ba11cc1d8c14305ce0fac1f3842308660fbc108840904de0ec43b5440980ea18121eec38101ba00e416c840503b211540a1826f07b304c438983ff08460ec611b822e85b301c42e941d780e216aa06ec38101ba1a0c00b8015078d037616c826f03ae03741c0835100ee0054059861b0afa1a041d887d7002e19021a8c0710b6d03761a882d904de00541c083dd0e66107c21183fd04be1dc4141801701ba07cc20e843d0a6615e43fe866086a30e040388351002e16ba1a8c35f002a1592198c275063f1c1c198823285d70f341f542d9870200e416c867e83e706b41f581f3063e099216cc03905b2005c32d42d980720d7c00a859883e70fac20481010fa606a20ebc075002a0e0416c41b188461cca06ec61b0c2a01f61af857480d300542ba403980fa00e431c862d0c6e01a429680dd00e201d40d885ab019a17820d8c1450361037603e80390c3601f401c801501ba15d20d8c27503f6033e3a8803c80730bac034807d07b2150c0a0868d07ae1ab435781fb0e42091c0a0827503f61c9420f81c702320f2c1f78417007200f4098835106aa07cc06680cf03ae06c420a43d987b20bac03e80690a9e01c403a81410b9606b438681d90bf90f66175807d07b2109e0a0842702020fac211870d03b211740fd847380ea182222ec0750c0d109e0a081ad064a109c22ac0710bad109e0fd8423084d0f66034807d07b206b417580750a4e0e742ae442787fe0fce0d2813085d701f4175836d0cd50f5e03a85f286db005400b864d06be1612175c3f307ae01f417580710cee1a0c2db8275028e06b4390873285d70f5c03e836d05d6033400a8017083a0f341e38147007a09d432b835f0b2110760d683eb04ca040408981470fea0d7c32f42eb80fa0baa1b6c07100fa005400b836c880b01c403a85a685d7005400b807505d50fce03e868100fa00541eec0170b360d7c32e43d980e2148a1ebc06900fa14ec00a851d06be005c29943c78cbe0d7c2ce436d8b6e15941af85ae85b317ac2b8801705b10bae2b882d986be179211dc275028e00f203ec23b00fa0b3e1c0861c847708ec03e838100d214f40a082c9802e02dc323421b825e086c1b1423b80fa0e04332820d802a005c2bf835f0c8d07860c583f28393045c078411f85d6047a0b7c1470e6d01f603881c900fa0e040b781e1041a091c118841f084a0f2c1f783ed002e01d416480930c4e03340a2823a85930504078812f0226055408685e30ca2033411dc2750079083603e83810d6a189400b8143016e193a0f0c5c105ae091c0a0801706da0fda0b7c1c900fa0e0416982cf0b820b5c38d8247028209d400a80170e4a15841b1811306fa116c0b785c4839301a41c0852105a61514123807d0a8e14a40a183f7022e14c405bc1c5089501f61c083c7080a0b4c22e82470462107420f84250842109c1ee83d70872005400b8011016e01f4053c07508e501f616480cd0e0e115403e81ef0392029a05bc7f70475029e066837d05b20b2405380b708aa0f64106840f03c111ce2f185e706be15b222ec015002e0abe33682af0b0d101600a80170b6615841af85ac878f0e040348015002e14c429b835f0a2d0abe1af864e851f067438c4279855e047c1e3845c83f709d4399419b8c8a051c297415382ea07ec09a810d0336054a040c405035101fe1f6826480d309e4147806900fe08d430d862d0c6e18e431d8075002a020403f86230bc20764123826d0e66005c20e841f0c2a0eec1f78753043604ca15cc30d04d509e6034807f046a005440580dd86be0d02034c279051e01fc06e80690d1a19dc36386c906d60ae4230c0710b950ae60a1823505ce00541f38081082e1d1a034c07f057201a4136807500e20ec6399841f082e0ec421283ed07de10741dd8247002e118423986090d06197c0ec87570ef111ce1b5875306a611cc0898143012e043c32044618dd211842ec447386d607d41a9834902860e3c406864088c30b9c34243b18d621abc1d8866a81bb01fc15c835f01ba0e4a132c1ad01fd037611a82b9009a02041af8279051e01fc03a843d04ca0374135443d802e10de00884e481bb09b4399841d0776091c000829d002e004424f86610cbe1394109875300ce02bc06e43d186fe1bb2193c1ad073909e603a807f0c0e))) (q (q (ReplayFast.packedGroup 6 0x24425786b10c9a07d4221833e8097012416b80490c4e012403a85dd00921894025819905a601241be8621055e012424885730c561f7c17287930f0218a415a8283052e0e9c1838345001a094c26f4051850612c415782990b0a1ac41b587150fb605540b0866b07ea1932025c6230093012410183810092117423980490096075c204404b80a206b4024837f00ea123c306809305ca1e4c3c0804b050609141b580fb07da0b9c13281010bd6045c08e813b0bca137409a87a5087d01461c0804904f5012e03a860a8093089c024805104ba0e0422a832504de0bac25983eb07e20d4402583dd02a60cb419f82830f25012e08b80ff01fa068c09d87b3021101260e1822700a206b40ec870d02820e041ce855d098e04f409f813b0dca01dc059800105ca1e4c3c0874f048a09b4024804b019602d432f8779038a028402a80ef832e0e3205ac1ad022e09941f283eb07d20eec1ea83df080e0d3403d80b5001e06a410780ee838708840e183810d05070e110822700ee014412e838106fe1b9437582e50f261e0415a874f048a09b4138855d0296070c1e3834b0cbe01341ab80a1065e0aa20e1c4c5022e004c132859d07ca0eec1a6800f071e143c1c583b9038606f43f242278762088602881d784de0b943a7419985a608b2028c3810332014422a41998702014431c81ad0332076423a863906fe1c340a0800d08c906661c080510d06014436f8077016611d4009865f016311e40504051870202c40cc8051047a0c941a880f503ae0cb411084b302be0dac1fd826d08a6099c141835c81630e040cc8051044e01dc15780b305b206b41ce84a50162190216cc2af09261854058c7b901621de2113c19900a20abc11381ad073a0b26009857c844f004c2d34199833201441c08635035a0e7433f405187020142036c05f00da0b22028c2d9044e0144059833d07b90cb6000832c867b11e400087090143071417280a10f010cb638485d885b30e040288013047b01c4230422780a206661c082d881230a940bd849b012a0182028c38100a101b6000823d01220b74019805f00d901460598077065a0abc223837f072601442cd865d001a0dbc261839f0a1901460d680b300ee0cb4223812d067a06d411381370332102c006847900a213243768511073f0b943c98779056a0a5c1cf4479855e03cc3dc83f5052e1dd2205c2af096e167a19ec2af093e15e433187b90fbe0b943c082830cc209141b580fb07da0404006814709ca0cf42994393855e185424987b907ea02c60e282e50f020a5c3ba80a1821e02c40504053833201461b5847900a6014438a4137835a114422c8705081609940808113027604da196c447070204b41c9865b06ae0d7c0e282e50f260e3415a832d0551111e0098645055e0e042d3859b0916045c3dc87df05ca1e0413282830b3e09141f684468c8b004c1c086350dba166408b82e50f261e04132849b050609141f686e1088f0dac07dc44708b203ea2d5c71106a5169e31a85a5855e15d22cac2eb069d05be13886d10da61bcc1e583cd07ce107c226816f045d14be0a1812e890b00e425e86d304de0374242825e863f09c418f45218ac20abc2de4427884e160a28dc0390b2a202c28d44c18faa1d4a175c26f087507e603387f2836b07e40a881b48547051c37982eb02010a56151829506890d2e32f84c501ba1ba219fc36b04de0cfc12f8155085604d409d834a87270e4c33f44b7855e122c3dc8297051a0a0c1fa81550e2a0dfc22885a1076a0e7c26a824d023a1d4a1cfc165073e0c840f283ab068a0c1c1d144b38442050c1a583f8890b0a2436a448387d610ee2118433087608ba1e3c3c70d051206208810088eb1b7c157859c88cb1b7c26286eb0aba0cf42874227844e03d433f422786ae089c1c944618ba60abc2b242e185c20a841214449861a09a221fc165073d10e61c085888863050c2014421828e0e1a1cfc1710fd50e1e13a80cd019e08ca1bcc36b019a09d40a38353079e00f21b6c3210f320e9a1acc78704650b2e1be86a0845b09bc18087e1085610c420d8439045a1d6c165434b883608bc22487050e6d021624b80850aed0d261b5834b09a2121c07e880307ca0f9c229841706421e641cf4343848a07d219ec32100bf0cf418583070fe100b624d82a503021eb422d805f005a08fa19ec26b0fde09a2190c2db0593094c12042af85361f143dc4153800203743b281528473077433e422781ba0a6411387c30f9508860a1821081eb000414c87df04ce0cf41a180f5050103e606e8153068603e207dc34906b20e3c1d6838681270a643ef8243068603ec190408586f20a6c398404586021bea01cc085007201143574039810a024c11082d3008a00e435380750bee0c0435a82470462107c21083fd08720b2c11c82628443011438d421b80e20882049c0450d21021604280450072188404982d70c460c043af861c841b01d42f84085808a0214106866502860b22106c0450419029e03a85ec810b11841378045010a029c0a1821b0d5a1ccc20f83ef07fa105c097876b0ee20d4c0aa8283087e1ac210dc14304de01141808261002e10ac21a870508360f0407e84650435029e0538045055e19aa042c26f014e01141b6814308ea1ccc20f83ef07fa105c097876b0ee20d4c0aa8283087e02121b6c0750bcd) (ReplayFast.packedGroup 6 0x26a070c1fd01c108561508214870f05f4110822885b31354112c38109a108760ca8225043a0b621c2c275028a0d52064c0c9018607f43d7437384ea1ea2161c28904e2097a15ec3af0f9a1ef41b982bc810f034c043421784e21d32055c241043e0274055825a837f1efc0df8217013500d600380a9006a00c4161825486db09d40a3877c849b093408e871e81b70c343d8408981b602221b0c3af06c10d960a582ee86c70df41c085fa840b064c3bd814e82ef05dc3914047800a0ee4102804686bb0d8c1ae867b028e14e21b1c6330a56051430c435d828605042aa41598af20564320435b828e09cc1a8c36b02790d3618681ed07450d2e08e84c108cd0d26277824709e10d163d5829384960934344408f811e173210ac293053103ae10a80ea81a30f84068433f860e09a205cc3ff07be02e219ec1410a690cc61c08650865b1854194c3810c210c961c086168637039404e4319838a0b9418bc241021e000c014832901d9087e03880a9013903ce09081230451022e10f81d1011502c607980b082d303cc0b440dd81e60372177c0f3087d0a56079829480bf03cc02f421381e6084a175c0f30fbd059e079816685b303cc3d042d781e61ee2155c0f307e907ae07981ea853303cc1a2422981e608a213dc2850e8109860a0875501e1094e1ff844d0ec204c211ec141025d08b60a0871281ef0b4c21040f381ee08b425580f3002e125a07bc22d094e01243e740f381e603dc0e28039013508b61c0822d009212ea116c38101e603dc04d809d038a0b9424f8017097908ae177809a844f09c437b4221821e0654088421b824205ac0864215842a027a0d1c21b0bfe068c366421b84361b5c182860084370c0417f860282f302a404340df8b5604ba045c08701160c6406f40918122000a0b4c17902d1083e1388260841b18fc1c0864082b305640af866084070cbc15541f985360ae20f9c463063a0a020b4c169045106860d087c2837300840dc4137828604dc08b83be8387005c30841b583aa04e20bec1c102fa04420d1c3030d9d06661808262832f0b0c12d416f84e200f20a9c271028210020a8c1070265014e038807500a504fe1be8672827b104407e410581fa0414097413782b614ba07fc37d0d5503e61c0864a81eb0e0431040ef8d0e0dfc33540b182a20eda050c31b05010256152818106ca1eb2029c0a10ef203bc3c9832f0ee90136137874e809300e4024804d00a601c4047c3810b75014e03885cc809b00e4024804d00a601d4036c3810bdd014e03a8600809b012401c804d0d3600e402680490d3a00e402680490d320b4c059861f00a21a5c029866702860e1c29f806d016e1922036c03900921a641698077022e003c00980fd09e216041f58471062d014e024804d0072187c34c82d300a6108429f405380720134024869906fa1a841698051095600dc0a580530c920d7c3bc851b087e015600684f080a700e402680490d320b4c02886970c3e02cc03b8001022e004c007858109e2019c18b87f304da04ec394404d809a0e0402480390da101360248039009a0e04369404d80aa01340d6839d00ee012401c83810cf201b432c813706be06d407c81c50ef2165c36a815506d60d6c1d68053012a0e32036c03900920e041bf86d7035a0e7433c80b300ee000408b801304ca165c1f283e705e60eec20b86d506d607d4126850300da08ac1a9813b028e1e940fc855080db02cc03b804900720cc4393855104da0c5a02ac055016209bc03681ad073a012401c8679011e19640f9835f086612142cb408f807201240b7855104de045c00982650b2e0fac2118433097e08bc12f8503048a0a0c04740b1809200e4049c3810d990156024803900a901b616983010ded015631887fb0c5d014618086f8809b00e4024804b870218c2024c0490096086c024804b0e3602cc024804b00021c240eb8521009a004c02a836280970144024804b00ea17da028c04b0092075c10682af00ee01d42b6801300aa178a025c0b300ee014402580f5033202c4049806c81eb012c02486b48163012c0288049033201b415785870026193a036c0490d49012e059807700da02c40258051087201b403b80ef8f26028402b8778809701b40598077009602c60268054809701440cc806d016601dc0258093855e0152025c1030096012421382010cd101b6024806d0ca2004c03680490162194402882d30096012408b800f0b12024c35340b585ca126a058c049055e1622049c30109f21bdc13682710f02151c1228085877204ec1fb406d80a2066403682d30092004c32584970fbe1ee4006865305060a5c14684e306fa0db432a406d809601240368093055e021407a857b022e162c0a1809782b61102049c2d3009601243258669022e050c3c183f680db012c169804901260abc0428487022e003c3ef87b909a2162c1418297051a0d24401813b028e04d403685168127012c02485830c96024408b86a90f02091411883850ea5014602486ad009201dc02886ae80ab0b9405081c501dd014602484b10166012c02a82af0b0a004c32687b900a2114422c8705078210c4058866a80ab012c02486a305d60fac02a866b0286165407e81170c99015602486a305d6115c25880550b0a004c32683f502a6055435882890e290156025826f0e9e025c17584450092)) (q (ReplayFast.packedGroup 6 0x4c2b6430b8b020bac2c541938ef61e3c0c9834c853b004c2bd42678702005c13382bd055e187a135c00f09c1099e15e8213802615ca0acc15904ce09ac185821282b30a740ac8213067d10c639584f686a3004c2bf42bd802e0af2197c59b0392147215ec2bd055e0cbc1a882bd0642017a1a8c2bd055e0d44197c32f084f003c0098224883b0e0428b4351857a0abc15e832f06a2004c1e3c3810afd0d46175804907b60c841e3826d002610741a8856a883b0b4c1c08517082310842c443518a2a159c2b4811706a1100e3c187248803025c0ad851f0b461e0c17a42bd865e100415e840305e60cbc1fd842708220e0408b853f0d3e107434e44278e560e0420d4411801e141215ec32f08020af21aec75908110af6197835d080601fc0078439057a1b0404b8426857b0af4007807f086210d42088508886b01fc04b8557086a1b6a218c5530db203dc21844398a7219ec27583db0cea03dc2da443587b61b0c07b85d0884f109c2a644318a0a0f6c2e744278d8619d436087c102820724136800f07d613fc1e6872b0de2172220ec27506a1106e29f869d01ee16ea201c403065d104628381370a09102e009858088031004204c3810ecd100620087588807004c404440180920fee1c0868887b3004c2c24297852e0c2c1354351828e0d42197c32f07b21b4403f83fb0aa21d643b943fb8d32045c00785030e561afc2e6826507ce105c369814704ea1eda1ecc2af00fe004c2cd83d90a3a0fd605183f3801e13521ecc2af0b0a045c007800309aa001c1908565078e099413683e70b3a105c1c6c1470f6d0d9e0a1859c86c7050404b432f865e0bac15780130b3d0cbe36a80130b2e0af63e0829f05790c8e0bd813485a313743ac852684a30d8c1ec40a380fe1d62029c779038a014c3c980a3065e1dda0dcc141020106c60dc8323071a06e416881b106be0e0400a856c83630d9c1c681b905a209441c085e70bee06c42fa43e3855a10d4107438d83720b441d3806c86cf0d9c0dc41a183ca0c0a04ac0950342116a0dcc2d10bfa06e41c68601002a0d7c2b8438d874e0b420dcc2d10bc2181c12885eb0372180430481b184de06c41a741b98bc21654304419f871a1cca0b9c79d02e61f740cf81b900050f4e163870085a30b442f183810bc90c1e0a183ed07820fcc08042d1860e0b441914097822e025a168c30707c60c1c02483d304a20b4408b83810bee09bc1fa8783045d0fd621283ed0fa214943ac800f09b50fc602b813487c70e0400b85ee860f17f42f083070c0e094430483e30c16004c05a857087c7012408b835b0a4e1d6400784dc87c30dac0a1813c87b318341bf85f28657136c3ac85248533026c195809e84a318141c085f0842b0a6410a8251047d0f4e1b385e084d3050438640a184d2118c05042cf8f1a016a15fc3810b2d0aee00985708523050c0a0854682c3004427140a385ca028a0acc291059d01be1ab815902c21e8a01fc0cd0c0100860cf82bf007e008403742398b3a0dac2cd41dd83ba199c11c85e883bb0aec0ee81df0d410aee2f781db0c0502e606680b884ab0aec12a41dd83ba076433e4315862a15740a08638862b051418a852c823b050c08e43c784ce070413443b58702158217ac27505e90ea613a8310874b0dfc2a14315828e050c29d43118f0e08ba08ec11d0e59033e06680cf045d0bd63bf83d2855b05041f683c10805011e033804684bf09bc1aa419587fe0fe41e684230e0a00ec117801f01f9042e15683a881d3065408540618f820e9414f83150e720184074831084b7009c17a825a8413082406340a5814a026a11bc23704bd0eb6138837b0876044c1ff810d02aa08f21bdc271090603c2015c02b0135064e1038192860703cc08640df828a037a167c29d05310a2e14586b3060a1a8a145c30106061aaa131c3810cf109663cd828b047d01fe1da807f04c6012412c80130cad096602983b5009200e435f41f58fd208a20c6c2590e2901fe03f837b00fe012416740fb87021afa03fc1f5075a06340fa8381009200e435f86c7016a014c3c0879305ca1b2432b824505060dac08b807f01f5098e0248263077f0e042c843b58702098a1bdc0490c59098e02481f50afe00e43448013074e191a0fac049078e0b3c02483c700721a241be869503ea1a4c17c82a506f507d602483c7031a1a4401c8689055e1a2c1df8647014e0c043c987810506091413181f5076a10aa1e3c0490d190efe01c804900a61a221dbc6910763053c13e836b0ec611fa1d6c04907b10636024818d0d1d03ae1728793043e02a419780ea870f05ac0dd838682cf04e40a5816686930714051429385260d221d3c0530631006e158801a863701d418d42f9854a08fa0f8c1d90351062e13781430dee1bbc17c841f084a0fbc20b83ed026204bc1aa80fd0202082c0c581f10752071c3b643a18702191a1b3c3810bb90ade15b836686270e0431d41e78756079a0fbc29f057103460fb812906260342191c3810bd90c1e00b8600851b0e042bb41c186460c1c1468298837707040dd822881730f8c0ef80b8873f07a41144279868e09e21c9c37d0a950e3e1e4841b007a08cc065871c83cf079c1d0418d87021b12032c6a106fa1a62027c41d0c39006e00d818d009e01921c6c41f07fa1dc21c5c29104cd0a8607281fd8152) (ReplayFast.packedGroup 6 0x3c36680270a15027e042811704ca00cc037806d0142027c37040a187ce0fbc1f28371022e056c050409f802e02d4366407b810a045c13283eb07aa0f941b881ad00fe00cc037806d013e06c406680e5002e003c08381ed0ef603040aa80cb021201ec0db80a4820f19e427687930f020b541418245042e19da066c11704ca0fa420383eb086606b40668155020e06a40ea873907860622066c3e707de0f941b880a18212069c099409f822e09941f4840707ce0fbc1f583d5079a0f941dd81ad001e005c08a81510142008c056802780061e4c3c082e5004e027c04e81b700ae06d40d440ad8a221e041a1850e814302cc03b85030d7e02842a880cd04ce05ba050c14b000a019c3f9813b02921b4c050826f0159054627682d50de61a0a08ac1d902a207c2048c53d0eb213ba042c017010902261388732810b01fc0448085006601bc35686990d62045c17c8245004619ac357878b0d19008e0118090820b098429f408b82161362044c089022e0214019800f09ea0c741ad86ae811300cc3564085806601b4351403380fe02ea018c0890012019c05480330062087405081cf03a210340424089800e02a4044821d011502260548007006a1d1419c82ed05e20c6c0444085815200d40e687910226091412a82cd010902ee1c080ba8117049404581cf0541038e2a2875909ed02ee00b8105022a01bc001806d032e045c00781c905ca1e043c982b504b60c6c04e81b101c6015c1808135027204ec0ea80fd01760f7c1f541c9822e000c34584f307b616f416982e50f021e4c122802707ee027409d83f0832f1a94347878104621ad412283d2804705ec24d82a505f20b7402e8023032d0456037810500da1a2434d8117022a0ada09ec7590a7d045634b82710d3a051c1ad813d0d3e0da40bd8360820b01bc08286650d1e1a2405a8693026e1a42082c11500de01b416981c904be0414118c2e50f021e4c15a8245050608c420f83fd033206c4391825b063504161698105056f14fc00782618eb213c212fc6970d4a1e0408b824507ee050400782fa839319a433387810f2609141418217001e0d32082c2710282041208ac06f022a1a3c33286890b7211bc05a853d06c61a4a08ac25f00de01b41a8835d04c2006408a81c908de0dec17280b5056a152405582b701ca06c2130c35d04c211bc218811706f60f6c265426186ba072634d81c90f1214fa0e4c11704e205040e48261012e0fac0ea869f08661da4143435d8cce1e043c9846f048a0a0c10b853686a317042dd85b3016a171409b85c2869b0bf4274425f801e01b412f85bc85f70bec27940ad815a0b22197c3810a150c763ac854285fb1d6429b41058466041421242fb8eb2150216ac7590a750b2603387e3039904161f683c102090af6007850a856f0c0400784ef02ce132a12fc3db09e5059e0a0820f0dfa1c2a050c14b073e059a037c06d00de06c403a80170026028415b859081430284036825f0026089415b800f0b2e13543ac851d04e2120c19740a18026097c15e83bf002e01b403781b1056e02842be878f0276166c2cb851d022e09c420142bd8026097c0368224856f0e0412fc06d00de06c400985870b06162408b825f0af61e3c09d8017001e03f42c084d107d61d643b1843b0afd097e03680130b0616242c38117026e050c2c580fd0e5a0fac1f381d508660fbc0978155075e1064143406f80fe01ba112c3810b3106be142819882f30f1c2c84169875e0adc1b0410b8eb2148a075c169082a08a2037c01700de03ac00980a081d7004c0378759044901be036806f021603ac009858f0b2609cc0a387e1001e10ac26983c90e0a1bcc01e81010ac6032c0d5800702f1042e009859081d7004c28c406f80de0af408580b30026003c1c080eb09a1042e009800f07b61352037c06d002601bc2b2851d0b32042c210859c8217042c2ce86f30ede083a085c2fb05fa09c4244848d072e0b542ce86f3028e0f2c1e683c907ce1134215810106a6097c21481af021501be009806d083a004c164830104e201bc1da42c980260e042c142bd802620242cb42bb87021542133c707028e0b4c36940c584e201be16986f680db01b403780c50307005c31840c580de01b400985a480df01b403780c5057211240fb829b04da060c00b86d10daa1b4c08b83e08307031415c806f0536010c03680170cf1031603782bd00da005c157860080870c3422482b90086064a037c06f00da004c1fa40a18eb20fca037c017057a01b41cb8103018a0ae4224830d032601d415983d905920c540a780a105020c7406381d50026165c2ce82eb0736167c0c181ad00de11f40688476818b0af403682ba80e7003c26f406d802e01b2021c1ed0ef61e3c02b8043018901b6039806d0572099c14d83fb05720a6c024835c86171c8c020817684cf01cc0368469084d0896007822481b7112406d80430f1d01b600b806d04ce01cc009856f00921d641854073802e0d34039835105720a6c19d4351869a01cc13382af0bbd0d36039838104250a7600884da80e7005c14e834d06a201cc1ed82b9053610221a8c29d069a0c34224807501ca03221a6c017053a01b613382af00d90a7600b829c867f01cc1ed429d87020a72185c00f099d0a761a8829d0522102c009840106150a76133833f061a02841a6829c867f)))) (q (q (q (ReplayFast.packedGroup 6 0x1642ba403386fe00cc31e404d874e0134053800f0cae197c13781430fda1972053c25d006a02461bf8090809b0e9c0264099828202da03ac25d006a014c03a84e1001e185203ac05304ba06c401a804d03b20dfc048800f00e9024627280270a2501d632f811d0cb901360748640807b000401e80530c2a139432f865d04de09343f681ad028e16bc3c48532807b000428086570cee0d7c0068590800301fc000402d82820ab41a78275084a113c1e68355007a08cc16980d0800300a400086210d4600bc05d864a800300b4014804d000201240554001800200a41eb804d805200b404c807501560244053837d0c56013410940a7804e03141be86b6813300a40168001013206c204ec2d30de9026604c8075013a0df413880a707b6033401381ed0b520b4c37b801305ee1cec2b940cd802601642c640a78c2e009c339409d815601d204cc07501231d6406f852880eb1a343ac86ad0c46150c138811708760fac3e886ae805b00b402480290002029a016c00103620334014809900ea0cfc048802d0139024600081b100ea0cfc04c8759019a00a4048809d8c8e126424a86110b5a0b4c1be818b0ca10246096802904360b04048809d075a18a4312862706d60514084409184360b04014812d00320244347861d0d2605041db4075813200040d88759019a00a403a8647093212542bb86110a6205041bd827108760fac1ff8101047a04c40e3815702ba07bc209840f06fa078a043c0a9010d027629485950a8d026600081b10eb20334014809d01da0cfc3ac835f0c8e0df404c865505ee07b43c783a3040e0812076c6170cca18fc29b802d04e219b4338843b089a0e34337409d800206c43ac80cd005203b419f832101fe037417086470a6216b410a827105a61bdc17f865503da027207fc0ff074e15da07fc33f0eb201d432385310b5a194c16982890de903b600081b1005201d431f40cd805219343468001005203342a183d70eb103360148623019a0eb433540cd84e200a431180dd0d6210ec22686ad071a1aba014c035019a0e0401440cd870200d41d3865a818b045c1bd403587020334062803500260dfc02c85a0819b03140008250818b00d41c08032814b0dfc331407580ea00ba01ac381006902761848286806b01fc3ac809d0cae14cc3c080350f25027603f802f8f021e540e2802f04fd00060528001019a192c04e862101771a2c02480bb01fd02d613a8096814b0e0404ec0010d46033432d802986fe1b8c01386348003027405a802905f200b41228001018a01243ac8301014a14a429880df804e0e4a062c647015703b430e4001813a00a417c8245005a02d4346864d00020294019828a8003126c152831d0a86000403382ce812f0dac06f4029822a02d404e8133012e01241ed875900520c040558529018a16a2055c30101320df4013854b018a171a04cc531018a16b2014c0030fba12bc0b980290132090204bc133016a02ac04b86290ca6009c06cc37d0d79025e04e80b5022a04cc05580d900921d641808019026a0df404b413581c618940b3864e812f025c308804d0c55025e12c8291012e0ec432840d98c2e18fc013813e815702d404e8115026601243ac830104360b0406c80ab0c520f8c2a440ab816a01243ac83010156053c13e81350c4e14a4137836b0e6904d62ca82910a8e09c41bd80a5068e11fa06cc21b00920c0417e8227014a0b341698245064205f42d9823f052a07d400381b301b20232099c0b5026619ac35881150c46027435681370c9a045c3578049026904de3ee86af0092044c09ac35b063904ce05a86b10c46045435681330c9a04dc35741338b2a1aba092c18d0331045605a861d0d1a033432380ed804e03b2084c763029e09f423f40b5870202d2074c02701dd02d606680b506fe075c32f80330dd502d605a8382813b03a408480cd022a0df404e858c822b0f64326410b86fa18aa084c0e9019a0e041bf85a10026198a076c37d0d2903a607480cd01da041c1c0857300261842083c0330c2903b601380ed0702075c32840ed804e075c32f40e9809e009c06683a1016903360598052818307a40ba81a0816b195c013862c815b05140a3860e81571ad42ca8624814b09c437f820e814313e426584f7028a027e1b583a8810b0214121409d80261952042c2b5010a03b2045c22902da0c0a042c337055101ae15a806a80f704b418a4071832209e2037c07103f901ae03880aa809b0134019807f00da01ac02c81b080d7009c180800f09be1d6429483db0b52031430e404d804e005c30f40358506091410b40338066009c03f87930f020a0c122862d0e9a09c429680270eb209aa019c027030500c61c08574804f00cc03680270dba009c01980170da21b14172804d0dc9009e019806d0062009c2e9807f07b60af2018c035001e005c037802700fe045c019810300d600c401182e50f261e0400182b50506091412d809d00ae04d409d80fd07ca0eec05683db0216085c2e540318b9a140c01886be80d716dc1ed84ec806b003c00b802700fe045c042803300de01b4081807b036200d402cc2e50f021c8c18d82b504b500d607285cd0a06087c0fe82df037a00d409280e900d6016203dc1d90e5a0504045846f07b61332013c07b013e021408b826507d2101c0d6807f006601bc036867f002e) (ReplayFast.packedGroup 6 0x13c30f40198c4219a410086a68013000c0108009012a006434c866b0006008435886af02861ab41b5802b0eb21a34016854280571ab427a824b0055006600180210012025400c86790da6050c36a80250d7e01042e6846f000e154428182750fda1b42020c143035a0b9c1ce83e70c02105c224826d0f6e1b4200cc0030042002404a80030032001c020801908de01ec001800708de0084040805700de091c0088511013e1332037c50d022e03642ad40578d92140407086c4803300642db86770d061a040d6824706da14ec3ac8041802213b200cc025008200643ac807b0106015c0d685cb0bae148c05d85d480af040402b83eb07ce108c1f782110c12181c0fd82d08083000c0108025001601042e585d70bb2136406d85d4808300dc020806f01030044287406f835a0e7400882d080af1b1c1ce85fc808306b4001830d0572112402080c3018e015c0ea810d0222044c0db808104c900b612383a8801302e4001802100120e04333869f0d1200b4082869d0d360d141a5402d82820ab4227869d04ea1edc34d4009817200b41c0806f0eb2000c00480bd017e004426b84f905a6029a037c381000600840378007014202fe00884e8814302f4008843109f60a4c050406f870200b405c806f0b6614dc33780f70cc902ee156842503f5029e210834f01c6108c3cf402d81720e04012802d0eb2000c01080a70bce136c2fc85ed0bee09241a585f4805b000c0168007053a0c342248463050203540bb402d80060e5c005801901060cac2f385ed005a17da041c21b061a031404180e7017e0c0c0f580d7074502e600180210171009603f8024816b026c31d406f852202da012c06f00a60d7c05d806f016a03340d880250fae11bc07980e90cf21b342a881dd0346054a074c0e901da03ba079c0e901de1afc076c3a503be1cfc1ff843306fe1ac413d86a281d31b5c343855f0dda1b8c359828503b208b413886ca819b02d40128003004202541af8003000e11bc0668391020e0dfc2a184f501da1abc06cc42506e5033600180070dae004428940b5874e02d205cc04f067502d60018025000e0df407a838105890256027863080df009403780e500b501be07281c500dd016e3bc879503a605ac095402586be0092015c6af02161ab2012c02b00a600ac0018095004900ae01580ff01ea00ae05a80ef01b202d401581b10396033402d837f0b7d016e02d830501720dfc2a18759002213d2066c5db0d6607640d682690abe00443ac8512816b04743eb80d9005602ac0d8837d016a0e0435e81af08660d3c35d40b587021aaa015c7d70055016e371837f0d4500ae06c817d01ca03340e28795004a0d24079802b05c6016c153833505660c3c3f380b481b3036407480fe820f0dfc34c40e981ea036609080ef01b2000c010804f024209441c8836f048e045408381230eb20dfc07480ed0849048e2ed86eb064e1aca090c11d00060084027837d070207142258011028213f43ac854a823b0e0409f40b9828202e208bc681055a156a06dc24706950366001802101b6045406c80db07020452010c29f030200843e0411587a21ac2083c10706fe1abc085c34b09e9041e289834b0dd5040e07a80ff8d320dfc36b40f587020b2a076c543055a19aa074c6ad0d1a1abc0fd854281c3092c1a540db86ae000c012c0250199035e0ff820880430174010810c816b03940c480e10185026e1ab80bb01ae026c000806d016a0cb400080e901b618b2074c0010702187406dc049010a014a05ac09b01ae000415780db0c3618b42ba86370092057c3ac852d016a18e206dc001055e0e042b986250c2e18740af80490eb214a405a862681af035c06d857301bf003426f405f80be052c16d807f03760c5a06dc0d707021384006857481af035c06f80d7013602ec1c0809d00da185206bc0d700a6026a06bc0d701b6037e26f800f0c21036e05d809b03f2034206bc3a7013503461c0809c8137013c04d40cd81ca07141a481d30455027601986348137012c30f406984ee0e2a027c04f00d20334027c04f01360274068863506be041a068c06d06be1852067c275019d02760e5809b809e0e041af81c2810b036c0c9404f80fe013c314804f0625020e15c80570189013e027862d0c36020c1a087590a5a1de40aa8637048e0bd431c404f864a013c1c081c2809f026c142825d0ef2055402781b1010a18940928626809f013c041809b013a03361c08090813b03443ca81230ef20714142825d046a0e1c072873d00560b8c25182a70566011c1c085a9013a14a204dc32501ea020c3ac804f070214a41be862b00da18443bc862502aa091c17a8626804b07143bc87950136088401281bf0199034605481c50ef21e5409081bf00de03360728184813707143ca802501350316224830d0191020e04180d6809b01b402640bb839602ae1c0810a814f1124186830a812300542b9408583b20c04387407d838a1cf2026c37f070218f201ec28300c6128a01ac381006700f4019803d009a185403e825d006a00f400684e0807b00f4007825d006a01660818090807b013402c803d004615e412e803500eb0034272403d80b2197412e803509ca0134096866106fe198c32f803d06d6195c400878e80b3016412e8035009a0d7c172808480b30374026c04d04ba00d42708075001a)) (q (ReplayFast.packedGroup 6 0x192006c033001a0ca200cc05109c50036020806b0032008c0378001001a00ce0358041006601f2025c07f00ad008603f8020809301fc046404180960104025800900320bac024404b80120ca41c0801905d6012c02d4005800a013a047c271084610cc11b87b480ef002403b408b80ca1952006c00d0702138a024c04b0091021e0138102806700cc326403584ba000401a84e30c9e194c3c1834a810b0e04020406b80d61922041c0090b5900f621983cd04e61d7401e84288103066c0a1833c80ab0dac02a407d81f2196a03dc3a10cad01de00c804f809e184a03ac01500dd01ce32b8659048e1972037c28d0af101a61b5814504ea0d62033c72b09c9016e02d864880c30e0401f40578b620f6c273404b82f60bcc030404980ae196200cc01900870d7c00140198032191c00c804909c6010c325804b0a621944138814700a31fb4327404b8032010c02484e30ca2192c32687890b5a0b4c137864d06fa014432a85e30f1e012c32740438032010c02484e3055e00342bb40498ca6191c32680490eb20f6c29885ad05a619440a3827506b20dac327405b802a15da021c0190ca6194432386490c9e0dac12380550a6201243ac81608033016c0028019070200c6019865a80330014032807f010a0abc01883810cae197c2d7865d003217943ac83790a6500c600282af00fe0f6c1c0801980ea15e2002c05b003200141c0865a800b01ac03283810cbe195c32e824700de16bc0d6836d0a66052c002804300ad001632b865d048e197c1b6853306d600542bc806902b20dd40028257024e1ffc23d4005867211ac0338005015e09b43f9813b006101be03b843d07ba0f6a00cc05b003201ae1c0865880330e0432f865700321972032c3810149016e1c0866080af00542bc403f80ca009c02d803f055e015a01fc06500b6009c01f40578026015a032c62300ca01b4055406580b60004039405f8282110202dc0170c3e009c03240579006201a029c36b062100fe000803e808f0d840b4828e807f003c01f40418c2a00260048002807305141294031800a0b22005c395037a0e22001c0030016024402080310017010401c85851006010401c8057008e000c029800b00b605fc3f4808b075e079a02dc2350b16016c2c18587033e09bc2c4405b8572112418682b304060cfc3ac80c880af014c0208047007215b42c2800b0eb2145c1ed856105a6104201cc03900820e0406e857d06ce02da01cc0530082011c00183810b3e167401c859b04721d64123851d00ab051c1d44053808205e201fc03f09e9012e09d87ec808f000c020801105b1010600a800380060e9c0208064808b076c134403b828e09d401d404180060e9c1bf80f50dad00fe1be84fc80530e0440240038052000c30f8573007e000406f403f85d6026c314400380520e9c00185810d1201240208054805709d4015402d83b209a2015c15f012d00a61d3804b074e000c1c082010da500960a081950e910086186844903e6031a001c07f0005002e024857e8007000c18c86670d32187c344858100161a5c00684f1004217bc3bd817504320d943bd81750d3e055429f82c3085a114c34e87150d35008634b813d060209c437b82d30b761a740038147008a10ac38283b3071d002e30f86890b0202142f780550eb20f6c20d400380fe000c02580d105d60e0405a400380060c641314003804200a401282d70556000c190804705dd000e15581650006017c0054029804200a401a822480530084014800d006a0cba010c025004200ac3ac82ba805700ac01680fb010a023c1c086d50da200fc369802f84ea051c11d83cf0f6d00b60ba80c1027100ae07d802b03621dec3c781ed02ea059409d82ef07560e8c17b8187021e044c07e83eb0866083c049402b812600ac0d6831f05a60a8c369402b87021732012c02500560e04237853a805700ac1c0846f0066014c2ac402b870211bc2a84025804a00ac1c0857d001a13b2015c02f04c60096012802b07b600b4029c297055602143ba82ab02ca05c416b81d300d608a416e804783ca0eac0e083a2805b0894006832e80570f6c010c021057d009601a82bf04ba00943bc81c502e200ac0d8878f0162003427f8007010e0bba015c0b3001a0a6405484fe804b097401281b10ef61e3c0ba817102760034015800705de02c406980a90e2d00ae28487950586044c1de842a804b02cc3bc81c5053202a4010c00d0702140a004c00900a60b9403e400986be002200cc26f033d002603f87d7003200240108019012a002401286d50cf21b3435f86d3028609bc18386d1089e1eda012c0190012009433f86770d0a1a0c137819f0d0100960048019012a00ac01282010dd1009604c828500b600b43bc81c5004a055422581b102760764008842f080a143a016c099050a016c0a1802d004a06c40ec871304da015c1dc821b008e053202dc54f005a1572015c2010dbd0096072875900b5008635886990d461abc346826f033e1ab200cc7d707020084012800900320e5c0158667095a12a434e806f0d1100ae1c080210012006401586710cde1994137819f0cd900ae0128397005612e425a86930d7201be0c5826f058e0ccc1a7402b8056004427c8041838a1d64148844a80570a140a1802b005b1dac219834e805702f410d868f06ee0dac3ac81088043) (ReplayFast.packedGroup 4 0x190432b86610cbe19743dd814306d61394051853304ea01a4017848100f21cac2d74015801201b40028021005a1904330865f0cba00543dd8022805b0e040368009000a18fc036800c80430024036807a802b1984299865f0cba01cc02a4011800a18fc32886470082193c3dd84e2801b014400a802107020144021800d00a20054010807d06fa022c3278247002211240fb865104da01040a1805280230034028864f048e178c008803309c614c439581410ca2033c041402381461392010c07d0c9a008c008853300ce16bc0d6804504d200b404581d50042179200ac05104ba015c3268023002a00442998003028200f40d8821107fe023c32b403d893a128432f8657007a0c1c02384250111015e1c0805700a200cc298405780a20e840a08271002a0e0424a8499011e00441f583ff008e03f4080873f047a067c08d811903de082c0b1405180a2015c030863080af021c028c00900d5013e0028642808b06b4022404787fe0fac07881b90e7e08f40e381ef04160782021c0150005010601f86528007000c03740338022028c271400d807e191a005c03f0c210016021800d002a01bc002808b001a08d403b87d902f60c8c0f283af06c2067400580ea800b0df40024023814610da002c64d001a08d4002800d00ea05ec191864d008e))) (q (q (ReplayFast.packedGroup 3 0xf1400d401d834a0d840204007800a02b400e844f089a0f3413a841f04660b3400280ad07ce04040d5822f01fa1d74183823b003e032c11185ad09c6001c024401d87ce040407e81c704ea107c1178353003a01c200ac00d00a209d41ab80050c820df4045801500fa067c0274003800a0204106823504ea0d5c0108003053600940aa805d00c600ec1e680390046022a012c275025e025c1ff83f9032a0f342118705047608cc08080790095008613a815f0e9200ac012805f08be0bd41ff83f9031e0ac421187050466040417481c7023e093a008c06d0012028c175802107020042011c2af00290086004806d000a) (ReplayFast.packedGroup 2 0xe03d8005001a001c0a1800307020df4298808b0146004403e826f0031001e00185330c9a0034051803105d6139433087bb0cb9000e01b8007002a000c03e800506ae00d2002c0050419001e002820d04ea0014056800707960fbc20b875d047604bc39f838506a605541cc8369011600743be812908da)) (q (ReplayFast.packedGroup 1 0xa2005c381000d002600180270009001e01f80038012000c002c00900160214030803f000e02740024007809a00fa002c01700a1000e001865f0662) (ReplayFast.packedGroup 0 0xc00380050002002c00780588003000c0038009002e004c0288001055e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15098 : (runProg 6 (evenMask 217) (s15098,get4 s15098 0) p15098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h69 h75 h89 h105 h114 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u122 (R u114 (R u113 Z2550 113) 114) 122)
  have u118 := (R u122 (R u114 (R u113 Z2553 113) 114) 122)
  have u98 := (R u122 (R u114 (R u113 Z2556 113) 114) 122)
  have u82 := (R u122 (R u114 (R u113 Z2557 113) 114) 122)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s15098 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1556 96),Z3525,(R Z7454 u105 105)⟩,⟨Z486,(R (R Z1976 u98 98) u118 118),Z5598,(R (R Z7667 u105 105) u116 116)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2313,(R (R Z6841 u98 98) u105 105),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1193,(R u57 (R u49 Z2913 49) 57),(R Z7119 u89 89),Z1193⟩⟩,⟨⟨Z179,(R u96 Z1649 96),Z3637,(R (R Z7514 u82 82) u89 89)⟩,⟨(R u75 (R Z563 u67 67) 75),Z2020,(R Z6423 u105 105),(R Z7704 u89 89)⟩,⟨Z1021,(R u112 Z2428 112),(R Z6906 u89 89),Z1021⟩,⟨(R u96 Z1245 96),(R (R Z3153 u117 117) u121 121),(R Z7157 u105 105),(R u96 Z1245 96)⟩⟩,⟨⟨Z291,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3793,(R Z7571 u105 105)⟩,⟨(R Z665 u69 69),(R u112 Z2073 112),(R Z6602 u105 105),(R (R Z7735 u98 98) u116 116)⟩,⟨Z1101,(R u112 Z2483 112),(R Z6984 u89 89),Z1101⟩,⟨(R u123 Z1404 123),Z3328,(R (R Z7242 u89 89) u116 116),(R u123 Z1404 123)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3859,(R Z7614 u105 105)⟩,⟨Z723,(R u123 Z2232 123),(R (R Z6799 u82 82) u105 105),(R Z7799 u105 105)⟩,⟨Z1167,(R (R Z2835 u115 115) u117 117),(R Z7042 u89 89),Z1167⟩,⟨Z1488,Z3456,(R (R Z7404 u82 82) u105 105),Z1488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 Z1561 96),Z3560,(R (R Z7469 u105 105) u118 118)⟩,⟨Z507,Z1993,(R Z6141 u105 105),(R (R Z7688 u89 89) u98 98)⟩,⟨(R (R Z958 u17 17) u51 51),Z2331,Z6852,(R (R Z958 u17 17) u51 51)⟩,⟨Z1200,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R (R Z7123 u89 89) u118 118),Z1200⟩⟩,⟨⟨Z183,(R u96 Z1658 96),Z3658,(R (R Z7518 u82 82) u89 89)⟩,⟨(R u75 Z593 75),Z2027,(R Z6497 u89 89),(R Z7708 u89 89)⟩,⟨(R (R Z1039 u82 82) u116 116),(R u112 Z2432 112),(R (R Z6948 u82 82) u89 89),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z3181 u58 58),(R (R Z7204 u82 82) u89 89),(R (R Z1275 u9 9) u17 17)⟩⟩,⟨⟨(R Z296 u69 69),Z1822,Z3810,(R Z7579 u89 89)⟩,⟨(R Z670 u69 69),(R u57 Z2095 57),(R Z6638 u105 105),(R (R Z7750 u98 98) u105 105)⟩,⟨Z1124,(R (R Z2649 u50 50) u51 51),(R Z6988 u89 89),Z1124⟩,⟨(R u32 Z1425 32),Z3372,(R Z7248 u98 98),(R u32 Z1425 32)⟩⟩,⟨⟨Z382,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3874,(R Z7635 u89 89)⟩,⟨(R u75 Z768 75),(R u48 Z2253 48),(R Z6818 u89 89),(R (R Z7823 u105 105) u118 118)⟩,⟨Z1178,Z2840,(R Z7048 u118 118),Z1178⟩,⟨Z1507,Z3493,Z7425,Z1507⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R u96 Z1599 96),Z3613,(R (R Z7490 u82 82) u89 89)⟩,⟨(R u75 Z542 75),Z2007,(R (R Z6358 u82 82) u89 89),(R (R (R Z7692 u89 89) u98 98) u118 118)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z2344 u105 105),(R Z6865 u105 105),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1219 32),(R (R Z3075 u58 58) u59 59),(R (R Z7130 u98 98) u105 105),(R u32 Z1219 32)⟩⟩,⟨⟨(R Z188 u67 67),(R (R (R Z1736 u2 2) u33 33) u50 50),Z3666,(R (R Z7532 u82 82) u105 105)⟩,⟨Z617,(R u48 Z2048 48),(R (R Z6506 u89 89) u105 105),(R (R Z7714 u89 89) u105 105)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u112 Z2437 112),(R Z6960 u89 89),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1330 u58 58),(R u48 (R u32 Z3280 32) 48),(R Z7221 u116 116),(R Z1330 u58 58)⟩⟩,⟨⟨(R u3 Z317 3),Z1851,Z3818,(R (R Z7583 u89 89) u118 118)⟩,⟨Z694,Z2141,(R Z6737 u89 89),(R (R Z7776 u105 105) u116 116)⟩,⟨(R (R Z1146 u82 82) u118 118),(R (R Z2756 u50 50) u53 53),(R Z7002 u105 105),(R (R Z1146 u82 82) u118 118)⟩,⟨(R u96 Z1450 96),Z3394,Z7261,(R u96 Z1450 96)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z1931,Z3881,(R Z7639 u89 89)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2279 112),(R Z6830 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1185,Z2865,(R Z7075 u105 105),Z1185⟩,⟨(R u32 Z1523 32),Z3505,(R Z7436 u89 89),(R u32 Z1523 32)⟩⟩⟩,⟨⟨⟨Z141,(R u96 Z1608 96),Z3617,(R Z7503 u82 82)⟩,⟨(R u75 Z557 75),Z2015,(R Z6407 u89 89),(R (R Z7698 u89 89) u105 105)⟩,⟨Z1002,(R u112 Z2387 112),(R Z6891 u98 98),Z1002⟩,⟨(R u96 Z1236 96),(R u57 Z3112 57),(R Z7145 u105 105),(R u96 Z1236 96)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),(R u3 Z1783 3),Z3703,(R (R (R Z7547 u82 82) u105 105) u118 118)⟩,⟨(R (R Z643 u5 5) u9 9),(R u112 Z2065 112),(R Z6519 u89 89),(R (R Z7723 u89 89) u118 118)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u112 Z2477 112),Z6973,(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u75 Z1394 75),(R u112 (R u96 Z3309 96) 112),(R (R Z7238 u89 89) u98 98),(R u75 Z1394 75)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1868 u98 98) u116 116),Z3825,(R Z7598 u105 105)⟩,⟨Z716,Z2191,(R Z6757 u105 105),(R (R Z7782 u116 116) u118 118)⟩,⟨Z1160,(R (R Z2808 u51 51) u53 53),(R Z7009 u105 105),Z1160⟩,⟨Z1483,Z3432,(R Z7274 u105 105),Z1483⟩⟩,⟨⟨Z478,Z1959,Z5243,(R Z7653 u105 105)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2300,(R (R Z6834 u89 89) u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1189,(R Z2890 u118 118),(R Z7100 u105 105),Z1189⟩,⟨(R u96 Z1546 96),Z3517,(R Z7440 u89 89),(R u96 Z1546 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R u96 Z1557 96),Z3540,Z7460⟩,⟨Z491,Z1977,Z5843,(R (R Z7668 u105 105) u118 118)⟩,⟨Z936,Z2314,(R Z6849 u105 105),Z936⟩,⟨Z1197,(R u122 (R Z2995 u121 121) 122),(R Z7120 u89 89),Z1197⟩⟩,⟨⟨Z180,(R u96 Z1650 96),Z3639,(R (R (R Z7515 u82 82) u89 89) u105 105)⟩,⟨(R u75 (R Z564 u67 67) 75),Z2021,(R Z6424 u105 105),(R (R Z7705 u89 89) u105 105)⟩,⟨Z1023,(R u112 Z2429 112),(R Z6910 u105 105),Z1023⟩,⟨(R u57 Z1258 57),(R (R Z3156 u117 117) u121 121),(R (R Z7158 u116 116) u118 118),(R u57 Z1258 57)⟩⟩,⟨⟨Z293,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3794,(R Z7572 u116 116)⟩,⟨(R Z666 u69 69),(R u112 Z2074 112),(R (R Z6630 u105 105) u116 116),(R Z7737 u98 98)⟩,⟨Z1102,(R u112 Z2485 112),(R (R Z6985 u89 89) u105 105),Z1102⟩,⟨(R u123 (R u75 Z1405 75) 123),Z3331,(R (R Z7243 u89 89) u118 118),(R u123 (R u75 Z1405 75) 123)⟩⟩,⟨⟨Z353,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3861,(R Z7617 u105 105)⟩,⟨Z724,(R u123 (R u75 Z2234 75) 123),(R Z6807 u89 89),(R Z7802 u105 105)⟩,⟨Z1173,(R (R Z2836 u115 115) u117 117),(R Z7043 u98 98),Z1173⟩,⟨Z1489,Z3488,(R Z7412 u89 89),Z1489⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R u32 Z1574 32),Z3561,(R Z7470 u105 105)⟩,⟨Z509,Z1996,(R Z6142 u105 105),(R (R Z7689 u89 89) u98 98)⟩,⟨Z967,Z2335,(R Z6856 u105 105),Z967⟩,⟨(R u32 Z1206 32),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R Z7124 u89 89),(R u32 Z1206 32)⟩⟩,⟨⟨Z184,Z1723,Z3661,(R (R Z7521 u82 82) u89 89)⟩,⟨(R u75 Z595 75),Z2028,(R Z6498 u89 89),(R Z7711 u89 89)⟩,⟨(R (R Z1041 u82 82) u116 116),(R u112 Z2434 112),(R Z6950 u82 82),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1307,(R u122 Z3191 122),(R (R Z7208 u82 82) u105 105),Z1307⟩⟩,⟨⟨(R Z298 u69 69),Z1828,Z3813,(R Z7580 u89 89)⟩,⟨Z671,(R (R Z2105 u9 9) u33 33),(R Z6720 u89 89),(R (R Z7753 u98 98) u105 105)⟩,⟨Z1129,(R (R Z2651 u50 50) u51 51),(R Z6991 u89 89),Z1129⟩,⟨(R u32 Z1432 32),Z3375,(R (R Z7250 u98 98) u105 105),(R u32 Z1432 32)⟩⟩,⟨⟨Z385,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3875,(R (R Z7636 u89 89) u105 105)⟩,⟨Z774,(R u48 Z2261 48),Z6820,(R (R Z7826 u105 105) u118 118)⟩,⟨Z1180,Z2841,Z7049,Z1180⟩,⟨Z1508,Z3495,(R Z7427 u105 105),Z1508⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R u96 Z1603 96),Z3614,(R Z7492 u82 82)⟩,⟨(R u75 Z550 75),Z2009,(R (R Z6374 u82 82) u105 105),(R (R Z7693 u89 89) u98 98)⟩,⟨Z989,(R u48 Z2364 48),(R Z6868 u105 105),Z989⟩,⟨(R u96 Z1229 96),(R u123 (R u122 Z3081 122) 123),(R (R Z7132 u98 98) u118 118),(R u96 Z1229 96)⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R Z1737 u2 2) u33 33) u50 50),Z3668,(R (R Z7534 u82 82) u118 118)⟩,⟨Z618,(R u112 Z2058 112),(R (R Z6514 u89 89) u118 118),(R (R Z7717 u89 89) u105 105)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u48 Z2471 48),(R Z6964 u105 105),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u122 Z1352 122),(R u48 (R u32 Z3283 32) 48),(R Z7227 u89 89),(R u122 Z1352 122)⟩⟩,⟨⟨(R u3 Z318 3),Z1853,Z3820,(R Z7584 u89 89)⟩,⟨Z703,Z2145,(R Z6738 u98 98),(R (R Z7777 u105 105) u118 118)⟩,⟨(R (R Z1147 u82 82) u118 118),(R (R Z2757 u50 50) u53 53),(R Z7003 u116 116),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u96 Z1456 96),Z3395,(R Z7265 u105 105),(R u96 Z1456 96)⟩⟩,⟨⟨(R u65 Z437 65),Z1934,Z4884,(R Z7642 u89 89)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2285 112),(R Z6831 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1186,Z2876,(R (R Z7084 u82 82) u89 89),Z1186⟩,⟨(R u32 Z1531 32),Z3510,(R (R Z7437 u89 89) u105 105),(R u32 Z1531 32)⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),(R u32 Z1642 32),Z3632,(R (R Z7505 u82 82) u105 105)⟩,⟨(R u75 (R Z559 u67 67) 75),Z2016,(R Z6408 u89 89),(R (R Z7699 u89 89) u116 116)⟩,⟨Z1004,(R u112 Z2388 112),Z6892,Z1004⟩,⟨(R u96 Z1238 96),Z3134,(R (R Z7152 u105 105) u116 116),(R u96 Z1238 96)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z1786 u33 33) u51 51),Z3756,(R (R Z7548 u82 82) u105 105)⟩,⟨(R (R Z644 u5 5) u9 9),(R u112 Z2067 112),(R (R Z6542 u98 98) u105 105),(R (R Z7726 u89 89) u118 118)⟩,⟨Z1095,(R u112 Z2478 112),(R Z6975 u105 105),Z1095⟩,⟨(R u123 Z1395 123),(R u112 (R u96 Z3310 96) 112),(R Z7239 u89 89),(R u123 Z1395 123)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1870 u98 98) u116 116),Z3830,(R Z7605 u105 105)⟩,⟨Z719,(R u123 Z2223 123),(R Z6782 u89 89),(R Z7787 u118 118)⟩,⟨Z1161,(R (R Z2809 u51 51) u53 53),(R (R Z7016 u105 105) u116 116),Z1161⟩,⟨Z1484,Z3434,(R Z7277 u105 105),Z1484⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R Z1971 u98 98) u118 118),Z5378,(R Z7655 u118 118)⟩,⟨Z894,Z2304,(R Z6835 u89 89),Z894⟩,⟨Z1190,(R (R Z2892 u116 116) u118 118),(R Z7107 u89 89),Z1190⟩,⟨(R u96 Z1547 96),Z3519,(R Z7443 u89 89),(R u96 Z1547 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u96 Z1559 96),Z3553,(R Z7461 u105 105)⟩,⟨Z492,Z1989,Z5844,(R Z7669 u105 105)⟩,⟨(R u3 Z942 3),Z2315,(R Z6850 u116 116),(R u3 Z942 3)⟩,⟨Z1198,(R u123 Z3044 123),(R (R Z7121 u89 89) u105 105),Z1198⟩⟩,⟨⟨Z181,(R u96 Z1652 96),Z3641,(R (R (R Z7516 u82 82) u89 89) u116 116)⟩,⟨Z565,Z2022,(R Z6466 u105 105),(R (R Z7706 u89 89) u116 116)⟩,⟨(R (R Z1037 u82 82) u116 116),(R u112 Z2430 112),(R Z6935 u89 89),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u57 Z1261 57),(R (R Z3157 u117 117) u121 121),(R Z7191 u89 89),(R u57 Z1261 57)⟩⟩,⟨⟨(R Z294 u69 69),Z1818,Z3799,(R Z7573 u118 118)⟩,⟨(R Z668 u69 69),(R u57 Z2086 57),(R (R Z6634 u105 105) u118 118),(R (R (R Z7748 u98 98) u105 105) u116 116)⟩,⟨Z1105,(R u112 Z2487 112),(R (R Z6986 u89 89) u116 116),Z1105⟩,⟨(R u123 (R u75 Z1406 75) 123),Z3335,(R Z7244 u89 89),(R u123 (R u75 Z1406 75) 123)⟩⟩,⟨⟨Z378,Z1899,Z3866,(R (R Z7633 u89 89) u98 98)⟩,⟨(R u75 Z761 75),(R u123 (R u75 Z2235 75) 123),(R Z6811 u105 105),(R (R (R Z7818 u105 105) u116 116) u118 118)⟩,⟨Z1175,(R Z2838 u115 115),(R Z7046 u105 105),Z1175⟩,⟨Z1501,Z3489,(R Z7416 u105 105),Z1501⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R u32 Z1575 32),Z3564,(R Z7473 u105 105)⟩,⟨Z510,Z2004,(R Z6143 u105 105),(R (R (R Z7690 u89 89) u98 98) u105 105)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2341,(R (R Z6863 u105 105) u116 116),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1209 32),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z7127 u89 89),(R u32 Z1209 32)⟩⟩,⟨⟨Z186,(R (R Z1733 u33 33) u50 50),Z3663,(R (R (R Z7524 u82 82) u98 98) u105 105)⟩,⟨(R u75 Z599 75),(R u48 Z2038 48),(R Z6499 u89 89),(R (R (R Z7712 u89 89) u105 105) u116 116)⟩,⟨Z1042,(R u112 Z2435 112),(R (R Z6952 u82 82) u105 105),Z1042⟩,⟨Z1315,Z3211,(R Z7216 u89 89),Z1315⟩⟩,⟨⟨Z300,Z1834,Z3816,(R (R Z7581 u89 89) u105 105)⟩,⟨Z676,Z2136,(R Z6724 u105 105),(R Z7769 u105 105)⟩,⟨(R (R Z1143 u82 82) u118 118),(R (R Z2652 u50 50) u51 51),(R Z6992 u98 98),(R (R Z1143 u82 82) u118 118)⟩,⟨(R u96 Z1440 96),Z3378,(R Z7258 u105 105),(R u96 Z1440 96)⟩⟩,⟨⟨Z403,Z1924,Z3877,(R (R Z7637 u89 89) u116 116)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2273 112),(R Z6822 u105 105),(R Z7829 u105 105)⟩,⟨Z1181,Z2843,(R Z7071 u89 89),Z1181⟩,⟨Z1512,Z3496,(R (R Z7434 u89 89) u98 98),Z1512⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R u96 Z1604 96),Z3615,(R (R Z7494 u82 82) u105 105)⟩,⟨(R u75 Z551 75),Z2010,(R Z6405 u89 89),(R (R Z7696 u89 89) u98 98)⟩,⟨Z992,(R u112 Z2376 112),Z6884,Z992⟩,⟨(R u96 Z1232 96),(R u123 (R u122 Z3082 122) 123),Z7137,(R u96 Z1232 96)⟩⟩,⟨⟨(R Z191 u67 67),Z1765,Z3670,(R (R Z7539 u82 82) u105 105)⟩,⟨(R (R Z639 u5 5) u9 9),(R u112 Z2061 112),(R Z6517 u89 89),(R (R (R Z7718 u89 89) u116 116) u118 118)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u112 Z2472 112),(R Z6966 u118 118),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1354 u82 82) u89 89),(R u48 (R u32 Z3284 32) 48),Z7229,(R (R Z1354 u82 82) u89 89)⟩⟩,⟨⟨Z336,(R (R Z1865 u98 98) u116 116),Z3823,(R Z7587 u89 89)⟩,⟨Z704,Z2151,(R Z6741 u105 105),(R Z7778 u105 105)⟩,⟨Z1148,(R (R Z2759 u50 50) u53 53),(R Z7004 u118 118),Z1148⟩,⟨Z1466,Z3418,(R (R Z7272 u105 105) u116 116),Z1466⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z1943,Z5037,(R Z7643 u98 98)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2286 112),(R (R Z6832 u89 89) u105 105),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1187,(R (R Z2887 u116 116) u118 118),(R (R Z7088 u82 82) u105 105),Z1187⟩,⟨(R u32 Z1534 32),Z3514,(R (R Z7438 u89 89) u116 116),(R u32 Z1534 32)⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),(R u96 Z1645 96),Z3633,(R (R (R Z7512 u82 82) u89 89) u98 98)⟩,⟨(R u75 (R Z560 u67 67) 75),Z2018,(R Z6421 u105 105),(R (R Z7700 u89 89) u118 118)⟩,⟨Z1005,(R u112 Z2389 112),(R Z6894 u105 105),Z1005⟩,⟨(R u96 Z1242 96),Z3147,(R (R Z7153 u105 105) u118 118),(R u96 Z1242 96)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1796,Z3759,(R (R Z7551 u82 82) u105 105)⟩,⟨Z651,(R u112 Z2070 112),(R Z6574 u105 105),(R Z7729 u89 89)⟩,⟨Z1096,(R u112 Z2480 112),(R (R Z6982 u89 89) u98 98),Z1096⟩,⟨(R u123 (R u75 Z1396 75) 123),Z3318,(R Z7240 u89 89),(R u123 (R u75 Z1396 75) 123)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1871,Z3832,(R (R Z7612 u105 105) u116 116)⟩,⟨Z720,(R u75 Z2224 75),(R Z6786 u105 105),(R (R Z7797 u105 105) u116 116)⟩,⟨Z1162,(R (R Z2810 u51 51) u53 53),(R (R Z7017 u105 105) u118 118),Z1162⟩,⟨Z1485,Z3445,(R (R Z7400 u82 82) u89 89),Z1485⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R (R Z1973 u98 98) u118 118),Z5429,Z7659⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2310,(R Z6838 u89 89),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1191,(R u57 (R u49 Z2910 49) 57),(R Z7111 u105 105),Z1191⟩,⟨(R u96 Z1548 96),Z3521,(R (R Z7446 u98 98) u105 105),(R u96 Z1548 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u96 Z1560 96),Z3559,(R (R Z7468 u105 105) u116 116)⟩,⟨Z506,Z1990,(R Z6126 u89 89),(R Z7672 u105 105)⟩,⟨(R u3 Z953 3),Z2329,(R Z6851 u118 118),(R u3 Z953 3)⟩,⟨Z1199,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R (R Z7122 u89 89) u116 116),Z1199⟩⟩,⟨⟨Z182,(R u96 Z1655 96),Z3644,(R (R (R Z7517 u82 82) u89 89) u118 118)⟩,⟨(R Z590 u11 11),Z2024,(R (R Z6494 u89 89) u98 98),(R (R Z7707 u89 89) u118 118)⟩,⟨(R (R Z1038 u82 82) u116 116),(R u112 Z2431 112),(R Z6939 u105 105),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u57 Z1267 57),Z3158,(R Z7195 u105 105),(R u57 Z1267 57)⟩⟩,⟨⟨(R Z295 u69 69),Z1821,Z3800,(R (R Z7578 u89 89) u98 98)⟩,⟨(R Z669 u69 69),(R u57 Z2089 57),(R (R Z6635 u105 105) u118 118),(R (R (R Z7749 u98 98) u105 105) u118 118)⟩,⟨Z1114,Z2647,(R (R Z6987 u89 89) u118 118),Z1114⟩,⟨(R u32 Z1424 32),Z3339,(R Z7247 u89 89),(R u32 Z1424 32)⟩⟩,⟨⟨Z380,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3868,(R Z7634 u89 89)⟩,⟨Z764,Z2242,(R Z6812 u116 116),(R (R Z7822 u105 105) u116 116)⟩,⟨Z1177,(R (R Z2839 u115 115) u117 117),(R Z7047 u116 116),Z1177⟩,⟨Z1502,Z3491,(R Z7423 u89 89),Z1502⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R u32 Z1578 32),Z3589,(R Z7489 u82 82)⟩,⟨(R u75 Z539 75),Z2006,(R Z6322 u105 105),(R (R (R Z7691 u89 89) u98 98) u116 116)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z2342 u105 105),(R (R Z6864 u105 105) u118 118),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1218 32),Z3052,(R Z7129 u98 98),(R u32 Z1218 32)⟩⟩,⟨⟨Z187,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3665,(R Z7531 u82 82)⟩,⟨(R u75 Z600 75),(R u48 Z2047 48),(R Z6500 u89 89),(R (R (R Z7713 u89 89) u105 105) u118 118)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u112 Z2436 112),Z6959,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1324,(R u123 Z3248 123),(R Z7220 u105 105),Z1324⟩⟩,⟨⟨(R u3 Z306 3),Z1843,Z3817,(R (R Z7582 u89 89) u116 116)⟩,⟨Z680,Z2138,Z6733,Z7775⟩,⟨(R (R Z1144 u82 82) u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z6994 u98 98) u105 105),(R (R Z1144 u82 82) u118 118)⟩,⟨(R u96 Z1444 96),Z3380,(R Z7259 u116 116),(R u96 Z1444 96)⟩⟩,⟨⟨Z405,Z1930,Z3878,(R (R Z7638 u89 89) u118 118)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2275 112),(R (R Z6829 u89 89) u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1184,Z2844,(R Z7072 u98 98),Z1184⟩,⟨(R u32 Z1520 32),Z3500,(R Z7435 u89 89),(R u32 Z1520 32)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R u96 Z1606 96),Z3616,(R (R Z7501 u82 82) u89 89)⟩,⟨(R u75 Z554 75),Z2014,(R Z6406 u89 89),(R Z7697 u89 89)⟩,⟨Z993,(R u112 Z2378 112),(R Z6890 u89 89),Z993⟩,⟨(R u96 Z1235 96),Z3105,(R Z7138 u105 105),(R u96 Z1235 96)⟩⟩,⟨⟨Z247,(R u3 Z1772 3),Z3697,(R (R (R Z7546 u82 82) u105 105) u116 116)⟩,⟨(R (R Z640 u5 5) u9 9),(R u112 Z2064 112),(R Z6518 u89 89),(R (R Z7722 u89 89) u116 116)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u112 Z2473 112),(R Z6971 u89 89),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1360,(R u112 (R u96 Z3300 96) 112),(R Z7231 u105 105),Z1360⟩⟩,⟨⟨Z346,(R (R Z1867 u98 98) u116 116),Z3824,(R (R Z7590 u98 98) u105 105)⟩,⟨Z715,Z2189,(R Z6753 u89 89),(R Z7781 u105 105)⟩,⟨Z1151,Z2787,Z7005,Z1151⟩,⟨Z1480,Z3420,(R (R Z7273 u105 105) u118 118),Z1480⟩⟩,⟨⟨Z459,Z1954,Z5088,(R (R Z7645 u98 98) u105 105)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2295,(R (R Z6833 u89 89) u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1188,(R (R Z2888 u116 116) u118 118),(R Z7096 u89 89),Z1188⟩,⟨(R u32 Z1535 32),Z3515,(R (R Z7439 u89 89) u118 118),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨Z160,(R u96 Z1648 96),Z3635,(R (R Z7513 u82 82) u89 89)⟩,⟨(R u75 (R Z562 u67 67) 75),Z2019,(R Z6422 u105 105),(R Z7701 u89 89)⟩,⟨Z1014,(R u112 Z2390 112),(R Z6895 u116 116),Z1014⟩,⟨(R u96 Z1244 96),(R (R Z3152 u117 117) u121 121),(R Z7154 u105 105),(R u96 Z1244 96)⟩⟩,⟨⟨Z286,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3763,(R Z7567 u89 89)⟩,⟨Z657,(R u112 Z2071 112),(R Z6576 u105 105),(R (R Z7734 u98 98) u105 105)⟩,⟨Z1100,(R u112 Z2481 112),(R Z6983 u89 89),Z1100⟩,⟨(R u75 Z1403 75),Z3322,(R (R Z7241 u89 89) u105 105),(R u75 Z1403 75)⟩⟩,⟨⟨(R Z351 u67 67),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3854,(R (R Z7613 u105 105) u118 118)⟩,⟨Z721,(R u123 (R u75 Z2225 75) 123),(R (R Z6795 u82 82) u89 89),(R (R Z7798 u105 105) u118 118)⟩,⟨Z1164,(R (R Z2834 u115 115) u117 117),(R Z7021 u105 105),Z1164⟩,⟨Z1486,Z3447,(R Z7402 u82 82),Z1486⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z1975 u98 98) u118 118),Z5477,(R Z7660 u105 105)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2312,(R Z6839 u98 98),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1192,(R u57 (R u49 Z2911 49) 57),(R (R Z7118 u89 89) u98 98),Z1192⟩,⟨(R u96 Z1549 96),Z3524,Z7453,(R u96 Z1549 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15098 ok15098)
