import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s18882 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9298113871936450363438) (lf 22541666230281) (lf 22541666230281)) (node (lf 8389107771) (lf 15570108430) (lf 8389107771) (lf 8389107771)) (lf 1876165) (lf 3162443)) (node (node (lf 1269787) (lf 8855401042256591503444) (lf 1269787) (lf 1269787)) (node (lf 179226167279687) (lf 107763548586026) (lf 179226167279687) (lf 179226167279687)) (lf 7986913395) (lf 3506559)) (node (node (lf 57727112241161) (lf 90170758414372) (lf 57727112241161) (lf 57727112241161)) (lf 14027448525) (lf 68727732002907) (lf 6346391615862070296604)) (node (node (lf 3691421747) (lf 11006148616) (lf 3691421747) (lf 3691421747)) (lf 8389369947) (lf 3293453) (lf 9371873817837565493278))) (node (node (node (lf 112711552868493) (lf 9297996782744185028662) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341807) (lf 127553684439066) (lf 4228341807) (lf 4228341807)) (lf 1621361843598065704) (lf 3539291)) (node (node (lf 119857371906203) (lf 9372081032898448162936) (lf 119857371906203) (lf 119857371906203)) (node (lf 1044953874766045380) (lf 137447141326898) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 13724936103172250681396) (lf 6862945479326081286160)) (node (node (lf 102816082665643) (lf 141302814277670) (lf 102816082665643) (lf 102816082665643)) (lf 16443449557) (lf 1144052860663513274) (lf 9297978754052024352796)) (node (node (lf 16443154597) (lf 909804095508955148) (lf 16443154597) (lf 16443154597)) (lf 6376087639) (lf 3490077) (lf 8043564134837543878696))) (node (node (node (lf 9346855575561) (lf 7600977394952135344186) (lf 9346855575561) (lf 9346855575561)) (node (lf 499769) (lf 137449960325156) (lf 499769) (lf 499769)) (lf 16980517037) (lf 3211625)) (node (node (lf 14966579355) (lf 141303619682312) (lf 14966579355) (lf 14966579355)) (node (lf 51132458639373) (lf 9224281871739832057924) (lf 51132458639373) (lf 51132458639373)) (lf 66528440148023) (lf 7600977371862391160848)) (node (node (lf 11611234445) (lf 141300398080068) (lf 11611234445) (lf 11611234445)) (lf 5973385289) (lf 14093889002893308837950) (lf 8855401011470265925660)) (node (node (lf 8120639541) (lf 1125976880844259340) (lf 8120639541) (lf 8120639541)) (lf 17114587295) (lf 3244331) (lf 8855337967672552390696))) (node (node (node (lf 14228553880) (lf 9150548940839411433544) (lf 14228553880) (lf 14228553880)) (node (lf 2105529) (lf 1126007667169984550) (lf 2105529) (lf 2105529)) (lf 17114652847) (lf 3424633)) (node (node (lf 160532187676709) (lf 17247551502) (lf 160532187676709) (lf 160532187676709)) (node (lf 52232104534087) (lf 134155988795496) (lf 52232104534087) (lf 52232104534087)) (lf 66528440295481) (lf 7600959361861928157208)) (node (node (lf 104465417232554) (lf 15570575464) (lf 104465417232554) (lf 104465417232554)) (lf 67626206978123) (lf 2105593) (lf 8043564129339985739806)) (node (node (lf 32439015923739) (lf 311310) (lf 32439015923739) (lf 32439015923739)) (lf 2105561) (lf 3440961) (lf 9372080988917983051816)))) (node (node (node (node (lf 1188972293469110281) (lf 9371909855430677545006) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 8389107741) (lf 90170288537626) (lf 8389107741) (lf 8389107741)) (lf 15369543845) (lf 3342667)) (node (node (lf 3959660571) (lf 9372026969911710318676) (lf 3959660571) (lf 3959660571)) (node (lf 48933166964805) (lf 111062083518506) (lf 48933166964805) (lf 48933166964805)) (lf 7986896947) (lf 7379382255796850196496)) (node (node (lf 101166882300068) (lf 11006910500) (lf 101166882300068) (lf 101166882300068)) (lf 16174948557) (lf 69827243630651) (lf 8043492070646436053020)) (node (node (lf 3959873587) (lf 137447141064712) (lf 3959873587) (lf 3959873587)) (lf 6241755165) (lf 3293455) (lf 9298122870339612098590))) (node (node (node (lf 112161729937549) (lf 7822347328837284118582) (lf 112161729937549) (lf 112161729937549)) (node (lf 4228309023) (lf 90163309232164) (lf 4228309023) (lf 4228309023)) (lf 136904835670185) (lf 3440993)) (node (node (lf 1286173) (lf 141303753916449) (lf 1286173) (lf 1286173)) (node (lf 1486246156383649867) (lf 15570108466) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 139104933028021) (lf 8043537100045640073232)) (node (node (lf 12483674283) (lf 909820594022334506) (lf 12483674283) (lf 12483674283)) (lf 1761367) (lf 2072701) (lf 7600959364060951412764)) (node (node (lf 34638307680295) (lf 76969169698828) (lf 34638307680295) (lf 34638307680295)) (lf 8523604055) (lf 3522847) (lf 7379517376979811090472))) (node (node (node (lf 96767761850508) (lf 9298140900131284402234) (lf 96767761850508) (lf 96767761850508)) (node (lf 96718788214909369626001440) (lf 11408850982) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16980222125) (lf 3285391)) (node (node (lf 270365) (lf 765700456734605324) (lf 270365) (lf 270365)) (node (lf 114912724082829) (lf 137452107808836) (lf 114912724082829) (lf 114912724082829)) (lf 140204444672215) (lf 9371900831738748370960)) (node (node (lf 103915460010125) (lf 1157559257807093828) (lf 103915460010125) (lf 103915460010125)) (lf 5973286937) (lf 17114816735) (lf 9371927859933582409756)) (node (node (lf 12416639145) (lf 9395814412) (lf 12416639145) (lf 12416639145)) (lf 761945) (lf 3506477) (lf 8855364989270316662824))) (node (node (node (lf 1499289) (lf 9372081006510169096264) (lf 1499289) (lf 1499289)) (node (lf 9445588753034933305504) (lf 13556596774) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139654084739246) (lf 3244411)) (node (node (lf 125355869667493) (lf 2105358) (lf 125355869667493) (lf 125355869667493)) (node (lf 14966972619) (lf 137455329034356) (lf 14966972619) (lf 14966972619)) (lf 113643749955257345633878072) (lf 9298059816646293913624)) (node (node (lf 3288702993) (lf 17249026170) (lf 3288702993) (lf 3288702993)) (lf 12765696389844770185242) (lf 3350935) (lf 8043618172535514284062)) (node (node (lf 138001394393259) (lf 1044928579017981966) (lf 138001394393259) (lf 138001394393259)) (lf 9445732885817342951584) (lf 3547567) (lf 9150404811357684154414)))) (node (node (node (node (lf 24740957921293) (lf 9372080992216517935150) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685058221) (lf 765696603746287642) (lf 12685058221) (lf 12685058221)) (lf 1908841) (lf 3391829)) (node (node (lf 6107160603) (lf 9298239994716249522262) (lf 6107160603) (lf 6107160603)) (node (lf 57729259970569) (lf 137450362978346) (lf 57729259970569) (lf 57729259970569)) (lf 16846348531) (lf 6198808649475800924176)) (node (node (lf 127555698294953) (lf 141298653020198) (lf 127555698294953) (lf 127555698294953)) (lf 16174948497) (lf 140204713140467) (lf 7600815248872875294748)) (node (node (lf 1482805) (lf 137447141163016) (lf 1482805) (lf 1482805)) (lf 16980353243) (lf 3375385) (lf 9298140884738121613342))) (node (node (node (lf 43432789811215) (lf 9298140897932261146678) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325111) (lf 11006263332) (lf 12819325111) (lf 12819325111)) (lf 9150666052579047833768) (lf 3539297)) (node (node (lf 10537361549) (lf 93469293232136) (lf 10537361549) (lf 10537361549)) (node (lf 13826097355) (lf 1126027458379579442) (lf 13826097355) (lf 13826097355)) (lf 9298276040563618513076) (lf 7527055287578597376016)) (node (node (lf 11068316686594672508940) (lf 17248370730) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 16577667287) (lf 14020102025498824769596) (lf 9298059818845317169180)) (node (node (lf 16577454263) (lf 1125976880844161036) (lf 16577454263) (lf 16577454263)) (lf 8523603999) (lf 3326245) (lf 9371765736944066543656))) (node (node (node (lf 417819) (lf 9372080998813587701818) (lf 417819) (lf 417819)) (node (lf 1564833) (lf 4698030118) (lf 1564833) (lf 1564833)) (lf 138554572898476) (lf 3457393)) (node (node (lf 1319069) (lf 17248124940) (lf 1319069) (lf 1319069)) (node (lf 121509793849485) (lf 16375513158) (lf 121509793849485) (lf 121509793849485)) (lf 9372063017957968363734) (lf 7822122132363240767512)) (node (node (lf 6936768500368374268044) (lf 141302814277702) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16711885015) (lf 9445881521099733975230) (lf 6420223629252828135454)) (node (node (lf 16711622837) (lf 134149814779916) (lf 16711622837) (lf 16711622837)) (lf 1827025) (lf 3473717) (lf 9371900844932887904296))) (node (node (node (lf 117659959279768) (lf 9372062994310682837068) (lf 117659959279768) (lf 117659959279768)) (node (lf 178126521434181) (lf 16778215462) (lf 178126521434181) (lf 178126521434181)) (lf 1974385) (lf 3441021)) (node (node (lf 161631296618535) (lf 88521021374490) (lf 161631296618535) (lf 161631296618535)) (lf 7583965263) (lf 136905641238713) (lf 7896161310237346398232)) (node (node (lf 11879702701) (lf 1157562559697469558) (lf 11879702701) (lf 11879702701)) (lf 122610245001371) (lf 3514795) (lf 8043681222930297585694)) (node (node (lf 138001528610971) (lf 137447141163022) (lf 138001528610971) (lf 138001528610971)) (lf 1990885) (lf 3293509) (lf 7600959373956556062766)))) (node (node (node (node (lf 1207006483456327693) (lf 9371900851529957670964) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16980091053) (lf 107762474844186) (lf 16980091053) (lf 16980091053)) (lf 66527500509225) (lf 3359063)) (node (node (lf 120407194837147) (lf 9372081016405773746266) (lf 120407194837147) (lf 120407194837147)) (node (lf 118761216090308) (lf 1044942872669356082) (lf 118761216090308) (lf 118761216090308)) (lf 68727597867093) (lf 7379409277394614468624)) (node (node (lf 1342104577880981547) (lf 311329) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1531274456747122756) (lf 139105067032763) (lf 9371702679952213475356)) (node (node (lf 12416622757) (lf 15570108424) (lf 12416622757) (lf 12416622757)) (lf 14832803997) (lf 3490073) (lf 9372062969021915398174))) (node (node (node (lf 1216014782356914191) (lf 9372062982216054931510) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12819226783) (lf 111061680865316) (lf 12819226783) (lf 12819226783)) (lf 7181262891) (lf 3260771)) (node (node (lf 10551960982613844549658) (lf 17247551496) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 44535388921925) (lf 909834881834991684) (lf 44535388921925) (lf 44535388921925)) (lf 9298276040562678857908) (lf 7822320286348798918672)) (node (node (lf 103915460059301) (lf 2105394) (lf 103915460059301) (lf 103915460059301)) (lf 5973401685) (lf 9445872513900345000124) (lf 8855364982673246896156)) (node (node (lf 3825655849) (lf 882782497342373900) (lf 3825655849) (lf 3825655849)) (lf 14967070879) (lf 3309863) (lf 9150422822457658785832))) (node (node (node (lf 14295670941) (lf 8855392028460266979400) (lf 14295670941) (lf 14295670941)) (node (lf 1548449) (lf 137447141163046) (lf 1548449) (lf 1548449)) (lf 17114734799) (lf 3178869)) (node (node (lf 29140078370853) (lf 17247289358) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758931085) (lf 127556905664586) (lf 13758931085) (lf 13758931085)) (lf 9372063017957162926262) (lf 8043492068447412797464)) (node (node (lf 34637770743823) (lf 13557309514) (lf 34637770743823) (lf 34637770743823)) (lf 16711885001) (lf 1056889) (lf 9297915704756752678942)) (node (node (lf 1531963) (lf 11006148622) (lf 1531963) (lf 1531963)) (lf 1810641) (lf 3522871) (lf 9371909852132142661672))) (node (node (node (lf 10330573028833030774792) (lf 9371909873022863589454) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 125358554284229) (lf 909820588183666730) (lf 125358554284229) (lf 125358554284229)) (lf 1974505) (lf 3359103)) (node (node (lf 22542605918217) (lf 10335821850) (lf 22542605918217) (lf 22542605918217)) (lf 5436448785) (lf 2056315) (lf 8855401009271242670104)) (node (node (lf 11879686289) (lf 84665750994952) (lf 11879686289) (lf 11879686289)) (lf 999920078253801626) (lf 3293449) (lf 8043708244528061857822)) (node (node (lf 1126004373065261210) (lf 573454) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16443580645) (lf 3227975) (lf 7600977388355065577518))))) (node (node (node (node (node (lf 40133852274697) (lf 9371900848231422787630) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094074925) (lf 16375513102) (lf 4094074925) (lf 4094074925)) (lf 1876133) (lf 3195211)) (node (node (lf 2080612379) (lf 9371909876321398472788) (lf 2080612379) (lf 2080612379)) (node (lf 179226167328839) (lf 8560172049193664806954) (lf 179226167328839) (lf 179226167328839)) (lf 8255348851) (lf 3539327)) (node (node (lf 57727112224777) (lf 90170758578212) (lf 57727112224777) (lf 57727112224777)) (lf 14027448521) (lf 68727732002875) (lf 6420178592157042720796)) (node (node (lf 63225610018867) (lf 3355754504) (lf 63225610018867) (lf 63225610018867)) (lf 6241820749) (lf 3326221) (lf 8043735266125826129950))) (node (node (node (lf 112711552966797) (lf 8855337975369133785142) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341791) (lf 134150754304026) (lf 4228341791) (lf 4228341791)) (lf 136905372803303) (lf 3318163)) (node (node (lf 981886983952629915) (lf 88520082333708) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1663051) (lf 13556596786) (lf 1663051) (lf 1663051)) (lf 139104933028083) (lf 7379454313390888255504)) (node (node (lf 102266259734699) (lf 141303619682342) (lf 102266259734699) (lf 102266259734699)) (lf 14832804037) (lf 1144052860663316666) (lf 9371765730346996776988)) (node (node (lf 1098981675520925860) (lf 9395355660) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6376087631) (lf 3522845) (lf 8855220874082240544808))) (node (node (node (lf 82209907429036952849072140) (lf 8043699252721969889338) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 466993) (lf 93461844148262) (lf 466993) (lf 466993)) (lf 16174915757) (lf 3309929)) (node (node (lf 999903581619609754) (lf 88520081391628) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12249052440094493458500) (lf 127556503011396) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 65428660084791) (lf 9150512881256066826256)) (node (node (lf 97318390243469) (lf 13154656324) (lf 97318390243469) (lf 97318390243469)) (lf 8120901717) (lf 17114816759) (lf 8855419025868775440412)) (node (node (lf 3825541145) (lf 7453367388276404027404) (lf 3825541145) (lf 3825541145)) (lf 778333) (lf 3309867) (lf 9298059825442386935848))) (node (node (node (lf 14228553884) (lf 9298239987019668127816) (lf 14228553884) (lf 14228553884)) (node (lf 1450145) (lf 573478) (lf 1450145) (lf 1450145)) (lf 15503843503) (lf 3449251)) (node (node (lf 99517413531813) (lf 111061479538702) (lf 99517413531813) (lf 99517413531813)) (node (lf 43435743043599) (lf 135255500439656) (lf 43435743043599) (lf 43435743043599)) (lf 66528306077753) (lf 7822320290746845429784)) (node (node (lf 3288719405) (lf 17248878696) (lf 3288719405) (lf 3288719405)) (lf 67626341195851) (lf 2105585) (lf 8043591150937750011934)) (node (node (lf 67623924949035) (lf 882798990016725006) (lf 67623924949035) (lf 67623924949035)) (lf 1777825) (lf 3473729) (lf 9372062976718496792620)))) (node (node (node (node (lf 1188989886728896521) (lf 9150666020136072118318) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12685107381) (lf 765696601867206682) (lf 12685107381) (lf 12685107381)) (lf 1908967) (lf 3375437)) (node (node (lf 6107144219) (lf 9372062998708729348180) (lf 6107144219) (lf 6107144219)) (node (lf 57729259987013) (lf 127554758180906) (lf 57729259987013) (lf 57729259987013)) (lf 8255332403) (lf 7600743184681767469072)) (node (node (lf 1044936280432255140) (lf 1157559255659610148) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 14027432081) (lf 69827243499579) (lf 9297870667660967264284)) (node (node (lf 7717969971) (lf 93461844148232) (lf 7717969971) (lf 7717969971)) (lf 8389369885) (lf 3440913) (lf 9371909846634584522782))) (node (node (node (lf 112161730035853) (lf 9298086854736732602422) (lf 112161730035853) (lf 112161730035853)) (node (lf 8523341879) (lf 11006165028) (lf 8523341879) (lf 8523341879)) (lf 9150666052579048063176) (lf 3473761)) (node (node (lf 10478164998020239958042) (lf 88520081375240) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1486246157188956235) (lf 16375513138) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 136905641074869) (lf 9297915697060171284496)) (node (node (lf 1417261) (lf 11408850977) (lf 1417261) (lf 1417261)) (lf 65426915254343) (lf 14020102025499227619420) (lf 7822320292945868685340)) (node (node (lf 65424633258023) (lf 882782497342275596) (lf 65424633258023) (lf 65424633258023)) (lf 6376054815) (lf 3178789) (lf 8855256902879259574312))) (node (node (node (lf 936845490254913676) (lf 9371927876426256826426) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1564861) (lf 1044928579017981990) (lf 1564861) (lf 1564861)) (lf 138554573095116) (lf 3375473)) (node (node (lf 270361) (lf 88520081850380) (lf 270361) (lf 270361)) (node (lf 13758980293) (lf 13556596806) (lf 13758980293) (lf 13758980293)) (lf 140204444672183) (lf 9298239956233342550032)) (node (node (lf 12684992677) (lf 111061479538758) (lf 12684992677) (lf 12684992677)) (lf 8120901657) (lf 17114816703) (lf 9298239962830412316700)) (node (node (lf 16711622839) (lf 111060070252556) (lf 16711622839) (lf 16711622839)) (lf 729169) (lf 3522861) (lf 9298086847040151207976))) (node (node (node (lf 1761433) (lf 8043708269816829296716) (lf 1761433) (lf 1761433)) (node (lf 1613893) (lf 15570108454) (lf 1613893) (lf 1613893)) (lf 131956832059566) (lf 3375485)) (node (node (lf 125356406538405) (lf 141302814277646) (lf 125356406538405) (lf 125356406538405)) (node (lf 122059751022794) (lf 137455463252086) (lf 122059751022794) (lf 122059751022794)) (lf 136905775554793) (lf 9371846792941266337816)) (node (node (lf 7583703085) (lf 1099005863232700520) (lf 7583703085) (lf 7583703085)) (lf 121510733373595) (lf 3416479) (lf 9371783745845017919518)) (node (node (lf 138001394393243) (lf 107756703334414) (lf 138001394393243) (lf 138001394393243)) (lf 942187) (lf 3178821) (lf 8043618181331607306286)))) (node (node (node (node (lf 42333143965709) (lf 9371765743541136310324) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685058205) (lf 93468823470106) (lf 12685058205) (lf 12685058205)) (lf 66528037642313) (lf 3424597)) (node (node (lf 50031738740763) (lf 9372062999808240975958) (lf 50031738740763) (lf 50031738740763)) (node (lf 128107132035269) (lf 107756837699634) (lf 128107132035269) (lf 128107132035269)) (lf 137455464251635) (lf 6420169578360718196752)) (node (node (lf 1044936280432255140) (lf 107762944606246) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 1744981) (lf 140204713140443) (lf 7822176177757792567324)) (node (node (lf 33538661834789) (lf 13153894408) (lf 33538661834789) (lf 33538661834789)) (lf 14832853149) (lf 3408153) (lf 9371927861033094037534))) (node (node (node (lf 43433863553039) (lf 9371927874227233570870) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819325103) (lf 1044925280483164196) (lf 12819325103) (lf 12819325103)) (lf 9150666052578913616040) (lf 3162467)) (node (node (lf 12684861581) (lf 10804936712) (lf 12684861581) (lf 12684861581)) (node (lf 14631403723) (lf 1108019656671526962) (lf 14631403723) (lf 14631403723)) (lf 9298276040563618382004) (lf 7600842263873569800208)) (node (node (lf 97318390292645) (lf 1044928582843695146) (lf 97318390292645) (lf 97318390292645)) (lf 16577716439) (lf 16980599029) (lf 9371846795140289593372)) (node (node (lf 135252682408119) (lf 7231889365801174908940) (lf 135252682408119) (lf 135252682408119)) (lf 14967070935) (lf 3162407) (lf 7379535391378320605224))) (node (node (node (lf 12147990681) (lf 7822347338732888768584) (lf 12147990681) (lf 12147990681)) (node (lf 2105535) (lf 111055640870950) (lf 2105535) (lf 2105535)) (lf 138553767592108) (lf 3482023)) (node (node (lf 1319065) (lf 1157552656979132428) (lf 1319065) (lf 1319065)) (node (lf 13758980237) (lf 16509747270) (lf 13758980237) (lf 13758980237)) (lf 9372063017957968363702) (lf 8043483061248158040088)) (node (node (lf 1433647) (lf 141303619682374) (lf 1433647) (lf 1433647)) (lf 14564368585) (lf 2105473) (lf 7379454321087469649950)) (node (node (lf 12416524441) (lf 135249326424076) (lf 12416524441) (lf 12416524441)) (lf 2105567) (lf 3506485) (lf 8855401018067335692328))) (node (node (node (lf 1253401) (lf 9372081008709192351820) (lf 1253401) (lf 1253401)) (node (lf 178126521466949) (lf 1126027458379579430) (lf 178126521466949) (lf 178126521466949)) (lf 1657395039200477232) (lf 3473789)) (node (node (lf 161631833489447) (lf 909815645750247450) (lf 161631833489447) (lf 161631833489447)) (lf 5436465169) (lf 9445854497302812229816) (lf 8855392002071987912728)) (node (node (lf 11879702697) (lf 9395339272) (lf 11879702697) (lf 11879702697)) (lf 138003676356763) (lf 3547567) (lf 8855337962174994251806)) (node (node (lf 138001260044443) (lf 909834881834975246) (lf 138001260044443) (lf 138001260044443)) (lf 1990887) (lf 3342661) (lf 7822320302841473335342)))) (node (node (node (node (lf 1207006484530069517) (lf 9372062981116543303732) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16980091037) (lf 10335338522) (lf 16980091037) (lf 16980091037)) (lf 1621361844068098120) (lf 3424599)) (node (node (lf 120409073885339) (lf 9298276037806919712880) (lf 120409073885339) (lf 120409073885339)) (node (lf 127557309112516) (lf 1126007667169984562) (lf 127557309112516) (lf 127557309112516)) (lf 68727597867061) (lf 7526983229984559317008)) (node (node (lf 1342130966160048171) (lf 1318950) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 1531287651155116117) (lf 140204578857147) (lf 7600842270470639566876)) (node (node (lf 16443187381) (lf 16375513096) (lf 16443187381) (lf 16443187381)) (lf 16980353229) (lf 3522841) (lf 9372080983420424912926))) (node (node (node (lf 1216014783430656015) (lf 9372080996614564446262) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 17114325167) (lf 127554355527716) (lf 17114325167) (lf 17114325167)) (lf 1630370142498668586) (lf 3309923)) (node (node (lf 86441664369572614550798350) (lf 111061479538696) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 51132458688581) (lf 13153910852) (lf 51132458688581) (lf 51132458688581)) (lf 2023543) (lf 7896107262643771342864)) (node (node (lf 95119232770189) (lf 141302814277682) (lf 95119232770189) (lf 95119232770189)) (lf 5973401673) (lf 2089087) (lf 9298086840443081441308)) (node (node (lf 3825655833) (lf 76970511974412) (lf 3825655833) (lf 3825655833)) (lf 14967038159) (lf 3326247) (lf 7527172394363048755240))) (node (node (node (lf 12080873624) (lf 9298113886230101524552) (lf 12080873624) (lf 12080873624)) (node (lf 2105533) (lf 107756837699622) (lf 2105533) (lf 2105533)) (lf 17114734767) (lf 3252619)) (node (node (lf 1315079681447624741) (lf 93469293232142) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8117504253868195217548) (lf 134153975529546) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9372058511608756486326) (lf 7379454317788934766616)) (node (node (lf 34637770711055) (lf 13557047370) (lf 34637770711055) (lf 34637770711055)) (lf 16711884953) (lf 1056881) (lf 6862963501421172195358)) (node (node (lf 67624059232307) (lf 3355754510) (lf 67624059232307) (lf 67624059232307)) (lf 2105565) (lf 3350935) (lf 9298239969427482083368))) (node (node (node (lf 1515673) (lf 9298239990318203011150) (lf 1515673) (lf 1515673)) (node (lf 125358554316997) (lf 11408916522) (lf 125358554316997) (lf 125358554316997)) (lf 1974481) (lf 3383707)) (node (node (lf 57727112241189) (lf 17248239642) (lf 57727112241189) (lf 57727112241189)) (lf 7583965257) (lf 69827377979499) (lf 9298239960631389061144)) (node (node (lf 16174686381) (lf 10334978056) (lf 16174686381) (lf 16174686381)) (lf 1126021967399051418) (lf 3326217) (lf 8855364983772758523934)) (node (node (lf 1126003273486385306) (lf 137447141326862) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 15638241477) (lf 3260743) (lf 8855364992568851546158))))) (node (node (node (node (node (lf 40134926016521) (lf 9150548926545760272430) (lf 40134926016521) (lf 40134926016521)) (node (lf 8389107765) (lf 16509747214) (lf 8389107765) (lf 8389107765)) (lf 16443547845) (lf 3244363)) (node (node (lf 32437673631771) (lf 9371927890719907987540) (lf 32437673631771) (lf 32437673631771)) (node (lf 1646665) (lf 11409080362) (lf 1646665) (lf 1646665)) (lf 7852679219) (lf 5756068777307456864272)) (node (node (lf 128104984289445) (lf 909817295487451172) (lf 128104984289445) (lf 128104984289445)) (lf 14027448465) (lf 68727731871803) (lf 6862900449926877265948)) (node (node (lf 3959857203) (lf 111055640772616) (lf 3959857203) (lf 3959857203)) (lf 8389369941) (lf 3211535) (lf 9371900839435329765406))) (node (node (node (lf 94568470151309) (lf 9150485880549023481910) (lf 94568470151309) (lf 94568470151309)) (node (lf 8523341883) (lf 135250265948186) (lf 8523341883) (lf 8523341883)) (lf 136904835915945) (lf 3375457)) (node (node (lf 119859250954395) (lf 93469293944874) (lf 119859250954395) (lf 119859250954395)) (node (lf 58829174317131) (lf 1044946171204288562) (lf 58829174317131) (lf 58829174317131)) (lf 139104664576213) (lf 7600815242275805528080)) (node (node (lf 11678351531) (lf 882798996258062378) (lf 11678351531) (lf 11678351531)) (lf 16443416773) (lf 1135045111048782010) (lf 8043618171436002656284)) (node (node (lf 1499191) (lf 84671790792716) (lf 1499191) (lf 1499191)) (lf 6376087583) (lf 3359007) (lf 9297942731852075089960))) (node (node (node (lf 82209907429036952849072136) (lf 9150512904345811009594) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1056825) (lf 882798990016725030) (lf 1056825) (lf 1056825)) (lf 16980418733) (lf 3342697)) (node (node (lf 1318945) (lf 88520081588236) (lf 1318945) (lf 1318945)) (node (lf 12249052440094493458444) (lf 134153572876356) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 69826975031351) (lf 9298086833846011674640)) (node (node (lf 11879686309) (lf 17248583748) (lf 11879686309) (lf 11879686309)) (lf 5973385241) (lf 140204578889951) (lf 9150566931048665137180)) (node (node (lf 8120639513) (lf 107761535320076) (lf 8120639513) (lf 8120639513)) (lf 778329) (lf 3326251) (lf 9371846801737359360040))) (node (node (node (lf 1302681) (lf 9372026963314640552008) (lf 1302681) (lf 1302681)) (node (lf 2105521) (lf 127550328717350) (lf 2105521) (lf 2105521)) (lf 17114456239) (lf 3187075)) (node (node (lf 125905692598437) (lf 1318926) (lf 125905692598437) (lf 125905692598437)) (node (lf 52232104534031) (lf 137454523727976) (lf 52232104534031) (lf 52232104534031)) (lf 66528305946681) (lf 7896107267041817853976)) (node (node (lf 3288719377) (lf 16509837430) (lf 3288719377) (lf 3288719377)) (lf 67626072629275) (lf 3219847) (lf 7822239229252087496734)) (node (node (lf 67623924883483) (lf 93463186325518) (lf 67623924883483) (lf 67623924883483)) (lf 2105553) (lf 3506497) (lf 7822239238048180518958)))) (node (node (node (node (lf 1188989886728962057) (lf 9298239972726016966702) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12685107373) (lf 10335076378) (lf 12685107373) (lf 12685107373)) (lf 16577798375) (lf 3457357)) (node (node (lf 50031738724379) (lf 9372081013107238862932) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 134151828045866) (lf 40136939708425) (lf 40136939708425)) (lf 16577896691) (lf 7895891089861657165840)) (node (node (lf 127555161366692) (lf 1157560355171254308) (lf 127555161366692) (lf 127555161366692)) (lf 16174948553) (lf 67627146502203) (lf 9371657643955939688476)) (node (node (lf 7718002739) (lf 11408850952) (lf 7718002739) (lf 7718002739)) (lf 14832853205) (lf 3457297) (lf 8855419026968287068190))) (node (node (node (lf 918828892453732493) (lf 9371873831031705026614) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228243487) (lf 93469494558756) (lf 4228243487) (lf 4228243487)) (lf 9150666052579048063144) (lf 3490145)) (node (node (lf 85837127663781805736280076) (lf 10804838408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1486246157188972619) (lf 16509747250) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 139104664461525) (lf 9371702673355143708688)) (node (node (lf 24741897609229) (lf 11409825834) (lf 24741897609229) (lf 24741897609229)) (lf 1540295950055702615) (lf 114852675792889672658288700) (lf 7896107269240841109532)) (node (node (lf 11437512784544570728498) (lf 76970511876108) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 8523604047) (lf 3195173) (lf 9150404808059149271080))) (node (node (node (lf 114361021759633) (lf 9150666026733141884986) (lf 114361021759633) (lf 114361021759633)) (node (lf 1564857) (lf 1107978974740693030) (lf 1564857) (lf 1564857)) (lf 138554573095084) (lf 3408241)) (node (node (lf 270353) (lf 141296639983628) (lf 270353) (lf 270353)) (node (lf 112713566560397) (lf 1044946171204288582) (lf 112713566560397) (lf 112713566560397)) (lf 136905775308983) (lf 9372062961325334003728)) (node (node (lf 11611185293) (lf 1318982) (lf 11611185293) (lf 11611185293)) (lf 14564384981) (lf 17114783967) (lf 9372062967922403770396)) (node (node (lf 12416622761) (lf 9224281840953506480140) (lf 12416622761) (lf 12416622761)) (lf 106390194915959185433296928) (lf 3195187) (lf 9371873823335123632168))) (node (node (node (lf 14429905049) (lf 9371900864724097204300) (lf 14429905049) (lf 14429905049)) (node (lf 46734412161093) (lf 16375513126) (lf 46734412161093) (lf 46734412161093)) (lf 139654084542638) (lf 3391869)) (node (node (lf 125356406571173) (lf 738678859909857306) (lf 125356406571173) (lf 125356406571173)) (node (lf 5436465229) (lf 9224480056511715786868) (lf 5436465229) (lf 5436465229)) (lf 136905775554777) (lf 7822347312344609701912)) (node (node (lf 7583703081) (lf 1157559260223012968) (lf 7583703081) (lf 7583703081)) (lf 138003542139035) (lf 3449251) (lf 7600959365160463040542)) (node (node (lf 105015911211163) (lf 111055640870926) (lf 105015911211163) (lf 105015911211163)) (lf 23757471850) (lf 3195205) (lf 9297996778346138517550)))) (node (node (node (node (lf 42334217707533) (lf 9371846808334429126708) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980091061) (lf 9224137733462011756570) (lf 16980091061) (lf 16980091061)) (lf 66528037642281) (lf 3490133)) (node (node (lf 6107389979) (lf 9372081014206750490710) (lf 6107389979) (lf 6107389979)) (node (lf 128107668906181) (lf 909834881834975282) (lf 128107668906181) (lf 128107668906181)) (lf 2007157) (lf 7379400270195359711248)) (node (node (lf 1400875) (lf 10805100582) (lf 1400875) (lf 1400875)) (lf 64327403610181) (lf 140204713140411) (lf 7895963154052764991516)) (node (node (lf 64324987412517) (lf 573448) (lf 64324987412517) (lf 64324987412517)) (lf 14832804045) (lf 3424537) (lf 9298239963929923944478))) (node (node (node (lf 43433863667727) (lf 9150666024534118629430) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819325087) (lf 107763145932836) (lf 12819325087) (lf 12819325087)) (lf 8255266891) (lf 3195235)) (node (node (lf 8117414157133615939724) (lf 141300398063624) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14631420107) (lf 1126034055449444402) (lf 14631420107) (lf 14631420107)) (lf 9150688575524852891828) (lf 9371765723749927010320)) (node (node (lf 97318390292621) (lf 1107978977626996778) (lf 97318390292621) (lf 97318390292621)) (lf 135254830153943) (lf 139105067245757) (lf 7600977378459460927516)) (node (node (lf 1515577) (lf 765688907164893196) (lf 1515577) (lf 1515577)) (lf 14967070927) (lf 3211559) (lf 7600896320263237877800))) (node (node (node (lf 14295474329) (lf 8855365006862502707272) (lf 14295474329) (lf 14295474329)) (node (lf 1548473) (lf 409638) (lf 1548473) (lf 1548473)) (lf 17114734823) (lf 3506545)) (node (node (lf 1319057) (lf 88521021014030) (lf 1319057) (lf 1319057)) (node (lf 14027432133) (lf 16778215494) (lf 14027432133) (lf 14027432133)) (lf 9372063017957968232630) (lf 6420178589958019465240)) (node (node (lf 26941189316623) (lf 141303753916486) (lf 26941189316623) (lf 26941189316623)) (lf 16711885013) (lf 1056895) (lf 7822176178857304195102)) (node (node (lf 16711622825) (lf 137448349712396) (lf 16711622825) (lf 16711622825)) (lf 1826977) (lf 3359031) (lf 9150548923247225389096))) (node (node (node (lf 1261056277933719577) (lf 8855392031758801862734) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 117111747322053) (lf 882798990016790570) (lf 117111747322053) (lf 117111747322053)) (lf 13577380161131920359472) (lf 3506557)) (node (node (lf 161631833538599) (lf 10335035418) (lf 161631833538599) (lf 161631833538599)) (lf 5436448841) (lf 9445854497302006923448) (lf 9298113859841822457880)) (node (node (lf 11879702673) (lf 3355557896) (lf 11879702673) (lf 11879702673)) (lf 138003407790235) (lf 3178761) (lf 7600977379558972555294)) (node (node (lf 855787295844155546) (lf 13153894414) (lf 855787295844155546) (lf 855787295844155546)) (lf 16242229476) (lf 3162439) (lf 8855337970971087274030)))) (node (node (node (node (lf 1207006484530167821) (lf 7379535399074901999670) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1564735) (lf 1125984577425817626) (lf 1564735) (lf 1564735)) (lf 1621361844068098088) (lf 3490135)) (node (node (lf 120409073901723) (lf 9372063014101892137072) (lf 120409073901723) (lf 120409073901723)) (node (lf 127557845983428) (lf 573490) (lf 127557845983428) (lf 127557845983428)) (lf 66528305913909) (lf 7600770206279531741200)) (node (node (lf 1342130966965354539) (lf 1056806) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 12544308438262711230532) (lf 140204578660539) (lf 7822203199355556839452)) (node (node (lf 12685058213) (lf 16509747208) (lf 12685058213) (lf 12685058213)) (lf 14832738461) (lf 3375389) (lf 7379472340983537303592))) (node (node (node (lf 1216014783430770703) (lf 8855337977568157040698) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 17114325151) (lf 134151425392676) (lf 17114325151) (lf 17114325151)) (lf 16175112397) (lf 3342691)) (node (node (lf 10551960982613844549646) (lf 1318920) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 42336231399437) (lf 111063828348996) (lf 42336231399437) (lf 42336231399437)) (lf 69827109511255) (lf 8855337954478412857360)) (node (node (lf 11611234469) (lf 141303753916466) (lf 11611234469) (lf 11611234469)) (lf 8120901719) (lf 115457138711704186634616894) (lf 8855392004271011168284)) (node (node (lf 8120639543) (lf 909804095509250060) (lf 8120639543) (lf 8120639543)) (lf 17114587343) (lf 3162411) (lf 7600959370658021179432))) (node (node (node (lf 14228357272) (lf 9371900862525073948744) (lf 14228357272) (lf 14228357272)) (node (lf 1515697) (lf 13153894438) (lf 1515697) (lf 1515697)) (lf 16174932143) (lf 3277175)) (node (node (lf 160531650773029) (lf 10804936718) (lf 160531650773029) (lf 160531650773029)) (node (lf 1695823) (lf 135253487173706) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 7600842268271616311320)) (node (node (lf 11879702699) (lf 17248632906) (lf 11879702699) (lf 11879702699)) (lf 9150562459341049888920) (lf 2105599) (lf 8043555122140730982430)) (node (node (lf 34638576050203) (lf 107756703236110) (lf 34638576050203) (lf 34638576050203)) (lf 1810593) (lf 3375425) (lf 9372026945722454507560))) (node (node (node (lf 1777817) (lf 9372062995410194464846) (lf 1777817) (lf 1777817)) (node (lf 47834058006599) (lf 1125993373518676010) (lf 47834058006599) (lf 47834058006599)) (lf 1974449) (lf 3408255)) (node (node (lf 57727649128487) (lf 90170758316068) (lf 57727649128487) (lf 57727649128487)) (lf 5436416017) (lf 69827377979483) (lf 9372026936926361485336)) (node (node (lf 11879653521) (lf 90163309215752) (lf 11879653521) (lf 11879653521)) (lf 6241869909) (lf 3178765) (lf 9150512888952648220702)) (node (node (lf 1126004372998013082) (lf 13556596750) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15638241445) (lf 3293511) (lf 9298086850338686091310))))) (node (node (node (node (node (lf 40134926082057) (lf 9298122879135705120814) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009373) (lf 16778215438) (lf 4094009373) (lf 4094009373)) (lf 16443547813) (lf 3293515)) (node (node (lf 50029859676187) (lf 9298239993616737894484) (lf 50029859676187) (lf 50029859676187)) (node (lf 44535120453701) (lf 1044928579018211370) (lf 44535120453701) (lf 44535120453701)) (lf 8255365235) (lf 6420151563962208682000)) (node (node (lf 128105521160357) (lf 11006148641) (lf 128105521160357) (lf 128105521160357)) (lf 14027432137) (lf 69827243630683) (lf 7600770212876601507868)) (node (node (lf 7717953587) (lf 311304) (lf 7717953587) (lf 7717953587)) (lf 6241820701) (lf 3244303) (lf 8043744273325080887326))) (node (node (node (lf 112160656195725) (lf 9371846809433940754486) (lf 112160656195725) (lf 112160656195725)) (node (lf 4228309039) (lf 137449289236506) (lf 4228309039) (lf 4228309039)) (lf 132506789159081) (lf 3408225)) (node (node (lf 119859250970779) (lf 141303619682337) (lf 119859250970779) (lf 119859250970779)) (node (lf 1486237360290627659) (lf 1126010965704917042) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 139104933028053) (lf 7895963147455695224848)) (node (node (lf 12483657899) (lf 93469293461546) (lf 12483657899) (lf 12483657899)) (lf 1098999269854716100) (lf 1144052310303523002) (lf 9371783744745506291740)) (node (node (lf 31339772796967) (lf 90169349013516) (lf 31339772796967) (lf 31339772796967)) (lf 6376054863) (lf 3490079) (lf 9371729708147047514152))) (node (node (node (lf 82209907429036952849055752) (lf 9150566947541339553850) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1056817) (lf 93463186325542) (lf 1056817) (lf 1056817)) (lf 15369609389) (lf 3359083)) (node (node (lf 270367) (lf 141296639721484) (lf 270367) (lf 270367)) (node (lf 14027432139) (lf 135253084520516) (lf 14027432139) (lf 14027432139)) (lf 13798732086666477846582) (lf 8855391997673941401616)) (node (node (lf 11879686285) (lf 1157552660737228868) (lf 11879686285) (lf 11879686285)) (lf 8120901705) (lf 140204578889919) (lf 9298140883638609985564)) (node (node (lf 12416639157) (lf 909804095509413900) (lf 12416639157) (lf 12416639157)) (lf 778321) (lf 3391789) (lf 7822347321140702724136))) (node (node (node (lf 14429708441) (lf 9372062992111659581512) (lf 14429708441) (lf 14429708441)) (node (lf 2105505) (lf 137447141326886) (lf 2105505) (lf 2105505)) (lf 139654084739278) (lf 3219847)) (node (node (lf 125906229502117) (lf 1056782) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027448523) (lf 135256305746036) (lf 14027448523) (lf 14027448523)) (lf 113643749955258445950943288) (lf 8855337958876459368472)) (node (node (lf 7583703087) (lf 17248993398) (lf 7583703087) (lf 7583703087)) (lf 12765570287955624935450) (lf 3318163) (lf 8043600158137004769310)) (node (node (lf 103916399583387) (lf 11408850958) (lf 103916399583387) (lf 103916399583387)) (lf 1712289) (lf 3522881) (lf 7896026214343152943150)))) (node (node (node (node (lf 1155085) (lf 9372062977818008420398) (lf 1155085) (lf 1155085)) (node (lf 16980091067) (lf 7231889373497756303386) (lf 16980091067) (lf 16980091067)) (lf 2023655) (lf 3490125)) (node (node (lf 3959676955) (lf 9150666042126304673878) (lf 3959676955) (lf 3959676955)) (node (lf 57729259986953) (lf 135251339690026) (lf 57729259986953) (lf 57729259986953)) (lf 16846332147) (lf 9297843639466133225488)) (node (node (lf 127555698237604) (lf 93469293232166) (lf 127555698237604) (lf 127555698237604)) (lf 14027399313) (lf 114248065300118170422165562) (lf 7379454319987958022172)) (node (node (lf 11289920815357227335731) (lf 409608) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 14832853197) (lf 3490065) (lf 9150566932148176764958))) (node (node (node (lf 25840603766799) (lf 9371900852629469298742) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341871) (lf 909817289648783396) (lf 8523341871) (lf 8523341871)) (lf 8855486620552901755048) (lf 3514795)) (node (node (lf 10478164998020239958028) (lf 17247289352) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 120410416455883) (lf 16778215474) (lf 120410416455883) (lf 120410416455883)) (lf 9298276040563618513108) (lf 7379481334988652527632)) (node (node (lf 33538124898317) (lf 11409563690) (lf 33538124898317) (lf 33538124898317)) (lf 12618104422856315822150) (lf 14020102025499227422780) (lf 8855337961075482624028)) (node (node (lf 11437512784544570728486) (lf 9395552268) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 6375989279) (lf 3309861) (lf 9297978760649094119464))) (node (node (node (lf 936845490254913676) (lf 9372062984415078187066) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1564849) (lf 107756703334438) (lf 1564849) (lf 1564849)) (lf 131956697825452) (lf 3441009)) (node (node (lf 1319071) (lf 10805673996) (lf 1319071) (lf 1319071)) (node (lf 14832738507) (lf 15570108486) (lf 14832738507) (lf 14832738507)) (lf 135805995245751) (lf 9372080975723843518480)) (node (node (lf 12684992653) (lf 2105414) (lf 12684992653) (lf 12684992653)) (lf 14564384969) (lf 17114783935) (lf 9372080982320913285148)) (node (node (lf 12416622745) (lf 127552744914956) (lf 12416622745) (lf 12416622745)) (lf 1827033) (lf 3326259) (lf 9298113868637915480104))) (node (node (node (lf 1761439) (lf 9372026965513663807564) (lf 1761439) (lf 1761439)) (node (lf 178125984563269) (lf 16509747238) (lf 178125984563269) (lf 178125984563269)) (lf 139653413453998) (lf 3416479)) (node (node (lf 30239724216359) (lf 88521021112346) (lf 30239724216359) (lf 30239724216359)) (lf 5436465225) (lf 136905775456473) (lf 8855364980474223640600)) (node (node (lf 7583703057) (lf 1157560359734657128) (lf 7583703057) (lf 7583703057)) (lf 138003676356811) (lf 3482023) (lf 7822320294045380313118)) (node (node (lf 138001528610987) (lf 409614) (lf 138001528610987) (lf 138001528610987)) (lf 1892581) (lf 3227973) (lf 9371783754641110941742)))) (node (node (node (node (lf 1206988891270283277) (lf 9371864822732938641460) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12684992669) (lf 10335174682) (lf 12684992669) (lf 12684992669)) (lf 62129453998121) (lf 3539285)) (node (node (lf 102815008792731) (lf 9372063002007264231514) (lf 102815008792731) (lf 102815008792731)) (node (lf 1044953874766045380) (lf 13153894450) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 64329148440629) (lf 7600761199080276983824)) (node (node (lf 58827831877675) (lf 111061479538726) (lf 58827831877675) (lf 58827831877675)) (lf 64327672045637) (lf 139105067229371) (lf 9297915703657241051164)) (node (node (lf 11363716799950966136882) (lf 13556596744) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 16980353237) (lf 3473689) (lf 9372026940224896368670))) (node (node (node (lf 1215997190170869775) (lf 9372026953419035902006) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 17114325179) (lf 11006427172) (lf 17114325179) (lf 17114325179)) (lf 8255266859) (lf 3228003)) (node (node (lf 1302559) (lf 10805100552) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 1126035154961088562) (lf 1679437) (lf 1679437)) (lf 9298262528114529304756) (lf 7600959357463881646096)) (node (node (lf 11879686315) (lf 111061479538738) (lf 11879686315) (lf 11879686315)) (lf 1777753) (lf 16980549821) (lf 8043699236229295472668)) (node (node (lf 3825655861) (lf 93467883945996) (lf 3825655861) (lf 3825655861)) (lf 17114587355) (lf 3227943) (lf 8855274917277769089064))) (node (node (node (lf 14295670937) (lf 9298086864632337252424) (lf 14295670937) (lf 14295670937)) (node (lf 1548465) (lf 127550328553510) (lf 1548465) (lf 1548465)) (lf 16175128783) (lf 3539313)) (node (node (lf 1351717) (lf 90170758299662) (lf 1351717) (lf 1351717)) (node (lf 14832738501) (lf 1126027458379579462) (lf 14832738501) (lf 14832738501)) (lf 9150697582724241866934) (lf 7600770210677578252312)) (node (node (lf 25841409253391) (lf 13556596769) (lf 25841409253391) (lf 25841409253391)) (lf 14564368537) (lf 1056893) (lf 8043537107742221467678)) (node (node (lf 16711622809) (lf 10334978062) (lf 16711622809) (lf 16711622809)) (lf 1810649) (lf 3424567) (lf 9298122875837170237480))) (node (node (node (lf 10330573028833030774792) (lf 9298122896727891165262) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 125358017413317) (lf 93463186391082) (lf 125358017413317) (lf 125358017413317)) (lf 13577380161131920359472) (lf 3539325)) (node (node (lf 1384489) (lf 10805788698) (lf 1384489) (lf 1384489)) (lf 7583965261) (lf 9445854496202495295672) (lf 9371900836136794882072)) (node (node (lf 11879686313) (lf 114696) (lf 11879686313) (lf 11879686313)) (lf 1126021967399051466) (lf 3211529) (lf 8043699237328807100446)) (node (node (lf 1126004373065261226) (lf 1126007667169984526) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1908965) (lf 3211591) (lf 9150485876150976970798)))) (node (node (node (node (lf 112710479126669) (lf 8043618185729653817398) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228341815) (lf 111061009776666) (lf 4228341815) (lf 4228341815)) (lf 1621357445551554600) (lf 3539287)) (node (node (lf 102265185861787) (lf 9372081028500401651824) (lf 102265185861787) (lf 102265185861787)) (node (lf 127557846040777) (lf 127550328717362) (lf 127557846040777) (lf 127557846040777)) (lf 68727329169461) (lf 8043492064049366286352)) (node (node (lf 1342130966965370923) (lf 2105382) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 14564368581) (lf 1144052860663513306) (lf 9297942725255005323292)) (node (node (lf 16443220149) (lf 16778215432) (lf 16443220149) (lf 16443220149)) (lf 1826911) (lf 3391773) (lf 7822203205952626606120))) (node (node (node (lf 1187857) (lf 9150485882748046737466) (lf 1187857) (lf 1187857)) (node (lf 516153) (lf 135250937036836) (lf 516153) (lf 516153)) (lf 16980517069) (lf 3178857)) (node (node (lf 12819095707) (lf 141302814277640) (lf 12819095707) (lf 12819095707)) (node (lf 51132458688525) (lf 8560199085085080240196) (lf 51132458688525) (lf 51132458688525)) (lf 69827109511223) (lf 9371846788543219826704)) (node (node (lf 12684992683) (lf 107762944622660) (lf 12684992683) (lf 12684992683)) (lf 5973401625) (lf 14093889002893577273406) (lf 9371900838335818137628)) (node (node (lf 3825639449) (lf 9395650572) (lf 3825639449) (lf 3825639449)) (lf 14966972575) (lf 3195179) (lf 7896107275837910876200))) (node (node (node (lf 116560313417880) (lf 8855401035659521736776) (lf 116560313417880) (lf 116560313417880)) (node (lf 1515681) (lf 1044942872669356070) (lf 1515681) (lf 1515681)) (lf 17114652879) (lf 3408249)) (node (node (lf 160532187643941) (lf 107762944606222) (lf 160532187643941) (lf 160532187643941)) (node (lf 44535523106831) (lf 137452510462026) (lf 44535523106831) (lf 44535523106831)) (lf 66528440393833) (lf 9371765728147973521432)) (node (node (lf 12819226795) (lf 1157552661139882058) (lf 12819226795) (lf 12819226795)) (lf 1794139) (lf 2105597) (lf 7379481342685233922078)) (node (node (lf 67624193450011) (lf 4697931790) (lf 67624193450011) (lf 67624193450011)) (lf 1777873) (lf 3408193) (lf 9372062974519473537064))) (node (node (node (lf 14564139161) (lf 9372081009808703979598) (lf 14564139161) (lf 14564139161)) (node (lf 179225630408775) (lf 882798990151155754) (lf 179225630408775) (lf 179225630408775)) (lf 1990771) (lf 3441023)) (node (node (lf 57728185999399) (lf 765702107411333156) (lf 57728185999399) (lf 57728185999399)) (lf 7583965201) (lf 69827377979451) (lf 9372062965723380514840)) (node (node (lf 16174686353) (lf 909817289648668680) (lf 16174686353) (lf 16174686353)) (lf 6241869901) (lf 3244301) (lf 9298086841542593069086)) (node (node (lf 4094124061) (lf 1126010965704917006) (lf 4094124061) (lf 4094124061)) (lf 2007269) (lf 3342663) (lf 9371873826633658515502))))))
set_option maxRecDepth 524288 in
private def p18882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf941f082970ac215745cf8867116b25044a3828f1169209e41c80e70626158c2b0855d07ca0f8444e8499174225241368865104e0a5a5d0c40104f52e7e2b0855d07ca0f84135826d052e219a5cac407096112e625c829117292dbe1f083e50532158c2b0855f07f210c42158b8f07e62dba5bfcb7f04e12e7620c87dc9737101c07546fd882a1f1202ac5610abe015402984b28dd70f941f082a10ac615842ae86fd0dfe2e5c3754b99800a22fa5cbc4130972251c5cac28d12a12e4e2b185610862157444e86fd0fba219420c8007117d2e3e132826102111ec619287b096ef21cc1374af384e621ce5bf80de90e3000445f466995fa0fb22e3c6690b8d21be1328261022121b620381a101d920ce0f98b18902f0fb457982a881cf158c2af88330abe15742b0887110e60f841ed80e7093221b45b68401064d039e40b855f0ac611442ae856110e221bc5bb80e70895205e2af85630aba1584438887310de205c41c849b16ee100c5b64b778abe158c228812b12162db41fb840112da2524209841512bb09bc41dcb7f01b920e61ff8b6c90670ffc225482787ee2db2219c56f0ca110c621983ef086112e645c88b5051622fa259c4b907e212ca409c5630ac2039c07184328f63101413d46df85021ad6138859395fe17d21a3c55d0ac220e42af883b04c2096c3d8834708060fdc1ff8b7712d90d1e3d8855d0ac220e42b188370abe20ec2a983e107b61134225859307920f2c1a18347069620bc41386df04ea0c9c24a80550e460824298866d0ad62e2432686b502de11da2c9c5630abe112c2ae8561107220ec2a983e107b60f4c5c784950932126c4178813064e015c02c82cb0dbe1c8c065838b0412164c2b5859f0cda02ac297808106f220cc1b2895c8b2715742b08839038a032c2c98074971f1ec42ae85611072158c41b855f1076154c1f2826704ca2e3c39180c9071608245c68531048619b433a856b0ae219342d08477015e0bfc007804f0d692e3e2b1855f089611343d8855d0ac220e441b8553171e13a4330856d0c9e2e2435a8b9182de0bfc23b4205840a14c25c7c1c503821b7c0298812971b08241c584e90a62197c337c66f0cd92e2e57b811c97130f9413382650042013a5a9c49906860e14274831b16a6197a5c3cb8304e52e16205842c970717cc2d880e09703223c0794b7f8b5e2df631185f08f6315742b188370ac220e4209882708220f941f087b108020a822cdc5730b351ec65be855d0ac620dc2b088390826209c20a87b10abe20ec2a98261089a112c5a18813093608145bf826b04ea20bc1a183850a6219c42b6861306392dfe2ae85611072158c41b8413104e10441f283e105412df62ae8563106e158441c8413104e10441f283e1052e158c2af83ff089611342ae88370ac220e42098827082a1ec4208826504c209d426c84b896f709bc2f5c3ed0bd62de6332863296ef126c0d1881296eb0a345b9c0f11647002c2d985758cca15d22ddc5bb16460a025b8c26504a605825b7c1a109612db62b1855f08952dae2ae83bd07d12da62ac833d07420f3257ac30715e92d665ac80ae96cf157423449b39366055c4d54b6584a60f4c0614b6387f609ea5b0c3fd01d51b5601980310da92bd613a82988edb0c0c1da8af50eda0fa41578b5f86a609ea5aec275072a0b6a57ac38d071e09ea36ec2af05d51b5e36b802f0db9177e2ef82488fe30fb457a811a8edb0c0c175475f8eda00cc018875e8edb1db401787f0969f2d3c12444d981c6044a26ac4d507e613625adc5730c612d661e6859f0cde189a5aac37d16a92d5e33785c696ab0e845aa439d81a20e7401180b496ab0ce41e683198632189c5a9c66f0c2118b62b8862d07992d461e782ea8c1f18bc3074b4f8bba2d3633d867896970fec13c4b49885213da5a3c1770422038c0a84b4589220fd25a1c0e30422068a5a0c3f707e92446108817704d1243e487891104d12cfe1548b07960e047259ec2e315752c4e1f68b1301e12cee01e8b398b0e17e259bc40f07e92cd601e8b338b6e161e32d85869133150c20784da90a315542a047b98cde167a3dbc4750f67092432886530bc519a6337864c8c33196c33445078cf6186227dc55f0aba13ec28185090a1a2262280c5630ac21ee43d984130f6d13ee2af855d09f6212c280885089f7141c27d8848963f2c7c13f4b318c4617f2597c157023d2cb60788b2b81be223e58685b28b8b158c2b0888e8ad315a42e24b2988720ab4583811e960b2c1413f4b278ad216ea592c5bb05062c8e2b485fe8b0b199c2c24b218ac61584215842d050a03dc13f80f1163f17f431185b8963b102c21548358ac6158420b84191069223e20b8419111d2c6e090844c854f0a9c15b844a96172c2c1f646058cb6181258cc8fb00a224e22d8c5690b612c462b1855f16212c5e2b1855f027a113258ac3ed162716d4333863496230b2c2254b0f81f6037a2e6caef0b992c3633285aa8afb19942be45678ace0aaa579caf30c09203e262880e961718ec584c60705592c06580826e960f170c303c6230c0d159e30383ed0ace18ea582cafb0c052c0e15582731603180457fc6650bd515962df85650b6a03c257ec63515f7199c2fb4af987da2bd408f45c18cb6170231bc63707d92bde1f68af58b822bce32d863695e316fc577c6670b69) (ReplayFast.packedGroup 6 0x15cc2d443c7811a02143c9438183ca04721a1c92112de06ac49d401f8aba158c2af801f113d0c762af8563089909063318594840b178412441c187ca099c132804c82d7158c5b340e78ac615841328261081610ac1fe810881771654331858a80df15c430a406d8ae6176202bc67b0ba9014e3178598809f0a2c4a2401f8ac615841f283e1009e0a6400f83f71639007e1f083e5009e0a640b5801f0ac615842ae826704ca0c64432886710ba014c4b6849b102a015c375806d0f8a01bc02686be80db013c18c83e107ca0a642ae856110ce05ac029896d093620542b1855f04ca098408980bb00ab100c2264053809e0f842ae83e505320c642b0886704ca09841a1404f8ac615842ae83e507c2099c13282610802014c14f827705b2013c02a889d10ce1b3403381110fbd019e20b8b9880ab0f9413283e100a60a7c130811100a9014e20085630ac22c74200801f0ac215741f08053078e222a029c411003e158c2ae855307ca0f841338265063a0e0407382d915ea013c44488830d92033417f816f08ee193432786510ad615b42b7866d0b2a19842f181c1103208140338053038a06f437b806d068d014e2ae855300ea014a033c55d0aa60d2c27280538dee014c033806d0e7e1e141a3820904520922102c55d0aa6070440c83db0a62090410484e90e7e0d2c10243db8aba154c1e4838b09d21cfc0e2820580a61bda0e0c49b038208141e484e88703100415b8b6c863b007c0b58381082210041f0831d078f2bd45b6431d8ac6157c2ae855307ca0f6c1e9826704ca22245d082cb05b2013c36480cd05fe05bc23b864d0ca215ac2b7859f0c560c74442837706f21484040809b0e7e0e2c10480aa8703104420085630ac2157c2ae855307c20fcc216844b089a2bd45c488890d920bfc0b784770c9e15b433083c70702220a1e3c55d0aa60f841e98261066a12ec2678b43068e20640de849b09cd081624d8204870315742a98261067a2d0c40c849b038213a218ec38116d105ae00f85630ac2157c2ae855307ca0f841ed83d304ce099441c83ff02d60c9416582d904f2222444584af009e0a7c246848f0d92104419a8377019a0bfc0b784771106221432883810ade18ac5b4416b8ac215741f283e105322dbc18c816b10cd0c6625c88b482d72dbc132826102220f841f2829916de01562c68962803f007c24c831907ca0f841328261053205ac02a831d12da0d0e088858c863b158c2af826d87fe11320b5c3e504ca099c026831907c20a6400f8343093209b4189855d0aa60984223816b00d20d1c0de831d02220f1c029858d12a2251c45f8b8d051a1cca2c6c5630aba16342098b9c8b1b158c2ae86fd10c90f1e130826502220f841f282990ac2157c2ae84b301d623044b6894912a6248c48580f905161f1218ec55308222d4a0b5c3e107ca0a642b1856100c205ac2188813171d05ae1f083e50532157437580bb17262e5c35f806f0f8902ee132826109b101be20a887080ab158c2af858c803f0c6413683850626158c2b0855d113a0c7402a86ff068a01741e3806f001e0b4c011801f01621f8c366816b0ac215742a983e507a6099c5b282eb0f3221f41d78031079a010c1b3862a80df0f1c2b0855d0aa60f941ed826704ca096c16d80b5010201bc02582b510fa1b3404c809b0f32213c1d7803104460f3405d849f87461892037c55d0ac2158c44e8553055e225c24f86cd02de11cc328856f0c560f341d083a5112601bc3cc458d87ee113224fc3e504ce099402543c78aba15842b1889d07ca099c13282ff0cbe1b34169804a85f70c4c02e4055863a15842ae831904da0e1402a874d04120bea1b3c56f0b190bee2b0855d0e9a158c44e855307ca0f8403287990532219c035834105f6224c1d58b59001e0f941ed82db054615842ae80650f320f1c43e82af112e021c1d280ab0b460d9c1e5c5730c410f1e2b0855d07ca0f8413382650532013c43386cd00d600c4449827d11c101562b0855d00aa014c40d849f12a625241f283e1053215842ae8867051a230218ec5610aba0324065874d0dfe015402988a7093e206a18cc26d0ac215741f2826704ca0b6418e8319019a013c36643198ac2157418e8313080209e413682d906320f141e58339068a224c37f85a5010215742b08563113a154c1f283e104ce09940368067009e0a7c1a387990d9a104411483c68b4b157418e856106320ce444983450dfe0f2c1e28313080209e413682d905960f6c1e9826704b602d43a683790ac2157444b855d0ac2158c44e855307ca0f84133826500da019c027829f068e1e6436684110452021c1e3c16f08ee02e432583a38cf6169218cc31d04da0b2c13583850aa60c641d1865f07990e8e136826b05960c7418982d907b6099c12d83c7074602d441343a38ac215741f283d30746225c4a08799075e18424a0c09900ca01721d1c5610aba0f941e983a30c21209e2b0855d07b60f4c4138379112d209e18985610aba154c5aa83a511261e64033805c86330e1418c465f8aba15842b1889d07ca0f4c178861185d621f218ec313080209e413583850aa60f941f0849906860c7430886130ad615b432f86710a6209042748411053d09b61898ba1104e20e4073855d07ca0f84132826116da100c1fb8297128212644a4896d04da105408587c49283)) (q (ReplayFast.packedGroup 6 0x11ce2ad84728b4f17a42e545a38bd2168a2cfc62f0c39162631785a68b07176c2e745818bb6160a2bdc5db0af515fe31185808af3188c2bc45778ca618322b5c6630c35158e33186128abf198c2eb443b8cf610ea2aec65b0afd154e33386408aa3199c2bb45418cca196229cc6650c7d10ee323843a87db18ec1f643cd8c620f32280c62b079913ee31483cc89ef189c1e642498bca092227ac5e3049102e606380b8808b033402240bd818e02f2273c3b509cd012e06a804a89cb035427244f38ab62e42262c30716b912f60e68b4280930354024404d81aa013205ac0d1016912b621c82aa88c7158427b44198ac213d220ac56109e5030e06780c2882715742a843e58abe14e214ec0d505390e7610b839c87c309241e68b5b0bcd0f4e12485e90bcd0c7607d80f284cb0994575848b155909962448487155d098613f825b95f616b2129c34701b9070631983ec82170504093409d8d6a09fa033c59304dd013e48f894f07ca157400f856308ce0f4c1758b19013a25a42ae801f0ac6119c16e846902a6013c03386670c6a0f8423f83f10216158c2af83d308960fb427384fa8217007c027855d0ac6119c16e846902a60f841f8855f1635019e2b0855d0bee16d4141825b01e9013e48f855d003e158c233846902a60b74027894f003e0fdc590404f929e259c033855d003e158c233846904a609840d9815305ba09944b185bb0c7a0a1402784130812042a033c3e50aba007c2b1846707a60bac58c8067013b157c2ae81f3013a148a033c01f0aba158c23382dd07a60f941758969063a258c03385bb038209fc588804e80cf007c2ae856308d2048412982610366119c1e9806709ce2db206dc19501b50f8600f85610aba134c26881a5065217620e0c01f0aba158c23481530bfa188c2dc80f101f607044864343966a03d2188c6230b1109f63be802f0d85096e19481a509a9076e08080f2834f192432e409d86ea2c6200fc40f04a609840d983e107a60cd447483f30abe1574132801f02c215ac256809d0a4225a448f893102ae0c4430a81e3127902761f9855f0aba096c12981f703ea0dd428f401f8816094c13081b307e6157c2ae85530686258c48f809d0252148423189690bc221bc00f8413083213141d4822b1152255449e8541034e19e433d85dd082a09f425e81db09fe09240b687c2897b158425e8500882b10642b0855f0c9613fc3da841510890a5e07b8b12813b20cc205834312c60a5c129826103660fbc2b1855f0aa6096c0fc80810bc221bc00f8413098a0ea411588a912e21504340862f0b4e02e458d85610b3e189431c809d0ea10d0e20585e106850a5e205825304c206cc2b1855d07ca0f4c0a9846d05d6171414b886f003e258c20984c512cd171614b834390de0f841e983350686258a14bc3ef07ca0f8458882968b572bdc59743438ac216ac2b083430b8a17522d5c34310c210543df459981c20d1e1f68b790b55019e2cc80670abe0d1c2cc84ff1061192e3e5841710ad18962b086250c72167a31ecb1f01e918862f582728b3f158c2b08620897b105441f43438ac612f200fc01f0685106600f85630ac2167c27f8501109a106441e459f8ac615842af859e8b1b2cc414144bd8fa6171442f401f8ac2157400f858d097a105c4334639882a105c3fb46258abe15743d387a509fa1e82310c80b0f4610643fa45f18c460a2c2f8826e8c2b0fbc2b1855f0aba1fbc3f684fd0fd60abc22546118c720fb2209c5630ac2104c41a8823082a2092209c5630ac21eac3d684130f5117861f283e1053d12fe58a80f2897b15842ae858d0fbd0c462b0855d0622178425f84bd0fcd17862ae856106220d1c26088088687098412981b306860d1a2eccb2501e9175620987d48b7706ac49c45a98c7a0fb22d2c63507d9168619482828b3f226c3ed841910c516662af8347103e13f441040678a1614140334595856e159a2c7c5bf0235162e21c8b3e8ae70a2c13745718d621b0401a869a8adf00c401987608adb0fb457e827e8ad70f941e982eb095913a63af86b6895b158c2ae826504a6058423640798192070c03c44a5894a12b41fa404b82f2012a188c7e9101e201214ec31102fe013214dc29b07be0a72273c3010db911d62ad847489cb0c3c02544cf82ce11ca25cc55f03a212a4279449f841214ba24dc40104ed0eee1a783bb06060fa21e5c3cd093e02f21b4c0b906d20f2c2d4443188922e82057c0cd00260e2405742078192081c00880ae863316ec0794267907609c20e0c403162d039e166802680cf007c2af855d0ac222840e0886908260f941e980e711d62544033895f05d60b8c43f40e78382039a033c55d0abe0f941328267009a1b3c00f856111420704434841311d622fc03383190082102413b82cd11a5039e2b1856101ce10c20e0c5630abe15741f283e107a60704367849b05ba0bac14f840b16ce054c0e085630ac20f941f0826504c2094c14f829907f610b408481610972133c2728b21115e010446344e59172010446644cf82760b3401444b991c22c8446c449b8aba158c1f283e1053e102c23344778c5e163a03bc0cb00ed044e24683f9081a0fd2033c01f0abe15741f283e104ca0984089829f0fc2019c43443c78c5e1682049c3ff07e9021e04387490e4e024c3864087878e1dac043884a87b7) (ReplayFast.packedGroup 6 0x1cdc22188850e8502b606a80cf0a0a1da4042869f03fe034417c82ff0e6e1d0c21f84430e661c0400880ac8a630e2c29847698a0a033c04187688f1b05bc17f87b68e87033c0688743010a1e32423c3e304be11e420c47458a0a1d1442347338a0a033c0688732913b04f40914745819e03443a2452388ca148a44dc3f708f202ec44785110895225e2a1885c8c1b102c306489395de062407a488f88f2102c234488b8826219620788648a0b033c06880a30a0922160b784728b8b05bc17f85c4874b0b4c15940b9874a02e23c9c3f909d610aa324c2e302ae013a282c25104b2097c131864889fb13f428284ff0f2513f627e8768910719bc297400380a60d2400144ab87c6033c0e181bf0eae1d8c255856090df0f8c12f80cf0d0619dc29e84bb082a1254253888289930f8c1ea825f04a2132420c886f082914b606780d1043e08943b384cb010d072e067808501aa1a7c0ff83e304be12e420c81cb0db21e4420884950a5a19cc21984f289970f8c1ea825f04a2132c20c886f0395220e29687908007000c03b4709811e1c2243ec4fb0ad60cb23c7c59b00e91d163a280850f1d1b66042838b0f211b4e06780d101a61b6404286d28a17033c068850b09fe1cca439c12d01b91856145861490e30324066801690df1eb4209486986ae0c9a433c2cb05652196246809290c3086442fc17102a12176248852690af0acc18082b48a4b123c2998524909f154c2d6480b8806202a152c26f054a09fa426c7ab076a0aca425c40d0c191186247853307fe148423083f4909303540688026866b0cd40384845917a0a3c4b046cd81f21b34311484381f2257241fc927051a22c241ec4ad08722c1a05cc0b9015520ee00088aa90730a4414588b6904b0a4426f8271104a108205dc3f70ca5011603b80bb008920d617c838309f520ce0e48173022120c60a5814503f9209e0a1814903f920965be8642904714cc2904431886212ca410c5750015207e187804c90370b4c0a680288783102407540c3847a0f04061459d8276167240cc13d0806113a40ac3fd0f4710345a2459d824a049c3d1859c902708ec11b81288bab10242ea82b304ee0d4c1da838d060609a2402c2bd04dd1fbe09e840308a5167609d859d0fde2014076480f82a60492405c127024a03a407687f70416202a402c20b1009202e119880582e607f23fbc0ed039a03a23f8c29104dd1fbe09d859d039a03b23f6c04100151fae54f828d1531136e26984db06a2118a3f4c28d04dd1f163e284208fcf07cc05347e382ee08340fe462b8c5616ca10ac44d089e08543efc39b07c91f56145841f04fe1f16598864289a3103c2a184d089832bbc57d8281098203ca3dac35108311eb620586268ac307542b040ad871619bc3dc8b570a5e02b40f281308f570b2c15846c98202108436480f28f53124459b47a785b209da3d1c1250466049a3d0c47908161e6411d84668f33102c23c846a8edb00ac01381790099194623c844e803f007c32845e1803e17821ddc01f077516d600f876c87d3007c2da4269803e0fa20fec01f04d107ee0fd824b03f91e1609b81248efb0adc3aec2dd05611cce39987908eb721cc13847378e6e1ddc04288428e031c043ae808d0eb51dae0f981268ea30404078474d83ca047a3a4c1e315f11d1e24383ec8e67212404287468e4f0af440b46ff96fa09c237ec0b1005513f627e876a8def0b34158466785c6199a375c2b70ccd167609d80e8817316741d180b88dbb0c9413c46d781f603c236ac14105b5013e21c804e8d9f03ec06e86cd911e03c2364cb270c8918260f9810a809f1824154401f803e013c5b846c3851615b2360cb8304dd1afe0a081248d6b100c1fa46b18cde13da2f5c5eb04e11a6e58485c28cf7131c0d386108cf307cc094466d97020372333cb050551199615b88168c3b0b4c1584253825a094a2c9c61d01e1019e145806682d7164c13f406780ce09fa00fc01f02d5090e066850109f60d9c1208045048601da331c0b504260182330c285085d197e0288a968cbb19bc2ef429782ae0a5a32dc429096919660d580f28ca7102c1fa4651842205c4134464f83562a5a325c8d1119e09a2324c8fb11ee09a2323c4df0841190626f84a0852f0a5c074812b0fe118fe31b83ed0c0a2cc42e7463b851e09fa31cc05113dd18d617182a88c67014450c453f969e14fa312c1cd0221182631286088397072c20a45cf85c6173c13f432b85120cac140463186be0adc2564369874a0da2317c1d5082918ae58686228c5329740ab89f48b1b0fb4171858c8c4f123c1fc83f48b0316042f946258ad2046a311c0f901b91876578811a8c37055c07a46158cd20a02309c1d9013d18361fd83f48bfb040458945f78c6e055c2e0811a8bd30a2c14045e782ae046a2f0c1eb0bc1179620480ec8bc70c2c02645e183e209a22eec19d01d9176e020801a840b040c06e416782ce08122ecc15308e211aa2ebcb0105511756204827a8b9f0aa414282b704ed029605880a48b9702c403145c588e610cc2804369818e0da22ddc6d50dad01e61a28078899f156c267449f8aae127a2dac1cd122115862b08b48815b032405640ab819202aa29ec5550a7914fe2aa853e808f03340234043819a010a03ac0cb00e914b62ab852c8a63155c298452b8aae14aa297c5570a5d))) (q (q (ReplayFast.packedGroup 6 0x3cc0788203037a12740c081970ba210cc2674231838e08c2468c47d042923362bc8b7d001a09c403988c7862601821ccc05b00c20e6405a48c181f22cb20aec15f02b90d965388a0d06ca29a2341c06d0d0522fe24784b7095e0d640e884189173009c182876c906b0fdc41a439787ee11e410cc44f089608641cb83e4916f014452148b5857a0aaa457c1f7046a0282455c051141522a623c8466914f0a2c15248a38362134a22dc45b0ce122860d08b9a913302c401541698ab605a21c0c43707011d3621b874c815f0fdc05748858162027a439c371056905760ae81fc90df08340fa485d8a66147a428c29102061fb2426c13d10d9114e2998452908f06ac30d483588f210aa330cafb15de09fc33080f08bbf0a2c2e48b3116fa177a419c12b08a5203e251844c901704c454347b982a6223a37fc28b0dfe17223dbc48d166d1ed6593847488b7116c33c41e7827e079c093417d82fa01323d3c479085d198607b86608f2710e45344791891e0fd229bc14105a6113a259c53709651e3629984b68f0f054c3cc4783947210d4520446587c611923bcc777151210d45484777886e10e456f446587ba0c9c23247718722112a2eac1910baa12d23b4c0f700851d9e2948452878b09441ee825903f20f123b1c2cf06d60aca2eec48914dd167e09581530d9d04e609c85dc87b7214405e83db0d05164e0d0886d01d604ac07b85928b3b167c2e942d19522122c53d413b8b3a04ec168476183a21ed23aec487144d1d5e556848115551d161fb8ace8e87168c30b473786ea0e92399c1570dad1c961ba82b288eb03ec23a446581a60964068825f0346017a22dc46506ea116a2bbc401146915660f781288a0315dc280441d8ab6156420e45638ac60c6a384c3f715151c162bf85ae8e030ffc2018a3c8dbf0ffc2008ac48b430b742d046d381f621ca33bc6d30381166e2cd86768dbb2cec13f46d9876e0dea369caff0ae51a7e242848b15d119d62428a548ce30dd415a416b851a05aa320caa909162b92307c2b70eba09fa2f1c28b0bfe17cc2efc27f0efa15ca2eac4dd0841172607d85af0b7211d606e84750dad05ae0b587e88b8b28cc0808a28887f040c21f456f851a09fa2b0c9ef0916281a296c0fb0206261a293c0b100b914661ec83950ed900ae01285e30055142e0e8846285a3034406a80248427084c10882d104ae084c108804d0049141608180df001a15e42d744fd85620ed41bd41cf839e0172168c02b06160092118c23103f90b2616482d0841f146410783e489eb0d942b344f38a86147a268c0d301a2016a266c1750099132e0a7814703f913261468270871b0e341ca82b2897310e415644ab8af61912254c2e705920ac2253c15301e1127e14686de88ef03e431180f108eb04ac407421f89ba087a22dc1f30a4d10fe06f849d0841109e15b86fc87c30a2c2f543d383c604721e4c05113ad0f1e14680f90eb50b461688268878b0dec00143c385ba18721d4c2b7056504d609a815d02490d9e21c829682d303342e2401182d2004217cc0cd10690b962ea82b0858b120432040af881602ba150c2cb109909262068792821f101436e410d821e0974086423f827a202a110c4911131087e24884d0840f10e415441df8716127a021c403008507761ac8560839710043d3416f881209da0b2c4c1084104c61488270815f11e421640ad87060b12043c39107c901de0b88160808705340744011802a04c2001c5050006025400185050116141400180cf01a20244382400381a2000c3928505019e1c22001c505019e1da43698085015e0594056823f03be14b43a2834b00221ccc36c849f0ce2090403b85050ed2021406780d50d3e1b4c0578165015a08fc0ef80110db21ccc24f867500061dc4339843304421d8410f876700021d5c4198411084e13cc3a140118a0a1da43698085015e0594056852d0e8a0d2c06780d1044a021c1108761043e1d9c0ee80d50d3e07fc062845b0e860bfc008870108921ddc009838902de195423b860f0c5a010c16282e508ca1de20b7c0d5019e1a7c023c2ff1109004617f8011026217245ab84770c9a011c23a8001082220cc3ab416581aa033c2828769010a1a7c068855b0aae1d0c3c8843f08821ddc0168013114502be06a80cf0a0a1da4042869f02ca05bc3b0874308b6035406785050ed2021434f816f0e8603440b4870108861ddc22086d90e6607fc27e849f0cea0f1c05740ad819e14143b4808503fe1b4c06280d104b20f7405683c507920cfc1a2834b06921e1c3c187450ee21324255808707a621bc27c850b094e0f92056c0cf0a0a1da404286d301a202b40dd81c5037e1d9c3a287630996021c10387330db2142c24f86750cd62d3412483a90f0e133442381cb0e85092606a80cf0a0a1da4042869f018a18b417f853d0e8612ec423420787c609641ee84b9095221741f240ad81aa033c2828769010a1a7c0ff86d307c6031406883e709ea0f4c2ef8249086619dc3dc80030ee202b417c820707c21b641c483870e6e1e0c21f82750e860a84208878c840f14143b48085019e035434f81ff078611cc3a182070e6614bc27e845908b615bc3bc420781aa033c2828769010a1a7c0688441040e1c0217cc0c50ed207fc2ef80ad09ea10cc1b380d5019e1414042869f01a2010c00880130e02) (ReplayFast.packedGroup 6 0x59e2ad8166844b156c11284ff075a14fa0eec42903ba106424683ff096d118e231810d022205dc43644d1841608cc02544cb81be09c40c888c6897b1eac200886703fa027a229c6710cf20dd40f9852287d30c0c14f43e7859a09621f1c0f515e2022a1eec40b07ee1e9a1eac3590606056a1e2c5c501f2040c52b43bb8fd60a3c1488a928733037c0c385a4866b198430142fb96fe03820e7c1cf03450bde2b184fa85cb06ac07a85cd031d095612a81cd0731057651381e3142d000e001815c8593000c46c4231800608c2157c0030ba109f600182c884d3000c26542638006209a12fc003106108fe001823e84b3000c172401f8006007a128c0030bc107fe00183ba83fb000c2da41f580062daa0d9c00307d1056e00182688097000c0fe40218042012a0aac7050bb505461ff845281cf0af425640d588ba113a041c083002d034e09e82f681a303e4067cb2301e5031607c80de81731e943e580350eb1004e0098b2e813f0b2c24d4003929a05440aa891b018a13440ad88bd11ca033c073825f02a2096406284d1034605540ad891b0172239445e80d301a20174142827501aa03a404f82fb0005027e12c83dd0e4a0f943f7809e81ab097c06a80d104b2098c12880f7097a00940fa864b02df03c40208b2281cf097c12c81a301aa0344131825102de039c07b84bd004a192c02081f5036607820fac15302ae049449641e180762ccc07841b385c60b2c4ac40e7881a03a4221842e819f239445e891b07c60f5412f80d5019e03441f3826312c2211414f811102021a8c3a980410062233c3de80e705d502e63d480b882b7097c12c84d1018a10240d1415187c60f5406780d310ca05420acc0f901e105561f183d5019e034c0a8c33504be09440d940c587c60f7419380d101a6017204fc0b9019e034412c825103ee027a05cc3d50789022e21c811a81130a3c042c4df0d9100be15b883c80272bc430d40038256094403b80c50006252c48b88e302ae00bc47980130b7e04640f089368027055c06a80cf01a6004a017c00311c6031448b81570256033c068802f0c260462017c00311c6031448b81571296094403b80d5019e034c2df801395f62bbc30d80f1034a22ec03883290502001c0028686800703141ea83e705d6094403b815107c6004c00182b71092230c2018799057a09f446f400382a2094403b83d507ce0bac06280130256000c1af883d03b200bc46a81e111b900be06780d1013d000e06780d10142000c12c825103e9004e21c812b01aa034401782e3122a179c0ab85c30c0e004c3498089010a12b2044c3e307ce0adc42488cb08061e6415e827d127d004e21c85e70b86181c0ab82e3019e03440188703010a0aac15b80131092232a042c35f019e034404580a111e100be21c812b019e0344042802f0172162c02781d902ae02240aa40b9805e034c06785bb02560adc4248013118a179c0ab85bf15de0aba017c0cf01a21c6c0178706810b10e409580d5019e0344359869d0d2e055c0ac8915010a0adc1c48849118a100c15e891304ee0a1413f85f90b82181408e82ad010607fc05c4085819e03442c581d9010a055604f88ee818b0f541f382eb04a201dc0a8825f04b2098c494890f124e236c28f84f3029a249c17180d5019e05540ad83e307ce23242018799018a15c415e892504fb0a7c13b40c58f3224cc06880d50d2e22941f183d504be033c06282510892110c362846d08d608241c5840f0826106449a84f904fa14bc270865c89e7147c17183d5019e0344128802f0e0e053446480130eea1124221877f08da11ac279877a8a3f0b8c0a680d50d66034438d83d504a2232400987f90892110c3fe846d08d61fec279c2090716103c02384130c9a13e444142af907603c20a8c26304b20544157884889d31a6c08d444782ae1b3a157c2af04c609640a882d912850bee1ea80cf01a20f74050809f03e60dda157c51f088e0abc2b3813d056e1b5417d88bd07ce09ac1f18299025613a43f4884289d3033c068890311ae23b4146809f024213a217dc4f305f6014448042fb8c92034406980f905f62bca36ac6d511591fa6146894c8dab04ac48a87e90be616c447e80e10c930644268451f8ace09ac1f383dd0da913ce02888b288cb124427944478ace04f42238449019e0344050800304d6096412881f90a3e123c232451f856a0fd422f851e89d3035406784e88acf159c135825904c619240a8483982ae03c22b3c14d0acd19261f180d107ba034c268805d03420c9a274c75f09d21abc01a869889d3035406784e88acf159c15b82d311d1159e1ee83e704d60a8c16d84430892111c0a0814d02560adc1ea825100ee0bac1f1825f0f3211ac1f9840f0832192441f8439116204740ec800306be12b458185670c020c4c5868aff095e03841378497107225aa458c5c30b7a17045be8b0d0c6e09bc13980e1092e20e41898191096a25aa324c8fd11fe235c3248902907f097c12c826304a222c4487883f108523a609588bb120a245c421828d1295238603e832100b9236618f832304d1234e0ea8177022117461fe85d08fc70af458147d586ae01c22e8cb610fc603b2072c0e301ca12da267c301093b0b6c1cd844c85ef100c0744217842e05420dec0fb0516019c3ea827f013a0bdc2fa85ff161a14e459380df0842)) (q (ReplayFast.packedGroup 6 0xd6c02e4663809608c411a80708cbb0e9c1778557085111561ff853308aa1132326c2cb08022d7c04f42a185961eac150827b04ee0c0c164464b880604ea2f3c1ef009515960ab85650bcd185e0588024899715d45868aff001a01cc265426d8a6609b20dfc1bf06361e3c30b41d786b6075c20c422f845e0eba04bc09700e10d461f284a301250d3e1a783511069192624783ff0f19099e07d82668c27123c42e460f881622a225ac1a110da228446984b48bc302c402d44d78136017a246c3ef07e612d2199c48d09d6135c198833302b5175e20182d3029a206c14e844e8ba3041407445cd95d2121c57345c585c6199413d45bb87be2d422dac1bb00e908c61058230876b0ed4180815a8b3f0d6420a45978496095c0b043b1881e0ec22bbc2e304fd14de35f853708ba1872084c173021209340b0411182e60584126811089eb10d427a452f8912121457345058fee000c0924261851e098410244fb8ed6167c33c447584f21b5c0c38b2a8823062c0c3826684f303ec0c0c5a503822bbc586818101e509d615e85d684b3014409884751432096413d82d904b214bc028841108ea286412c813104f209ec183829e84b3014423a8a1904b209d404f8a1e84eb014423a8a19064a288c24284fb0262275c5068367047e284a12cc05108ea286418f8411053e0c3413a897b14360a3c1928a23090a13ec4eb850504b2287a282c2e304fe2bec2d288190872284a27dc05108ea28645048a1b09f6043c5118195038a25ea27dc0511412141427d85968a0b0a14028813108ea2864208807300fa0a7c4bd83070a0a09ec0ca85768b2f014450484751432283407d86d70b662c3406f8191032a01842bbc325144513ee0288a1b00a213ec4eb452f87ae01f428f44fb80a213ec2bb8597143e0b8c40b84350872289c509852f051e25ea297c05102621ea4512827f0bfe2c9c50681ab0a5d165e02884750b1712f450c457780a204c423f8489166e289227dc051056e28340288475143204c413b82850822055c50984fb0a5e16e4598827f05ba0b8c1588a1e8a5f03cc18e80f701a6282227dc051026209ec192831f04ee06ac51287a9043211ec14f447580a2286c4eb897b141a04041a580f102ae0cf450985ad08ea08fc504434b85160d2a1ccc5ad07310c562458748826314bc0988051143613ec09883ff00a2288c5048a0d0aee0c5c18a819511f223d42cb858b09f6037c2d685af15f62bbc5be80f303560a0413f826f074e0bb443e4597851a25ea2bbc13107fe0144511819509f6162c3ad8a1b051615da2c5c0fb0aef0fdc51041818302037a2b3c0f90356099a291c2910109138e09683d287e3050437e42fb89161214576408583560212133cb8101bd084e0968b8a83eb095c12e81a2826307d409883ff04262b6c565819504ce0fdc56c4267838a265a109c1f501ae13ec1ff821304ce0ea429889950b160adc15e82fb1391099e27d81f504ce019c17183f10b1625da1f8c3ff03ea0654501426789f60a2c0fa83ff056e0af41f88191032a27442e586fd0626266c095810304cd0fc627d83ff03ea0a2c0e282bd056e25cc17dc0d70dfa04ac0e7831305f5084e0fa80d709f60ffc1f882bd0e8a0fdc57089cf032a073c189821287e307d427d83ff07ee1d14570819514d6266414680f916ed07d61f883ef0d6a07d41fb8a3a83eb159c09884fb07e20fbc0fa84e30d6a28e2271c3f107de148c21c84e305c6019c15e86b50f0628b430489a68a470a2c2d28afb04fe0b8c271c40313b107d62428700826304c427d83ff03ea0fdc5708999051a15c42d784031476065406f80f914d5084e4cc83c714d5073e05881cf0b9507d60988744839f084c0e7413189f60ffc09881f50aee265456885310206037c3ad85ad062a15442a9800b001a108420f84e30a45162e148810316ed15de0fa85678a5e28da0fac4fb07fe14bc098828b0ae216bc2dc86430b2e1a7c2b381f50b1615dc51684371481165e338872505ba0adc033458b961e0fbc4c08a2d0202076c21b80f1083e06ac520815308e20ec451f41f589f604c4297828b0ae2190c2dc83f107de1d8c2c585c9130204040ed80f10842107c0d281ab02a613742388a3f09ae134c198846b05ce07d22c5ca2b0aef07144c3457196622df413f877d04dd14c61458530869716e42d98b310af22df429c827f0502002c006826f04e2108420f83a706960e0c0b445678b4a19dc57d860e875328dc0ca8ad0826306040c2819109f60ffc2018567026217b457781db14da065451541318a7e04c41d44567930206544cd413184d6104414d829102620c4c0318061013601a440e456385ba19c229fc57304de14c6148899489f713ec297c3f107de1ad227dc6df0aee0654200899307ee2b0c0e28aba867b154457d828f09f609fa0e2c103051e037c2d68afb0aa2154c140800d0016107c210833d038a148e03a80470866165a28fc66300b913fe07884fb8066002a279c0b11171138606080a087b72cf44fa417582ea207a1d8c54308d106be0dc80ef035d0ebe1d8803507b508a611483af0179091e11d8412848b112c430844e8487090c1228247008907ee0ea804a83f307ec0fc82330d7d08de11b888a896f0824298442981920e2c35881de852b0a545a542f38f6e104a018c0c705e600c41d6c3af0795) (ReplayFast.packedGroup 6 0x159c4bd442995de1962211c0f707b9106623c83f70a36145c58d888e882f06ac25f43cf81f212fa1e5c40904be08542f243b5834221b41928430876703dc05743af8b5207042f585b10a720c4c2ea80de875b04ac10843a38a9a223a1bcc3d7079e0de21cfc647109e037a12dc25b01c10e7612d80c4871710341fb8b4486930b741a44257849e095c0fb4387841607da11dc1e3091608ea06cc0d9097d0e161478b1f0ea10dbe4c3899901f626021adc45d08a1074617381d0861b0c3404f434386161332179c81305e5088e21c81570c36004c1a185b90446181c25c820706fe0da21a9ca55069f014450643498ea217641a442c7859e0b1c0ad434d826229521a4c101083d0cce4c5897502ae260a197c5d100950c5653a8051141d0c3e3198a9686130adc2ed421b82ae1d420fdc34d0fa905de2478535096102364358735011a210209fc17703f502d605a821b027e114217fc38d06a6056a17ec539161a0a44081843f10490bee24384350b510b9626585b285bf03ec0ab8b12815b17cc2ff828b04fe0a042b982a504e20e9c17680ad07060ce42804243837a098211dc4370b5508d621b81ab03c6004a117c489038108b61ba80a684572c9c07842298b5e16e423b4083825a010431181570b5a16bc2c2857f010600da112c0f9107108761a48074839b073426841d78f32084416e81d684230fdc328420f962a186a104c2910fd900be0128027025600ba100c4df090219ea0efc85705660b3c0ad41d7856e081a0e8c2e902b5070e21b8439158106fe2d887b4837307641af889682e306540b841b3851e04042a98164835f268c09689d882e3040c06f416d89120b920b4c2010449059e2068332819b0d140df40cb886e0c52064c1d508c5031e205834e81870cfc2da40bd89120bea05cc40b1069024e1c8820e80f3101c2c94057861e05f2022c54309b500d621c84e880631ecc239402386420002010c0c102b5007e12d80dc800f2c5418e4001891e0ffc000800708ae0fd2003c0010c920c240bd848f07fe14cc25781d10422012c0108231046a123c2998649061208441ff84af03a200040bd804b003e001a010c533091e0d6a00fc23b04661482003c30900020ffc3248211091e14cc25781d102f6012c23c854b08de103c0eb876100e1000624780bb00010016119801e800314cc1ff844b0c920c2424784af03a2125427c80570832075c3b088bf07be0cdc05c83af0126008c1698671073a008400080c70366204c5a34001873a000400280cb000e00c401a8079008a0e9c1778423017a1b2a022c739008a21ea05ec0cb074e108c3a5880d070e00cc12140798e822244022c0790b36077a01ac6c70e7a221c440887505fa155c01a4031800e00c2002c0bd05fa001436886f30dea1bc4376855b006b0e9c214400585fa033400286fb0df203243774005800a00c620b899880030e7400080bd0dc61ba437286e70dc203340b3400181960e740b480c30002216435c885310b61fcc3b7855b071600c2000c38700021af443188550fea1dcc2ab8031845a00c2000c55b00021abc35b869905e208b401a86bb01960e9c1e5400182da070c000875f05fe01120b4c6950e5e1ca439687310e56059e17f80c9874e13da063c16701921a8c3e187bf0f821ef41c580c6819305a406482fd0aae12dc21486730866011c3e983a70f9105a635386a50cba1aaa0b3c7110e1e1a4438987150e2e0e9c17780cd084503263e787d70f961f6c1c380c7874e05a205ec68d0d0a1a2c344865d0d1d008e184810f05b6008c02e40938172123c22f80928173123c32483ff0a6612bc0e883090896015c3b084190a4222fc05c81d70422115433140b98c2614cc24785210c920c241ff84af03a20dd4128810f028e0b6a02bc53307fe112c32483090422123c25781d109da0dbc0b8804b0a8e148430981f1071e0de4324848f07fe14cc25781d10612112c276817109b2084402585470a4207c41ce8613071e0ed411a84d10462087425d849509f20e7c1d980b902ce06e402b8339045603241c380c7017a1e6c408889f006a156c17883ac817b155429e867f0d0215ac2c4862d065e0b7c17880bd0f29031e415887f0ffa14f434181ae80af0ce41c2866b169a0e8c02b85070a7a082411480c7017a108c19781af05be1ffa114c5570e1a1e5c29587808413155c41687230a5620da0dcc21103a2012c10e849503720e143358b4d074614f443c878b101200d405e41b9900e1e2444a822f10ed059e10881d10096087411481b90a3e14f439f8803111a222410481af0abe03240b3451f8cfa19fc337855f035e1c740ef8800845320bc3b287e5045e20a205cc51f0a8a14f433e86810cde16241c287af0eb202e411487ca8a8b1f643f087cd0fba1c6419c85570a570bc4214451f8fa21d543cf822f0f8d0dbe16382cf02b60dbc2a2861282e30c240b883b089ef0ce42114385870a14aa211c557070a108a22ac137049e21ba16dc3d707be0b6a211c4f70cde14aa1d7c23b003d0d6e2a5852086130ffc299844d091e12bc184842316810c2618483ff0a66123c257864903a21ea420c422b8e761d3c385871f0e4208ac1d74309891e0ffc29984af02a211543098521089a0c241ad83cf071e19941bc82d30a3d1a1e1ff879088ab0ffc247845507e919961b9809b02b6)))) (q (q (q (ReplayFast.packedGroup 6 0x7f404684510cf2054c04a899301f201041ed81e0812b07f404684510ed604ac05380e7132a1eb44cd819501c216b41c5809481cf03e4073420795022a1417182bd02ab05ac4c6415189122a3a08fca890cf2054c3b5812b0d9a265a073c2bd02aa037200ec12d057a039c070801d04e609bc1be8195032602ac1a08743063503be16c86fc814f27bc07780a703fa02342288aa909f62aa40a88a7b02ae10e422386d7025616e42db86070b82047c0ec889706be12b421384d082a329ec0ab8439088e0b7c36b812b0b7216dc30385c1023e07643ab85250c620542077c0a703fa023422889ed154a13ec55280fb075629e42dc85b3088e132c5be8b0d025626f406f81910dfa172c15b82d9062609cc54a40a781de07f4046845107ee11e454e89ef023629ec0f986790ed618240f3815302be04fc14282db059a183c1c580a682370b8c23c840b07ee055c21c86610b7e180c08d40a788f20fdc17186dd012a02dc30180a706be144c153411b823610cc10342db800214cc262844a859b0c0c1758373077e1f9a0cfc2e30445048e44787991136152418082ea81df07f455140b5833e012a00fc2e3051606f400f8576815b2c9c056408f80061564025408d8c7207f426682cd05c60234028808f14f60e2c05a408d899a07f416682e300a2023c53d808d016b2aa405a8577037e17fa05acaa9051e263a046c051099a07f416682e3011e29ec0408479017611fc247841906de26fc07785b9166215dc14283dd01720c7c0ea8415152e0f5c2dd837905b60af405a808c81df02542d68aad05c613dc14285770bf217ec2c381a708be14d40a980ef024514d601d8041131d13de1ee80b901ee075420a84f701e102561fb82e315f614d4048c2850aed023e0ab80950b0a00f404780911651025621c85bf0c060254597453588160f7405c847903aa105433084f78b761e1a1d5caa50e6629e204ac09509710dbe20c810a862f04ac13642e581f20dba166c05115450a1e142800a827f0f7409f80b883fb0a1c0fe84f70e6e2822143c28703fa269c4ec815705ca0b344c08041075628fc18b8a3b0a030a3c0808b72862f12440fe8317109628d21d5c28702ae07f40288847141216e433883110a010c5e0fe828d07ee1e8c51f8051035628242b1863c85cb07f451b42cd83fa28c2143c1fd145a07f422984f7141107f614382e503fa275c338872505ba0adc16689f513f205ac4bb41fd85ca0a1c39b81fd1426162c50d897b051a03e42b882898b7220e20fec289062e28640fe8454862f14ec50d42898e6e285a143c28705121c9418b82cb13e90c5e14382890e4a0c5c16589c4862f0a1c14484530756055c18b872509960b2c56187ad158a264c0ca88c087571c941658a80862f1c941658a9685130b942c582878a6a14f4338872508a60b7415b806702d626344c7899912ee055c33882dd0e4a0adc0b5838b0f5a25cc096899b032a1b040708b8705120a1c2d685af062e2bec2c28aef0afe0a0c01e884710e20eac4b2887c8a7b14f417289a513ae145c4bd453d8a6a0b94509853b89da25ea29ac9f90a6a114c5428a9d1392132c567838b0f5a2b4c1d48567132914d61728a1a8a5709bc139828506260d7228fc0f90cd9146e16587248a2f04b407c862b1071141e41085f488a71c943b5844908a513de02884f68a030b7401d44ff8202082227bc2e5146113a61468570887b10f423344db890a280a1e1c99b02262672172c05109b6133417283c31552177c54b86f705ba1724598863b131d0f0e0fe8a9709da263a172c4db09d213341728a7b078612f44fa43c3897a055c561899307860e12274c4db03fa2a5c172c4cd14f627bc0ab898f01f20a3417280f0843f087c21044db897a197c26684e909b613b61468571045113a631c84db00a226fc0418a7a89b701444c744d981f215bc14684fe868f280436989a284ef103c1a341fd859a1bdc15983fb03fa09da268caa9137e27bc2658a7a899b014454e44cb825a111a263c325000111460ae84508247048c06e4187830e062c133415d88160572257c4890356083a22bc2e304f71014192810f04f60a14375443188f211321f0c4df020610821cbc2e30add0d1e5778afb0a8603cc07881a502a608842d0846e85c30b645d04171868e05c20aec15d08a10ae61cb8b6282bb05741fd8431143e0ae451384cb086a16941f68afb0c0e286c2e789d685730fec3d4415d9432131c21884bb143e057417088f511f2289c51084351436132c15c42e1944e286c21a84cb095d05760ae845085770b740de42b98cee0f8430a86c305720aec19c82e110f9115612c8a2082bb131c50f8455142605742658af90c6e2e2c0a9860508ad132e513848b142d131e2638450837310e41fb854308f2183c44782dd02a619842df8603023e06e415644c7871610c65068431144912fe142810e863f2d2c05c83dd063e18ba25bc43504f110c62188a09143e1d745138a17086a06ac1e7897a896301cc2bc800c886311442188a2488ef2c9c23b44af87da181c4eb82e30c6a1c9c15b89a502820842091c12b024511de0d5845e88e706444664463857a15ca22fc0f501e6054c07b888f015e14ec26e84c688af04ac0eb4455886a10e450a40d981b2063a228ca2104b2285a218ca090862285a219c2b7075910c63138a23032a) (ReplayFast.packedGroup 6 0xd64077409393b2024c51b411b83960b640588027028e1bf2049c0931456046c0fe8a390f5a036a08dca2b1462094c19d8a3503b628e43c182e30d8628ec08d8a2d04920dfc333424985c61b0c51d8479050a09241ee8a3f01ee105a0edc33b146a290409887b7147e08d40d58a2d130213a42dc81db01ea28ec0a983da867712f451c878308ad0c8e40780ae8127024c51581fd14720b8c06d833b147e046c5168a3103560c8a19dca2b03fa28e41c580da864702b43b5867903ce054c0af83230c79024e0498a311456290411d8a2c81270e8419d8a310126269c51a8a3d1456260414684e90c8601440988a090ec6079c1f283d507c211e4226844b02560adc13785810bb50f864c08a2b14760a6c0868101084212643e143d5934e01041468271013a17b416e8551056a0ac427f800b06e20b1c51d80f7039a13bc05743a1897a0cee518833b1472094c1718a350f061b0c40b8a3b06ff0adc15e82110282269a19dca3107aa12ec1298909120e28e43c182e3102e16341f68b0b06fe0e84598857705ea0cec43e43d5892618341298a390f0628ec17182451301077e174847907ee02bc1ee835907aa0b1c3b881de84ab15bc0208254852b0b2414a815a83c30b2c15c4085851e0212048c2e3007607842c380f70bf2024421743db8f32223c174881308250efe24289d08757121456243a5886e1d1a1cec2e30e4d0e6653d843915450e162458ade86fb0b6415c426784ce18721bcc28f157d0dbe21c863e86d30a3c1f0435b82062144255864686af10dc271434992f60a3450c40a989122812051c0a901450c8e142813e863f2b544e48185886e122c0c2431d8a6e0ffc04942d785ae0c8c5d04317890a2b42172c43915950b6e2e583570bc106e60288a1a816b0b643d8407f830206e453c405f80be066c05a405f8642017c259807f00950b36571848715c90afe34f8aaf09062aaa111c40304be113a0bac28d044500a616c81cb02821afc0ba8028854f19c439282dd056e05aa133c2d309e50966334856e84ab2ce401d425389162902049c0930215091e14782468127187416986bf074a0504049835a848f0d2413f4245851e15b2111c57107d9084e16382b0841f1eac32683e9013d00de05b8036840b040c14882050fe2002c20f80110b8e011a0c6c479093a08420c5c48b133d004e0c6818b0025081e245827883bb04b408e40db81b6007451d41d5890a1a7c536801d1479074e2ee8a54839b1e64123860e837310e421b8aa6835309143ef844c834f014450f4171890a05c20cfc05114a5061e0288a2e82e706645b04147828e207a05ec0bd02e506160f18212830310e421a8a7c82e705cc2418481156d05ce55984871569052e23c83fd0422112c0a583e48247035c172411f83a6095208cc1730399007606b801c81df07540ee40e7880e12d206dc01d146228dc00e80db145a276417182590cf2054c1c2898081b7007427c81310f5228fc0d58051033e2762056c05108a1029e0288454812b03ec129408d88220602045c5a511262be201ec52f0ead007605381fd011a1144045801d015a279c4fe84391402061c13c401d8116007401e83fb0f52281201ec1fd0116029c0468451007a12240fe811913f9022e00e80a703fa023422884f9012a036c04580e715b2111c265812b01de272a073c9970a2e272c16c81cb01620a4c3b640db812a007405381fd011a114408f813101b606ac09140db83fa039c17181850cf21dac27d8153025603d431e85b3050a0b94586810f01b62b820c2ca8b063a099c2dc8195166215dc25f8a8c823f025400e80a703fa023422883fb023e048e3d4812282db12145464123951e19e43b5815302561b344ce411f823e05b40a9812282db0b8c0d584bb0c7a0a1408bc10f063d025605381fd012a045c0b681310f522b4a0b6c489159610e416f8ace822f07f408b838b15a5045e5658439095d02560fe808d08a2025454284fb159d025600e80a703fa0234228809507f61e8c569409583562a140f986790ed6054c09580f50b662c344ca846101f2036c568401d822e02540fe80a7003a27f40c2848902da10e45008a0501f609dc1cc416d891205b20c2c43904f2280408c816d940a10340dc4119887218440d384770b51045e00e89f8815b19e43b5815302561b3c5004095803a07f40468451007b279c33c876b02a604ac3668976803b007404a81fd014e02b421c8157014e023427c803d01162b3c0538439095e2b4c09887a2815b2af40ab800f022e2b2c4ad8ad912ae1b5c056803c822f045c09887a315b9045e0ab81ab0912211c10785b30b6e2c342e08479022e06140ca8119062e2b6a08bc0e1022e05b204ac1fd011a114400e8609012a2a02073ca8909f62b6204ac01d03fa023422880950c122a1417180e70322172c189809d03130a344c640e7931a0e742b740bf84a202fc442409583fa023408f8450807b03ec23a401d812a029c0fe808d09f200744e5803d01170b8c111843902ae062c0c48af8807b272400ec09502ae029c04684f9025a039c21c808b0b7e170c2de858515de15fc5be8607161a007455d82e30c6a03d425c803d057e06a41b440e783fa145c4cb409583fa02342288095136e1dac095867902a61b344b9409583fa0234228811f040e1dac27d8095158604ac0738998812b)) (q (ReplayFast.packedGroup 6 0x1442dc8a19062219c439282dd05a600ec4e28041132504661fe8366822f152c288825f08990426027810900a2284c338872505ba0adc0aa4109809e205454781ab13ce041c54482e300ae054c0c4863c80af11e444781090f32152c17583010445001608383fd0466051c08c800501d1013e540802d809e007404980570059043e18b8a9c805b013c00e8093005a08fc20484bd01cb2a14172814a80af013c2048057035d00b6027801d0126102402b81af005902fe26d89ee80b3050c05f8262805b013c00e8093047e013c00e809300ae00b44f784bd009e00740498057005a0164027801d0126015c0168aa280b3094c53d4057891e015c02c402d809e0074049823f005a07140728123140103960e2802d009e007404984bd01ca094c56c80e795ba2b6c042899681cb071401680af95162a3c5468085131900b6016804f003a024c20481070676013c01681c50a3602bc16b82d5052a28140d581170212152414281530c1e0b7431e40af838a013c00e8093020e102405782d705aa045c23c8295050a167c2a48b850c1e03dc16e8b1f107102be0e2804f003a024c083840915120b5c16a811708f20a54142859f021215dc5c281530bfe03dc115402d809e00740498409005a11fc05781af00b30c9407340578812043a016c0e513de013c00e809301ca10240b7813b14f60f9c1cc804f003a024c20483e70716081c2e282d9029a072c021805900ae00b2087c325021e22840d0865a835f1ea401e416f809e0074049823f01ca02bc53d89ef1552055c4c789bf02020a3c0b7412392ee048c50240b5851e02d2091c0851405039605380af809e007404981c5015e11fc01e832510da228429980e4815f06bc057812308720ed2091c0af009e00740498123055e27ba091c0af009e007404982af079102be0e2821905260a140d78123009e007404981070f5a167c4f38a890aee17fc59382d7015e0a5407b84a7021105b60b68a7a8433013c00e809308121e8c08b41c5809e007404984090f5106be027801d0353024c0b8c4090541057612f832e8247013c00e8061847e024a027c061047e013a04fc13d08f20852030c4bd00c101ce1c28aa280c3024c0398061080a1edc5518add0356043c142832513fa265c068804105c2272a030c07300c2024c56c8adb154606544cb81c5159501ce030809300e6027c2028325021e1edc1428265024610d42e28a0101f616942a9842109822812091cae5155e2bac07d86590b722cc42bb8a06813f027c21a80610126013c15f85a9037e048c0468aa8813f01cc030809315ca2ba4557899f032a0712039c061012601cc20287b704ca2b3c56a84b7153901ce0308093159e2b4456a8995153a10d40b840618126027c192810f02260a140308add1546265c0d580f9019e03cc2dc8579001a27f40398051008201740ae80b11395018604f810f050a013c306811308fe0fec04981a900c2267c4bb84350c7d0186087829305ae0a540848153064a0a1403041a9932a2b4c54e80f90356033c01489f900822722030c0f9118203c40c885b90962018204fc093013e2b6c4cb82d705aa0a5408481531182065455141098f320ef4447409f813e183420583fb0126124c084843505ae0b5423c82b9052a0adc2a683a30492183a084c60d09262ba4557899f032a23040a983a305ae0b5414a40b58082141c2bb409f809e0fec04989f9132a03e454e83a901be01442d7815d0afe0b5c23c837d03ce0f94226844b139204ac184404f809e100408480b50596193404f8ba10f620f0205ac0b502120b440498779151609e453d40b5880202d4165864d013e2e843d88219061a0a7c05a82cb0f62078205ac0930ef2042420080b50352043c3d887b7050a0adc13282a9035e05cc500823515c506be56f8ad50cce281a0d4c2bf035d02d620080b5057e06a4154817314020cd456742a993de0b7c55441a9857e2b5419a8a0682130b5416b8295080202ec23c81a9016a0aa41de888f0b2e042405784a310be1132154c4790f421e6403b8109064506a623c80bb08020df424983a30b2e217c0d441af855204b40d782df139d0cd616f863f15b10aa619a834701f61594154434795c2120c5724335838217dc58683468553280c2418a068493054c16e83350551013e02783cb0ef2013c1e5824901de2a242048a85057e18fc4f343cb81de1024165864d013e2e841e0c219061a0a7a124c777009e09221dac1a71545092607782bf0812092414b80ef057e10244f781e30c6e170408e812b01d217941d0c8d10c490e2e14b89ec82970a5c4fc404f87161de41d0804f0716041c07782d70812102c05d84790296124c1e582b70f42153c16e888f02a6198430182a915110b5616a829309350e86542804f87161de4077838b009e041c16b83a084932b7c1248a068743102420580bb08f2124c1e5824b0f42153c1f282dd111e11340a9812b0cc2163a1c5c1e101df0c94436810f11421ec40d083b5089203ba027c10705ae102405d847902960f2c24982b704961e842a783e505ba223c22681530256013c565433b82720cea1bfc40f048d0cee0018505025204cc0f6804a855f102414b424982ae102403c8248840f1024103425388120d9a124c2bf06cd081e07683c103b704ac07b856482e710dc1034147855e041e083817281df) (ReplayFast.packedGroup 6 0x27e002840f081628ec5718acf003a1204572899901962b6417d84350b62027c1f640cb8816103c5718acf000a28ec4cc828d003a2b940658005081628ec4cc80f9139e2804020851700162a2c2bc822881970c745008a8b046a032621b8034817f13f415940af891629c2054c76b025609844c34037850a02e201aca9d006a02a400e8037015e02a400e886504c900de1f686370382170458680bf013e25d401b8115066626443a68978817f070458689bf025a17dc3118974815f00d405480af03822c341f6809f131d02be054801d057d02a60028a30806f02c431b85c107da0c440ab85f7165e04ac0ec8025110a00fc01b409f81f20a3423980c4811f2b1c2438ac881170fe43294089886a27c203cc04b08fa088a02ac0550a2a11b202bcadd15b62b640448996808b0ad41b881cc807b270421a89bc8027066408f80ea800b100c0028013027a03b2002c4030342004c002803d000a004c0d0809e807b04f41d080d28027001400982bf03420fac1688407015e1582009c02d00262a040168a97000a2b2411d89f48027004c53d898f13de0014557843702ae0a5c2fe83fd1551004e022800500262b5411d89f8802701140098005007a21b445081a1025603dc2eb840700ae281c21b81e3023a1edc2df84291409015e0ab80af086e27544cf804116e900f60228013000a00f44bb8a07086e05d201ec013000a01e4073813100ae10dc572803d09d216e203cc23b133d015e0ab808a808b26344f38a850026175c14689b7008204c402288a101ee033c0d587b7151d01160098131136e2a3427485b90c8600f454581010a46082454785750bea0dfa01ec005020e02ec01d849301d603b407b825f01e2153c3dc403b88f20ff410a80e304be077c3d04013880600f402b803b00f2004c0f18437008a00142d48637019615a43028153023a04ac04781d7014d023e02786fd06be165203cc057000a2b7c0028367140d015e00980050ef22a2453d814d0c6e18140288a130dfa0adc542863513cd013e05888af014901160ce814901d9004e2018012807b001403f8a7b052e27ba009c0e5007a004c0028779052e00ec4d183ed16fa0a5c402828d12ed00ee0028779007500f600980050ef226dc4f3839d151100d60168a96802700b402789f5005a00140e18296800b100c002847f002600d409d8139035e21b4450813308b6047c0474035800a0fac01a81af034229ec05789ee806b00141f581af03421ea40544013808a004c08780048027004c01a814d10d900d60098005005a00f407f811700ae00d45544057822e00b400280ff002600f42428ae1006b1da408240138026213402b8035000a00b401e80ff15462aa414589bf100a17b457d8aef0aa6103c123898e80af004c01a8005005a213424283eb01fe0efc56d8ae1057a0a2c33380be8027004c022c0350191004e01a800508fe00b401e816d01fe004c5518aa90a86041407b80eb01d206640958045034a0f8c0a983b1088205ec118852080270fac00980be806b001401a884d021100d6002810707d6045c01a8a7b00f2054c02b4035822e00d40d0800507d602a60a880af0151045e0028109902a00f207fc3ab152d039e080834b043500162018005153a08fc00280e714f6175c4f78157137e263c0168a97051a095402082dd16e603dc08080eb01d22aa40cc87a104bd039e2018005005a2a5c0738aa3027626fc15e813915462a744f782e300ce2aa4083800300ad039e0028aa314f600141b389ee815f03ac0ed80ec80772a2414b89fc800b08fc002802d007603fc0648abb15a62b3c5688523132900ee002803b01fe032405784390232048c14580e70bae045c0d581090a46040406789d10082280a084c9770212211a08bc28b140a055c08b81011339039e21c80e682472b8c56c8a01108e16e42748998823300b45638ac3158a02144c940af819202ba08bc0f1021315c42dc41058922045a07fc4030f510116248804481fb07ec193403b8806001401d80fd0b4a0a5c07f8a05036625da07fc403052e280207ec00500760324201802d125603f454040c9891e22840d0853300022e5419080c881fb16942d481c115de154c2c18a8b0a821b0c14581090322041407f80fd151e2a340d584df04020b140c781690835042607580f7020b1964547403b880600142488119024604240d0819903820a5c2a0803b01ee03a40a2825f020a151c29085291402185408083290362064426a84dd0942266a022c40f0089048e08c8403005a0a5c4fa4119800a00ec545810113190426201810901d5045e145840f0a86045c0d2822109a60ca426e87c50bd1045e07983190b660ca429c821e821303dc01d410584a2029a01dc2770b49001611f8005114206842478533172a10943434035914204140d0848f020e0ff420684eb02ee150c451804a800b00ec205810707fa00d41fa8479022e223c0028109047208b40dc4035807627e45428acb02ae10e42578ad30a86183c44782dd000a225c1af84e7075a00d201dc03b0816041c1fe802d02322d141fa84790bae045c307888f05ba054c00281090472048c0d580510c7a08b41a44123940a274c12a899c8233041c016881500ae04243d085bb082a02e4181829882130ff412f85d102c100ee084802d08160ff431489f502322af45a28ac7108e))) (q (q (ReplayFast.packedGroup 6 0xd741948283159e14fc55d405f81d601ec3b5812703da015c3b1825d03ce0fdc23c840b015208442788113039a10b421582c700be07fc0e4809680130384075825d036a1dac0928009086a024c0a981e7022a00dc07282290af22df4016889901f604c456c8479081602a410884f1031a0c1c21540fb805a00dc070809301f203c42d98539161a23040c9820513e6270c02085011571039607580e104ba06d40728009812603ec004876b01cd002601b876b022a00fc11480f9087627fc2bc8591113227340208009043a002a07dc0370ed629c411480f5806e023c2748ad481d704940f3800281c303ac11f80e1000a0322076ca530872290a075c23f000a031a073ca7101cb10d453440e1800a034e01b80b5054e298a067ca45086e2982064ca71086e2922063c793149100de01b8997018e033c21a803f1321031e01b80cf01a6261201bc037130d02ee158844308d500de0028093019200dc4ca85df005a264a01bc9951332032406780bb092a044c1e1898f07b601440d5815312f603d401681e70b72264c001857109e200da05dc0c9000a11e41fb8093019e07844cd89930176263c0ca805112f6015c0f3876301520f94095844b01c20adc16385af018e13bc03e8b7d0a5502ee05d80cf0925038e52c843514a5034e21a8988819f033c06980d9800a07f2069c0c9019e114c1a940cf819e08fc06440d183d2179a067c987003a25fc01f897c8193261c06480910872007400281fd147100c614580fb0bc615c42d88b270c862c3c06e86d701e6107420f81b7037a080c0b1822705e200c2064c98d086e267a05ec05100fd02d628d8a5c814f22dc505403f807e027e00e80e4812300740028a2c807f00fc1518778807f024421a809f00a2029c51380bd007e032405a8ae4819310d415b83f113a900fe205843500a2289c09889d5140e02c40a0803f004902f621a82bd140e0b8c0b5899e816b17c42e440a988621f7c10840a7800a290204fc43515a9024621a808e807f11e40f3803f0122054c09481250f0a1afc0f684e5027d007e07d841104f2007421a808f086a03ec151801d140e007c076408f805a2b22042cad7086a2b3202bc2e910e5001e02b80851456027c02b80851456295402b840f0bba001c53183ef011e29a41b789e0811f05c4003408580ae103c0038085011e29241f78a6314d2278421c81d30c7d02564c3852d0169023e02b808514d2103c5378a63000e0fbc0478a71090e10d431f89e0811f015c52a808514d2102c5358a6313c20b8c05480a6810b12f40034057805a001e2078085000a015c04a8a35158e0074564808f017a2af421a864f000d02f602b8085012a103c0028a35003a2b240678a8113ea2b1c55d831d138a2a5c0d58993051e0104068409580ae102c5614057810a103c20580e7003a015c57282cd15c602f4545809515b210d455481ab079e266205ec437019216a40d581e30ad2160c06c83d2812b102c02b8acf010a039c276899880af0214073801d081e0994073808501f60074207805707e60fbc07580bd01a61de41d7809505162a12069c0eb003a034c07681bf01c503b656a84351595038e32285f301f60a2c231827108422b7418984c10b5a038a069c1bf0b5102f6076840f00ae021407380eb003a034c05e80cf0996281a05eca8f125e24ac07d8495017a16e432c8a7a817b0a2c5988b7d0bd20cac13f857304e20e9c05e40d3803a034c56a40ed881e015c04280e701d6177c2e4857913f213fc4ca40eb803a03ac5698ad51392033c54281bf05f60c7456540eb81f600741f983ef05160ebc07589d5019e10d44db85df139503ae14580fb01d615c42d7861d05760372075c28b01f600743bc86ff037e0c4c2ff85f30c8a0a9421080e315ba13042d640e7810a0396002809281c72c3c07d81910842137424640d3819e2a12042c057081629745318a6b010a29240698a6913c20c744d7884d1456261c2f1857b10a1034e2058a6b081e29bc53180d314e2038c4d782bd0196019a071c60906a5034e243843501a502162058a63081e29740428a69087229ac52a85dd01a71b0c065c2e313c102f617682c105ed0216531840b14d60a2c2078a6f0ae202141d28a70810b298c042898680af015c52e8a6d017a29a44c3840b14d6298c2078a6f13c2120426f828b0aee0b8c2fa824500ce14e417e8439056e106c5158a4908e2206205ec05714c62974536840f14de12044c38085017a29c40ba8437063a292205ec9af14da261c531840b14d60a2c2078a6f0902021453889e106b628ac0ba8437013f08fc5244085854e0d4a02bc40f0816015c0028abb146a2b0c5638ac5003a2b240678a81010a0a3c4c94085800a28d456180fb0c8e06fc322405788160014207805715a22b9c5708a3d0516007407d85cd15d2033c54685df15b610d40e085a50a72059202bc40b000a027c20780bd0196015c51f8981010a28c202bc01d01f6015c2ef80d315d6033c54740d38516191c2b8864280af2b7402b81ab1545033e0b980c8819700142078a3715a603ec29880cf073d02f600280db017a032c51b8ad315aa0bec2d88b0f019f065454e40cb8516001406d80cf16fa09c400280db0196033e151864307da10d43c1899f06d22baa065c28b16622df4453857703821694586853912ee00140d9843f147d) (ReplayFast.packedGroup 6 0x281a018c0150566006c00480bf00520e44053803d05620b7401b84e9048616bc38488330c45005601882d30052006c0048015000a011421b8a66808b00145234015808a28440288014808b024c01b843713f6275450e808314cd00f6542843715a900c600d802900120b3c15b803709d205ac2dc82dd056a00c4003837b076e00f4237846702a6110c064804501e203e40494045822203a201ec3ef087900c636c860e805300c40148016806312f4004830e805300dc11f8093045200242748a1b00a200dc11f8093045213a454e401b81b2005e1a98009805201140048031007a014c00b801b008e04ac06e85ad15de03c40a9812903da15440a081e7139227e401b84ff0082002c142813f159d011e00d8029097a2aea00dc029007a00240958031002e12f401b805301ba16bc27485ad15de03c40a9812903da154c57d81e7006e001c05d824705ba09fc142813f1585005e004812b006e00c402980dd0b5e15fc2d68551007a050408a80290546006c02389b10876299c02085db002e182c274800b05ea0e24161401b805200240958037006200f40a0805301ba16bc2bf8a6309d2012415b82cb00be006c4d54049806e0024095803100a603742d78029007a16b453184e903ce012409481ed15f60ac416e826104fe0a1409f820f14bd01260148009025600c401e814100a603742d78049097a017a024c03d02be002409081e70052015c09580370062014c06e85ad0aa2050409b804901c201c40868287027d01c6350850d0a06142435486ab0d5a1114179808680bf00dc02f84e913be01044d6405f93ba01044d54053806e00c4014810301f203dc02b805314d500f60188029006e015c01e80f7020603e40298a4b086e29ca029c3f708f20f745c281df06b2084a01ec029006e00c4004812b01ba16b42d78aef007a10dc023883914ce13a425e8a60808f00240958037006203742d7802913f613a425e89f6807b00240958037006203742d78029007a279427484bd13c500f6004812b006e00c406e85af005200f452384e9008d00f60148267005200240958031097a00dc06e85ad15de03c42d7857f0aa22bec01e82b70bb626d426c89b2807b00a4004812b006200f40d284bd01ba16b457780f102a616bc5be805701c20ac415982e706d6001c0e8805300fa017410b8099049e05ec03884690662104a029c2ff006e2bbc078855115f60c4c1aa80b900a613644054053806e2a0c19e8a7e807b147c01b402981c2024c014803d003a1de201ec0370052002409581410062007431182290b5a2cc42bc8aef00a600f401f89a1005a270c26c89c680a700a4018805f005a014a02fc01d006e0104044803f13f9014e0048037005200c407c812b0c4616b457780f102a604a40f682290af200740f3800b050a04fc01b83bb007e014c1bc8ab880a700dc148828d010900c607080928053038404980e714d229543c98009005229240a089af14c6278404a8a6a8053292409581e70cf2057c3d6813f050a27845318a6d0aee065412d4009801200a40638031087200a4070805300b7007451c4053805200243bc4031805200243bc80090122031c014c009005203840498a49097a24ac02982b7150a016c0188a8080b72a14540803701f213a4146816b0b7209bc16e80f10bda054c57d85510f3213644f44053801200a45428009005203840498a49097a08444958a8100622a2a023c4bd148900a6014804581b2034a014c0e1012610dc5388437006e03e450380f50511005653b84371541004603f8093003a03b2004c0e1006e079c3b580eb04ba024c004801107ee11e420580a908620844278842d08560e6c15b80f703920a141838167002a038c114857916fa002c1378028802b084415b8037024a054c3b5804505ba0054029802916e5005601b826f02d62df41148a50802304940498153006e04341e2804704d6016c008831d05360eec3ce80150452276c02089a8802b00dc5be84e904de00544dd4011822a00dc07188c1045203c42bc8b7d0b662c3429c862304060814008405b84d600dc02d80e3045215e400582910021016e01b831d00920a6c1dd86a2808f00dc092805304522cc4023805b01362a4a02dc02d00bd00a601b805b0112010402f80290079017e54d84351529011e0928153006e011c5b9805b00be00a403a8089811227b203ac037008215dc4de405f93d615dc54a405b824a00dc18e809b13d601044dc405381c6026c5274047806e0eec147809b00232ac421a8aa480130494075825d01c200dc004831d0092026c04b805f021a0a6c07280111356277452f8a5b00820a3c351401181c204940758009063a026c04b825d00be039401b829b021a012400889df135a0354532401181c2049409380eb00120c7404d809704ba06d403d805f01ca00dc14d810d0092015c049811509d20a342d786a30db61e7406f82030322016c3e080470caa195c02985a700ea004419b82c70f75039601b80e10126040c53540d580820a44351409b88020b2c06a87aa812f04940a9803701c21dac09380eb012608a45be8b3111820644004876303ce00b403d805f012e0f9402d81310899016e22e82b50136016a04bc0570ec6049c092876b03ce08dc003809708f611740ad82b50642135a04bc3ff05361134227846706a2129415b82c705ba)) (q (ReplayFast.packedGroup 6 0xce41d388e705f20904061404b81f20a342f685f316fa2bec2a88aef0b620054140800d01e6031406e849706720e9c0dd84c30306080c196859d032d011e146801300c2127c1e380f900c6132404e85ed074e1544577800d02b203cc19f81bb044e130c0c18023865a06b4036861e801f003c51680051491003e0008a7b00be03e44c640018026292452a8001001e011a000ca55135e01440008a0c8043298c0118a370042000c00e831f153a001c0dc4021950a2a7401080351329011e017834e8087065c18d806f0ba50006000818514e100c602880308083011c0094039805a004a01ac017002500c600384508027004c531803114d200d44f082e300d100d652e835314c6261c146803114d200bc0658052802729b40098a5d0cea298c0188a6913c20d3403c4013806a29b433a8a630062004c5344035935e001c1a9403194aa0d3c531845314aa02bc1518987010601d452e402f800e26ba015c18b131d009e0028a688043008c51b400986a6000604f800907ee008401380010ce202d43d185dd05ba006c4c34027813e2952010c09f14c50026010800914c500860048a550012000439282b70ce20b7405a806714d5002600281fd01b60022000c007135e29a44f08001016e298c171802714ba0af402e86030b0a00bc01c400194d227844d780010056298c1718403004e297415e805d00ce1804535857d020e00c401080a2805729a44f08a6305c60d7c015860315f6009c52e8397130d00c600c802f8082261a000c9af14d2298c515802714ba00040ea8013857a004c1468986800300041898533057a09cc03585ef15fe0d7c2e0805b0a4a07640f9807108ca2932013c027005a298a013c02d004e131c53640278802146c53480258cea01e44f04023800a298a010c1eb03e2057200bc0f900bd001e04380070c2e021400b80230042221412b804c8047009400b8007010a1bf430b808700460e3c0ad83b9110a0e1c127804c804b001c01282db004e149c19081f51131009e01380651109009e00b800705b6021c1c3824f1131008e00b8087014a082c0274017800e021437e8017071e0dcc0ad8023059201f2011c0070dfa0adc012801706ea027c534835f0062180457f8085071e0dcc0ad8023039e0c4c1398a5c802f02c405080170043001c04286fd0b960b6c1ca8020802f02940f881eb000e185c01280170096068c0bf826c802f001c12e8898800f021c003824b002e02940f8804e802f099c012808702560d7c01383b906e622140ec8035056e024c0218191005e20f41688016805f01cc0174043810e04ac133835f004e0ee444281d9006a0adc16c83730b960c4c0218073007e2af2021c83d05a200fc5404035804e0f4401a4027804e0f641c7803581621db2017c0491511009e1338007049600d40f88885047a046c013848f1045009e126824b004a068c03f4007829e0094049812b016201640c8800700f6066c293811b0626146419383df0eda0adc5c380ff002d001e0128059005e021c03b80b10346012c470802702f6030413e804305d6001a01ac0870069016601780c1010e01dc05885cb0bc20b6c28c807b02b6012c013817b00870c04003403586ee013a017c08700ee02c444280a103b208340fb835f06ea14741b68373013e29a401a82db02b600bc524403581620284442820d010e07dc1b6826900f6071c0cd8527023603f2003c00708d500960588035029a009201ac0350616010a01ac035010e1bf40138149009e01341ec83d109520dda01ac03507be023402c8617008705f40214035811202c404680590dfa02140ad8395071e00d4293408d80f606642f0408981620dcc270407d80fa149a043c1410c2e1bf41a186be810b185c18586fc805f00bc14e830508d9020e01684bd14d101fe2e588690bc100d603280a0804f02c401381790df9000e001803480f3000c31f4075800605d2038c00303b901ae00187e280d3000c13d4063800617aa02fc00301190176001863480b7000c1174057800622d202ac0030e4d014e00182748093000c5c54047800609e2022c00315f100fe0018620807b000c40b403b800616a201bc0030c6d00c600182aa8057000c15640298006143a00dc00304b1005e0018598802b000c1f6401380062dea008c0030b490026534800500b5000e00a80090026035c22880030021004e00a80090006005c0028a09002301440084003802a00241da8003000a024c001801d007e10d45574003800600540734003802a002401580ad0052006c00a80090806004c09e8139000622740f780d100f211f42678054805700ac11f8a288057295400a800901ae02b2014c029002e00ac00e8092805700c40858141001204d401580b303f100c600480310872029c0188439005228b401f801d030100c60048015143e067c00a80290012287c0c38015003a02f2014c0150012001432580ed034e0054002864b01da002421c88aa803700b400b40158036002401880bf071a2e8400a80290036033c00d80090052005401b831480630054014801b0596033c0188037886e023a018c029002a0b2c0048314802b006c004801505620acc1738007017e0f5c1c6839107261db4018809308061ad40098063089601740d0803b0a161164034806b09aa124a018c029003600c421b8037007a13a42dc80c9044a) (q (ReplayFast.packedGroup 4 0x840068027081203bc0128a6c801b06a4004c093000a29740498005001a29c40028008801b024c0068027000a003c4c380750041003e002800e801b0014006800f89162952006c00b000a247448c8037002a18145be800d005e0af402b8805007e00f41b0836306820bbc1e685a3001e078c52a400f80160014017803d010200dc2ae8045009204bc055801900662782006c00b006e18642e082a309f20014506836509ea07941c082b7005204ac20187668017003c006800b152e004401a89928023003c009802d0016003c00980051469003601c800e8017003c0058013131e0184008801b003a00545be80210082017c07b8973100a003414283dd14010076009801d04ca0afc245801f15ca13ac1d9805e803700444c78013000a0a8c01840118026263c030801d0056265c0098061002a00840208571050a2664211805e801b0b8c009801d00aa0af4033847f057e022c320400b801e008400980050126011c146801301f2002c2b7801b02d617d42ff83830aea2c34593800d018a037407983450376125c10181830085002e009804700160a34025826f070600442d680c5092e03e4066800d0af215d42dc85f502b203cc1408227036e130c0c18339074e008a005c28d0026011c025826f01f22bec2a88aef05021364006800b01e6) (ReplayFast.packedGroup 1 0x50002000c00b80090006002c002802b133e01444bd803b0ad2001c1ab89728013027c00040038002000c00540018002001604980050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18882 : (runProg 6 (evenMask 217) (s18882,get4 s18882 0) p18882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h89 h105 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s18882 := ⟨⟨⟨⟨⟨⟨Z158,Z5570,Z158,Z158⟩,⟨(R u32 Z1523 32),(R (R (R Z7152 u41 41) u71 71) u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u118 (R u113 Z2554 113) 118),Z3661⟩,⟨⟨Z618,Z5839,Z618,Z618⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7645 u41 41) u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u49 Z2895 49),Z3885⟩,⟨⟨Z999,(R Z6358 u89 89),Z999,Z999⟩,(R u112 Z2058 112),Z3113,Z5058⟩,⟨⟨(R u9 Z1257 9),(R (R (R Z6799 u41 41) u68 68) u105 105),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u48 Z2351 48),Z3378,Z5291⟩⟩,⟨⟨⟨Z289,Z5661,Z289,Z289⟩,⟨(R u32 Z1574 32),(R (R Z7468 u41 41) u105 105),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2652 u50 50) u51 51),Z3741⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5872,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1870 u68 68),(R (R Z7704 u89 89) u99 99),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R Z2968 u50 50),Z4788⟩,⟨⟨Z1070,(R Z6428 u83 83),Z1070,Z1070⟩,(R u74 Z2178 74),(R Z3153 u117 117),Z5136⟩,⟨⟨(R u74 Z1353 74),(R Z6893 u71 71),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u48 Z2402 48),Z3456,Z5335⟩⟩,⟨⟨⟨Z354,Z5717,Z354,Z354⟩,⟨(R u32 Z1632 32),(R (R Z7551 u41 41) u105 105),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u118 Z2775 118),Z3794⟩,⟨⟨(R u75 Z763 75),(R Z6020 u68 68),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1942,Z7747,Z1942,Z1942⟩,Z3009,Z4868⟩,⟨⟨(R u118 Z1131 118),(R Z6536 u99 99),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u48 Z2253 48),(R Z3236 u55 55),Z5179⟩,⟨⟨(R u32 Z1426 32),(R Z6991 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2437 112),Z3521,Z5378⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5776,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1654 96),(R Z7596 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u119 Z2831 119),Z3860⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6136 u71 71) u99 99),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1988,(R (R Z7820 u41 41) u105 105),Z1988,Z1988⟩,Z3061,Z5013⟩,⟨⟨(R (R Z1195 u71 71) u83 83),(R (R Z6630 u41 41) u105 105),(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,Z2303,(R u112 (R u96 Z3309 96) 112),Z5230⟩,⟨⟨Z1483,(R (R (R (R Z7100 u41 41) u71 71) u83 83) u105 105),Z1483,Z1483⟩,(R u112 Z2482 112),Z3616,Z5417⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5576,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1535 32),(R (R Z7404 u41 41) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2558 113),Z3670⟩,⟨⟨(R u9 Z624 9),Z5849,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1820,(R (R Z7660 u41 41) u105 105),Z1820,Z1820⟩,(R u49 Z2908 49),Z4741⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R (R Z6375 u41 41) u105 105),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,(R u112 Z2070 112),Z3120,Z5068⟩,⟨⟨(R u9 Z1266 9),(R (R Z6817 u68 68) u83 83),(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u48 Z2363 48),Z3388,Z5301⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5680,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1578 32),(R (R Z7490 u83 83) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2674,Z3760⟩,⟨⟨Z671,Z5946,Z671,Z671⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7712 u41 41) u89 89) u105 105),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2985,Z4794⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z6462,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z2189,Z3158,Z5149⟩,⟨⟨Z1371,(R (R Z6960 u83 83) u89 89),Z1371,Z1371⟩,(R u48 Z2407 48),Z3467,Z5353⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5745,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u32 Z1642 32),(R (R (R Z7571 u41 41) u83 83) u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u118 Z2780 118),Z3823⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6054,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1954,(R (R Z7753 u41 41) u105 105),Z1954,Z1954⟩,Z3031,Z4888⟩,⟨⟨Z1138,Z6560,Z1138,Z1138⟩,(R u48 Z2260 48),(R u119 Z3251 119),Z5186⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z7002 u41 41) u99 99) u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2461 48),Z3533,Z5393⟩⟩,⟨⟨⟨(R u75 (R u67 Z546 67) 75),Z5788,(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,⟨(R u96 Z1658 96),(R (R (R Z7605 u41 41) u83 83) u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u119 (R Z2835 u117 117) 119),Z3869⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R (R Z6144 u41 41) u71 71) u105 105),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u119 Z2017 119),(R (R Z7831 u41 41) u105 105),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3078,Z5019⟩,⟨⟨(R u32 Z1215 32),(R (R Z6652 u41 41) u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2318 u41 41),Z3328,Z5263⟩,⟨⟨Z1501,(R Z7112 u71 71),Z1501,Z1501⟩,(R u112 Z2487 112),Z3620,Z5529⟩⟩⟩,⟨⟨⟨⟨Z261,Z5586,Z261,Z261⟩,⟨(R u96 Z1556 96),(R Z7425 u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2628,Z3708⟩,⟨⟨(R u9 Z631 9),Z5858,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1834,(R (R Z7672 u41 41) u105 105),Z1834,Z1834⟩,(R u113 Z2930 113),Z4752⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R Z6404 u83 83),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,(R u112 Z2076 112),Z3132,Z5080⟩,⟨⟨Z1307,(R (R Z6838 u68 68) u89 89),Z1307,Z1307⟩,(R u112 Z2377 112),Z3432,Z5305⟩⟩,⟨⟨⟨Z309,Z5700,Z309,Z309⟩,⟨(R u96 Z1599 96),(R (R (R Z7515 u41 41) u89 89) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2679,Z3764⟩,⟨⟨(R u74 Z702 74),(R Z5982 u68 68),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7722 u89 89),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2994,Z4817⟩,⟨⟨(R Z1119 u54 54),(R (R Z6468 u41 41) u105 105),(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R u75 Z2225 75),(R Z3184 u54 54),Z5155⟩,⟨⟨(R u75 Z1405 75),(R Z6970 u83 83),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u48 Z2411 48),Z3496,Z5362⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5752,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1646 96),(R (R (R Z7579 u83 83) u89 89) u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u118 (R Z2784 u117 117) 118),Z3829⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6076 u41 41) u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1959,(R (R (R Z7779 u41 41) u99 99) u105 105),Z1959,Z1959⟩,Z3046,Z4914⟩,⟨⟨Z1142,(R Z6580 u99 99),Z1142,Z1142⟩,(R u112 Z2274 112),Z3260,Z5194⟩,⟨⟨(R u96 Z1452 96),(R (R Z7019 u41 41) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2474 112),Z3568,Z5402⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),Z5815,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z7617 u41 41) u83 83) u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2840,Z3876⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6314 u99 99),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u48 Z2038 48),Z3093,Z5036⟩,⟨⟨(R u96 Z1229 96),Z6712,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2336,Z3337,Z5272⟩,⟨⟨Z1508,(R (R Z7127 u71 71) u89 89),Z1508,Z1508⟩,(R u113 Z2508 113),Z3639,Z5543⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5637,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1560 96),(R (R Z7446 u41 41) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2648,Z3716⟩,⟨⟨Z648,Z5868,Z648,Z648⟩,⟨(R (R Z1866 u68 68) u99 99),(R Z7691 u89 89),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,Z2958,Z4774⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R (R Z6421 u41 41) u83 83) u105 105),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,(R (R Z2158 u10 10) u41 41),Z3141,Z5087⟩,⟨⟨(R u74 Z1347 74),(R (R (R Z6863 u41 41) u68 68) u105 105),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2387 112),Z3437,Z5311⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5706,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1606 96),(R (R Z7539 u41 41) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u49 Z2700 49),Z3771⟩,⟨⟨(R Z747 u11 11),(R (R Z5996 u68 68) u99 99),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1925,(R Z7733 u99 99),Z1925,Z1925⟩,Z2998,Z4861⟩,⟨⟨Z1126,(R (R (R Z6508 u41 41) u89 89) u105 105),Z1126,Z1126⟩,(R u48 Z2243 48),Z3207,Z5168⟩,⟨⟨(R u32 Z1418 32),(R Z6982 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2431 112),Z3505,Z5370⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5770,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1650 96),(R (R Z7587 u83 83) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u119 Z2821 119),Z3842⟩,⟨⟨Z894,(R (R Z6120 u71 71) u83 83),Z894,Z894⟩,⟨(R u118 Z1969 118),(R (R Z7797 u41 41) u105 105),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3050,Z4932⟩,⟨⟨Z1162,(R (R Z6602 u41 41) u105 105),Z1162,Z1162⟩,(R u112 Z2285 112),(R u48 (R u32 Z3283 32) 48),Z5206⟩,⟨⟨Z1466,(R (R (R Z7088 u41 41) u71 71) u105 105),Z1466,Z1466⟩,(R u112 Z2478 112),Z3579,Z5407⟩⟩,⟨⟨⟨(R Z591 u10 10),Z5827,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7635 u89 89),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u119 (R u118 Z2867 118) 119),Z3880⟩,⟨⟨Z992,(R (R Z6323 u41 41) u105 105),Z992,Z992⟩,(R u48 Z2045 48),Z3105,Z5043⟩,⟨⟨(R u96 Z1241 96),(R (R Z6782 u68 68) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2343 u105 105),Z3357,Z5287⟩,⟨⟨(R Z1515 u89 89),(R (R (R (R Z7138 u41 41) u71 71) u99 99) u105 105),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u113 Z2550 113),Z3645,Z5551⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5571,Z159,Z159⟩,⟨(R u32 Z1530 32),(R (R (R Z7155 u41 41) u71 71) u105 105),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u118 (R u113 Z2555 113) 118),Z3663⟩,⟨⟨(R u9 Z619 9),Z5842,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7646,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u49 Z2898 49),Z3886⟩,⟨⟨Z1005,(R Z6366 u99 99),Z1005,Z1005⟩,(R u112 Z2061 112),Z3114,Z5059⟩,⟨⟨Z1258,(R (R (R Z6807 u68 68) u83 83) u89 89),Z1258,Z1258⟩,(R u48 Z2359 48),Z3380,Z5293⟩⟩,⟨⟨⟨Z293,Z5668,Z293,Z293⟩,⟨(R u32 Z1575 32),(R (R Z7471 u41 41) u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2659,Z3756⟩,⟨⟨(R Z667 u73 73),Z5879,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1871,(R (R (R Z7705 u41 41) u89 89) u105 105),Z1871,Z1871⟩,Z2973,Z4789⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z6440 u83 83),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,(R u74 Z2180 74),(R Z3155 u117 117),Z5137⟩,⟨⟨(R Z1355 u89 89),(R (R (R Z6894 u41 41) u71 71) u105 105),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2403 48),Z3458,Z5336⟩⟩,⟨⟨⟨Z377,Z5720,Z377,Z377⟩,⟨(R u32 Z1636 32),(R (R Z7567 u83 83) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u118 Z2776 118),Z3799⟩,⟨⟨(R Z774 u71 71),(R Z6030 u71 71),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R Z1945 u54 54),(R (R Z7748 u41 41) u105 105),(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z3015,Z4880⟩,⟨⟨Z1133,(R (R Z6542 u41 41) u105 105),Z1133,Z1133⟩,(R u48 Z2254 48),(R u119 Z3248 119),Z5183⟩,⟨⟨(R u32 Z1430 32),Z6993,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2456 48),Z3524,Z5380⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5784,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1655 96),(R (R (R (R Z7598 u41 41) u83 83) u99 99) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u119 Z2832 119),Z3861⟩,⟨⟨Z920,(R Z6138 u71 71),Z920,Z920⟩,⟨Z1990,(R (R Z7821 u41 41) u105 105),Z1990,Z1990⟩,Z3067,Z5014⟩,⟨⟨(R u32 Z1203 32),(R (R Z6632 u41 41) u105 105),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2309,(R u112 (R u96 Z3310 96) 112),Z5242⟩,⟨⟨Z1484,(R Z7108 u71 71),Z1484,Z1484⟩,(R u112 Z2483 112),Z3617,Z5507⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5581,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1546 96),(R Z7411 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u119 (R u113 Z2602 113) 119),Z3671⟩,⟨⟨(R u9 Z625 9),Z5851,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1821,(R (R Z7667 u41 41) u105 105),Z1821,Z1821⟩,(R u49 Z2911 49),Z4743⟩,⟨⟨(R Z1037 u83 83),Z6392,(R Z1037 u83 83),(R Z1037 u83 83)⟩,(R u112 Z2071 112),Z3121,Z5071⟩,⟨⟨(R u9 Z1270 9),(R (R Z6818 u68 68) u89 89),(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u48 Z2364 48),Z3394,Z5302⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5685,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1579 32),(R (R (R Z7494 u41 41) u83 83) u105 105),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2675,Z3761⟩,⟨⟨(R Z694 u10 10),(R Z5954 u68 68),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z7715 u41 41) u89 89) u105 105),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2988,Z4797⟩,⟨⟨Z1095,(R (R Z6465 u41 41) u105 105),Z1095,Z1095⟩,Z2197,(R Z3179 u54 54),Z5150⟩,⟨⟨Z1375,(R Z6961 u83 83),Z1375,Z1375⟩,(R u48 Z2408 48),Z3488,Z5359⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5746,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1643 96),(R Z7572 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 (R Z2781 u117 117) 118),Z3826⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6066 u99 99),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u118 Z1956 118),(R (R (R Z7769 u41 41) u99 99) u105 105),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3032,Z4899⟩,⟨⟨(R u118 Z1139 118),(R Z6570 u99 99),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u48 Z2261 48),(R u119 Z3252 119),Z5188⟩,⟨⟨(R u96 Z1446 96),(R (R Z7009 u41 41) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2465 48),Z3534,Z5395⟩⟩,⟨⟨⟨(R u75 (R u67 Z547 67) 75),Z5791,(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨Z1712,(R (R (R Z7612 u41 41) u83 83) u105 105),Z1712,Z1712⟩,(R u119 (R Z2836 u117 117) 119),Z3873⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6148 u71 71),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z2025 u71 71) u99 99),(R (R Z7832 u41 41) u105 105),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,Z3080,Z5020⟩,⟨⟨(R u32 Z1216 32),Z6662,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2330,Z3331,Z5267⟩,⟨⟨Z1502,(R (R Z7118 u71 71) u89 89),Z1502,Z1502⟩,(R u49 Z2499 49),Z3632,Z5537⟩⟩⟩,⟨⟨⟨⟨Z262,Z5597,Z262,Z262⟩,⟨(R u96 Z1557 96),(R (R Z7427 u41 41) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2645,Z3710⟩,⟨⟨Z634,Z5861,Z634,Z634⟩,⟨Z1856,(R (R Z7688 u89 89) u99 99),Z1856,Z1856⟩,(R (R Z2942 u89 89) u105 105),Z4754⟩,⟨⟨(R Z1041 u68 68),(R Z6410 u83 83),(R Z1041 u68 68),(R Z1041 u68 68)⟩,Z2136,Z3134,Z5081⟩,⟨⟨Z1312,(R (R (R Z6841 u41 41) u68 68) u105 105),Z1312,Z1312⟩,(R u112 Z2378 112),Z3433,Z5306⟩⟩,⟨⟨⟨Z310,Z5701,Z310,Z310⟩,⟨(R u96 Z1600 96),(R Z7516 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2680,Z3765⟩,⟨⟨(R u74 Z714 74),(R (R Z5986 u68 68) u89 89),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7730 u89 89),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2995,Z4818⟩,⟨⟨Z1122,Z6470,Z1122,Z1122⟩,(R u75 Z2234 75),(R u118 Z3189 118),Z5156⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z6972,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u112 Z2428 112),Z3498,Z5363⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5761,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1647 96),(R (R Z7580 u83 83) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u118 (R Z2785 u117 117) 118),Z3830⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6080,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u118 Z1960 118),(R (R (R Z7780 u41 41) u99 99) u105 105),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3047,Z4916⟩,⟨⟨Z1148,(R Z6592 u99 99),Z1148,Z1148⟩,(R u112 Z2279 112),Z3264,Z5198⟩,⟨⟨(R u96 Z1456 96),(R (R Z7020 u41 41) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2475 112),Z3569,Z5404⟩⟩,⟨⟨⟨Z565,Z5816,Z565,Z565⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7622 u83 83),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z2864 u54 54) u55 55),Z3877⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6318,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u48 Z2039 48),Z3101,Z5038⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z6724 u41 41) u68 68) u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2337,Z3339,Z5273⟩,⟨⟨Z1512,(R Z7129 u71 71),Z1512,Z1512⟩,(R u113 Z2512 113),Z3641,Z5544⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5651,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1561 96),(R (R (R Z7454 u41 41) u99 99) u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2649 u50 50) u51 51),Z3719⟩,⟨⟨Z654,Z5869,Z654,Z654⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z7696 u89 89),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,Z2959,Z4775⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R (R Z6422 u41 41) u83 83) u105 105),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R (R Z2159 u10 10) u41 41),Z3144,Z5107⟩,⟨⟨(R u74 Z1349 74),(R (R (R Z6866 u41 41) u68 68) u105 105),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2388 112),Z3439,Z5312⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5707,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1607 96),(R (R Z7546 u41 41) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2705 u54 54) u55 55),Z3773⟩,⟨⟨Z748,(R Z5998 u68 68),Z748,Z748⟩,⟨Z1929,(R (R (R Z7734 u41 41) u99 99) u105 105),Z1929,Z1929⟩,Z2999,Z4862⟩,⟨⟨Z1127,(R Z6512 u89 89),Z1127,Z1127⟩,(R u48 Z2247 48),Z3211,Z5170⟩,⟨⟨(R u32 Z1419 32),(R (R Z6983 u89 89) u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2432 112),Z3506,Z5373⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5772,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1651 96),(R (R Z7588 u83 83) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u119 Z2822 119),Z3854⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6122 u71 71),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1972,(R (R Z7800 u41 41) u105 105),Z1972,Z1972⟩,Z3051,Z4942⟩,⟨⟨Z1165,(R (R Z6603 u41 41) u105 105),Z1165,Z1165⟩,(R u112 Z2287 112),(R u48 (R u32 Z3284 32) 48),Z5211⟩,⟨⟨Z1473,(R (R (R Z7096 u71 71) u83 83) u89 89),Z1473,Z1473⟩,(R u112 Z2479 112),Z3613,Z5413⟩⟩,⟨⟨⟨(R u75 (R u74 Z594 74) 75),Z5833,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z7636 u41 41) u89 89) u105 105),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u119 (R u118 Z2869 118) 119),Z3881⟩,⟨⟨Z993,(R (R Z6324 u41 41) u105 105),Z993,Z993⟩,(R u48 Z2047 48),Z3107,Z5052⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z6786 u41 41) u68 68) u105 105),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2344 u105 105),Z3359,Z5288⟩,⟨⟨(R Z1517 u89 89),(R (R Z7144 u71 71) u99 99),(R Z1517 u89 89),(R Z1517 u89 89)⟩,(R u113 Z2551 113),Z3647,Z5562⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5574,Z160,Z160⟩,⟨(R u32 Z1532 32),(R (R (R Z7156 u41 41) u71 71) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2556 113),Z3665⟩,⟨⟨Z621,Z5846,Z621,Z621⟩,⟨Z1818,(R (R (R Z7653 u41 41) u99 99) u105 105),Z1818,Z1818⟩,(R u49 Z2902 49),Z4733⟩,⟨⟨Z1028,Z6370,Z1028,Z1028⟩,(R u112 Z2065 112),Z3115,Z5062⟩,⟨⟨(R u9 Z1260 9),(R (R Z6810 u68 68) u83 83),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u48 Z2360 48),Z3384,Z5297⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5669,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1576 32),(R (R Z7472 u41 41) u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2663,Z3758⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5907,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1874,(R Z7706 u89 89),Z1874,Z1874⟩,Z2978,Z4791⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z6454,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,(R u74 Z2182 74),(R Z3156 u117 117),Z5143⟩,⟨⟨Z1360,(R (R Z6939 u41 41) u105 105),Z1360,Z1360⟩,(R u48 Z2405 48),Z3460,Z5338⟩⟩,⟨⟨⟨Z378,Z5729,Z378,Z378⟩,⟨(R u32 Z1638 32),(R Z7568 u83 83),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u118 Z2778 118),Z3800⟩,⟨⟨Z777,(R Z6050 u83 83),Z777,Z777⟩,⟨(R Z1948 u54 54),(R (R Z7751 u41 41) u105 105),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3018,Z4881⟩,⟨⟨(R u118 Z1134 118),(R (R Z6544 u41 41) u105 105),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u48 Z2255 48),Z3249,Z5184⟩,⟨⟨(R u32 Z1432 32),(R (R Z6994 u41 41) u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2457 48),Z3525,Z5381⟩⟩,⟨⟨⟨(R u75 (R u67 Z543 67) 75),Z5785,(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨(R u96 Z1656 96),(R (R Z7599 u83 83) u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u119 Z2833 119),Z3866⟩,⟨⟨Z922,(R (R (R Z6142 u41 41) u71 71) u105 105),Z922,Z922⟩,⟨Z1992,(R (R Z7822 u41 41) u105 105),Z1992,Z1992⟩,Z3068,Z5015⟩,⟨⟨(R u32 Z1209 32),(R (R Z6647 u41 41) u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2315,Z3320,Z5251⟩,⟨⟨Z1486,(R (R Z7109 u71 71) u99 99),Z1486,Z1486⟩,(R u112 Z2484 112),Z3618,Z5525⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5582,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1547 96),(R (R (R Z7416 u41 41) u83 83) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2603 113),Z3675⟩,⟨⟨Z628,Z5852,Z628,Z628⟩,⟨Z1822,(R (R Z7670 u41 41) u105 105),Z1822,Z1822⟩,(R u113 Z2921 113),Z4745⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z6396,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,(R u112 Z2073 112),Z3125,Z5072⟩,⟨⟨(R u9 Z1273 9),(R (R (R Z6822 u41 41) u68 68) u105 105),(R u9 Z1273 9),(R u9 Z1273 9)⟩,(R u112 Z2375 112),Z3395,Z5303⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5686,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1580 32),(R (R Z7505 u41 41) u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2676,Z3762⟩,⟨⟨Z695,(R (R Z5978 u68 68) u83 83),Z695,Z695⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z7716 u41 41) u89 89) u105 105),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2989,Z4798⟩,⟨⟨Z1101,(R (R Z6466 u41 41) u105 105),Z1101,Z1101⟩,(R (R Z2212 u11 11) u41 41),Z3181,Z5151⟩,⟨⟨(R Z1383 u11 11),(R (R Z6962 u83 83) u99 99),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u48 Z2409 48),Z3489,Z5360⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5747,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1644 96),(R Z7576 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 (R Z2782 u117 117) 118),Z3827⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6068 u99 99),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1957,(R Z7770 u99 99),Z1957,Z1957⟩,Z3035,Z4902⟩,⟨⟨(R u118 Z1140 118),(R (R (R Z6574 u41 41) u99 99) u105 105),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u112 Z2269 112),(R u119 Z3254 119),Z5191⟩,⟨⟨(R u96 Z1450 96),Z7015,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2471 48),Z3555,Z5396⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5801,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1723,(R (R (R Z7615 u41 41) u83 83) u105 105),Z1723,Z1723⟩,(R u119 (R Z2837 u117 117) 119),Z3874⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6294,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u48 Z2032 48),Z7852,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3081,Z5029⟩,⟨⟨(R u32 Z1219 32),Z6664,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2331,Z3333,Z5269⟩,⟨⟨Z1506,(R (R Z7120 u71 71) u89 89),Z1506,Z1506⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3633,Z5540⟩⟩⟩,⟨⟨⟨⟨Z263,Z5616,Z263,Z263⟩,⟨(R u96 Z1558 96),Z7433,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2646,Z3713⟩,⟨⟨(R u9 Z637 9),Z5862,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1858,(R Z7689 u89 89),Z1858,Z1858⟩,Z2946,Z4758⟩,⟨⟨Z1042,(R (R Z6414 u83 83) u99 99),Z1042,Z1042⟩,Z2150,Z3135,Z5082⟩,⟨⟨Z1316,(R (R (R (R Z6849 u41 41) u68 68) u99 99) u105 105),Z1316,Z1316⟩,(R u112 Z2385 112),Z3434,Z5308⟩⟩,⟨⟨⟨Z320,Z5702,Z320,Z320⟩,⟨(R u96 Z1601 96),(R (R Z7524 u41 41) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u49 Z2698 49),Z3767⟩,⟨⟨Z721,(R Z5992 u68 68),Z721,Z721⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7731 u89 89),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2996,Z4848⟩,⟨⟨Z1124,Z6486,Z1124,Z1124⟩,(R (R Z2236 u99 99) u105 105),Z3191,Z5157⟩,⟨⟨Z1413,(R Z6973 u99 99),Z1413,Z1413⟩,(R u112 Z2429 112),Z3500,Z5365⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5764,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1648 96),(R (R (R (R Z7581 u41 41) u83 83) u89 89) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u119 Z2818 119),Z3831⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6110 u71 71),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u118 Z1962 118),(R (R (R Z7781 u41 41) u99 99) u105 105),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3048,Z4923⟩,⟨⟨Z1154,(R Z6596 u99 99),Z1154,Z1154⟩,(R u112 Z2280 112),(R u48 (R u32 Z3274 32) 48),Z5201⟩,⟨⟨(R u96 Z1457 96),(R (R Z7021 u41 41) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2476 112),Z3572,Z5405⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),Z5819,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1749,(R Z7633 u89 89),Z1749,Z1749⟩,(R Z2865 u55 55),Z3878⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6321 u41 41) u105 105),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u48 Z2041 48),Z3103,Z5040⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z6737 u68 68) u71 71) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2341,Z3351,Z5277⟩,⟨⟨(R Z1513 u89 89),(R (R (R Z7130 u41 41) u71 71) u105 105),(R Z1513 u89 89),(R Z1513 u89 89)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3642,Z5547⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5653,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1572,(R Z7460 u99 99),Z1572,Z1572⟩,(R (R Z2650 u50 50) u51 51),Z3722⟩,⟨⟨Z660,Z5870,Z660,Z660⟩,⟨(R (R Z1868 u68 68) u99 99),(R (R (R (R Z7698 u41 41) u89 89) u99 99) u105 105),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,Z2962,Z4776⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R (R Z6423 u41 41) u83 83) u105 105),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,(R Z2162 u10 10),Z3147,Z5108⟩,⟨⟨(R u74 Z1350 74),(R (R (R Z6867 u41 41) u68 68) u105 105),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2389 112),Z3451,Z5317⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5713,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1608 96),(R (R Z7549 u41 41) u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u118 Z2772 118),Z3774⟩,⟨⟨(R Z749 u11 11),(R (R (R Z6002 u41 41) u68 68) u105 105),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1931,(R (R Z7741 u41 41) u105 105),Z1931,Z1931⟩,Z3005,Z4864⟩,⟨⟨(R u118 Z1128 118),(R Z6528 u89 89),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u48 Z2248 48),Z3234,Z5174⟩,⟨⟨(R u32 Z1420 32),(R Z6984 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2435 112),Z3517,Z5374⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5773,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1652 96),(R (R (R Z7590 u41 41) u83 83) u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u119 Z2823 119),Z3855⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6126 u71 71) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1977,(R (R Z7801 u41 41) u105 105),Z1977,Z1977⟩,Z3052,Z4971⟩,⟨⟨(R u119 Z1178 119),(R (R Z6604 u41 41) u105 105),(R u119 Z1178 119),(R u119 Z1178 119)⟩,Z2292,(R u112 (R u96 Z3300 96) 112),Z5217⟩,⟨⟨Z1480,(R (R Z7097 u71 71) u83 83),Z1480,Z1480⟩,(R u112 Z2480 112),Z3614,Z5414⟩⟩,⟨⟨⟨(R u75 (R u74 Z595 74) 75),Z5836,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1770,(R Z7642 u89 89),Z1770,Z1770⟩,(R u119 (R u118 Z2870 118) 119),Z3882⟩,⟨⟨Z996,(R Z6350 u83 83),Z996,Z996⟩,(R u48 Z2048 48),Z3108,Z5053⟩,⟨⟨(R u96 Z1244 96),(R (R Z6795 u68 68) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2349 48),Z3372,Z5289⟩,⟨⟨(R Z1518 u89 89),(R (R (R Z7145 u41 41) u71 71) u105 105),(R Z1518 u89 89),(R Z1518 u89 89)⟩,(R u113 Z2552 113),Z3649,Z5564⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5575,Z161,Z161⟩,⟨(R u32 Z1533 32),(R (R (R Z7157 u41 41) u71 71) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2557 113),Z3668⟩,⟨⟨Z622,Z5848,Z622,Z622⟩,⟨Z1819,(R Z7654 u99 99),Z1819,Z1819⟩,(R u49 Z2904 49),Z4737⟩,⟨⟨Z1030,(R (R Z6373 u41 41) u105 105),Z1030,Z1030⟩,(R u112 Z2067 112),Z3119,Z5065⟩,⟨⟨(R u9 Z1264 9),(R (R (R (R Z6811 u41 41) u68 68) u83 83) u105 105),(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u48 Z2361 48),Z3385,Z5298⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5671,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1577 32),(R (R Z7473 u41 41) u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2673,Z3759⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5942,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7711 u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2984,Z4793⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R Z6458 u99 99),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,(R Z2183 u105 105),(R Z3157 u117 117),Z5147⟩,⟨⟨Z1362,(R (R Z6952 u41 41) u105 105),Z1362,Z1362⟩,(R u48 Z2406 48),Z3465,Z5339⟩⟩,⟨⟨⟨Z379,Z5744,Z379,Z379⟩,⟨(R u32 Z1640 32),(R (R Z7569 u83 83) u99 99),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u118 Z2779 118),Z3801⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6052 u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u118 Z1953 118),(R (R Z7752 u41 41) u105 105),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R Z3021 u51 51),Z4885⟩,⟨⟨(R u118 Z1137 118),Z6548,(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u48 Z2259 48),Z3250,Z5185⟩,⟨⟨(R u96 Z1440 96),(R Z7001 u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2458 48),Z3528,Z5390⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5787,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1657 96),(R (R Z7604 u83 83) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u119 (R Z2834 u117 117) 119),Z3868⟩,⟨⟨Z927,(R (R (R Z6143 u41 41) u71 71) u105 105),Z927,Z927⟩,⟨(R u119 Z2006 119),(R (R Z7830 u41 41) u105 105),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3074,Z5017⟩,⟨⟨(R u32 Z1210 32),(R (R Z6648 u41 41) u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2317 u41 41),Z3326,Z5253⟩,⟨⟨Z1500,(R (R (R Z7111 u41 41) u71 71) u105 105),Z1500,Z1500⟩,(R u112 Z2485 112),Z3619,Z5526⟩⟩⟩,⟨⟨⟨⟨Z247,Z5585,Z247,Z247⟩,⟨(R u96 Z1549 96),Z7424,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u119 (R u113 Z2612 113) 119),Z3677⟩,⟨⟨(R u9 Z630 9),Z5857,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1828,(R (R Z7671 u41 41) u105 105),Z1828,Z1828⟩,(R u113 Z2924 113),Z4749⟩,⟨⟨(R (R Z1039 u68 68) u83 83),(R Z6402 u83 83),(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,(R u112 Z2074 112),Z3130,Z5078⟩,⟨⟨(R Z1276 u17 17),(R (R (R (R Z6832 u41 41) u68 68) u89 89) u105 105),(R Z1276 u17 17),(R Z1276 u17 17)⟩,(R u112 Z2376 112),Z3397,Z5304⟩⟩,⟨⟨⟨Z308,Z5692,Z308,Z308⟩,⟨(R u32 Z1581 32),(R Z7514 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2677,Z3763⟩,⟨⟨(R Z697 u10 10),(R (R Z5980 u68 68) u83 83),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1899,(R (R (R Z7717 u41 41) u89 89) u105 105),Z1899,Z1899⟩,Z2993,Z4816⟩,⟨⟨Z1103,(R (R Z6467 u41 41) u105 105),Z1103,Z1103⟩,(R Z2214 u11 11),(R Z3182 u54 54),Z5153⟩,⟨⟨(R Z1385 u11 11),(R (R (R Z6964 u41 41) u83 83) u105 105),(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u48 Z2410 48),Z3495,Z5361⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5751,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1645 96),(R (R Z7578 u83 83) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u118 (R Z2783 u117 117) 118),Z3828⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6074 u41 41) u105 105),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u118 Z1958 118),(R (R (R Z7776 u41 41) u99 99) u105 105),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3041,Z4903⟩,⟨⟨(R u118 Z1141 118),(R (R (R Z6576 u41 41) u99 99) u105 105),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u112 Z2273 112),(R u119 Z3255 119),Z5192⟩,⟨⟨(R u96 Z1451 96),(R (R Z7016 u41 41) u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2473 112),Z3561,Z5401⟩⟩,⟨⟨⟨(R u75 (R u67 Z556 67) 75),Z5813,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z7616 u41 41) u83 83) u105 105),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u119 (R Z2839 u117 117) 119),Z3875⟩,⟨⟨Z941,(R Z6298 u83 83),Z941,Z941⟩,(R u48 Z2035 48),Z3086,Z5032⟩,⟨⟨(R u32 Z1221 32),Z6668,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2335,Z3335,Z5270⟩,⟨⟨Z1507,(R (R (R (R Z7121 u41 41) u71 71) u89 89) u105 105),Z1507,Z1507⟩,(R u113 Z2506 113),Z3635,Z5541⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5624,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1559 96),(R (R (R Z7437 u41 41) u89 89) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2647,Z3715⟩,⟨⟨Z647,Z5867,Z647,Z647⟩,⟨(R Z1865 u99 99),(R (R (R Z7690 u41 41) u89 89) u105 105),(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z2956,Z4760⟩,⟨⟨Z1051,(R Z6418 u83 83),Z1051,Z1051⟩,Z2153,Z3138,Z5086⟩,⟨⟨(R Z1330 u10 10),(R (R (R Z6856 u41 41) u68 68) u105 105),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u112 Z2386 112),Z3436,Z5309⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5704,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1602 96),(R (R (R Z7532 u41 41) u99 99) u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u49 Z2699 49),Z3769⟩,⟨⟨Z724,(R (R Z5994 u68 68) u99 99),Z724,Z724⟩,⟨Z1924,(R Z7732 u89 89),Z1924,Z1924⟩,Z2997,Z4860⟩,⟨⟨(R u118 Z1125 118),(R Z6502 u89 89),(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z2242,(R u118 Z3202 118),Z5160⟩,⟨⟨(R u32 Z1414 32),(R (R Z6975 u41 41) u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2430 112),Z3501,Z5369⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5766,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1649 96),(R (R Z7582 u83 83) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u119 Z2819 119),Z3832⟩,⟨⟨Z883,(R Z6114 u71 71),Z883,Z883⟩,⟨(R u118 Z1967 118),(R Z7786 u99 99),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3049,Z4929⟩,⟨⟨Z1160,(R (R Z6601 u41 41) u105 105),Z1160,Z1160⟩,(R u112 Z2281 112),(R u48 (R u32 Z3280 32) 48),Z5203⟩,⟨⟨(R u96 Z1458 96),(R (R (R Z7075 u41 41) u71 71) u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2477 112),Z3575,Z5406⟩⟩,⟨⟨⟨(R Z590 u11 11),Z5826,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7634 u89 89) u99 99),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R Z2866 u54 54),Z3879⟩,⟨⟨Z989,(R (R Z6322 u41 41) u105 105),Z989,Z989⟩,(R u48 Z2044 48),Z3104,Z5041⟩,⟨⟨(R u96 Z1238 96),(R (R (R (R Z6741 u41 41) u68 68) u71 71) u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2342 u105 105),Z3352,Z5280⟩,⟨⟨(R Z1514 u89 89),(R Z7136 u71 71),(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R u118 (R u113 Z2549 113) 118),Z3644,Z5548⟩⟩⟩,⟨⟨⟨⟨Z288,Z5658,Z288,Z288⟩,⟨(R u32 Z1573 32),(R (R Z7461 u41 41) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2651 u50 50) u51 51),Z3724⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5871,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1869 u68 68) u99 99),(R (R Z7699 u89 89) u99 99),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,Z2965,Z4779⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R (R Z6424 u41 41) u83 83) u105 105),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,(R u74 Z2177 74),(R Z3152 u117 117),Z5113⟩,⟨⟨(R u74 Z1352 74),(R (R (R Z6868 u41 41) u68 68) u105 105),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2401,Z3452,Z5333⟩⟩,⟨⟨⟨Z353,Z5714,Z353,Z353⟩,⟨(R u32 Z1628 32),(R (R Z7550 u41 41) u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u118 Z2774 118),Z3793⟩,⟨⟨(R u75 Z762 75),(R Z6008 u68 68),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1933,Z7742,Z1933,Z1933⟩,Z3006,Z4867⟩,⟨⟨(R u118 Z1130 118),(R Z6534 u99 99),(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R u48 Z2249 48),(R Z3235 u55 55),Z5177⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z6985 u41 41) u89 89) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2436 112),Z3519,Z5376⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5775,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1653 96),(R Z7591 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u119 Z2830 119),Z3859⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6130 u71 71),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1984,(R (R Z7802 u41 41) u105 105),Z1984,Z1984⟩,Z3054,Z5001⟩,⟨⟨(R u119 Z1189 119),Z6608,(R u119 Z1189 119),(R u119 Z1189 119)⟩,Z2295,(R u112 (R u96 Z3306 96) 112),Z5225⟩,⟨⟨Z1482,(R (R (R Z7098 u71 71) u83 83) u99 99),Z1482,Z1482⟩,(R u112 Z2481 112),Z3615,Z5416⟩⟩,⟨⟨⟨(R u74 Z607 74),Z5837,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7643 u99 99),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2893,Z3883⟩,⟨⟨Z998,Z6354,Z998,Z998⟩,(R u48 Z2050 48),Z3109,Z5055⟩,⟨⟨(R u96 Z1247 96),(R Z6798 u68 68),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2350 48),Z3375,Z5290⟩,⟨⟨(R u32 Z1522 32),(R Z7151 u71 71),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u118 (R u113 Z2553 113) 118),Z3651,Z5565⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18882 ok18882)
