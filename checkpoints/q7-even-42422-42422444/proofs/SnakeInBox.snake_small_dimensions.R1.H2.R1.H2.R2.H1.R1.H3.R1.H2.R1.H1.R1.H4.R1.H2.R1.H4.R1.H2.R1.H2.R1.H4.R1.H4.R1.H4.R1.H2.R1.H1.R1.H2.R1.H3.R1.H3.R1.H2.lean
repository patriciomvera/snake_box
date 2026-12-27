import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s31063 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 7379409283991684235292) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915996995733) (lf 90170758299670) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327403610195) (lf 1099005863434027044) (lf 64327403610195) (lf 64327403610195)) (lf 136905641320661)) (node (node (lf 47830836387863) (lf 6863008537417445982238) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911211163) (lf 1062942981353209898) (lf 105015911211163) (lf 105015911211163)) (lf 67626206978075) (lf 9372081034555501002938)) (node (node (lf 86441664369572614550765582) (lf 8043618184630142189620) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 13556596744) (lf 1564833) (lf 1564833)) (lf 14967038111) (lf 3391797)) (node (node (lf 130303739125925) (lf 17248878600) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 15570468884) (lf 44535388872717) (lf 44535388872717)) (lf 68727060930637) (lf 6862891436130552741904))) (node (node (node (lf 41784394874893) (lf 8043555121041219354652) (lf 41784394874893) (lf 41784394874893)) (node (lf 1499191) (lf 17248239642) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 134152364916786) (lf 117112149942421) (lf 117112149942421)) (lf 9298262528114529304756)) (node (node (lf 972878685320454292) (lf 7822338308443889827870) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8389107771) (lf 1062957275004371012) (lf 8389107771) (lf 8389107771)) (lf 122610245066955) (lf 9445872513900345131228)) (node (node (lf 1351717) (lf 8043699252721969889338) (lf 1351717) (lf 1351717)) (node (lf 5100863557) (lf 6567779557548658819084) (lf 5100863557) (lf 5100863557)) (lf 1827025) (lf 3391821)) (node (node (lf 104465417232554) (lf 882794047046451212) (lf 104465417232554) (lf 104465417232554)) (node (lf 130306155323533) (lf 15838576662) (lf 130306155323533) (lf 130306155323533)) (lf 139104396091597) (lf 7527055287578597376016))) (node (node (node (lf 42884040736783) (lf 8043618171436002656284) (lf 42884040736783) (lf 42884040736783)) (node (lf 8120639529) (lf 909817295487451172) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470487) (lf 15570976850) (lf 52232641470487) (lf 52232641470487)) (lf 13872528070710125068344)) (node (node (lf 119857371906203) (lf 9371864816135868874792) (lf 119857371906203) (lf 119857371906203)) (node (lf 9298010295745849426076) (lf 1126010968322555978) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6241869909) (lf 2105599)) (node (node (lf 10920724719606218129416) (lf 9150666036628746534988) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 48933166948361) (lf 180238) (lf 48933166948361) (lf 48933166948361)) (lf 16242262244) (lf 3375473)) (node (node (lf 16174686383) (lf 2105358) (lf 16174686383) (lf 16174686383)) (node (lf 5436465229) (lf 137449289236506) (lf 5436465229) (lf 5436465229)) (lf 8523751503) (lf 7526974227183351070744))) (node (node (node (lf 46732801155093) (lf 6862945487022662680606) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 1900705) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901657) (lf 8707664936990316838954) (lf 8120901657) (lf 8120901657)) (lf 69827243499579)) (node (node (lf 103914386186381) (lf 9298086850338686091310) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325175) (lf 141303754883180) (lf 17114325175) (lf 17114325175)) (lf 16980353229) (lf 3424537)) (node (node (lf 102266259734699) (lf 111061479989322) (lf 102266259734699) (lf 102266259734699)) (node (lf 6040436811) (lf 1098971775351734286) (lf 6040436811) (lf 6040436811)) (lf 132506789159081) (lf 3441021)) (node (node (lf 1089973376620331187) (lf 10805739540) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8855378520966094717072) (lf 16510124068) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16846332147) (lf 6715425574329711493144)))) (node (node (node (node (lf 21991843299337) (lf 7895918118056491204636) (lf 21991843299337) (lf 21991843299337)) (node (lf 101716973625493) (lf 97867339808790) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158293) (lf 111062083518506) (lf 64327135158293) (lf 64327135158293)) (lf 134706483601589)) (node (node (lf 47281013456919) (lf 7379535385880762466334) (lf 47281013456919) (lf 47281013456919)) (node (lf 138001260109995) (lf 882803394304573490) (lf 138001260109995) (lf 138001260109995)) (lf 52232909840411) (lf 2072701)) (node (node (lf 999903581619609754) (lf 8043618185729653817398) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1548449) (lf 16375513096) (lf 1548449) (lf 1548449)) (lf 778333) (lf 3375425)) (node (node (lf 130304007577765) (lf 141303619682312) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 137448886583316) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68177238007884) (lf 6198817656675055681552))) (node (node (node (lf 94568470151309) (lf 7600842270470639566876) (lf 94568470151309) (lf 94568470151309)) (node (lf 135802505322675) (lf 909815645750247450) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771093) (lf 115461874925636) (lf 134704738771093) (lf 134704738771093)) (lf 136905775538359)) (node (node (lf 32437673631771) (lf 9371873817837565493278) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107757) (lf 141303754555460) (lf 8389107757) (lf 8389107757)) (lf 122610245001371) (lf 9445872510601273245884)) (node (node (lf 2953117733) (lf 8855419042361449857082) (lf 2953117733) (lf 2953117733)) (node (lf 125908377247941) (lf 111060070252556) (lf 125908377247941) (lf 125908377247941)) (lf 1810641) (lf 3457359)) (node (node (lf 12752126127) (lf 127554154496012) (lf 12752126127) (lf 12752126127)) (node (lf 130306960629901) (lf 135253084110870) (lf 130306960629901) (lf 130306960629901)) (lf 139104127590573) (lf 9371765723749927010320))) (node (node (node (lf 82208726765350394861289480) (lf 9371783744745506291740) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639129) (lf 1098968479837356068) (lf 12416639129) (lf 12416639129)) (node (lf 16577667287) (lf 137453047332946) (lf 16577667287) (lf 16577667287)) (lf 136905775554777)) (node (node (lf 1286173) (lf 9371765739143089799212) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 1157554860700041298) (lf 8523341883) (lf 8523341883)) (lf 8389369941) (lf 3416479)) (node (node (lf 1044936280432255140) (lf 9372081008709192351820) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14027399365) (lf 945846087204503566) (lf 14027399365) (lf 14027399365)) (lf 15638241445) (lf 3482023)) (node (node (lf 11879653521) (lf 111061479538702) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 8707664928194223816730) (lf 5436416017) (lf 5436416017)) (lf 1040431) (lf 6641539518842936737816))) (node (node (node (lf 46182978224149) (lf 8043555122140730982430) (lf 46182978224149) (lf 46182978224149)) (node (lf 67623924949019) (lf 17248911468) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 9003074050948594499626) (lf 14564384921) (lf 14564384921)) (lf 140204713140467)) (node (node (lf 8117414157133615939732) (lf 9298113871936450363438) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516157) (lf 1157562559563251828) (lf 516157) (lf 516157)) (lf 8523604059) (lf 3391773)) (node (node (lf 1417261) (lf 10804641800) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 9932292116) (lf 129207314800843) (lf 129207314800843)) (lf 1080992018976014504) (lf 3359103)) (node (node (lf 1482805) (lf 882794047583322132) (lf 1482805) (lf 1482805)) (node (lf 5772050515) (lf 9002776810074652622884) (lf 5772050515) (lf 5772050515)) (lf 16577880275) (lf 7822338305145354944536)))) (node (node (node (node (lf 1155085) (lf 9297870667660967264284) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 17248878614) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 134151828045866) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641074869)) (node (node (lf 13745439023113) (lf 7896044219945569435678) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 141302814883890) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 67626072694811) (lf 114852675792889672658419772)) (node (node (lf 270367) (lf 9371873831031705026614) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 9395355660) (lf 2105529) (lf 2105529)) (lf 761937) (lf 3506497)) (node (node (lf 130303739076749) (lf 725160913262510092) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 11006148630) (lf 121509793849541) (lf 121509793849541)) (lf 132507057873101) (lf 7526983229984559317008))) (node (node (node (lf 918828892453732493) (lf 6863008536317934354460) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135252279746738) (lf 1098966830100152346) (lf 135252279746738) (lf 135252279746738)) (node (lf 9003002018649834406084) (lf 16510386244) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204310421719)) (node (node (lf 31887850700827) (lf 9150566932148176764958) (lf 31887850700827) (lf 31887850700827)) (node (lf 12685107357) (lf 127556906131530) (lf 12685107357) (lf 12685107357)) (lf 138003407855771) (lf 140204578889919)) (node (node (lf 125906229469349) (lf 9372026963314640552008) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358554284229) (lf 134149814779916) (lf 125358554284229) (lf 125358554284229)) (lf 2105561) (lf 3391835)) (node (node (lf 3288702993) (lf 1157559254048997388) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 97866870046746) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298240007368016167084) (lf 9371864802941729341456))) (node (node (node (lf 114910844559501) (lf 9371864809538799108124) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711622837) (lf 11946696754) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101266) (lf 16779116666) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 136905641238713)) (node (node (lf 33537051025421) (lf 9371864818334892130348) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 141303754670162) (lf 8523341871) (lf 8523341871)) (lf 8389369885) (lf 3547567)) (node (node (lf 32438747504683) (lf 9372026966613175435342) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638143177) (lf 13153894414) (lf 15638143177) (lf 15638143177)) (lf 16443547845) (lf 3424633)) (node (node (lf 32439284441139) (lf 129753177489422) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 93469494558756) (lf 16174948559) (lf 16174948559)) (lf 1974385) (lf 8043492068447412797464))) (node (node (node (lf 117110136316053) (lf 8043564129339985739806) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916399648923) (lf 2105590) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885001) (lf 1126027463345782852) (lf 16711885001) (lf 16711885001)) (lf 139105067032763)) (node (node (lf 17044242358287) (lf 9150666020136072118318) (lf 17044242358287) (lf 17044242358287)) (node (lf 499761) (lf 114696) (lf 499761) (lf 499761)) (lf 6376054815) (lf 3490079)) (node (node (lf 59926403915789) (lf 88521021014024) (lf 59926403915789) (lf 59926403915789)) (node (lf 128657491853515) (lf 7231862348601457147924) (lf 128657491853515) (lf 128657491853515)) (lf 16846266603) (lf 5829855753602429288464)) (node (node (lf 64324987297813) (lf 127554154561556) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605092925651) (lf 9002812838871671652388) (lf 133605092925651) (lf 133605092925651)) (lf 16309182643) (lf 9372026936926361485336)))) (node (node (node (node (lf 42334217805837) (lf 6641602571436743295004) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 16510099478) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330785989) (lf 111062620389426) (lf 121510330785989) (lf 121510330785989)) (lf 9298276040563618513108)) (node (node (lf 84628054252200188107194376) (lf 9297996769550045495326) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 1125997774183022642) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 138003542139091) (lf 139105067245805)) (node (node (lf 1319071) (lf 9372026953419035902006) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 6272586616372495335436) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1056849) (lf 3424585)) (node (node (lf 8707709976289488486540) (lf 1157515273583230988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849485) (lf 13153894422) (lf 121509793849485) (lf 121509793849485)) (lf 130307900154029) (lf 6862963493724590800912))) (node (node (node (lf 43433863667727) (lf 7527109337371195686940) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639465) (lf 11007172644) (lf 3825639465) (lf 3825639465)) (node (lf 9003002017000365523092) (lf 129755928952906) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1117028513516011702)) (node (node (lf 102815008792731) (lf 9372080983420424912926) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091061) (lf 1098989370558283850) (lf 16980091061) (lf 16980091061)) (lf 9224371956933029675162) (lf 1056895)) (node (node (lf 125356406538405) (lf 8855392030659290234956) (lf 125356406538405) (lf 125356406538405)) (node (lf 1761481) (lf 9002776796880513089548) (lf 1761481) (lf 1761481)) (lf 9445732885817342951584) (lf 3473761)) (node (node (lf 7583703057) (lf 17247158286) (lf 7583703057) (lf 7583703057)) (node (lf 12322848423588720623630) (lf 15570518042) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 9298240007367613317292) (lf 9372026932528314974224))) (node (node (node (lf 936845490254913676) (lf 8855419025868775440412) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1531963) (lf 13557309514) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 16510779508) (lf 8120901717) (lf 8120901717)) (lf 2056315)) (node (node (lf 85837127663781805736230924) (lf 8043618181331607306286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325087) (lf 17248993512) (lf 12819325087) (lf 12819325087)) (lf 14832853149) (lf 3457297)) (node (node (lf 102816082665643) (lf 10805583880) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 15838576654) (lf 1663051) (lf 1663051)) (lf 136904835899593) (lf 3539321)) (node (node (lf 102816619602099) (lf 16510099470) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 115459727441956) (lf 14027432081) (lf 14027432081)) (lf 1153054011597390000) (lf 8043555118842196099096))) (node (node (node (lf 116560313385109) (lf 6862999530218191224862) (lf 116560313385109) (lf 116560313385109)) (node (lf 138001394393243) (lf 882798996258062378) (lf 138001394393243) (lf 138001394393243)) (lf 51133398278219) (lf 138005018534075)) (node (node (lf 52228882915343) (lf 9372080992216517935150) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788214909369626001440) (lf 11006148616) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 17114587355) (lf 3522857)) (node (node (lf 97318390292645) (lf 107762944606216) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458688581) (lf 97866467393556) (lf 51132458688581) (lf 51132458688581)) (lf 16846250155) (lf 7895891089861657165840)) (node (node (lf 101716973740197) (lf 1098966829697499156) (lf 101716973740197) (lf 101716973740197)) (node (lf 133055269994707) (lf 7748542328248197529636) (lf 133055269994707) (lf 133055269994707)) (lf 68727329169461) (lf 6420178592157042720796))))) (node (node (node (node (node (lf 40133852274697) (lf 7526983236581629083676) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517816152213) (lf 1318934) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045651) (lf 9003074047650059616292) (lf 64327672045651) (lf 64327672045651)) (lf 136905641320629)) (node (node (lf 47832447000599) (lf 8043600158137004769310) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001528610987) (lf 1098971778372239402) (lf 138001528610987) (lf 138001528610987)) (lf 52232909905995) (lf 9372081034554964132026)) (node (node (lf 122608365592731) (lf 8855355988668131672116) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105535) (lf 14093533192) (lf 2105535) (lf 2105535)) (lf 17114587343) (lf 3424565)) (node (node (lf 103915460059277) (lf 129753177489416) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458639373) (lf 129752305074196) (lf 51132458639373) (lf 51132458639373)) (lf 68727060930605) (lf 7600761199080276983824))) (node (node (node (lf 95118293082253) (lf 9297933718055750565916) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772796951) (lf 765700457674129434) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470319253) (lf 16510238770) (lf 134704470319253) (lf 134704470319253)) (lf 9298276040562678857908)) (node (node (lf 118759605141657) (lf 8043699237328807100446) (lf 118759605141657) (lf 118759605141657)) (node (lf 4094074909) (lf 1157554859760517188) (lf 4094074909) (lf 4094074909)) (lf 138003676356819) (lf 9445872513900345131196)) (node (node (lf 29140078370853) (lf 9371864826031473524794) (lf 29140078370853) (lf 29140078370853)) (node (lf 5637734469) (lf 93467883945996) (lf 5637734469) (lf 5637734469)) (lf 2105567) (lf 3457357)) (node (node (lf 104465417232554) (lf 909815644810723340) (lf 104465417232554) (lf 104465417232554)) (node (lf 130306960629957) (lf 16375513110) (lf 130306960629957) (lf 130306960629957)) (lf 139104396091565) (lf 8043564121643404345360))) (node (node (node (lf 1187857) (lf 8855274910680699322396) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 945846092506480676) (lf 8120639513) (lf 8120639513)) (node (lf 1540282755513507862) (lf 129756465823826) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 1693423836756377656)) (node (node (lf 981886983952629915) (lf 9372026945722454507560) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341815) (lf 1157562556744679498) (lf 4228341815) (lf 4228341815)) (lf 6241869901) (lf 2105597)) (node (node (lf 128104984289445) (lf 9298239989218691383372) (lf 128104984289445) (lf 128104984289445)) (node (lf 1477229061658452036) (lf 10334978062) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 15906709733) (lf 3408241)) (node (node (lf 11879686313) (lf 93469293232142) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 7231889373497756303386) (lf 5436465169) (lf 5436465169)) (lf 8523751471) (lf 8043483061248158040088))) (node (node (node (lf 46732801187861) (lf 8043537107742221467678) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624193450011) (lf 2105576) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384981) (lf 9224254835848416624682) (lf 14564384981) (lf 14564384981)) (lf 69277555056698)) (node (node (lf 121506572230797) (lf 9371873826633658515502) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 1126029660020228204) (lf 12819226783) (lf 12819226783)) (lf 14832738461) (lf 3473689)) (node (node (lf 128654538801323) (lf 134151224172660) (lf 128654538801323) (lf 128654538801323)) (node (lf 120410416455883) (lf 129757942218766) (lf 120410416455883) (lf 120410416455883)) (lf 136904835670185) (lf 3473789)) (node (node (lf 133053122248883) (lf 17248190484) (lf 133053122248883) (lf 133053122248883)) (node (lf 1728595) (lf 137449960325156) (lf 1728595) (lf 1728595)) (lf 16443662547) (lf 7896017195049270280216)))) (node (node (node (node (lf 39584029343753) (lf 8043492070646436053020) (lf 39584029343753) (lf 39584029343753)) (node (lf 134702591025317) (lf 107762944606230) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 115460130095146) (lf 48933972254741) (lf 48933972254741)) (lf 139104933028069)) (node (node (lf 47282624069655) (lf 7527109338470707314718) (lf 47282624069655) (lf 47282624069655)) (node (lf 138001260109979) (lf 1157532868319674418) (lf 138001260109979) (lf 138001260109979)) (lf 67626341195803) (lf 68727732084845)) (node (node (lf 999903581619609754) (lf 9371783759039157452854) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105533) (lf 2015240) (lf 2105533) (lf 2105533)) (lf 778329) (lf 3408193)) (node (node (lf 130304007577741) (lf 16510099464) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 9224173758960495902740) (lf 114912724082885) (lf 114912724082885)) (lf 61579966644268) (lf 6346391609265000529936))) (node (node (node (lf 112160656195725) (lf 8043564128240474112028) (lf 112160656195725) (lf 112160656195725)) (node (lf 104465954169010) (lf 945844442769276954) (lf 104465954169010) (lf 104465954169010)) (node (lf 134705007206597) (lf 15570862148) (lf 134705007206597) (lf 134705007206597)) (lf 140204444672215)) (node (node (lf 50029859676187) (lf 8043735266125826129950) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 1126007669787672644) (lf 8389107741) (lf 8389107741)) (lf 138003676356763) (lf 2089087)) (node (node (lf 3489988645) (lf 9150566947541339553850) (lf 3489988645) (lf 3489988645)) (node (lf 1026937276964864197) (lf 115458116829196) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 2105565) (lf 3391829)) (node (node (lf 12752117930) (lf 1062938032141598732) (lf 12752117930) (lf 12752117930)) (node (lf 8707854109071898132676) (lf 90170288537626) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307497500845) (lf 8043618164838932889616))) (node (node (node (lf 82209907429036952849072140) (lf 8043681221830785957916) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 1157559255659610148) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 15839592556) (lf 14967038163) (lf 14967038163)) (lf 136905775554745)) (node (node (lf 15944730714125) (lf 7527109346167288709164) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 1098993768604794962) (lf 4228309023) (lf 4228309023)) (lf 6241820701) (lf 3449251)) (node (node (lf 127555698294953) (lf 8855392031758801862734) (lf 127555698294953) (lf 127555698294953)) (node (lf 14564270277) (lf 1098968476816801806) (lf 14564270277) (lf 14564270277)) (lf 16443613413) (lf 3506545)) (node (node (lf 16174686377) (lf 115459526115342) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 1107993270807986202) (lf 7583965201) (lf 7583965201)) (lf 647215) (lf 6862900447727854010392))) (node (node (node (lf 46182978256917) (lf 6862972508620426952734) (lf 46182978256917) (lf 46182978256917)) (node (lf 67623924883483) (lf 16375881844) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368585) (lf 9224434979833511772202) (lf 14564368585) (lf 14564368585)) (lf 140204713140459)) (node (node (lf 8117414157133615939724) (lf 9371900848231422787630) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516153) (lf 137455463571578) (lf 516153) (lf 516153)) (lf 6376087583) (lf 3440925)) (node (node (lf 24741897609229) (lf 17247092744) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398221003) (lf 84672327663636) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1117020815994978472) (lf 3383707)) (node (node (lf 29140480991253) (lf 909815645347594260) (lf 29140480991253) (lf 29140480991253)) (node (lf 6040485971) (lf 7231925407792333471780) (lf 6040485971) (lf 6040485971)) (lf 16577880243) (lf 9371864807339775852568)))) (node (node (node (node (lf 24740957921293) (lf 9371657643955939688476) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322458773) (lf 129753177489430) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400518164) (lf 16510173226) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139104664461525)) (node (node (lf 31337759301653) (lf 8043618172535514284062) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150620029082) (lf 1157554858552557618) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 67626072629275) (lf 114852675792889672658288700)) (node (node (lf 270365) (lf 9371900852629469298742) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 81373255860236) (lf 1450145) (lf 1450145)) (lf 729169) (lf 3522881)) (node (node (lf 130304812884109) (lf 88520081457164) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 801730896981164054) (lf 130305886871749) (lf 130305886871749)) (lf 132507057873069) (lf 8043492064049366286352))) (node (node (node (lf 25840603766799) (lf 8043600157037493141532) (lf 25840603766799) (lf 25840603766799)) (node (lf 135252682408119) (lf 1157559254988521498) (lf 135252682408119) (lf 135252682408119)) (node (lf 8117540287063797563540) (lf 137452107808836) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204310192311)) (node (node (lf 49480036745243) (lf 9298140884738121613342) (lf 49480036745243) (lf 49480036745243)) (node (lf 16980091067) (lf 141302815080522) (lf 16980091067) (lf 16980091067)) (lf 138003407790235) (lf 1153061709118423230)) (node (node (lf 125906229502117) (lf 9372081006510169096264) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358554316997) (lf 16509927436) (lf 125358554316997) (lf 125358554316997)) (lf 1777825) (lf 3375457)) (node (node (lf 7583703085) (lf 135250735890444) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 107762474844186) (lf 1695823) (lf 1695823)) (lf 8855504637150434525356) (lf 8043708236831480463376))) (node (node (node (lf 96767761850508) (lf 8043708243428550230044) (lf 96767761850508) (lf 96767761850508)) (node (lf 12416524441) (lf 13154656324) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 134156257230956) (lf 5973401673) (lf 5973401673)) (lf 9445854497302812229816)) (node (node (lf 51129237069837) (lf 7822230230848925761582) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 1126015366369067090) (lf 8523341855) (lf 8523341855)) (lf 14832853205) (lf 3375377)) (node (node (lf 3087368235) (lf 9372081009808703979598) (lf 3087368235) (lf 3087368235)) (node (lf 128107132035269) (lf 13556596750) (lf 128107132035269) (lf 128107132035269)) (lf 16443547813) (lf 3449251)) (node (node (lf 3624304691) (lf 141303082745870) (lf 3624304691) (lf 3624304691)) (node (lf 14027448465) (lf 97867541135396) (lf 14027448465) (lf 14027448465)) (lf 13577380161132188794928) (lf 6420223625954293252120))) (node (node (node (lf 117110136348821) (lf 8855220868584682405918) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001394393267) (lf 16778535034) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564270233) (lf 1099008067020685420) (lf 14564270233) (lf 14564270233)) (lf 140204578791643)) (node (node (lf 34636696870935) (lf 9298239972726016966702) (lf 34636696870935) (lf 34636696870935)) (node (lf 466993) (lf 9932275720) (lf 466993) (lf 466993)) (lf 8523603999) (lf 3424553)) (node (node (lf 59927477723149) (lf 90170758299656) (lf 59927477723149) (lf 59927477723149)) (node (lf 128657491869899) (lf 7748371182666264117268) (lf 128657491869899) (lf 128657491869899)) (lf 15906726091) (lf 6346364587667236257808)) (node (node (lf 93091568025198314593337380) (lf 141302814638100) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 133605361377491) (lf 9224173767756588924964) (lf 133605361377491) (lf 133605361377491)) (lf 2007157) (lf 9372080980121890029592)))) (node (node (node (node (lf 24191134990349) (lf 6862963500321660567580) (lf 24191134990349) (lf 24191134990349)) (node (lf 9002839869819446395028) (lf 137449758998550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206611) (lf 115460666966066) (lf 134705007206611) (lf 134705007206611)) (lf 9298276040563618513076)) (node (node (lf 119309428007061) (lf 9371783745845017919518) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094124085) (lf 909834887673495620) (lf 4094124085) (lf 4094124085)) (lf 121510733439131) (lf 139105067245757)) (node (node (lf 1319069) (lf 9372062982216054931510) (lf 1319069) (lf 1319069)) (node (lf 1613893) (lf 6567734521552385032204) (lf 1613893) (lf 1613893)) (lf 106390194915959185433296928) (lf 3457353)) (node (node (lf 8707709976289488437388) (lf 10805673996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 13556596758) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091621) (lf 7600833256674315042832))) (node (node (node (lf 25290780835855) (lf 7600896313666168111132) (lf 25290780835855) (lf 25290780835855)) (node (lf 3825639449) (lf 765702107411333156) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834291348) (lf 134153975529546) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1144050661371592886)) (node (node (lf 120407194837147) (lf 7379481348182792060968) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 1157559258209747018) (lf 12684992669) (lf 12684992669)) (lf 9224371956933029609626) (lf 1056893)) (node (node (lf 125356406571173) (lf 9371900864724097204300) (lf 125356406571173) (lf 125356406571173)) (node (lf 1761487) (lf 9224137725765430362124) (lf 1761487) (lf 1761487)) (lf 1925349) (lf 3490145)) (node (node (lf 11879702701) (lf 88521021014030) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 129752707727386) (lf 14027448523) (lf 14027448523)) (lf 1040497) (lf 9372080975723843518480))) (node (node (node (lf 1220629) (lf 9150566931048665137180) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 13557047370) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385241) (lf 137455329034356) (lf 5973385241) (lf 5973385241)) (lf 69827377979483)) (node (node (lf 86322065875085) (lf 9371864819434403758126) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325179) (lf 137454524047482) (lf 17114325179) (lf 17114325179)) (lf 14832804045) (lf 3490065)) (node (node (lf 129204361732267) (lf 88520082333708) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033081294923) (lf 16375513102) (lf 50033081294923) (lf 50033081294923)) (lf 128108474212521) (lf 3375485)) (node (node (lf 133602945179827) (lf 17248993294) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948553) (lf 15570599972) (lf 16174948553) (lf 16174948553)) (lf 1153054011328954544) (lf 7379481339386699038744))) (node (node (node (lf 116560313417877) (lf 7822230222052832739358) (lf 116560313417877) (lf 116560313417877)) (node (lf 105015911276715) (lf 909820594022334506) (lf 105015911276715) (lf 105015911276715)) (lf 67626206978131) (lf 138004481663163)) (node (node (lf 52231030431771) (lf 7896026217641687826484) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564861) (lf 11408850952) (lf 1564861) (lf 1564861)) (lf 14967070879) (lf 3391789)) (node (node (lf 97318390292621) (lf 111061479538696) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 107762072190996) (lf 59928551710789) (lf 59928551710789)) (lf 15772246187) (lf 8043465042451602014224)) (node (node (lf 101716973740181) (lf 1157559254585868308) (lf 101716973740181) (lf 101716973740181)) (node (lf 133055538430163) (lf 1044946175230820388) (lf 133055538430163) (lf 133055538430163)) (lf 68177774944340) (lf 6641539521041959993372))))) (node (node (node (node (node (lf 40134926016521) (lf 7600770212876601507868) (lf 40134926016521) (lf 40134926016521)) (node (lf 134702322573477) (lf 2105366) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158341) (lf 97867943788586) (lf 64327135158341) (lf 64327135158341)) (lf 139104664576213)) (node (node (lf 47832447049751) (lf 8855256897381701435422) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001528610971) (lf 1157559256062263338) (lf 138001528610971) (lf 138001528610971)) (lf 67626341195859) (lf 9298289549712696230074)) (node (node (lf 104464343359642) (lf 9371864822732938641460) (lf 104464343359642) (lf 104464343359642)) (node (lf 1548473) (lf 1900552) (lf 1548473) (lf 1548473)) (lf 14966972575) (lf 3359031)) (node (node (lf 130303739125901) (lf 141303082745864) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 134150351650836) (lf 59928551661581) (lf 59928551661581)) (lf 62129722466349) (lf 7822122127965194256400))) (node (node (node (lf 112711552868493) (lf 6862972507520915324956) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437260579666835947542) (lf 801729254693158938) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 134704738771141) (lf 137450899849266) (lf 134704738771141) (lf 134704738771141)) (lf 140204444672243)) (node (node (lf 972878685320454292) (lf 9371864810638310735902) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8389107765) (lf 1098986072023400516) (lf 8389107765) (lf 8389107765)) (lf 122610245066907) (lf 9445872513900345000124)) (node (node (lf 28590255439909) (lf 8043708259921224646714) (lf 28590255439909) (lf 28590255439909)) (node (lf 5637767237) (lf 97865930522636) (lf 5637767237) (lf 5637767237)) (lf 1826977) (lf 3490125)) (node (node (lf 11812593834) (lf 945844441829752844) (lf 11812593834) (lf 11812593834)) (node (lf 121509793800333) (lf 2015254) (lf 121509793800333) (lf 121509793800333)) (lf 132507057627309) (lf 8855220860888101011472))) (node (node (node (lf 9346855575561) (lf 9150422815860589019164) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 141302814769188) (lf 12416639157) (lf 12416639157)) (node (lf 14564384979) (lf 134154512400466) (lf 14564384979) (lf 14564384979)) (lf 13872528070710125068344)) (node (node (lf 119859250954395) (lf 7527055302971760164908) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341807) (lf 127557443002450) (lf 4228341807) (lf 4228341807)) (lf 8389369947) (lf 2105593)) (node (node (lf 128105521160357) (lf 9372026965513663807564) (lf 128105521160357) (lf 128105521160357)) (node (lf 1477229061658451976) (lf 11006148622) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 16443580645) (lf 3441009)) (node (node (lf 11879686289) (lf 97867339808782) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 8707628899397204787226) (lf 5436448785) (lf 5436448785)) (lf 7583948847) (lf 6198817661073102192664))) (node (node (node (lf 28589181566997) (lf 6862963501421172195358) (lf 28589181566997) (lf 28589181566997)) (node (lf 32439015923739) (lf 15838576673) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384969) (lf 1062977066817650730) (lf 14564384969) (lf 14564384969)) (lf 68177976049722)) (node (node (lf 103914386137229) (lf 8043735274921919152174) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 1157562559026380908) (lf 17114325167) (lf 17114325167)) (lf 16980353181) (lf 3490073)) (node (node (lf 128655344107691) (lf 137449759055994) (lf 128655344107691) (lf 128655344107691)) (node (lf 129206509478091) (lf 134155988795406) (lf 129206509478091) (lf 129206509478091)) (lf 1117024664621449416) (lf 3506557)) (node (node (lf 133053390684339) (lf 765700457271476244) (lf 133053390684339) (lf 133053390684339)) (node (lf 50033618231379) (lf 7453250307880231714852) (lf 50033618231379) (lf 50033618231379)) (lf 16443662515) (lf 9371765728147973521432)))) (node (node (node (node (lf 39585103085577) (lf 8855148809891132719132) (lf 39585103085577) (lf 39585103085577)) (node (lf 134702591025301) (lf 115459526115350) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995510293) (lf 15570649130) (lf 51132995510293) (lf 51132995510293)) (lf 139104933028053)) (node (node (lf 47282624118807) (lf 7600896314765679738910) (lf 47282624118807) (lf 47282624118807)) (node (lf 138001260044443) (lf 909824992068845618) (lf 138001260044443) (lf 138001260044443)) (lf 67626072694859) (lf 68727329366077)) (node (node (lf 122058542678175) (lf 9371846809433940754486) (lf 122058542678175) (lf 122058542678175)) (node (lf 1515697) (lf 16778215432) (lf 1515697) (lf 1515697)) (lf 778321) (lf 3440961)) (node (node (lf 103915460010125) (lf 137449758998536) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 9224470996535902896148) (lf 130306155323595) (lf 130306155323595)) (lf 68177036410924) (lf 6862900443329807499280))) (node (node (node (lf 112161729937549) (lf 6862999529118679597084) (lf 112161729937549) (lf 112161729937549)) (node (lf 1107989974287311026) (lf 1157540563290570778) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 121510330671253) (lf 129755526299716) (lf 121510330671253) (lf 121510330671253)) (lf 140204444672183)) (node (node (lf 50031738724379) (lf 8043744273325080887326) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 945866983227408458) (lf 12685107381) (lf 12685107381)) (lf 138003407855819) (lf 14093889002893577273406)) (node (node (lf 3490021413) (lf 9298140900131284402234) (lf 3490021413) (lf 3490021413)) (node (lf 116561924391109) (lf 15570403340) (lf 116561924391109) (lf 116561924391109)) (lf 1810593) (lf 3539285)) (node (node (lf 3288719401) (lf 1157554856002420748) (lf 3288719401) (lf 3288719401)) (node (lf 8117504253868195217548) (lf 6567779565245240213530) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127393965) (lf 7600977371862391160848))) (node (node (node (lf 82209907429036952849072136) (lf 7822338307344378200092) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 11409825834) (lf 12416622761) (lf 12416622761)) (node (lf 16577650899) (lf 16376463476) (lf 16577650899) (lf 16577650899)) (lf 136905775456473)) (node (node (lf 33537051025429) (lf 8043618180232095678508) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341879) (lf 1157559258746617938) (lf 8523341879) (lf 8523341879)) (lf 8389369933) (lf 3482023)) (node (node (lf 1044936280432255140) (lf 9150666037728258162766) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15638012101) (lf 11408850958) (lf 15638012101) (lf 15638012101)) (lf 15906676933) (lf 3539313)) (node (node (lf 16174686353) (lf 15570575374) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 9224254827052323602458) (lf 14027448525) (lf 14027448525)) (lf 8523472943) (lf 7526983234382605828120))) (node (node (node (lf 99516339658901) (lf 7600842271570151194654) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178124558541550665770) (lf 17248977012) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885013) (lf 9224254840246463135794) (lf 16711885013) (lf 16711885013)) (lf 139105067229403)) (node (node (lf 8117414157133615890572) (lf 8855419035764380090414) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516145) (lf 141304023400570) (lf 516145) (lf 516145)) (lf 6376054863) (lf 3473693)) (node (node (lf 59926403964965) (lf 88520618311688) (lf 59926403964965) (lf 59926403964965)) (node (lf 119860593524939) (lf 90169885884436) (lf 119860593524939) (lf 119860593524939)) (lf 1117024664621220008) (lf 3506559)) (node (node (lf 64324987412517) (lf 945844442366623764) (lf 64324987412517) (lf 64324987412517)) (node (lf 6040502355) (lf 7453286336677250744356) (lf 6040502355) (lf 6040502355)) (lf 16846315731) (lf 7896134288639582126104)))) (node (node (node (node (lf 42333143965709) (lf 6862945485923151052828) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936804533563976614036) (lf 141303082745878) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530437) (lf 137450362978346) (lf 119311307530437) (lf 119311307530437)) (lf 139104664461493)) (node (node (lf 84628054252200188107210772) (lf 8855274911780210950174) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150619963546) (lf 1098976176418750514) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 104576584825608357357895706) (lf 114852675792889672121417788)) (node (node (lf 270361) (lf 9371909859828724056118) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 9395421196) (lf 2105521) (lf 2105521)) (lf 1056857) (lf 3547567)) (node (node (lf 6936768500368374268044) (lf 725164211797442572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 11408850966) (lf 112713566560397) (lf 112713566560397)) (lf 139104127639757) (lf 6420223621556246741008))) (node (node (node (lf 43432789811215) (lf 9371765730346996776988) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252682399922) (lf 135250736005146) (lf 135252682399922) (lf 135252682399922)) (node (lf 9003002018649834406036) (lf 115462277578826) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1144050661371822294)) (node (node (lf 49481915793435) (lf 9371927861033094037534) (lf 49481915793435) (lf 49481915793435)) (node (lf 12685058221) (lf 1062960573539254346) (lf 12685058221) (lf 12685058221)) (lf 9224371956933029675210) (lf 1153061708849987774)) (node (node (lf 98967590600869) (lf 8855365009061525962828) (lf 98967590600869) (lf 98967590600869)) (node (lf 14430101705) (lf 137448349712396) (lf 14430101705) (lf 14430101705)) (lf 2105553) (lf 3408225)) (node (node (lf 3288670225) (lf 1125988426924900364) (lf 3288670225) (lf 3288670225)) (node (lf 5302214671) (lf 111061009776666) (lf 5302214671) (lf 5302214671)) (lf 9298240007368015970476) (lf 9371873810140984098832))) (node (node (node (lf 936845490254913676) (lf 8043735265026314502172) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622825) (lf 17248583748) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 16510713964) (lf 8120901719) (lf 8120901719)) (lf 9445854497302006923448)) (node (node (lf 85837127663781805736280084) (lf 7600878309163263246382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325111) (lf 141303083761772) (lf 12819325111) (lf 12819325111)) (lf 14832853197) (lf 3408145)) (node (node (lf 3892674603) (lf 9298239993616737894484) (lf 3892674603) (lf 3892674603)) (node (lf 128107668906181) (lf 14093533198) (lf 128107668906181) (lf 128107668906181)) (lf 15369543845) (lf 3473785)) (node (node (lf 3892740147) (lf 134151224066062) (lf 3892740147) (lf 3892740147)) (node (lf 14027432137) (lf 107763145932836) (lf 14027432137) (lf 14027432137)) (lf 132507057856721) (lf 6641602569237720039448))) (node (node (node (lf 98966516727957) (lf 9371729702649489375262) (lf 98966516727957) (lf 98966516727957)) (node (lf 103916399583387) (lf 17249026170) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711884953) (lf 1126029664784957548) (lf 16711884953) (lf 16711884953)) (lf 140204578791611)) (node (node (lf 52228882915351) (lf 9372026949020989390894) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056825) (lf 180232) (lf 1056825) (lf 1056825)) (lf 14967070935) (lf 3457321)) (node (node (lf 90673421238059478307651596) (lf 1318920) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 9002749779680795328532) (lf 1679437) (lf 1679437)) (lf 15906726059) (lf 6420151563962208682000)) (node (node (lf 93091568025198314593337364) (lf 1062938032678469652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089990970954121427) (lf 7748515306650433257508) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 68727597867093) (lf 6198817663272125448220)))) (node (node (node (node (lf 41783321034765) (lf 7527046286976412385308) (lf 41783321034765) (lf 41783321034765)) (node (lf 9002857884217955877012) (lf 738678859909857306) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330785941) (lf 15570714674) (lf 121510330785941) (lf 121510330785941)) (lf 9298276040563618382004)) (node (node (lf 101165808427156) (lf 8043681222930297585694) (lf 101165808427156) (lf 101165808427156)) (node (lf 4094124077) (lf 945863684692525124) (lf 4094124077) (lf 4094124077)) (lf 138003542139083) (lf 139105067180253)) (node (node (lf 1319065) (lf 9372080996614564446262) (lf 1319065) (lf 1319065)) (node (lf 46734412161093) (lf 9224065668171392303116) (lf 46734412161093) (lf 46734412161093)) (lf 1827037) (lf 3490121)) (node (node (lf 1433647) (lf 765700456734605324) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 14093533206) (lf 130306155323589) (lf 130306155323589)) (lf 132507057823949) (lf 7822194185559232315408))) (node (node (node (lf 42882966880271) (lf 7822257242551085383708) (lf 42882966880271) (lf 42882966880271)) (node (lf 8120639541) (lf 801730904430362660) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 16510435402) (lf 1761367) (lf 1761367)) (lf 1144050111280234678)) (node (node (lf 120409073901723) (lf 9371765736944066543656) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091053) (lf 135253487525962) (lf 16980091053) (lf 16980091053)) (lf 9224362949183415074970) (lf 1056889)) (node (node (lf 1384489) (lf 8855419052257054507084) (lf 1384489) (lf 1384489)) (node (lf 14362984648) (lf 9224173754562449391628) (lf 14362984648) (lf 14362984648)) (lf 1990885) (lf 3514795)) (node (node (lf 11879702697) (lf 90170758299662) (lf 11879702697) (lf 11879702697)) (node (lf 14966972619) (lf 134150754304026) (lf 14966972619) (lf 14966972619)) (lf 925775) (lf 5829873772398985314328))) (node (node (node (lf 29139004497941) (lf 9298140883638609985564) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232283) (lf 14094180434) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 16779231354) (lf 8120901705) (lf 8120901705)) (lf 69827377979451)) (node (node (lf 103914386186389) (lf 7822347324439237607470) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819292335) (lf 141304023285882) (lf 12819292335) (lf 12819292335)) (lf 16980353237) (lf 3522833)) (node (node (lf 129205167038635) (lf 88520619204628) (lf 129205167038635) (lf 129205167038635)) (node (lf 5235114059) (lf 2015246) (lf 5235114059) (lf 5235114059)) (lf 136905372803273) (lf 3391869)) (node (node (lf 133603213615283) (lf 137449758998542) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027399313) (lf 129753378816036) (lf 14027399313) (lf 14027399313)) (lf 9445818463007429755056) (lf 7600842268271616311320))) (node (node (node (lf 954862087519273109) (lf 7896017198347805163550) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 105015911276699) (lf 127554758647850) (lf 105015911276699) (lf 105015911276699)) (lf 51133398278171) (lf 9372081034555501134042)) (node (node (lf 34636696838159) (lf 9371765743541136310324) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564857) (lf 11945787400) (lf 1564857) (lf 1564857)) (lf 14967038159) (lf 3506477)) (node (node (lf 103915460059301) (lf 115459526115336) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 111060607123476) (lf 42336231399437) (lf 42336231399437)) (lf 1126029664986939562) (lf 5829873768000938803216)) (node (node (lf 134702591025331) (lf 135250735955988) (lf 134702591025331) (lf 134702591025331)) (node (lf 133055538446547) (lf 9002956954059747770404) (lf 133055538446547) (lf 133055538446547)) (lf 65978550091828) (lf 6715326497336932417564))))) (node (node (node (node (node (lf 40134926082057) (lf 7822131141761518780444) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702322573461) (lf 93469293232150) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 107763548586026) (lf 46734814781461) (lf 46734814781461)) (lf 139104664576181)) (node (node (lf 29688827412503) (lf 9371765731446508404766) (lf 29688827412503) (lf 29688827412503)) (node (lf 102816351084699) (lf 1125993376136511530) (lf 102816351084699) (lf 102816351084699)) (lf 52232909905947) (lf 9372076526007534436538)) (node (node (lf 122056529404058) (lf 9298113875234985246772) (lf 122056529404058) (lf 122056529404058)) (node (lf 1548465) (lf 15838576648) (lf 1548465) (lf 1548465)) (lf 17114587295) (lf 3359035)) (node (node (lf 97318390243469) (lf 134151224066056) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 16509992980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68726792233005) (lf 8043483056850111528976))) (node (node (node (lf 112711552966797) (lf 7527055294175667142684) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669491) (lf 882794047985975322) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307415701) (lf 111063828348996) (lf 119311307415701) (lf 119311307415701)) (lf 136905775538391)) (node (node (lf 1269787) (lf 8043708244528061857822) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 1157559257807093828) (lf 4094009373) (lf 4094009373)) (lf 138003676356811) (lf 9445872513899808129212)) (node (node (lf 28590255439909) (lf 8043735281518988918842) (lf 28590255439909) (lf 28590255439909)) (node (lf 117111747322053) (lf 107761535320076) (lf 117111747322053) (lf 117111747322053)) (lf 1810649) (lf 3539277)) (node (node (lf 104465417232554) (lf 1157540562351046668) (lf 104465417232554) (lf 104465417232554)) (node (lf 130305886822541) (lf 16778215446) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590605) (lf 9371729694952907980816))) (node (node (node (lf 44531361882121) (lf 9297996768450533867548) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639145) (lf 1062939682818326564) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415315) (lf 16510500946) (lf 135804250415315) (lf 135804250415315)) (lf 136905775554793)) (node (node (lf 119859250970779) (lf 7822230229749414133804) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228341791) (lf 141302815146066) (lf 4228341791) (lf 4228341791)) (lf 6241869853) (lf 2105585)) (node (node (lf 101166882300068) (lf 9372062994310682837068) (lf 101166882300068) (lf 101166882300068)) (node (lf 12101460473106039078920) (lf 801730896981164046) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 15638241477) (lf 3457393)) (node (node (lf 16174686381) (lf 107762944606222) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 7231925402294775332890) (lf 7583965257) (lf 7583965257)) (lf 1040463) (lf 6420178589958019465240))) (node (node (node (lf 46181367611413) (lf 7527046288075924013086) (lf 46181367611413) (lf 46181367611413)) (node (lf 67623924949035) (lf 15838748780) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885015) (lf 1099005863836680234) (lf 16711885015) (lf 16711885015)) (lf 69277487677498)) (node (node (lf 121506572181645) (lf 8855392014166615818286) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 141303754948724) (lf 17114325151) (lf 17114325151)) (lf 6376087639) (lf 3522841)) (node (node (lf 128655344124075) (lf 88520081375240) (lf 128655344124075) (lf 128655344124075)) (node (lf 129207314784459) (lf 1099008059235991566) (lf 129207314784459) (lf 129207314784459)) (lf 1117024664621449384) (lf 3539325)) (node (node (lf 133053390700723) (lf 801729254290505748) (lf 133053390700723) (lf 133053390700723)) (node (lf 49483795300435) (lf 1044928583044513828) (lf 49483795300435) (lf 49483795300435)) (lf 16846348531) (lf 8043618169236979400728)))) (node (node (node (node (lf 39585103151113) (lf 9150296715071022415900) (lf 39585103151113) (lf 39585103151113)) (node (lf 103915996881045) (lf 15570575382) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 129753781469226) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028021)) (node (node (lf 1253401) (lf 7822257243650597011486) (lf 1253401) (lf 1253401)) (node (lf 7010609527555859234970) (lf 945853789087875122) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 50033349713947) (lf 114852675792889672658419804)) (node (node (lf 1318945) (lf 9371864823832450269238) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 1098971775351734280) (lf 1515681) (lf 1515681)) (lf 761945) (lf 3473729)) (node (node (lf 130304812884133) (lf 88520081391628) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 10334978070) (lf 114912724082829) (lf 114912724082829)) (lf 139104396091627) (lf 7379409277394614468624))) (node (node (node (lf 112161730035853) (lf 8043591149838238384156) (lf 112161730035853) (lf 112161730035853)) (node (lf 1107989974287311026) (lf 127554154610714) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 134704470204565) (lf 134153572876356) (lf 134704470204565) (lf 134704470204565)) (lf 136905775308983)) (node (node (lf 50031738740763) (lf 8855419026968287068190) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 1157540566511796298) (lf 12685107373) (lf 12685107373)) (lf 120410684874907) (lf 140204578889951)) (node (node (lf 99517413531813) (lf 9371927876426256826426) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358017413317) (lf 129751768203276) (lf 125358017413317) (lf 125358017413317)) (lf 1777873) (lf 3359063)) (node (node (lf 3288703017) (lf 1098966829160628236) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132620) (lf 93468823470106) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298240007368016167116) (lf 7822338300747308433424))) (node (node (node (lf 82209907429036952849055752) (lf 8043699236229295472668) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 17248370730) (lf 12416622745) (lf 12416622745)) (node (lf 16577716439) (lf 2015464) (lf 16577716439) (lf 16577716439)) (lf 136905641238745)) (node (node (lf 51129237069845) (lf 7822338316140471222316) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228243487) (lf 135254024396882) (lf 4228243487) (lf 4228243487)) (lf 6241755165) (lf 3514795)) (node (node (lf 1400875) (lf 9298239990318203011150) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 11945787406) (lf 15638077641) (lf 15638077641)) (lf 15906676901) (lf 3408249)) (node (node (lf 1466419) (lf 17248878606) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 9224434971037418749978) (lf 14027448521) (lf 14027448521)) (lf 69276749381678) (lf 7895918115857467949080))) (node (node (node (lf 117108525703317) (lf 7822203200455068467230) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916399648939) (lf 2015393) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368537) (lf 9224434984231558283314) (lf 14564368537) (lf 14564368537)) (lf 139105067163835)) (node (node (lf 1302559) (lf 9371927869829187059758) (lf 1302559) (lf 1302559)) (node (lf 499769) (lf 9395339272) (lf 499769) (lf 499769)) (lf 8523604055) (lf 3490077)) (node (node (lf 59926403964941) (lf 10804707336) (lf 59926403964941) (lf 59926403964941)) (node (lf 128656686547147) (lf 6567779561946705330196) (lf 128656686547147) (lf 128656686547147)) (lf 9150666052578913616040) (lf 3539327)) (node (node (lf 64324987412501) (lf 1157540562887917588) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953392339) (lf 7748434241857140441124) (lf 120410953392339) (lf 120410953392339)) (lf 16846315699) (lf 9298113859841822457880)))) (node (node (node (node (lf 42334217707533) (lf 8043537106642709839900) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 134151224066070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530389) (lf 107764085456946) (lf 119311307530389) (lf 119311307530389)) (lf 139104664330421)) (node (node (lf 84628054252200188107210760) (lf 9150422816960100646942) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224218816401005428890) (lf 1157559256599134258) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 121510733439179) (lf 114852675792886373586534460)) (node (node (lf 270353) (lf 9371927874227233570870) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 84671790792716) (lf 2105505) (lf 2105505)) (lf 729121) (lf 3408201)) (node (node (lf 8707709976289488486564) (lf 738678858970333196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629963) (lf 11945787414) (lf 130306960629963) (lf 130306960629963)) (lf 139104127639725) (lf 6420241635954756255760))) (node (node (node (lf 43433863553039) (lf 7379535384781250838556) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655833) (lf 1125988427864424474) (lf 3825655833) (lf 3825655833)) (node (lf 9002984002601856041108) (lf 15570911306) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1144050661371822262)) (node (node (lf 49481915809819) (lf 9372026940224896368670) (lf 49481915809819) (lf 49481915809819)) (node (lf 12685058205) (lf 1157554860163170378) (lf 12685058205) (lf 12685058205)) (lf 8191345281055680184474) (lf 2105473)) (node (node (lf 125355869667493) (lf 9371873843126332932172) (lf 125355869667493) (lf 125355869667493)) (node (lf 1695945) (lf 6567806579146423091212) (lf 1695945) (lf 1695945)) (lf 1712289) (lf 3440993)) (node (node (lf 7583703081) (lf 88520618311694) (lf 7583703081) (lf 7583703081)) (node (lf 6375989263) (lf 115459056353306) (lf 6375989263) (lf 6375989263)) (lf 9298226494919463764140) (lf 9298239956233342550032))) (node (node (node (lf 114361021759633) (lf 8043744272225569259548) (lf 114361021759633) (lf 114361021759633)) (node (lf 16711622809) (lf 13556596769) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 137454792163436) (lf 5973401625) (lf 5973401625)) (lf 9445854496202495295672)) (node (node (lf 85837127663781805736280076) (lf 9371765740242601426990) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 141303620632692) (lf 12819325103) (lf 12819325103)) (lf 16980353243) (lf 3440913)) (node (node (lf 3892690987) (lf 9372026971011221946454) (lf 3892690987) (lf 3892690987)) (node (lf 1044953874766045380) (lf 1900558) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 9003074085041038983332) (lf 3506553)) (node (node (lf 3892756531) (lf 141303619682318) (lf 3892756531) (lf 3892756531)) (node (lf 16174948557) (lf 111061680865316) (lf 16174948557) (lf 16174948557)) (lf 1153054011597586608) (lf 7527046284777389129752))) (node (node (node (lf 116558702772373) (lf 6715425577628246376478) (lf 116558702772373) (lf 116558702772373)) (node (lf 138001394393259) (lf 801734202965245994) (lf 138001394393259) (lf 138001394393259)) (node (lf 1794139) (lf 1126034062831468660) (lf 1794139) (lf 1794139)) (lf 140204578660539)) (node (node (lf 34636696870927) (lf 9372062977818008420398) (lf 34636696870927) (lf 34636696870927)) (node (lf 1056817) (lf 10334978056) (lf 1056817) (lf 1056817)) (lf 14967070927) (lf 3506473)) (node (node (lf 90673421238059478307602444) (lf 97867339808776) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921925) (lf 93468420816916) (lf 44535388921925) (lf 44535388921925)) (lf 16846250187) (lf 7526956208386795044880)) (node (node (lf 93091568025198314593222676) (lf 1157554856539291668) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119861130461395) (lf 9002893903664964468772) (lf 119861130461395) (lf 119861130461395)) (lf 68727597867061) (lf 6346391615862070296604)))) (node (node (node (node (lf 41784394776589) (lf 7822194192156302082076) (lf 41784394776589) (lf 41784394776589)) (node (lf 9002857885867424645268) (lf 10805788698) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 129754318340146) (lf 134704470319301) (lf 134704470319301)) (lf 9150688575524852891828)) (node (node (lf 118757994471572) (lf 7600977379558972555294) (lf 118757994471572) (lf 118757994471572)) (node (lf 4094124061) (lf 141302815031364) (lf 4094124061) (lf 4094124061)) (lf 121510733373595) (lf 139105067180221)) (node (node (lf 1319057) (lf 8043681238323460374586) (lf 1319057) (lf 1319057)) (node (lf 46184589230149) (lf 90169349013516) (lf 46184589230149) (lf 46184589230149)) (lf 1827033) (lf 3539273)) (node (node (lf 3154468879) (lf 801729253753634828) (lf 3154468879) (lf 3154468879)) (node (lf 114912724033677) (lf 1900566) (lf 114912724033677) (lf 114912724033677)) (lf 132507057823917) (lf 7379481334988652527632))) (node (node (node (lf 42884040622095) (lf 7896044218846057807900) (lf 42884040622095) (lf 42884040622095)) (node (lf 3825541145) (lf 882795697723179044) (lf 3825541145) (lf 3825541145)) (node (lf 48934106587159) (lf 137452510462026) (lf 48934106587159) (lf 48934106587159)) (lf 2039929)) (node (node (lf 102265185861787) (lf 8043618178033072422952) (lf 102265185861787) (lf 102265185861787)) (node (lf 16980091037) (lf 141303754604618) (lf 16980091037) (lf 16980091037)) (lf 9224371956382669815962) (lf 1056881)) (node (node (lf 1333096279248805896) (lf 9371927886321861476428) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1646665) (lf 9932275726) (lf 1646665) (lf 1646665)) (lf 1990891) (lf 3539297)) (node (node (lf 11879702673) (lf 1318926) (lf 11879702673) (lf 11879702673)) (node (lf 122059751022794) (lf 16510042138) (lf 122059751022794) (lf 122059751022794)) (lf 925743) (lf 6862891440528599253016))) (node (node (node (lf 46731190542357) (lf 9371927859933582409756) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624193450035) (lf 17248698450) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973286937) (lf 7231925411090868355114) (lf 5973286937) (lf 5973286937)) (lf 68727731871803)) (node (node (lf 121506572230805) (lf 8043708253324154880046) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819292319) (lf 1157559260491448428) (lf 12819292319) (lf 12819292319)) (lf 14832803997) (lf 3408153)) (node (node (lf 129205167055019) (lf 93469293944874) (lf 129205167055019) (lf 129205167055019)) (node (lf 6040420427) (lf 16778215438) (lf 6040420427) (lf 6040420427)) (lf 136905372803241) (lf 3416479)) (node (node (lf 102266796671155) (lf 725164212334313492) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948497) (lf 134151425392676) (lf 16174948497) (lf 16174948497)) (lf 16577896691) (lf 7822203197156533583896))) (node (node (node (lf 30238650343447) (lf 8043591150937750011934) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001528610995) (lf 141302814818346) (lf 138001528610995) (lf 138001528610995)) (lf 51133398212635) (lf 9372081034555501134010)) (node (node (lf 52231030431767) (lf 7822257255745224917044) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564849) (lf 13153894408) (lf 1564849) (lf 1564849)) (lf 17114587351) (lf 3522861)) (node (node (lf 95119232770189) (lf 15570575368) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 115458653700116) (lf 59928551710733) (lf 59928551710733)) (lf 1941613) (lf 6420169578360718196752)) (node (node (lf 103915996995749) (lf 1125988427461771284) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 1062977066414997540) (lf 1744981) (lf 1744981)) (lf 68177573347380) (lf 6862900449926877265948))))))
set_option maxRecDepth 524288 in
private def p31063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32644c487a90a8a06e43118343033604bc2b34343802200943d481170685245e06a898491af14c41888cbe8e2f035436086c712321b0c48e8327121e16044c243f1814e035436086c512361b1c48c86c3123a1adc29a85310a560c5c185805b087603a42f988350c8a325c06587510b06160436588c9121e1b5c1d880250f5206e41a1c3cb009d035606a854313021b04361891d0d8a246c06a85430a962b5c2fa89130bee23f42a685310a5610ec03887e50a9e14d418a831115d1035646b86c10d8a246c36386c30a6214ac29185af07e2035422a845908ba118448a8913121a1f941938431086601c430d85df08a103561f886c70d86235c2d7857f0d821b1448d891d0d6e14c429585231a96016c6a985f30bea17dc48988fd086201c4039831b07260c9c3f28835121a045426882ab06861b24374875d01aa1a5405384b7122e12442498aae86871b043638919078e1c5c1a14d539a96016c2bf86c10d8a246c36389190d86247435b8535062e0c546a98835022613441558c970d2e0bcc3ae87650d921b3c3a186ef0ba603641e580111a85354e6a586c70d86235c2d785b10afe1b04362891b12321adc6a986450ea21b2c3a28c990f5235660dc83cb0ba5355e15286969aa7090c11e87e500da23f26a5c3f10d8e1b0c46b85af0b621b0429583170616352c6a98d55906a009c0764d538afe1b04362891b0d86247435b8531062e0c4464b8d518486353605287e49a971b04362891b0d862474298852b0be617d421a8912992f0aac26886450d2e1d3c485c75f0eb90fc636386c311ae16bc2d8857f0d821b1448d8919123a1adc29583170616242c45e8241036e0fc402d8c971a9a19143a787510d921b2c3ae87450ba614441e586970f520aac0128d4a9a9b0fc402d86c10d8a246c2308d3f0fc9325e1f8805b11ae1b0c36086c512362474188830b0be617dc47e891104310fc636086c51236242c45e824107c61b1c36188d70b5e16c448e86b70a620c5c1888a451226325c1f886450bee23f46a68c990f5200043f28d4f80e202926a6c6c70d8a159c4c043f18d6e1b0c360891d0d8a246c1f1890b117a0904522891311ae115448a83f10a81325e36086c7123206dc36188d70b5e16c42bf86b70a6a0c5c18a87510d961d142e983cb192e1ea2522c5f508b2132432289d7882233dc3a749b18d8a1b1c2b34125824a2912488c5f10a81242e36386c311ae16c436086c512362474188830b060635342a085f10bda336447e85f71362244448549b191ae1b1c36185b1030a275c4d84d4d8bc61502373c6d10dcd352e07688349a932b74559848d158d351e2b9853b0d8e1b1436185350ace15940978d1b0b712a465488a7f04ce2b72485c2911215235e2b9857511ad351602b802a95d30d5c0a6890d000e22f254bc4d101b124465748a8504ce2a5a46bc6c10d8e246429a8523062a0c0c0d383bf11ae17144884d4380b21ea26a0c5f103cd34fe2988317062202824ebc9d70d8214d418b83151312015c02287a89a7b17bc14581e6990b154c2f28c849a770a2c05f4d398122003a69bc3150606068269ac1f1025934ce24683ea9a631b1c36185750b5d34be2af865699f7070c67d48239a5e0a8414e88229a5f206c15488469a5b0be43218d010e1933fe67f80d89a570c0c291810a9a53146c35687690e65349e38081f69a4b10bc03c4d119a2212da691c555027134862a481389a3f17bc0f14d1d88d610d2689c4f71a32344a68dc32709b60eb22eec6c70bb9346626984d50665345e38582f89a2b063409d4d13879e0d2c29c4d1187ee0fe42f684ba9a1f04bc0a64d0d825e00b2685c57d0a8134262f581e49a0f08ac0f285eb046534162f386349a071b4439f4d018d961d4267fc51b0dd21d7c39a4cfd8ebe1bea67dc12f028d33e608d84e3004e03aa67bc75f0e551cee367873b0a351c9615484cd0b0e05dc1c486fd0e7a1c923b4c76b0ed133d63af870099e70d340a54c5f84d2317a678c547066133be358863699db15c42db4ceb8ac6195a674c5710b65339e2aa813a933326644cb831899cb070c15a812f0329338e08e8cbf0a620c62670c0d903ee1bac66fc7530e0533762f3854099b7178465d4cd9825e0ad410b4cc38ae2330a66bc57119ab150c2a04cd38a9e15541d5409d823a0272082c1190209334623583d5199f0c9c1ab4ccd8ae215024f1c9e113c60c623e2c119023a1f12665ca4d149e0c621b2c3650a81331e03a8cc700f533261298cc788de32fa662c20300e9330e2a68540998317bc2a04473823a11cc0514cbf823a028a65ec11905b2041265dc5790a8132e62bd8540995b0aac6564cb78af60dca65ac5e9196932ce2bc8cb2996b11341fe47078ed61c1a659c28902cd32c636385a507ae071c2ec4caf86ea0d7a656c6bb09a20be406c870b19571d7c3744ca985f21d1c3a4870e994f17a41fe4ca5869a0cf2651c17f005132862a98540993f17ac2a04c9d8bd6078a397c76b0e5d326e109813a91eb1b1c36186c111f223d42c088da993314d418b8315192f009402a4c9581e202da649c5ed0a81324620283ea991f0e541994c8d8bee0752645c0cb00d5322603089fa990f07b40ea4c858d8a1b0c102861a99070dec1af4c818d8a1b04226863498ff0c9c1d54c7d82e20dfc63dc0cb004131e618a83110291) (ReplayFast.packedGroup 6 0x14d429183150606150c2d785710ae60d0c42880230f62045c0dc83cb0ba61d2c36786db0096069c1df88db006e24da1a1c6c10d86252435b852b0a460c2c181811309a20aac34b87650d9e1bbc06b80a7052a12ec49180ad127d06de36186c7036615fc36286c1128e25244a286b7048206dc1a1802310a213441558c970d2e144c3b185d3078f1b343a343438d8a1b044a386c7128a06dc120857f0d6e14c418b83110f6200ac1e585d30e8a1b2c3a8864508b2118449d87eb00e60292154c6c30d8e06cc0c880110d821b144a389490a6a0c5c18a8311061617cc2fa821f1276016c039807110a21fac08984d10556036423082430dd21b2436f80990552230400080570f610aa636183110d8e33ec0d9c5b90a7616d2092c0c902d2160c0098031135903fe311853d0c39035636386c50d861b0435b85310a56247448c891b07e224341e3845d0e2e049439587e5022a090c1a188c90366160c2e987450d961b8438c80d501321d541a340d581aa0044360872b0fca0fc44868535062e0c540018d4281ab1b04363891907e224341e386c512361b0c48e83431192160c35b81b30ba61d1c36687390e1e1d1436586e10e861b2437d86e9024a035456f85f711fa0aa439587e50486045438b845d06220c2c0bb8121043e016c039809501fe20d21a1c6c1024a1c5c36389190d8a246c1f880d50d86247429a8317062a0c44185871b0bee23f41a1890f0b022b542b7821f033601cc6a2456f8d8e1b14099812f0add1d5618d871f80b610ea1a1c6c10d8a246c39587e5048604541f8890d08ba1b1c48c83c7110e1c7c0088027004a20d43d481b906861b5436b86d90d921b2c36686e90dc21c3c39c80ff012d1c7e44386c10d8a246c361891d0e3617dc47e872b0fca090c363891907e2243422e83c701aa14d4295831506160ec40cd831b024204bc1a388bd0e3e06dc0a086f98da21be238dc6c10d8a246c39587e504860494363891907e2243422e83c701aa1b0c48e86b70a6a14ac56f86450b021d5448786cd0e36221c1a3891306360ec2443c6c10e561f941f8890d000632643d4472b8e2e1b04362891b07e2243422e80d50d86247435b83150616221c48a8d3f00b601c403788fd106a0a9411e86450e561d3c0cd86c90242349a48ac7170d821b1448d86c3123a17dc47e80711a7d221e09287170d821b1c48c86c512360354361891d0a620c5c18888c90b062b7c2fb8d4f11f9049636386c507e2221c092491380221b0436389190d8a246c1f8890d08ba0f1c35b82430c8a1d44365872b022a1b5c41a80230f5206e4027472b80221b0436389190d8a246c1f8890d08ba1b0c48e86b7192e1cac2c087a9004a243a092c5f30d821b1c48c86c512360fc4486845d01aa1b0c48e85350a562b542c185811192243c48983b10022009401387a9106a1cac120823d117a23f4097812492271b0436389190d86247406a86c512360fc44868ad50b02243c2c188c90be61c5c22e8531062e0c4421789130022009401387a9106a354439549138d821b1c48c89f30d86247406a8ad50b062324298852b062e0c54188830b033603b441a8d4d02421b0436389190d8a246c1f8890d08ba1adc121805d0c8a23f43aa812f0d9a22f437a81b7000e050238bc6c10d8a246c1f886c3123a244c2fa8717066233c42a88ad68e2f1b0c360891d0d8a246c48985f50d8e24641f8890d01aa14d429583110e2e243c1d880111312245456f85831192009401387a9106a352c48b49898a5614d406a86c10d862474363891907e2243438b890f07620044362891b062a0c4456a85831192009401387a9106a245c120823d117a343c47e49158d8e1b14443c5450ac91c5e2c0831d154511562a8833287e31b0436389190d8624741f8890f0b0203542918317062a0c441858303067204346718a15122a221c04087e487e30fc43608535062e0c54188830b0606115445e805719c61ea400087e488ab115406a871715be2b542ad898901aa1b1436186230c3207a42f281d31525262606a845506ea0cfc1ff8327063e2a8a38bc0d50d821b1448d86c3123a14d4298852b062e0c5418885f30bea17dc48988fd064e10ec03983b100ae33ec014445581aa1b04362891b0d8e2464361891d0a6a14ac18885831aa6232464c87a90e2e0ec40088027106a115439585f715d1115636086c51236115419c89148e571b0c360891d055613443638919079606e408b86c512361adc18b872a922f1b0c360891d055613443638919079606e408b86c512361adc18b85f508b21cae322874f0ea21b2436586e90dae1cdc06b804b0a36029c07c8d2b110d1c5e36086c712321b0c48e85831192354c362891b0d6e14c4295831706220c2c18d8327122617d422c84c90c8a1d3c364872b0826016c05287e500be355207fc6c30d82247435b8523062e0c0c26882ab0a36035c17c80ff014e042444343f181aa1b04362891b0d8e2464361891d0a6a14ac48b85830b0223244878d5313121c5c1d88011004a009c3d48835022e06e426882ab06861b5436486e901ae03641f8846111ae1f926a9c6c10d8e2464361891d0b062324362891b0622352e120823d117a2ba667d88fc93131b04362891b12261164361891d0bea1b1c48c89170b02243c2c188c901aa1adc18a830b0c8a1d4436586d71302)) (q (ReplayFast.packedGroup 6 0x1b762a585b08db332a42e946d5815a02a445a46d184d60552367c54b07611b362aa83328d97155419846c9822a134402e83428d6f1d2437a4109822a0422322c7530dc1188e21980fe8c3b1c3417c445d8a8e1592036c0d500da1b0436387b911ae11743f845b9862a0c0c0d4445d8d8e1b043628523062e0c541888303021a052c0a388b70a9211742b28957066e02044a88035137101b636086c70f72235c3f888c300da000436386c10a460c5c181833712a225ac0868035116d16d608a8099009e144e37087530dad117636386c10a6a0c5c18a833b0672254402b89310f72000c01a896a88b31dac38244558e7a1b921a1c2ab01b10c2e2fb8d5683e7146c0dbc6e10ea61cda0adc6cd0db104962a683328213026415480d8814b154c09c406f95520dec55f406d8d8e1b142b686c10fe2230c49880071301016621784548047029418a8311028e298c0ad83430d8e1b044a286c3129204942c188d100b20c2c01187b1079606e408b81b701b6016c0f981cf00221b144a386b70a460c5c181806f127611642fa85130c8a28cc48287510eae01b436586cf0fd61b5c3728095009603c408488a48617016429a8317062a35120dbc1b7014a1b0436189490d8a251c298852b06220c2c10f8d3f086a24143f5893b0bee32220dbc1f3039e02940db86c10d8e25143618949024a160c468830b062a065c53186c5128e1adc2958317062217c422e85470666108469f821f0fd624140f2846104860a1c28980e900ba214222ec6c103e6073c02c86c5128e14d4298852b062e0c542da88c10482117449d843b1a8a01be02d86c50d82251c36189490d6e01ba2dac0a50add01be03780730fd6241423085128adf0c5418881468a2717dc15281f50c8a1c043af874e88bb029436086c312920f8c36289470d6e0c441858a4500b634fc10f87eb00c224121a1c6c50d82251c2988311048632fc3f5425f8a8e0d3419741f38d8a1b044a386c312920294188830b042e24142fb81f3027a292c3638945024a160c09441f38d8a298c363856d06721b0405283110616085c48286c5128e1b0c4a485f70d8e298c2b3853d0c6a2b9a0adc545136104960db8a6880b302940db86c70d822514361894906160c540cd88d10b0601643d889ad130a01144e940b98da21b72052c1b70d821b0c4a486c7128a029405c88d1026e160c2a48ad4817304940bf86c1017229fc0ad8d3711b5056e0cf89ce81731b1405c81330d8e02942b340b98d8a1b044a380a50d86252448281390bee154c2a48ad6814b04940db86c10d8a251c36189490d8e25142988317062202e42fb85f5120a24ec09788d10b0626140178073014a27dc3f58091142902e636080b901aa1ec207ec11319c1035629a8315062e015a05cc1250086343436386c1128a0f2c0dc8117024a004409086c5128e1b0c4a486b70a620c5c1888905054a08f405c87eb014a016c0fb87010e061b2436586d50e161bac02582f901aa2a5c42840d58d8a1b0c360831701b601bc69580ff114a03dc51940b98d8a1b044a3823d0d86252415286c7128a06e408b81210d6e14ac18b830b08c203f402d805d10a203a40ad86c90e021d740f980b901770be438686cb0ea2191205cc1cf0d821b0c4a486b701aa229405c80bb124624fc12f84c50d2503561888303059608ac06a415b8d8a1b044a3823d0d6e1d3c32240fd8d8a1b044a38461047a1b0c4a482a50d8e25141e581b9022e049400881210d6e148c18b830303ee1c0436486d50dbe1c2c025809505f203f408688a480b314d418b831500b104960db86c50d82251c36189490d8e2514295831706160d0c482845d02b604bc09288d110a2160c0768adf00e617d449d415b82b615244d8445d82b61b041a189050a921b14363852b062e0c2c10980ed10a2159c092c6c1068624140db86c312921b1c4a28535062e0c5409788d100b204943d843438d8a1b0c0f4815b0a920d0c30d83f18bbe29c21a1c6c10d862524362845d128d056e0db86c50d82251c36189490d8e251456a858311a2056c2a9813315ae17dc482415b861606dc18a86c10d8e2514361894915aa160c468819902b62b5c3458add1976179c56c415b861606dc18a86c10d8e2514361894915aa160c468819902b6150436086c30d8a14c4295831706220c2c1a1890501fe0fc421780ed13e6214402e80a50fd50fc61ff856e8687178c56386c1042627cc30484551276101c54f415b8d821b1c4a286c3129206dc56a858311a2056c2df88f4836f1b1436086c70d860c541858303036606dc1a183f10a9616bc6988571032a33942b38c8505222a4449143f1836e1b0c36381b30d821b144a38949062a0c2c1f885f50a26065469885430a9a15be1928a9e8a271b0436289470d8625242fa893b036e0d0c36386c3036604cc2d78d470d8204bc46085350a620c5c18a831100b226043d880011a9e1faa1f8c343036e1b0c36381b30d8a0fc409781330ace2b5a1a1c6c30d821b144a38949120a0d0c22ec5f714d90fc636186c703660c5418581951a62150c56b43438d8e1b14361854b0c3614fc2d742a98dd21d7c36f41b78d8a1b044a386c3129206dc2fb82a9120906de36186c70366064436286c1062a0c441a1814d11822b5c2a585af0a7e06dc30d43438d861b1c0d98185002215fc36089450d6e) (ReplayFast.packedGroup 6 0x29c2473c3f10a7a1b0c363853f0b5e1b14295852314e21d442ef8a6d14ea16ec47988f10cb632344768a8b072612d2472c36309690fc61f885b18ea229c21f8c3f106361b1c361853d0a7e16c42d786c50d8214d4298852b0a4610c44f788e7159a23a446e88eb077e0d8c19b88e50aca196c56e4acd862a0c444648181028e354c53148e78a560c6c29883f108620c4465f86c70d8614f429f85b111ce01e44868d5313f72b1c2028ad693df179c53848e791ce2b3420389fa91cf101420789ee91bb1b1c36088eb11ce170446e4d5f850e059a464c8c9138135762028324991b19746464d5b8e420e226acc5711245355e2b9839b06dd35562b9836e9aa7150c4d84d51849619526a7c4d3097535362f78d2e9a970aec0cc4d4788d6118c19e4d458aa210946a1c34b066128462f684b107f5283e5088a0f063134fe3498d379216345a11ac37b064a0d7c1ff82349a63158c30f4d2f84060792695c3ff0bfd349e2a485409a3712c45744d0f856a06ec18c49a7934e269418c4a2d945a28ac18c4d0d880a17fa681c405170933fe1bf837b164d33ee0e385d899f31a34262871299d705a44c2420b828a082c0524ce587fe338e23b83ea910f0f64443401f82de007a670c375066533661bd8324995b17b41fd83f9088a128a654c6850cfe0b8442f4ca18d0e19f415986a8993713041924c998496194a11ac47707f508c611a82fd0461325e23b83fb19130ffc1924c8584aa194a251c499094614e2640c6850d520bec35a4aed883e0fe2574c5ed07f9251606d891d018201dc03d8279050a04644a24adf87ae1762551c28b12392a5e1e885d89527030408d80e30a712a462f087048d0705b40aa46818d0614fc3404a7f833e054a527c3cd065d1bc637882f8948b17bc50a4a3386ea0ffc19944678ad2159412a84670ca528562a3854093ef070c0a349f388ee0d7a4e9c16d0259022e048808a93730f6402b49ad841e04ea4c4c6690a81261612c815493030e94199496b85be04324abc4771239254e103892e92a30dec4a4c407064922de0aa812d04b222da4a3c045003d251612783188dd31784374493f83d604b249dc265126f07540aa81e902d204ea499c40507d124c6102892f8bde0a2c0f249238bc2328248ec0db0189246e1bf835c923303bc063491788ee24561d983609227123c1f648b783d20792452c0db00f51fc61e387348f4b044c67f475f879222922e6c5cd0f4906de08a81b68e03044c38040fd854603f23a9c6bb192d1cae22d872a8e93044c656473f88b622da39ec6bb0fe10c2e35e830a8687044c1a147398d8a34ba39bc24704551c563628cea8c871af432140d78226035a06cc11301b11ab635c86ac8093045c02446418d7a1902348c6bb0d21013e08b804e8097045c02545d38d7e174a04cc1150131025608a8094812f045404b46938d761a4a34bc6bb0d2d1a3e35d868e8d2b1aec34a46ff8e2a1bfa38ec73d0e391bc639e86f08e531d2439447238e921c8a38cc7530e311cc63af87308e431d7c390451b8e7e146a39ac7390a351cce39b851a8e231cd428d470f8e66146a17cc71105f1044638782f8809b045c02641018222040242fc6c110bd20d63618834857f1b0c15f4887823e221a3a2c1170e89243e35f8d58921b093467d490587aa346a47ec24d19b1014e08f805280af047c02b40e9823603a202ac11f00a903ae08d80ea821b046408645db8d8e176a2ecc6c70bb1175e36385d6813f047404f40a1823a0282354c6c30d51195e36286568d6b1b0435a46558d8a1952329c6c50ca5041e08c81068217046408546b38d821aca353c6c30d4d1a9636186a48d471b0c35146a18d861a82428c11f10a123e615d8cf88e1b04fc17c870d0de71d4c379471385f2146c68187128e131c2417c41ab85f21c5438941a5834a0bfc0d548f58aea06140b245898d161622454c045007d1ed645480330f6921ce55f887315d9236e34585fa91af12bc1b948758bea23aa3d3c7a7006a21d2468c4b30cf923260cf8a4e9187160401148c189260d82439c6c30d82238c470865b06c11e962e087a5006a21ca3ccc81b002a1e623d6c5cd0b8a01b23d0c7a10f5a00e43c847a391821e4c01c87a2918300d401b8870917b080c03d48b981e2010245bc11300be08fc04c48a5800606c400985b48c0b18143098540910f071402a485f89f21ad2428c3df039a015a15fc2bf0d4d21261ea84d50a7120d630b84dd0d49204e36182510c1e194a076c11b01d91fce2f583fc8fe30aac34a47eb8a9a0cba3f2c51d0a420eba3dcc5ad02491ec608b8015099e03623d4c113054e004c06c476b8bc6108c1fd41b78486118428d81b701291d7636386c508bb0d3422e4241848205023a8c5e919011d1e1ca802a8e57017c2658108862f08ac2f5863481471b0c360872b12660c5c29a85310a460c54188830300ae1eec051810d0fe622e4001896b00661d1a395c3370d861b0439589528db71cf436d472b8d861b04395806c8e8f06a447c472b8b721caa3a2c1b90796012a395c5c511f11c6e25783708e2f10bc198470b8bbe1c162a285408e07154c64d470189a20d0c34b87650ddf1cf437746fb8bbe150237ac5e50a811ba62a885408dab1b5442f8849015e204a36ac6d5113602ac49746e58aa6152c0cd46cf8aa21b3a370c3270761))) (q (q (ReplayFast.packedGroup 6 0x2b7614680c495b315ec52f816315af0b5c56ac1bd052d2b4627180ec959b137c0764ac98276093409b4ac782fe238c126813a801b01140064ac387b6176a55fc4db05312aee09b82b502712ade1e683be9567140c3594aaf8a061ad2554c56302992a9e2568ae8953f059c157816288cb119429c4a938aea1502545c24b1aa2195c31483f084ef09dc0b24a8589aa0eb253ac185005929c61c8834b053129b61238a5494d30b7c280810c94c70ed41b04a5f8af6059252ac1c3055e0a5a525c247052d2886065896c940b046408d8287017d27ee08d811d198927be21887030865276e14880be8fdb046c08e80768f9f047c08c811d0fda1de401a87ce939f17c41fc41c187a207042ed49b188c613f627e8298929f17bc0f2494d86f60d724a5c2d909f602f40854945857603a24a1c57706e125061258c990cae18a466b43ef88c60fbc22845178a1e145428b865d059234fa38ac2550e29035e268890b195633f434a80d704d605d249ec23d0bee190249ac3931aa9240e15e85ad0d4d01560e6805491ef156c2a048f195221aa2154c2a9012923a6256837091bb0e9c19748d182c60b5c0b248cb89aa136c1fd48c3805e00ac0e2805690d301ec03b824f197d008e0118d0e90cb008c4a2484980462a4a3aec0231959128e01184a28a73008c42443198046344a14cc0230a710a5e0118318843b0a5c17d829884370874182821a8ea3035445946c78156211a362c337065d1b0e2f883fc8d8305bc0a9463b89e60b4c69445c78cf602fa2d8c5ed197515be2f38cba8aaf213c45180a9124114d625880c08a63232c40e80a910cd01b6036881c8a571fdc43480ad10c9148e1f784b6862f15e41468164862b134406c409381261c4a188c5f103c904c613581568047008c36386c514e204c419c856514c50c0e2bc88e882631b14360831106060c5c31d40d5925a02a442e40a382da22da036c0ab10cd008e2d8802311e215bc036402380da008c2a4856e804701b418a83110046154c0a6402380da16c406a85350a56028c2aa8cd302622b5456b8a9f06f6008c2dd86c70d8a1b0c4a189410bee240a051cc7900d901be24783ea80db01b405185bb00da171c2d886c70d8614d429183bf129d01b62e388f711a216c429e80d50d8e1b1429a852b11860eac46e806d0aae15b43ae853100de0cdc49a406f8b6201ba298c6c70d8a1b04298852b0c6a1d4419a8431129a24d44a5837b0bea2a9a3aec5350b6214ac06a83ab0eb901b629a85b10a56035446183ab11ee01b43aec5810b76008a036c5450a7a14ec36286c30d8201b433e847715b218d43a8843d0eb901b62a288dd118623dc56c806d0a8a14d42d8852b01aa0eac36385230ea212d454f8add06f6196c49e48dd91ee16c44d888dd15861a2c55d8545156526c62d88abe918716c42a388c31565237636086c30a7614f433e84770b621b1431a8751087a0fb455748c38aa2151c2e388f715ae1a2c56e853b0a7a23722e3c9b1076a171c2a389ce8b8f14d42d8852b01aa0eac47b88c30b8d27066808732936326c42e3c5c7014526c62d889b10a8e2aca4d8c8f70b62035429a852b0756230e4d885c1118526c62e3806c92ab0cfc19148f781aa2b8406a85b1156e14f436286c10c6a1d4421e8ac911ee21d45724939880a0c8a47bc0d5159214f429d86c30d8219f423b83ec91a303542a48ad511a216c4478c549156523462a48555153e0dec56c85350b6214ac66980230aaa152454f85530d8e14c43a8843113f616ec49c45b981b600ba2d8c9c111a223c40b488f70a76298c2a285490b621a2c525816d0b722a122d8c52b14c6151429885b10a8e10c436386c3014616ec4aa89b1080a29524e0c5b114bd23c646888f711e2163434589b194c6151453648f18a760dd41b788f10d8a1b0429e89b091e3234447b85b11382276c56886c70d8614c429588f115ce1a2c56c8547155210c420285bb12a9276e0368581014527064e088f115cd2706345858c91a3234436086c30a7a14ec33e8a7493630cec31a48d194ea1b0429e84770a761b0c33f88d104b228845028c951381234629e853b0d861b0446848f781aa29a2479c1a902cd23c62a28ad891df096405b48ed9122220404187ca9137196c44d45b98b72058a475c39506dd238e0bf813691c304bc0cb48dd8d861b0433e88c988ee0d82439c18507591ed62ef83f08f5b0a3447a475d87da2b1a06ac5b901a90fc62a5854081ab03542b983f10eb91e9e2ba818502c503561f880d50aea1d762a0854314c503561f885350a6214ac291831506221d743d380d50ae216c40a38d530a82152c21883bf119223744fd8a9e81ab1e9c18a831101aa150c0a389b081ab035456e47a781aa0fc42a785410ae229d22e6c54f0a81035632c86c70d8614d4295852306061e9c1df80d5021a23243d685c10b9a23cc4ed865b0ea212d447647ad8cb21b0c295852310e623843a8865b096a237a3d3c3030a6a148c1df810d01aa270436087ad0f4e238a3d6c6c10f5a1ed2473c90b0e211d763ae8a6290eb12341f643f187e217242df806c87e30fc429e86c30d8e14fc2d786c50d8214c429588e7014623dc4f788eb0ea2177c43a86c10a56148c1c9875d096a352447748eb87e22aa43ae8ad890eb2a9c218887491cf27bc47348e9851a059a473c8e70bd6) (ReplayFast.packedGroup 6 0x522136c6b50d66068c2f385790d0907de05d80a9023e04643c98537062607dc0dc822483ef02ec054831f023e04643c9829f0fa21bc4299810f0356187417c87670c8a1b6c470889d03ee21fc13688b10e2a17cc3078de70d2622ca136c0bb015204640fb887f0fa2047c3c9810f063e0a7c30e864505f21b6c470889d12ba22bc37787090e0e06ac3968767061214b413686a90be6185c45584cb14f907de08780bb01520c7c14f861d0c8a1f4402e81f7013129f602f87b10642104a136c0bb053e02a4378811902360c241898de711661cf434985f70b0617cc43f852b11fa04bc0e78197029e09b24aec537062615842ee48e180060f2442ec0990ab7032c027431f82321afc35e88af1bc622c20fbc119017602a429b831303ee1afc112c5d9115d07de05d811901521f4408f87930006227402e81e9053e1bc4299810f023614dc29682f90dde1ec42ab81f711560c7c1938aab06ae0eac2ad85770a822a442f6843083ef1ec408d811d07fe132c03e87a901b2251c4db40bb8fa20c3c08f8119021e046c184852d062604744058787058e089442e86a90be602ec307860d105e01f442a829b0476018422d895d10b6205c6f18859037218743228cdf013207dc00181211552212a42dc001036a363404c40bb8a5a0c2408d822510ba1a9c35485e10232202c16387d10a6e0c4c42d824308c223842ee885914fa19ac05d829b105e18542a040bb8236047c3c381b908c2090c35e85f3021e02ea0a4c923029129f608d811f0f0e0c4c29b822510ba1f4442d824308c223842ee885903721af429683090d4e1aa42f0811910160b1c378810f0d0e1b542bc84f314fa096c0d5876f8ede1ab2470c11b10b61af429683090d4e1aa42f085f30232202c163811f0f0e043c29b83130a8a19042ec875910b206e40d5829d0536208441787f30d0e15e447085668fe71494180866b0e161ad2112c1190236202c16387d10542089442d824308c21fca503c537062617623f9c6bb0236047c3c3810f0a6e190c3ac81ab036206e44108cfb10b111662f581e70c661fca112c6890fa21bc4112868115b61bc408d811f0f0e263400180011096158c40b42258a4a0c0435a82a10d761a2408c811b10160b1c08f87870fa21bc4087853706261894316883300fe08dc50d86850bb215e442c8a0703720994384845904491bc629283010cb21acc3784def823e04643c681b9112937b608c811b112e02ac42246c78232046c36347bf8232046c08e87bf01561f2a6f5c745019602526f4c85b015222c26f3c0a909a222ca3e8c119023604743e880a90f85379635e824308c227043214de38a6e0c4c2af85dc8de3046408d86d50a5a0c2432c86a71bc2377c29b83130bb216ec494410180fe08dc37881009bc3046408d86610cba1d426efc1190236196c363c6c711313776015819a9bb70e54475837106320cba5fbc24504652dd60dd819a89b313640744b7196e22dd42038bf6928b13644a24b71880a10245b84dd984e207926ebc16b02510286127807108de02826eac57b06dd374e0138ad09ba3094430886569b9f11bc218442b884a10ac14c4dcd87260dc26e5c5e70ae21a1a6e4c371079a0dca6e3c5710bc21a643424dc587a2176a6e1c5e30b9901ae03580ad03a9292e143820303be079429f853d1abe059409c81bb05ba05f45254dc187fe01ea6dfc28714bd36f610285e50c4136ee46b84af0a7e0ff26dcc1e5048a079a6dbc39506d936d60f5812d03aa05a412c81649b6715d42a78ad694db15dc65049b185aa04ec53680a491970f342f688cb0bda2ba44d883fa9b6310546784daf880e0faa6d6c93509ee0dc26d5c22703fa0782141c57b05f60a0c6898cac9b530d342a385689b4f14dc29683ab1b25206614680be8fab046c08e87d500be20626d2c2050149368e18983010351368620289f89b3f046c08c83090602276a6cec5370a5a28542a085430761366e12c80be9b331a2c2078d9783e217fa6cac11f023600a26c9c11f023600aa6c8c6470c35363e187830906260c044d3840713413636322861c85530ba417582a901b1362e15586929b131514323856a9b0f17940f149678002259a6c2c3ff03d201f26c1c5ef04e619fa6c0c191027535fe1018d208a47134c27a85229afb02fc26c80ec8c07159c2b4847104a2180c32985eb043135ee1868305048a04e409a854f0331144e1218461012e144c0264d7986ee0de43994d77848e06f40a54d7584861902534c5070219042e2f8810b197a079a085c5f105be29a408584fb07f935ce24883ea8313063c0c48296830f061c0c682969ae30b8427f86330d6920d615c88349adf1a6433f4d6d8aee33723dcc7b901fd35ae1ff80769ad30f7402b4d67873606440164d6582fe05926b1c2e70a0e042a26bc4d70d4d358617086b29a9305fc6a44d558302153c2d94d538a9215ba6a8c5530df535260b1816511a22b5269fc17f03020ec2689c57b1a1f0b9416d816699a711c423686ca998b15ec16e82d502cd32b634086870bc21aa256cc5550af62b2409d813702ca0ab456c4c8d8af61b361b785550d9a0dc4197846b09ee134c1e7829888cb13d42324c798302153c2db4ad582fe238c5638ad502752b9e34585fe95cb12341b04ae191ce1a4a56bc16502c604dc09d8ac9055a2b5a56ac2ad15a9)) (q (ReplayFast.packedGroup 6 0x2e442e41f7817603546f68119023603343ff84c70f7e139c24484871122118408c811b0ffe1494184852d06021ad43598631029215dc34285410d5218542f9861310f235d4447805d13ad05262268aac81ab0c5408c80cd0176046c0fb814901aa139c2748891063e1b5218ac119019a1bc408d83090a6e14b418986bf0d721aec4b288950daa22642ee87f30d51052608c80cd023602ec3df845708be2244444831f0daa052408c889506260c042e181a910d5052629b8313029107de08c811f0f1a14dc18983cb0792225444481498aba177206ac0bb0232046c06687ff098e047c3c687bf021e14dc189873b0e22146c3b286f7195633dc05c86e701aa22542ee8de30aba218444481b5047e238206ac0bb0232046c06687ff098e047c3c687bf0de214cc18783090a6e14b42e881b901aa17cc35486570d8e1cf42c08583111614ac0a4888f03ee21e411d86c911c20044370888883ef046408d87ff0556047c3c6830f061207dc0088315009e016c000821f025e21820fbc3090a6e14b4189819b0762152409783270ad1052608c811f0f1a046c3ff83090626017c2fc834310f200440cd8121025e2184000823f0281035608c811f0f1a046c3ff83090a5a362c44c86a90c1a183c447887904760a8c4708a7c819b02ec3df811f0232043c08d83090a5a047405584eb0f02035436a86b9140e210c1e580cd0d4e1aa465685f30aee05246f6860d0c1e20f4416807d0982116c030871113d633dc24784108293046c05d80ab140e210c275811901aa1b5435c811f0f020f2c2968309019a1aa42f986a7195a15dc3df824308c214ec0a4810f1562190423f89c0829318fc08f811b0f02210c1e5810f0a6e14b42b286410eae1cec26184c1107231fc41e40cd823e046c05d80ab0f02281c42183cb0372046406a86d50d72033427587bf0de2043c3638681098a2b8c56d81491bda090c23087130e761a343ab86408293047c08d8781131a000c00088370ac6205206ac11b017602ac29b831301aa176442140d5819a02ec055852502360c0435981491bda07dc26288470cd603520fbc0bb0f7e047c08d80ab0f020f2c275810f1bc9052629283010d6a047c08d80ab0f020f2c0dc86bf09d61efc187810f061214b4189826d063e20c441f807f046e284c22b8a0f0c8e1aa450b8cf90d8d035608d83090a5a13142608847107a181435440cd823e046c05d80ab0f021efc08c82ed05a603dc07982cf05961b544128831140e09b44218ded0796144c0008149102902ee05d8537062603342ec8928819b047405d87e703ee24ac23082430c56046c420811f0f560464449810f061214b418981b9079618ec06a86a70d52178437180cf05460a9c06680d1120223342da8615000222fc0978cbb032d1b8e08e87e7023e1eac08c889302360b4c07b80f3059e0b2c36a851311b224243f980011aee22fa067c6e3079606e438982f9019e034c36d84550e8a03c404a46e383721b8a31dc1b908c2090c155863b0dc703ec07c80f505f21b6c22a8dea8c770aac26883cb0372118412187130a3603dc07980b90e8a032c0db41f78c5602ec08e87e70236210408f87ab0232224c3788533021e0c24296870703ee08fc11b823b117e24244808de304da24a436a83cb09e61b8c354871501aa247c268845f0c751b8e08e87e70236210408c8893021e17cc308860f124e0354265845b15c118ae05d811911261bc408d83090a6e14b418986bf0d721aec4b289290daa035433588f10bb907de05d87090e0e07dc08e87e70236210408f87ab0232224c3788533061e043c184852d06260be468b861d0db6115435b890b0de6247c37188bf00021cfc493862b0d52195c06a855d09a21cf40a0892902420f2c2c1804f119a00440cd46e381761c2438381f7023e1eac3788de30dc60f2c49447098232224c08d82d305961b5413689088e0f046c05d88410232224c184852d05460aac480870701a91b8e08e87e70236210408f87ab0232224c299810f05f2345c22a890b0d6e247c38a862b124e132c22d805f0e2603d404a46b788aa1b6c22f88e08c5717cc30680d509a21a4a0fbc11f0f5606d40dc88bf1bc624a205dc6f1023e0464087811b0fa202ec054829f0f2607dc285851508b6115c22f8461115622b444e88b104820c7c36a876f0ab606ac0da81b910c62574457455b8a66046411f823b10c621fc3088714863f1494180862b0d69090608c811b05860b24441822584da1b520fbc119017602a408f8793053e1f44187810f02360c240fb8863000206d411f82250daa281c45786bf07960c7c161888304da22c42ad85b5009e016c02e86d710fe34043798641048217cc090821e8ab708fc0da80010232046c18483130022004c065852b0132066c37181210d6e090218fc23f036a000417c885b0db6156a112c7d1047e047c08c80a90f2606d4000829f021e14dc18986b90592216c17c80cb0db6013c1e5822483ef046405d80a9023e1e4c3e886f1021e046c184852d063e07dc1758237048608ec44188b110fe378c45783cb04da1b54316862f115a13bc356876d0e76379c383c60f0d5118b6136853310261a04575426d8a4a0c0431686b483ef02ec0548119023607dc16282c910e21b540a4c1490a4a0c4c180826c82930c3c184852d06261a9c354866b0fe6) (ReplayFast.packedGroup 6 0x134409386e108c2090c07d805b0e9203cc15440fb824e1b842fa89270bee240408e87e7048603ec08f87ab01b2233400981b10be6034430a80bb0afe14cc18783090a5a087c21d8121064e05dc48f86b70df9049e2f9811f0f56036446681b10c0e24a435d80d1023a1f9c30a8533061e043c32b87090e72157445f891f047e1adc17c40fb8be6047c3d580d9119a06c43038929002604743f38533061e046c490803101f61b8439c8967117d03ee08f87ab078a03644668013036217cc068811d0fce046444986150a660c3c184852d0bee17d423082431202249c07d805b043e10ec090831b0e4903ee26886bb0e9203ec3d240d98be6034408f87ab023a1f9c08c88930c2a02ec299830f06120a8c37986bb09a2049c17981b5037222fc49487390b4a1b8449085f708c20f1400a8901025e087c02d80d90f4a1bac07a86450129049e15186f309a2047c3d58119112602ec2bf85250a6e181c49485a512420f1400a86ed02b61c8c0258387006a049a376c11f0f5602ec15186f30c0e24a42d28921002a164c2cf80d1023a1f9c299830f061214b437687b10d92016c02f89010432249c48884348c0f134435d80d1023e1eac08e87e70232224c30a80bb0afe14cc087811b0c760f2c3708709121e1d2c3a683c70db606ac3a88237117e1a4c38a826d123e1b5422f84f30e690a8e068811f0f5604743f380bb061214b42d185970b5a1a942d489291242005426782a30dda036402d860700ba2402303c30f0612330410c42a3823e1eac1e580bb0afe149429b815b0e461d141c383b5024f0d641df892481a3185408f87ab023a1f9c05d830f061214b418982f1054e034415182ab119a240449685a30b2e24a430380010006049c45f891f0be604bc47e86a5029a17bc47b4607823e1eac1e580bb0afe013c36d874b0ba5049e46680bb0b2e240408f87ab023a1f9c18783130002000c45f891f025e053409388f70c0e2922396c697078a239a36cc1b907961b62390c11b023e1e1c4208615017606c40dc88210b461db2347c5a11bbd17061e587f1121d10461e280150e221c841c340478232046c30a80bb1b8e1a4403080ab0b061b5427486b9023e1e3426387bf0be6043c08e860d0c1e01f4447887908b6017c11d804680c3185434887bf0176371c2f9857f023e0464087811b023a1e043ff858309d61b5435c868f0c1a183c03e883d105a130422d823b00c2011e4ff8493092227ac20885730b821cb467b89910dce1c4402380988d1f046408d87ff05a613ac3638ddf098a1ff434746918176371c2f986150afe046408d80ad015e160c36a866109d20b243fd881105421a443fec4870eb51fee08c811d02361ef4306860f00fa201c3fd87f380c227fa3d9c1190236185405d8dc70b061b5440582c70fa217cc087825d1bc209a4306860f10aa20bc11d80611a2e33d40fa476d8232046c42c80a9115d1cce38387328ea3000411f804f01a206aa399c533061e195408f87ab023a1f9c2af88bf0002262a383c5370626191c2ed46e18c2a1b8449546f38c2a046408d87508de30b2435646e38a660c3c184852d00b6017c02e8219086a23fa370c119023637a2349c6150232046c4848881015620c2346c0bb0ae21a1434386318ae2169c4c4462b8d0a1a042f38aae8c2b046408d80c3143d184e3348a148c17047c08c88a70f6600cc46f45dd8bd633522c7c58f0a81170e2b985c187360dc22c1c52506021aca2c0c5450c8e15922acc5450c8e159a05dc11b0232030c05d8a1e86cb05a40b241f7876a0d720a4c24308c234b206ac6b3019b033432f865d1169033644d88928177035408d80bb019a02bc08f8119015a1df4503880d07961afc08e87bd0de214cc18783090a6e14b40a486a9102213140fb86d50d020b2457185810b82200c4028adb0a2e116c22b845f08c2201c4048801101e0c9c32985590c4e0d941d54517821e34a2243c7690d5907de08d80bb019a02bc08c80ad03ee1fec29683090d52204415084c501aa047c3be8a07101a0f2c0dc86bf023a1ef43788525021e14dc18983010d6a1acc1a185e70d0a1c4439a85770af2242c0ad86950b02160c401852b075e065c008812f009e00043fa41f7819a046405d80af015a046c29683090d52204415084c501aa047c3be8a07101a0f2c0dc86bf023a1ef4087823b03ee0d0c39987131a020b0c49e87fd04da203a1a1c11b023204743de845708c2202418f880e83ef02ec06680af0232046c0568a07101a069e2dd86d48293035408d80bb019a02bc08f8119015a1df4503880d079606e435f811d0f7a1bc408785f30292204426282a10d261d9439d845b08ae11844038809101e184418f87fb0daa08ec28b41498a5a0c2435380d5023602ec06680af023202b4503880d06260c040a486d5195a15e42e181a70ff1052608d81190a5a0c2435385e1023e1df41e5811d0f7a043c33585410c0a182c403880f0982379206ac0bb019a02bc08d8119015a04743de8525061214b418084e709d2122424388090daa1ad435986330c6205243fe85770a821a1435486130c2a201c3fd807d03c201840e889e6819b047c08c8537062603343c680d50796176444a40d58a6e0c4c2ec81190236033406a86d50b76225206ac0bb0f7e03546f68119023603343ff84c7021e07dc6f243158dce)))) (q (q (q (ReplayFast.packedGroup 6 0x46440582c70176043c06980d905f20a7414d8821105e165c2d480d10c4a150206cc11b0092210430a80bb02321afc35c89650eda1b542b886690b361502069c11d023601243e18237047620cc417826d01a1012e067811b0092210430a811910160b1c08f87870de6034c28484cd0992155c42a80a900961b5434080d901f6013424386d281f7047408d87c3023e1e1c001884b064203de1938aaa81b3012c3408119023618540548049101603c450d404b8236046430a86f301a613342ab80490a4a0c040258853155e1acc2f3868c8097046c02486f301a6132442a81190c2a13342ab850910820a8435d80cf10160b1c08e87c3023e1e1c0878035020220cc13686e1048604440ad8729009a012c0018011109624141ac83b881a71bcc06980a98cb21494180811902361854379804901522102069c11b0092210415086bb0232202c163811d0f86185405d857f021e1a543ad87670ed206ac11b824310661b8413686d509e61ab2067c11b0092210408c880b058e04743e1811f0f0e185405d857f0a66043c28c8511078a0f2c2ab876d0b4a16442d086f31046033c34a8767035608fc11b8243102e20cc370855f1515033e30a85250232046c18086590153197404ac6b30da9012630a80bb0afe047c08c80950fa202a43c980d301b2033c1758263058a0904370846101ee1bcc6f3873d0ec21d8c3b3864502b603ec04c8315012e032c1e188b9009103ee30a80950152046408f87930fa2034c06c80cf05d602ec2bf826301ee379c379873d0eca1adc44e8763078e0b1443882c3110600044318d770ac2243c3b640f78c2a025405480d301b2033c08c811b05921b54162887104c2047c3c9829f017615fc07b876d01f614ac2d4852506260c04093c6b30d6a15bc0d140fb8796004c0ba8cfd0e86174a07bc119023e1e4c292811b060216842cd85a3114600c435986b5002a15bc4ce40d9823e046430a809501521e4c05d811b0d7e1aec3b688b30b42168c4518031002a256a069c11f0232185404a80a90f2602ec292811b060206c40dc852b0eda164c2d180d30d661ad406bc5e70d09034e08f81190c2a0254054879303721db405d811b036214ac2d288a3002a168c6f386f30b3e164c14f87d10afe0c3c1848681019a1cf44da876511ea06443778a870f621b24132854100b621fc54c85e5043d033e08c8615012a02a414f87d1021e046c184852d019e142c22b845b08c2117c45688ab0dc2227418f855b0daa06ac3b786591bc2183435240cf8232185404a80a90fa202ec2bf811b019e08dc121823b11061b8443f826d0daa03443798de71bc21cf43ad87690d5a13bc456862f0c59034605d8533061214b4409860f1b961a92067c11f0232185404a80a90f260a7c3e880bb0afe043c08d81111a2e0be439186b7019e034406987131bce133c2ab85a10db21db2069c615012a02a408c80d3113903562b085da81a7142408c8615012a02a408f8793017615fc292811b0a6e0c041db88a7077e0d642b98335115a13bc36a86b30d6a179c3428631114600541c340d1821e025414f8d17019e06ac3b3811102b6047c08c861501521e4c05d857f0a4a046c18080d30096142400980150a56155c2d686f30d2a196406a40cf823e046430a809501521e4c14f80bb0afe046c1e283cb0aae1db42d085a50de614ac00980d6812b185405d811f0232043c08d811d11261f9c3d580d1012a036407d86e10d7a118407b8dc70b061b5416980cf024e24a2069c1110e26056c069804a81ef04743f380fb0dc2118435e80d901a2047c3d581191126185405d810f02360c242968177125218ec0dc83cb019e24b416980f701e60b3c16586a50daa144c46c86930ae219a40008003117e247c47b8d7682ef046444986150176149408d853706260c040bb82d30daa176c154c6b30d6a0a8e2f38cd682ef04743f380fb0dc2118406c809501a2047c3d580bb021e049e35e857f0ea6190449687590b4606ac0d888cc81f7036404a80d1023e1eac08e87e70c2a02ec2bf8533061e043c38480fb12c61b644948739117e00044c340fb8c2a1c2406c809501a2047c3d5811d0fce046444980bb0afe043c08d8dc70b061b5435c8733125206e406781ab0a1e116c3b389270d2e183449640d9812a034408f87ab023a1f9c08c88930c2a02ec2bf810f02360bd411b824304761a4c370890104da1b5427980d90c1e1844379892709a2116c02f86970e021d9400980150e7623342ab83cb0b4a24a206cc11d0fce090c37082370d2608fc45f82f3017614cc18783090a5a1ce44a089290d4a181c3794095823a1f9c05d8533061214b42f980fb125a1a9404a823704861a4c4a086e0812b02ec184852d0be603ec49686a50ae204743f38533012a016c02f8927087610d42a68c92812b047c3d580d9119a06c4068811d0fce185408780950a2a143c23087a90dc21bbc38482f8812b02ec184852d0be603ec49686a50ae2047c3d580d9119a004c0d8811d0fce18542998119023614dc3af891f012a144426784cb0b6a155c4938001064e22fc1ab84310bda23da04ac11f0f5604743f380d9119a1d7c48f8013036217cc068811911261854299810f0f52042437586ef0002191445f80950e2a03cc37086bd05f103ee08f87ab01b2233400981b1023a1f9c08c88930c2a) (ReplayFast.packedGroup 6 0x12430a80bb0a4a0c0405483c50796222c44a86b50d6616442d080d681531efc08c811f0f1a00040da811b0ffe131c12184610d7a15fc08783090a5a0c543b3874d0a36122c39e86c70d4a19a4487889519ae012a030c119023e1e3430a80bb023614dc18980611bde06c429585a511160f1407c80a90bb50186024811902361ffc263811f0f1a011c30a87bf0486118435e80bb0afe043c03086d509d2035444480cd01b203e41e283cb0786222c44a888d0b4a16840e0852b0d8e21ac153869505a234da07cc6150092046408d86d501b213a43ff84c7008e1efc23086bd017615fc2998525061e043c184852d0602047439d87650e7a1b1c35285711b961a1c2f785ed0dc606dc117845111d90366184852d0cb21a946ef40cd8232047c3c6810f0ac2033206ac0030792034618a851a80c302ec0548060819b170444a40a98a4a0c0415440618a4a0c3c18983010d6a1acc2b885e70201012e29b83130bb5011e0248615017615fc299830f023e0464087811b023a012c05584c7015a1e343e588970152011c38a86570e72222403088951bde117c35f890f0e961adc39d823709d2089434940478152012430a804b0156046405688970a6e0c4c0238def0abe176a023c5f30096185402480ad0156046444b80470d8e0aac26380bb0afe1a5c3ad87690236371c2c186d51bbe13a406682eb0d5903362f9804b0c2a012405680ab0232225c02386c70556131c05d857f0d2e1d9c3b2811b1b8e160c36a86b90152043c0d580cd059a1a4a066c6b9023204743e5811f0f1a14cc087831306021adc0d5888905a2158c43581a30aea2a2a054c0490c2a012c0558119015a225c08e87cb023e1e3405d811b10c200040548dc70b06011c36a8ddf131902a630a8049009602b408e811901561f2c08f878d000206d444b80bb0afe14cc187811b0ca6195c03080a9009e004400980150a56222c2d685991b3a1b1c31286290c4e179c06688ed143502a608c811f0f1a0c3c299865700c204743e58001036a08fc29686d70db6191438c874b0e7e174c44788950aba222422f83470eaa0262030c3cb079222542ae88888097012430a80bb0afe14cc187811f023602a40308657009603443df878101b203541e583c91086157441b40d5823e046c3c08815000206d406a804c81b3047c08d878102321ffc0198da31049035608f811b0f02205400081b5047e04643ff84eb061e14cc32b810f0a5a1b5c36d80b90c8a1c643a585d31086157441b895908be0d1c28d80990636130402d843b1079034618785330092018432b8615023e046408d811d015e1df43de80d10fea08fc0da800101aa20342ae880101b21bdc09f40d98236047c08c877d079204743de845f0e3a0d1206ac119023a046c30a8049015e1ef408f877d000206d411f80bb0afe043c35f83cb121e1d043a5874d0ed21b6c37c804f028203541a186d50cc21bc206ac455047e1cec04c84c30982322c09180208097185402480a90a66018405d857f00961c5406c811f0232043c08d87bf0f021ffc421883709d61afc1e5890f08be000c3a5871d0e7603541a340d98092185405d857f023e0464087811b023a02bc3be87bd101a200435f83cb121e117c001874b078e1c741a380d10e6a03562618c9a81a3012430a8119023613a427386d5063e2022054c119023637b4057880e80970124299830f0236012c42280610e71012e02486150a660c3c08c811b015e203c348873880931854299830f023e046c02488410f0e012c0da81b9102e1db405486e10e72157c3838654815302ec024804b0c2a046c420811f0f0e06e43b680d10e421bcc0d888210b4a213c26683c50b3e164c0da881705e60bdc08c880b023a1f0c2bf810f06021184054809700fe03d4419873b0e6e1d9418580d9105d02a6024804b0e421bcc08d811f0f0e06c441080bb0c2a21040dc876d0b4a213c26682f10afe1b7c48580a90d29034e07880f903e6025a068c11b023e1e1c0da8817023a1f0c29b83130006035442540cf8a4a14dc18086b3077e18c42b883708097046c02481191016047c3c3804b0066368c415404b8096046c02488410c2a046440582c7023a1f0c08783090a5a033c32c825d0d4a17cc2c186d50d721ecc3708461048618746808d74819f046c0248841023a1f0c08f8787019e000440b80d1053a0a6c410890d105d034608e811b00921f0c025811f0f0e033c00088170006212c06886e104861af4420811910160b1c05d830f021e0c4c30e8d0101a615c407d866911ee04062e6814c81f702ec2b8811b0092210408c880b058e04743e18615061e043c18086d51b961a1c27985ef020208bc41940d3823a046c02487c3102e212c06886e108c20c2429686a50be635d2068c11d023601243e180bb0a661c546e3860f0c1a20bc42a807d0fe5033e02580cf02360124420811910160b1c08f8787017614cc187810f009a1b6c06880fb0dc2194c06988131b8e20bc4b2829b05f103ee08d811f00921e1c067804d0db6012c420811910160b1c08e87c301760c3c08783010d7a090c28982f900fe0a7414d8833104220bc11785970b5203660ed854081a3046c08f80490f0e033c02686d30ed21b6c420811910160b1c08e87c30c2a0344370851300fe020407a883310ae1ab431986d481a3012c08d80491082)) (q (ReplayFast.packedGroup 6 0x13e4359404b8cf6057414840498d52335c35240478a4a046408d83010176185402786d5008e1acc35a857101ad011e08c811b0c2a013c36a8049009602bc05680bb00ba0134244850d0a12011c08e87bd0486047c3be86bd0afe043c2c185710cd218c42a088030b5214ac018801713460e1c52f8727133a098402f405d8cb2160a026c1190236185402786d5008e012402580ad023a02bc3de8461023e1df435e80bb0afe1494087830100ba0ba404b804d10221a543b2873b078a0f2c1e18803101a20142c8862b0d65013605d80470d7a1854024804b015a02bc08c811d02361ef4230805d05d2013c36a82c50ff2025c02686ff04c20bb408f877d0afe1494189830100c2200c04c852b0b52049a04cc01702e901862ca85ad00c1025e08c811b061214b426284c30982204440188070b2a18c430286a480c30c4c18081650345017608c811b0c2a013c36a80470092012c056811d015e1ef423086bd01761494180805d00c214ac14e804d098a130c40888030c621aca026c7670afe0464087811b0a361a54026881080c3046c08f81190efa043c030851b078a0f2c40185a51019018608c811b00c1017602386150092012c0568119023a046c05787bd0486047c3be86bd0176043c02f852b00ba018626284c3102216b4401405d8c2a046c08c8049009602bc08780470d7a02b408f877d023a1ef4121805f0a56013c36a80bb0a4a0c0402e88110b2e16a44c486b280bf0a740d881aa80bb011c30a8049009602b408c811d023602bc3de824308c2047c3be86bd017615fc08782a10d2a06ac3b281b903621cec406852b078a1694401404f808e1854024804b015a046408e811b015e1ef41218461023e1df435e80bb0afe043c33084e90592013c40884c505421a543b287670e7606ac1e283cb0362200c40685a50a55013e02582c90092011c30a80ad0232047408d80af0f7a090c08f877d0d7a02ec2bf810f009e130c40185a10b5a2034295829d0db1013e05d86150092012c05680af009a0b242748661008e046408e811b0f7a118435e8516809b046c08f81190efa0f141e588030b422032025c0470d7a012430a80bb0afe047c08c810f02361efc2308243009a17cc6e3804b0156131c3c685830daa13a402780030792035402f873b05e206c43b286970a56168c363404f8092046408d8615017601346e3804b0156160c36a84e9023e1e3426385f3008e1efc23086bd021e013c1e2873b0eae35d2027c0490c2a012c0558119023602ec026854b1b8e160c36a84e9023e1e3426385f3008e1efc12184610d7a15fc445804f00be16942c8852b054e004c084805d10f21cac2a08609111d017e08c811f0f1a043c44a8def07960342027c1191116222408f878d08c21af429985370002218419080cd00c20d5c3a7832719ee223c02f8412809702ec0268dc70c2a01243df811f02361e040278003106e012c26184c1090220e419080f71079012e02486150232046c3ff811f0f021efc05d804d1b8e160c36a82d309d617cc023824308c21af4087804b00c21d5c3ac873b03560f141e58839108616942d0882280c311846ba404b8236047c3c0861500921efc0278003106e000440a81b90096210a027c1190236185405d804d1b8e160c36a80490ffe13ac08f87810be6011c3df824308c21af42bf810f009e0184421809705e206c440d85a50b4620e439686c6812f046c08787bf023e1e0408c87ff09d6018442182d301a60f14054868f107101860dc83cb01a5013e08d8615017601346e380490986130423f848110722b041c983251555013608f811b0092185403080ab0f021efc05d83090a5a025c26284c3098211f43638839107a1a942ca804d0002026440a404d817618540248097098a1b1c03080ab0236047c3c0804f108615fc08c804d006a20ec06781a68133046c41c811f0f02000c04c8837064223dc19385ed1539013608f811b0f020f2c0dc804d0db61d2c4874099823e046c3c085330a6e000c6678836812f047c08d80490c2a01840558781009e210c27580470f7e118435e80bb0afe043c2e04095861e0c4c0a5404f8236012430a8061015613ac02387bf08c21af405d857f0a4a0464087830101f2025c40a80d90a361cd439d80b90dce1c8c3b280991036013c41c85a101f60254363409981f2047c08d87810f7e090c230857f061e0c2418985a30d8e0c2c416812f043e016c04c8003029a158441b404f823e046c3c085330a6e06c400b804f0712000c18d88370ac20d5a07dc0f90afe046c2d285a110461a5436340d98092185403080ab0236025c40a811f0f020f2441b804b8ac2012a04bc0bb0c2a012405580f9023e046c3c084eb008e1efc12184610d7a149408c810f060203641e288390b421b1c04b80958cb2196c04a40978156046c08f8781021e1efc27580f901b20f1441c85a10d8e16944118001036a15fc054869501e61d84322809681f3046c26284c30d8e168441c40d9800206d4069c0d30a3602e402640a9823e046c3c0857f021e14441e288390b4a168441186c703561d9c34a4061808e185402487bf0486118405d8533023e046408d852d0f1a1ffc263806110c2000405486d501f203641e283cb111622542d285a10a561a041538013136a1cac08483a70e3e223a054c11900c2218408f878d008e) (ReplayFast.packedGroup 6 0x177c32386188cd3075433486648eb317ac65c475783221c0a3aac20502751d4e1e987518392015a394c5730e511d3e2468dae8e431a64390474d8faa231a3a5c2e70d691c86310861b05d21c823a4c19f02611d16133860c8e870dcc3a0c4771b5d1cfe2bb89228e7b0df4597473b896e011a38ac5df0e291ce62ba87b48e6f14cc29684310be91cd61b88047072e0a62399c26918d51cbe04283ec8e5b0f1410c472987760ef414c8397093e0dc2393c37d06bd110e397844284870c0429683090526090a392c48d14c51c8e2478c3e8e4311b4219471f8d6a19f238ec4ff0d651c660ea826918291c5e20386f987d61be419242f785ee075238ac6470dce186c26e8432811b03c4046471389221bf2384c53f0c8e3414335861a8ba7174c31a470783d204b2380c6470b0215ac0e58a968dff29645948d4918111bf61348c948df311dc32446f789be230a379c17d13591bc6294852107aa12e41b646ef989e15bc62846ed97c2177c5ef46eb8bbe1b9e323861e8dc710145ad40e381c6230a370c17f0e0516360b4858c8dbf05fc09d46db8bbe191c31a46d98af2059a36bc49306bd1b56323813b0da7187c055c0ab0c351b261a785d88d8f15dc66046bf8bde32ea35cc26717811ade0f78ae68d5b15e4491469785b61ad2349cd4902fe3652348c57708f90fd617483f48d1f15e460446698d1219a2346c577192519a60f486208cbb0ed4312465b82d20c5a324c37501b1133e08e852d0612046c187853313f210c426741d784b2075a322cbdf0a8a2f6a320cba30a8a2e7a31dc2ad043118c607880b08c5f0cfc1ff83228c5b09940ab43a987420ea2314c1f1081e322a313c16d02a518960cf88b88b2f165c2a5854318cd185630a8b630a8a2d9a30ac54b0a862d92307c3ff089a0fd2306c19f02ad182625985c28c0f12cc1b845f79876152c61c43e583d203241f2807d011e02222fac11d0612046c18784cf842e01f20dac4cf0369121e0b68a7e88fb088c253849d0981021605b808503ad088e1b9848706e1020e034808307d103f6078826501620fbc0eb81d5016e05bc111847d01f9174e31c82e1156517061c285b582e2251a2d4c4490a21168e20783248b43092c32b41078a7a14ec083459f986e151461d459b8a3e04322c9c16d07dd041e0838cbd01a21a1a08ac5930a9e152c2a18c008227044c08a80648b2b166c2a585431899164e2ca85928b37312c2a28c528b2f31942a28c688b2b15242a98c728b27300c2a28bfe8b072f9c2a28be88abf05bc0aa455d82d604b22adc1710259155e1c28171004114ae1c283248a370aec0b24519981e05c45914517829604d228ac43100f9144e25983728a2314f432486348a1f318c5e6826518d914360f589d28a171a2c686450984ce055227ec1ef00d113ce345890680d701ac1f544d186ea1342277c09103e2102403444eb880e0c8a274c28902c9139e202806e89cb10241f544d182d21336021802c859f0b3c1b744cb88c610ca264c029005a138c07444c782f605921d4c3a90531131627b8d4e8987036c03b44c184ba0a641dd836e897f10c43f644bd82d204b2245c53d0a7609ec0f382dd02cd122631981e6890f0ef412e4481837e11fe01489b9005d118615a819688bf094432b445b849e11a465f43c5856e0ad41e28307056e0ad402b802888ab0dc41b784f7097110e615a82ad14bd10de345866488270a1c0b2441185ba008a1f7c26502a90f2e1bd82be87930eac46143c785ca18da1e2c02f07b200a21dcc2d5052d09761c7825c876f0dcc6e484fc8713147428f843a870f14a4297843a868f23ec43b80810fc1041e27d8106868b0d1443e807f0fc50d1604280830f910d0e01582bb00590c2e1fc830b07f90c7e171810c862b047408d80748617134c21d42f9817e12ea0c9c19303160a5a17bc16904b2297a17ac25911e90b4e13281d4854f0b4c17983e30a7a0a9c5ae42f396b610145aa42eb969610145a442d385d60b4c4df8b5d16ae0b3c226853d0a760dc41b780fb092e12841dd82990c9a18d4178cd610c710bb6237807485a70b4c175cb5716a6150c15042d385a62d52174c4d309b60dc2169c53b05a3338c1b882cf86ea0c92166c43d07d10b2e247836085930a2418842c7895a03ec4658372854f0ffc153426d84da074a153c2a716a90afe247835e85570a1c0f242a98872149c21b42a7889a0fe2150ccd916b10a7e133868284ef0994643426d844218e2131c43d044218fc31c426182ca234414940998306026212ec3990531090e25c8046848307b411dc26903a908de6a38430845f32fc23984690679089628f84b883e70dd41b841b986ea06de19f8320836b045c20841ab8d7e17020a4c1150291069e2a989b082ef0b5c56a4175869229c20aec5e315d9012e157804a82b7091c6bd414d872636b20a0c5731b9904fe2a98dbc824f154438b412386aa36c2088c1811b6504262f28daa820313d41f740fb8aee23a207cc287018d03de2f88d2e81b315ec1b8404f8a9e013a06bc2bb1ba503562368dd081a7153c6c040d185ce29a2067c4710e2901561ef8054819b153446e40bb89c2240a05cc57b02cd02be2aa832e815b139415f40ab857a02a626e86a6813315e413b40978aa210d2030c2ff061a08aa02fc4bf0a3a12f202ec5e50c3d013e0c88136809b))) (q (q (ReplayFast.packedGroup 6 0xc546e186550c45180e30185cc8a1319e418d81911b4e216c1ba811902360c2418088770a120dcc023885d0a6a0a3c19d86c290bb011c299852502320c2429b830110b9142618d81911b4e05a41848301095e12b414a85090be20c4409985408a130c6c6d384ad095e0c3c18483130602332c43c83ef0a1228da43cca250da22a6243bc31b10be29744a4830f06120c4c18089e290bf14cc08d852d023a0c5403b82130861216e299852502320c2429b830106ce15dc42f46798cf20dd41848313032e0e6c2d585a510b519e618d85370a5a0d641d583ad030a16642d5867890e30d7c0aa886188ee096402346798a820d6443085250232046c184852d0602218c33c85ed05220be233cc5250232046c29684b7096a19e405f48638a66149408c83090a6e0c040238849051d2186299852502320c2429b852d060217bc2f884b510bf011c42ec8490529216e1878313028e0c8419f85691561216642b89811a860a6242bc427085a0a6242ac25510a7070c0a5445f99a6033c1a6845f1a45213e16d82949097136c21a48478a8e15aa422c37d0649202e2f882d91015126635186a90932137441048438d6a217c27f86c288d311a423783f88e63118c26e829884e709cc4a744958e221cc424a48418a9e04da41fc2d5046520f62aa8136907705fc0b048398386352a41bc57305a120ce26f843490630764410807301891ff615b8acc8837106c3fe43b9848a0ee2208c24509d21044659482f8d3215c46e3867f09f2134c25b482d844e07ec0f140eb80ea01e426f80ea905717940f248258be2022c11081e3068f07a43fc4345868a0d1a411cc39184e0e1459447238e4631245db849318691c8e3918491091a2ed2391c723178120862f883fa8fe30ba43f8481b8aea31e240bc57b02c520566a08bf70621146e28d80be844b134c1128434902720446148c2f08122dea408c8111a062dfa408c40f080e3112407c311129e203c25c84d51ba9203e188894f00bd203605f880b85be079a404c17d03fe059429d813a900f17c40f148018bca08140f181a703c91ffe2f183f90aa211923fec5e307f51fee01583d311851fe604880688b6716cc2d787f5857a1fce26e86a48fe3118c1db47e789a6118c27a829888cb1194198424b848a092c30d47e385220b640604465866611941fd47e186620cbc2318abe8fab0e5419747d1892232523d8c1bb0f611bd62a286f48f9707a405247c984260292390c54b0e411efe4528cc900e91ef66e484e307611ece06d847e8de3101416841ab879e1bc208bc1170355180e29e8602858f15dc16347a58a8a1e923adc5450eb513a62bc84e8829b15cc0a647ab86e60dbc23b83750f550bb606d82ed11491ec606382f385c606a2111c2f30952088a3d5c3ed064210f419f833c8f530d4429c472f81de02fa38cc0db017d1c2612782168ddf151438444c1808211dc12c891885e7088c24f84c0810b0bcc04243f18bc215c41f846e783860af40cc40858dce1bbc042826500c23032377c6e7010a09a403086ef00de10141e585948e2f31dc39c8c748dcf018461b45838d3219f2042c48f010a244a179c2f300c2313a179c6e70b060bcc03086f9080a2f6c2a98c4c899f060438142f38b06133c17986e780c230345ab868f84ca1832179c0a7020e1d8c03086f90e2e2d5c0788c4d1702152c179825914be02e40b4819d037604b402085d7035207442de8cc511090bce1ff80f105e5191606487a88b3f11dc64a45839ada133e03087ab18a10f6e1ed8cfa86cb09641b2812c87cb151466d42f3992a02c41f281d480c30bcc0308583182609942cf8c3d091e133a2cfc2650e5e124462e85978aee2a422c1c54519b631742488269099f32545ae42f385e610142c1806100de30f420284ce8b070bcc0308c5d08fb10146b942f380c23162131ccd7181d0186131806105e6191c2a285e7039e244c037843d07fe341431c86e70d62091411542f384c60184273848f07961cbc13285950ade3042175c19d0db1098e131806084db32fc29380ea84c7139c13685450bbe191c03783ff0dce07a4131891284db316c24782690e5d098e21e826c80c31c64030826305d615245eb42eb8ade098c604893b17ad098e2f3826301fa167a131c5e719ae15043478c39090e2d4a07ec40503da17f41f4826303a501866b682f30a8615142a481cf07c6018423e84cf080e1014175811501fa160a267c57705a101862f3852f08920d4432686390c6a018435887b088fb35b417985430a8a15242bb81cf07c60c6c1688407080a133c23e85970b26314a2cbc59716c22ce42e08b0e85e70bcc2a486f9080a1912179c5430bce073c179852f08920d44326863900c233143d8c22b0bb2091c2b642f38a8a15242bb81cf07c60c6c37c8407080a133c23e859505e62c242e08b308f5307a403d47198f561c6461f85450a760b442028c5a8ec7101437c47198f520ffc20287ab187e1ec462d85df0dce07a43b187188f6332e42ef8c5a8f5709a4248872e8f531ea46b98c3e8f531be46b98c1504ca055c0cf8b5e8f4b177c6c847878d3233b23c0c5790d251c862bb85e10e41181e2bb86068a2715dc289476f987215d4604476d87ae1d923b4c48d19051d9e2b58765839617623b1c26503aa316c6288c5d03d21baa3b0c5730e151d7e2ef8cb88eb7) (ReplayFast.packedGroup 6 0x364a3aac5530ea9206e2f28a928f57047c08d85370a5a328c1d6881a8f07046c08e8d6a8e6f046408d878301811afe00b881e8d6b11dc43e467f827e36522fac119023602fa274c4af10f9122619f86ca80c30c4c18081a9060501261898301112e29bc1878049060208ac530833d0af22a4429285370626179c6a9889b0c7a285439b81a9077e1ad444981630cee036409f87ab147d012653080490af22a4435f843d09d2226c35a8259051a151c2a485f50912018433f46b58af20c4c18088f28cff1cdc299852d08620c3c18482170232289454a8a89147a2a3c4f380f1080a07c443d40618a8e294c2a38891190e15245218061143917d65068a0b1266285a274ca61009215e454886bf0a7a15242a185470a66149408c811b08a214d4274867f020217d2314ca27138e325450545f58bea14dc29683ab0236230c314467f8a4a14cc2288a6100921afc2a3853d11060fea274c5250a5a0c0425686b514d912264e289bb139601844e340498af22a4429683090d7e14f402485330a4a0a2427480470cfe12b424484508d7f14cc292856f0d7d226e2928537089a0cf455383be91330c4c1808897835232ca44ac385064121060c0884091270c3c08c8309023a087c0f18a09152a28f44f381f1068922465188a17154a0214565462994d6294c51c899b13c218a450f46bf8b621142274c5790a6e14b42f78a450d7e335c1d58549023e046c18483131bba13a2447c5ef0512079a413c2891a811f4e00180668f430ed4165479591761e5400187d28f3b207c00a879c8f2f01140b58796806b047c08c811b006a1e8444788c50026209a447c033006e227a445c47706be0d841d98034911315342db4783895e12cc3c1488186120c042568881008d22160d18030910715e4299830f061214b465d8a910a92085c18a843a91031e8c147487f8b620a4a43ec1190236030243cc11b023a108403b487787261faa439c2430ade35b439d41d787da11dc0eb804690e311dc06047dd880e27c23cdc34d19e112fe299852d097d1e0e6cf82438a4a090a3bfcab913d6168c54d4035823e04643c180350efe00643c580390f2d1dfe08f811902361dfc01c877c806b046408d8017006a00543fb47838f0600543ee4783823e046c3cd80190f0521b62928119023614b440248638bce19d2414ca8d13d607bc55c4805896a03023bac97b012227aa002c007000a1dd23eec119023620a401988048f8b17b433a45c78a4a0c2429683010b8d1cee29283090a5a0c0439d47a38232046c18483010a6a276a0d1c1a3137d171e14a84bb008d0be62f7867483470c4c18081a30a4a14dc1df87a305f2171c3e287dd008e182c145886c88bf0c3c1898cf31b4a117a3eec5250232046c29687dd017e12da3e2c5eb0f8a14cc29b844d067a1b0c4398863012a0d5c3398da508be18d22e3c7a305f217ac2928537077e1f1408c811b0a5a0c0435985c7089a0cf431e86350d8612ec43180bf0a76076409c85630129171e18085250232046c184852d10e10be62e382f88ceb15c42e645c78a4a14dc1df87a30bce0c3c180822b0cea11342e348638f8a0c2418988628b8f1f1418483130b8e218e2e68541033215546d345c78a4a046408d83090a5a0c4c2b8819910c6171c25b46758bce1f14299830f067a18f431c88730cae248c33a8673008d21ce184831319ae0d346d3819885f3149408c811b061214b4180829105f2011a438c4b5008e030414a486d94b229742478a1e8fbb149429684b7051612d23d1c3010a4a1e8c29b83bf0626068c1878119023a08cc43887dd10da235403f8a188f470c3c184831306021e8a438c3b515791e8e0cf8cca8c17047c08c87a30c15216e4ea840f136d1f163e283130612364c0ca480f8a4a046408d852d018202fc14684b48f8b04fc0b4837506120c4c0cb8195074e2a6c4388a788e770a3c39d4603861e0c2418983010c051eae0b4893f13d11c8606580b0827f21cc3908363027e15ec18d85370a5a34fc0b483750f8a15ec50f88d70f5629723e2c313061e051c23b880f10b626f45008c9501e209641908167033a00ec00180050f89216e08f8119023a0c8409489bf1406001400380f10ee1203e05384770a4a25cc4b4896f10b632544bb8259025a07a4407485b825a07a40f5885a90e704fc18d85370a5a21cc1d547218e4204fa42dc31512d91c8608c811b018232dc023825906120c0419d872105261b0c4df8a03143e29743e88a728e430cec1448aa71406287c528808514b91456299811b0a5a04742f281dd0be21452301c9cb128e269a2d5c99d133e264c4ca859984ca3252284c213062904fe18483130a1206642d58195061e180c0a58139063614cc29b83570a5a0eb42cc85ad0b4a04fc39a8373061e0c242e6833d07e6217c39082188e6b046408d830906020d8c02380c10b9a077414747218a66149419e8c9f08a1188e64f88148c070dd4284852d0a6e0c6c1d68309062606642cc85ab0b5a169409f8195036e0c6c2968537075a14cc18785cd0aca194c2f585e90bce1cd209fc313061206540cc831b0c4604fc09c82130c0504fe299852d025e0c546e184330e4204fc39a462386260c240ca81990636188c6d28d591b861cd629985250232046c18485370a5a0c0414887350cf302fc25c46238a660c3c296812f0df6)) (q (ReplayFast.packedGroup 6 0x28a44f58ab501ea068c03086b508762ae4508840f155a0fa46d784f1087e125207ac1190236024e29a880e80c3024c37c4035823604740cd87c08067000c2e480f50066277c03089eb034600d44f240338b92000c07a85a30362068c01986b5150600d43bf403383460f0c53d8ab502de054c00f80330df10f0e0d183c3150200d61ae835f076611dc01a8047033a102e12c81568787068c189830112360ecc0d080348363280c2e480030b4614cc1878119061214b41898301023a018451885e1036228d41e18a2d0866101c1f487e9010222821e1c60f064906c64f98a2881eb046408d89bb136e20644e481a301ea270a0cdc11f023a1f5c009877681eb168c4ea835f0d6a11dc4e8804700db05bc4c240038b9219e4036800303360df407a81b1136e168c35689d483630df45018119023603c404988030df2032c0c089f5079627b42f682348337280c4f589c9019605ce07880b110c202ca07ac0f5137a26dc4e48c7d064a032c4e8885b004205a435a40f59406046408d80f10126200c4a38a20800719e4001837d01e501f664480768007172433c806d0006280c299811b0a5a047455c89c901e2024c37c80f3070a2ad40c08a41025a07a40f6807d151a0b2421840f38f060c92049c11f0232046c049880300261e42049c11f0232046c00c80170ef9000e5018003139203c404986b50e061be455a81711481024e008850902d2178450180a702360c24189811d0336290409681e900fa108c556882f010a0a24546400380220df400181690dca16c450180a70a4a14b425b804704b20a240498085091e226a049c60312f9000e1be85e10236047435a8703064a0c841ff807d03d2000c52383cb046a290a001ca03023e046408e812d02e2274407889830f9a000c3c8406d8cf2172408c811b03461afc35a80930e0603cc53d8a8114760df40b8806d06bd03ce3818119023603cc1be872708ee123c036876b02d6290a079c11b023a2ad4520852b1b0a1572049c1a30236024c07989eb156a032c1c2816f103903ce053811902360c24180837d0e4e11dc036804702d605bc1478755148d024e0d18a030232043c08d811d12be29ec4f28a8106fa032c295881d100600743e0840b081a0d740d8817301ea03cc1e180928d7f068c33c85330a5a1e1c21d87ed0a6614b421d811f023627ac55c877f0196103c35f87848fdb029c184830106fa1c9c23b848f008e0a3c41089ed0b462b2a3c3c7ed0cf21724299852d07fe10c429585ed0f0e0c941be8a7b157205ac13b88b715191e1e192837d148219d455a46799406047c08d86790346221401889a30cba263a35ac54b0f0d19e633c8a030b92047c08d87f71946268c4c78c95091e26942f686750d691fde2e485790cf2280c187830906260c0433f898f1332325423b80470512267c64389af13661c2c4d446fd8cae18d235ac235135519e612c804708ee19fc4d18361076a263a2e4c6790dfa219c2e487f70cfe280c4da89a3092632544c745c990ce1ad42e48893140a364c4ce489390ce21b437e4885823e046c442899c90db19fc4ca48678fee21b42e486790dfa149429684bb1406219c1be8a29139203c444e80b10be20ff40658019087a27ac04689fb0442290438381e290cf0c3c18483130602219c4498a29146e28b444fc48d06bd224e449889d94062274556889115a522765018c950fa2123c560489393920afc4e548678a4a14b425d88669123124c64a486d8b921ad43fb886d140a29ec37e837d10ce11dc35a87f70b92281453d87270df9219e64488208fef1ad42e487f7140a29323fbca1f0d6a19e4501830906021fdc14a89c30b3e011a3fbc67901b211dc501878b992a26fa37ec6b50cf2172453c8a050dfa036423b8a050c511bf65138aab1536124c31446f9823e046408d88670fee00543c540398072055a35ac67902ae067c4df46a5932227ec4cb46798a4a14b412c80470232046c05f84bb06260c0433c81a9017119e612c8119023602fc33c40b381e202ca33cca4d143e09ac5394667808e149408c811b0a5a19e22e4c1190236199c6cd86670d4a17242748a588b9317243338a5310fa11dc35a86fd0df236bc4f346f9901e046c08e8d6b0df11bf640786fd0f57046c08e83eb1b0a075237ecdaf13fa15ec3b189f90e1627c235ac5c90cce203c18aca8f0af6075456781e90d6a0c544f646b583de07ac5658d5114851a9633386fd06b2294c35a837b0b92364c18783090a5a0c4c180899f135626cc39c86a5135e1eac64389988dfb199c529837d0d6b1ad41af460b8a4a14b41f1848d096a182a333c30106120a4c2e485250a5a011c25d80b9033a37541d98a030cce289445c89c48dcb0c2418986e48ccf0c0418482930b92149429680470976375433386fd1b2626d237ec04708ee364c50189950dfa263a333c30106120a4c292852d008e12ec05c819d0766199c4dd803f008a25c2333ca03033a0ecc45c89be8b930c2418082910232046c05f889d14060c241808291008e11dc4498a03008e11dc4488a1f192a277402384770cce17240ab489d86120c04148804708ee280c54c8a770bea2894135889b992a271244bc02b1341224e5438a2304d232544e1489184ca099c51b487190e20faa441c1e9105516fe36085bf0b1521ee0b58152903f152c549467f8cfe) (q (ReplayFast.packedGroup 6 0x327c339863508be0efc19e407f895a20844a1800306521b1a030ca1f14ba00c401e8061000617ac2bb8a1514c10186292852d096e2964501804704b2123c3c5403d806217ac0018525061214dc180803d00c2199c12c8295193e32e40af83bf00fe22744e589c901030afc519806e80ff28dc5158a290c1626ea030c061006200f4292852d097617ac65c83010a4a00c401e852d09761acc1848295062217ac00183010c4611341b489cf0c6a0cf41a680d480cb0e4c2b985ae80c300c422686c2807b00f40014031800600c401ec54714c100ce1f68a5c806321cc018830f060208ac2f485250602113465c863d11021aca018c031048615bc39d403186021494184852d00620a3c0238033089a3442019c309060200c414780470b8e17a4187822b0a4618f433985408063149429680310b6212ea018c309060221fc02340079ab61c42001c00314a604fc6ca803300c2000c01e8d9d0bd6001c00180310232046c06083630a4a14cc274845114a60dd40db833c807b14b429b8003076200c408c811b000e00cc2748d3b0cce0184299811d007a14542a0854b086201da01eca530062000c00384e906ea0c943ee8ac4806700cc001803100c201941b18a5306ea046c08e807f007a1d0c1928d6b13cd00f601e806100ca11dc296853700060ec452983751b5e27f43da8da1064901fe08c811b0062001c05f82590e6e13a418a406590fa001a030c031000614dc29685770ae615ec1b3885d076100f608c811b000e02fc12c80c108ee1eaa003c03100060c241808061073615cc00380811b3a00f42f685f10526011c1b183f3067900f6003803100c215cc01e8a9100fd00f60328121010201840038543007a14cc18783130ca6051c2b54065810201840038543006215cc0018a53027e14cc29283130602019401e8451067a06a40b1873502750196032800314a60dd45248d5d148501960038065006201842b98a531406023452180850dea28f2046c92300fd020600181b914a501fe37a8242800f280c0328031139a000c030839b135203c4299811f023214dc08e835712fe01143c78771000e02543c4407d8a96206a032ca5300060dd408d811d00ca01f44ef406594a6000c1ba8a2f006201841cd85730b4628c46ce8a910dea178c12140618006294c09f85370a5a36541d840498122019201ec0310ae6150c64f8003073636742f48872806b17b466b40338cfe294a018c00314a614b429b867f075900560b589468007047c08d8003112e280c00185c9002a181c51389c701e200c41848313060200440198477008e036412c8195051e27ec39089e88067000c01a8a890006271c2e480150c0e289c501862904ca29e46ea83b3006500d600189c70b9200543038a27006205a40248629019609644f489fb129e1c1c51f40318006172400a8607144e280c01880f1138d005600189c7000600d451380150b92280c078803103460a240238a03000600d451380f10062068c0b480150b92149429684b7059207a46c989a10092032c4f489fb025a28fa018c003023e046c0188061134100d62e480150232046c69d40158b9200d40d180f5000600d44e381691b26268400a894712f100565018003138e289c0788a9b1b2626840248015076a00f2024c173140500d60018d9313422a2408f811902360c241808061009229e40468035144e0a3c13287990a6100d60018a9b1b2626840468061009229e454485c91406024c55286b515420dfc01a807f0102075c3d18a9c8127000c54485c90a66046c296811d0be6024c03a89e9087607bc3a640938be60c3c1848219097e12c44c28046811b000c030804914f21724187830902d605bc51f8aa10a9e1ad409d82190f8a12fa024c0030b92280c18b89c701e2289a001c5c914060c2418983010006181c0468011009226fc04980f100c206540cc80f301f60a3c02384770166032c42f8a0313ce02144f640fb800601244df8313061202340088a03012603c403081950332153c36385c881e7153c34685c88127172400180fb009217240018607144626fc046857714060dbc1b883b308ee024c0cf8a7f007e01040b48017010200d2049c30106120c3c18983ed145901262e480030c0e280c06c8dd508ee12b41d98049139626ec042889913890126501803306020c241878313145a14cc29b80491b5e277c25f859706ad02362e480030c0e280c33f8995011a03646ea8477076600cc4c7408d931e181c187830906260c044a18477095a02342d589a71b5e1a92046c995133a280c078895b06b20c3c1848313060211dc25680930b5602cc64a89a70bde096412d894f03ce07a411089d3025604b40468087047e054421f84410e5600ec0da8324812726544ce8a0301e211dc2d58c950bde09644a781e703d20884095812d010e0544000803a8067325445c825905d5000e001803310da172407a809300660c3c08f811902360c241898301034600c44c880f3134e363c43840f38236172408c8534812700cc2e480f50346221408f811b00621724187811906120c4c1808535017e12fc12c87030d6a266434189aa8067172408c811b021e024c0018a2906fa03cc019410f806603cc0d180330006172408c811b06fa0e145148ab50d6a14d425f40338006172432c8a030a66043c296803306fa0e141c0838312c2) (ReplayFast.packedGroup 6 0x3ca080c10115d1110e221870e8d2f12ac079422d89fe1a5a0ecc1d919520b5411643ad8a4e14bc1d64771838e176a3b5c4d509ea03ca3aecb43169e2d040428b508eab13dc24e83bb01e51d36226833c85d710842f882ea8e871b2425280f28593209c11f82c88a470a1c6af852302c9185e06e8271017d116e22d83f888b312c4508892f051634f430b868105c211644214423840e108c03c473b8aee12b41b543cf8a9a0e4c49a814d079d184e335861287eb15ec2f4844d154e174c39b849707e91cde1de83bb01e611b422343cf86660cbc1e78298827f153c47a813f0f4d1cd61be8d5c8e6317ac14380228e5715d442084b71aa91c6e06d802888c712bc38d836d0a7e0ef41dd83fb07fa14e423184df01e51ca61a685470aca1586236879a82370ef41dd82990ac2046c19946dd8d321b72390c021064a03246e0471d8a3e149c472470185be025237ec0fb094e1f9237dc38b01e51be66a6820302e6347a0e5c6470a7616042b581cb028d160e2f085710b0502361dd808c8dcb084c38187c910aa187a16dc6390c6e0b6c38e43698a8e0da2367c54902e51b3606d80748d930ff41fd86c58896106407946bf8aaa080c0b981e28d4b00ac4a2802c8d2314ec29f861e8cff0cc42c083d703350b1e1eb82c68cf712041b7467989b603ca33bc2071b0d199e1018d0888830b5416f80be85c7110417180be8ccb036c6634655891a3242314c143026d17262f785c88c4717a4226830a84470ab4111462189ee0f34079461b82f2343c04a460f88e2194a305c56b0d92159a194c34d0a8e11342f4833d0f360ca41fe46038c8e15142ef85d3066a1c022fcc6470bbe1bac26e861a82e70b5409d8139048e05ca2fac5770dd11726144802383ca008c0f344898aaa04ec09b81e9027a1fe469c83ff0911111e2f483fb07f2125c22380f28a0314042828dba8563031c06082b115a1095e2f285510c3e049c03c825708e5076e1da837d06b9008e12280b914be331401141d983b2076c65445c784a6052a2d5c04506fe007a2b0c32f06620f3414c45398182128c062453781b6247425180c08a6b32241fc4533860e0c3410b453189662b7212ec53d095e09741fe445b88b601da12ec53d0a7612bc12e83fa8903036c3fd4433890200a204bc097086514b625683fa8a4b1b0c12e88208a4707946dc80228a3717bc69e823f0555145613f868705c2079a284c4f7077d0a4e149821d05ae058a1d4cb1907522c72278c4190666106429e83fa89d30b540b944c5843a0a4c16b87a6897f178c21183f8896f072c25b44bb86aa33c225bc561158511d612b8475197d128e16c810c892b136c1ea80f2819f0f542b180cf0caa177c367862088cb2d540cf8c0a88bf141455b4441855a0b5c04a443f83aa0fac2fc866488771054079442b8af6144c259828d0c55104629d84668487107c121440d860e0bec0d4816087e70d3c07943e796e22fd45fe840f16e50f0e5c581ed17190ee60b58b2e876f0ea459e826516390ea6135826716350e0e128821687030c1c186821886e7093c04e436988420baa1b3c4b11a7a20c4497432989ee134c20a80f301ea293a18cc0cb01650c5627d85010d850c4e14381e684eb09d428d430f86a60cba184c3f9098a0ff2180c305049a03aa175c2eb07f1000e001880085d7000c23242c780061f8214cc00310ad0a5e0018730851f000c42c425d80061fc212dc003076d090e00187fe847f000c208422380060ee20ebc0030f5106e60018222836b000c1d441b180061ca20d3c0030d21068e00182c68343000c12e41938006064a0cdc003085506560018dda8313000c52541878006061a0bbc00303110446001811082eb000c0d34173800629520afc00315ad04fe0018176823f000c56c411d8006323208dc00302e9046600186cc8047000c011410f80061d72080c003094503ee001853881eb000c18c40f380060a6204ac003052d01fe001808d00fe3292046c38b06dd01fe3f38372808f0e4c2a686c5126900ce1c981248063154437d4003800611dc03f4003806610f401880030a4a14dc1df8ca514c100c60188003023610f408c80c114c200f62a3803c806700c402384e90065011e018804701ea0232023c08d008e0254079811b023a01dc1ff83e71396298c55640f387da27b204ac031000621e468d844d13f9011e0468031008e0fb44e589d90127113468d4047808e298c53d40478346024c12c8d95008d024e02d8031023e046404984b1012a00e41b08157006e1e4a04aca030eea03ca049ca03012a0244044803907da2ab201cc03906c1011e0d1803106260c0402384b107da2ab404989a4812b0fb44be408d8006023443c8095006227842fa8259140a03ec54681d5157a20a4226815c81f70d841d989751406024453789bf089a1f3a04ac1a30006023443c8a03012a27243ba8a7b01e603ec6ca89a281f70474001811f12f6280c43c8775008a1de43b9844d020205ac5208489001503ce01885330a4a047c08c811b0a6e047442487c30ef61f6400989a2812b298c4df40938342222a046c5250a5a12d403fc87d006101860f48ce6806300c4537403d869a0cbc1b1833c8063000c299830f061200c42f5803d00c221e422686c302ba01fc10f83110cf619dc50a86fc80ff000c22686c300fe17ac29285370aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe541a5832d1186109c074467d8ee6058a296c52f008e158228ac11b00fd07062bb85c30736355c47a87a7030a19c40e040f5872a23ac1b8854701ea0cba256c699043d129e1de84a7196d08b62968aa70bda12b42bb8cb5089608b226ec68d154e112c2568cb50a5a15dc28a860504e60a5c2d383bb0e7508b611684dd0d0a1f8433e485582aa04b412c81e9129d21360b588b684a3194c64c825103c5211e0f887f8908717bc66b48198bc61c121f2cbb507ca18e440c8bb90b422f0240ccbbf0c720f945db8329106918e65da83e50c722f0424688188c732ee45d98bbf176e210c41786391775210e5df8bb917560f945d78bc1009a2ef442186131761210e2268bb50d8611dc40cca63168501362f4804c87cb2efc2f38bab17720f945d98cc30a8e2eec2b78baf02da20c45de88b7025a07b45d843e597722efc5d58bb510320f945de8405054633645dd43e587ca179c5da8847177a101466c8842908f2ebc5da84f107e22eea40ccbb9177e2ed45db803510322eea421ccd7177521061d38124906b090c22685e9196a0fe420a8d4f09f313e426b45a18a8e1682418c34d048d20be2f4882886af11342f48cb506120fe41ab8d4e809b11340268cb48d7b0dec6ae467383d2342231cc819176908fe11f888e89e305b4125c37b19121af2115c54519ba191c2f3844d0db618e433986b10cd6092c361822a865728541a685470b221754278810106551ca61ba825e88bb36a422e87291909043e198810e9053150c549482786f6209a11fc5ef051208fc0f24827864a0d7c1ff847710411ee61098703085e1ee2309c267190d13fe2f586bf0ccd091e2ef86470e16072c42382fd048e093427f86370f4a184c359481d860a331a40dc3ff0dd502a637580a90f4918661018172842b186410a86ea86230e740574173900e05cc188481986f614d233cc3cd0cf1203e0f581d4901b0ab4148480982d60552401c09117111aee35d8c268a6b17a429a4733900620243998bc49013099c1328bce90073184637826b17911686246834d195e0cba234c469013d135e31a85a10c790af615e819909ae0362400c573111116de1a487f1011907062db81c10365111e18381a8856717a422384a107f502a615980a88fff0f4449a41c18a8607022d9c54d0ae616ca3fecb53033e30221b5c4f106d5175e6e289350bad0d5e29083568fef147428f84348f5f07bc3c744199baa03d406c410188321b14080874306120cf2278c41506960cb21b5c7af011a0dac17083bd09e11ebe19a853f07f21fc41a487af07f91fc629d832e8fdb155447147e989aa136c1fb47e78be2008a3d7c41505c11cde05d86a70572339a31dc5e90e6e174a2b0c5610ea90db66738ac90c750cd6222844b0df60cd41b5853b06d90cd622584450df60eec19a86c506590db622584450df60db41a4832e86db112c22286fb05c20db21b5c08d05c20daa3d4c39f015d1dae294852f086a0cc61a48330845b32841168c808e1f113c3874755869a151c00246fb87221bea1cbcdd50eaa03621c6c7af0ae61ea43f3836e83630e342b981b106dd0e362b98397071a1dac12d47e787760b82233c5430baa119a3f0c44d045913c627880f28a6b113429a47dd80f608bc03b47db84d61f421abc51f09ea0d5c19e42e189420b823d7c397071a03ca287c50f0f5e09ac1338bc68f5f317c5e1478595fa2bd4581808515ed08be127822e8e2318a404a42118422025235ec7070dd50066103882a802f0cc4425832e8027004c3c280171099004e00980190f5d1aee619848d18511a5629185c9097110ee25084970876273a2ffc5ff165d190e0398acc8bff150c59644998bde079c6b8868084e7126415c827284af081c12b42ef84023762152c8211a820c4406288310ff908f635d83771af21c44680890b054a190c177823d0d2a17fa152c5fd0bf60a9434a46bb8d761af42fd47d984b2008a3ebc40705a106fe38d81bf0f65148e29e853b0916148a3e7c1830819009601288868f9b0af42d68b748f87091c12688068f8314f4124824f03c51eae13d882d01291ea66e48371072e03ca3d1c26b19290226078809101111e7e24684e48f330e54303479586fe0afa3b6c04300751d9e0b68d348107020c0e943739a261aca050c55501420dcc1048473066115ae2b5876d0ac900163b3856480031e54002879f00021f6a3c9cb51033e301a22dc45b00f50b8624b80f2809b191c36d863905c201323c8c44906790ede0a1809487530edc1d48b3704d22cea0ddc1bb037e13223c7c26703a91e2e0f28173193913a62a482030cce35fc64e84e902751e262108cf08f0f036c29b80c10a421414461833d194a3342171c2ff05c51c562a287148c3705f430d477b8ef6339a12bc42f04ad1e0e13e880c896f155425b471d8e3a18822fcc5450bf114b62f6852c82eb084c0ba40658a9a01923bfc26f10111bae2a286ea89d3091c274462189aa188224ac46b09291d2e283874a8c33191c2ef85450c320ae437544ff8c7213fc31b44b7819a0e9c0c8804f01a612dc674877a8efb0f743a8477b907a04940578835096e06ca395c095030e050c41e471f8e5602ba28ac5ef0a2a1c7a3bcc32f0cfe160432385210eca211a3bbc57b11d51dd61bf889e8ee706940df88d103510e861d0802c82931af40a4470f8892) (ReplayFast.packedGroup 6 0x152401081010a4a0ca41158c328203008401c854906b2051c2bf840d0c860bac1218329069a02bc3cd812308ba136c1eb83af020214fc349440d881a008401c852598620d34057879b04860dd422e835d07ae0ecc2928ca485d730cc5a882eb17650c861bd81f6804300e4010854911120c8449d8b428643197435c860c804300e40a380210c860dec2a482350a7e057c1ae81690b7a162a010c14706f600e411a83210a6a14fc19f835d06be0ecc23b833d089614e40648c130a92057c349816900422cca115c267126d051e0a3822b0c72190e60a8b4d05d62eba31cc111007109de1be86d6845700e420681111825051e62b8b59028e0bac5dd4147881a315201cc039006a0d64087814704562e5c5cc8827174108ae01c803506b2043c2f686c506b200e40878035028e08ac13b86390bda190c11a848716a1190e32e8b5884ef284420f83ff182e336460f422b8bda190c1648c17046a307a0a3c039006a0d6408785ed0d8a19fc01c803506b2043c2f686c90c7209dc115814684ef099413b860d16b51b2633f8039006a024c62a848716b919fe01c803506b2043c2f6867f0d8b2f7411a8bd48cff00e401a8359021e17b432185791522051c65a847706ca0f8411a8c528c87303c11a8c06828f051c618436d8aaa0db2158c5df05610af605d82bc8833106419745618a5e15822d9c3930b65175613787aa83770c1c0dd45b78bd61e2a171c2fd05c50c0612983008a4b105436244e189c21cda284c3931001117e2bd8524878715c436e438b871616da1a2c2b70c850b1e2f5882c819f095406741d9848a0762158c5490da908c62a2877882bb154c372409f8a8e19fa01cc039013e02de194824308ba112c158409f816e00e41a6878906b2090c10d83290462329412f815d08be30945d38be30786048c04f834485630d342a382c704bd05761a6878906520d640ae8ca504be0ecc1e6845f024614242b280cd056223041f2456588ba1d5454b830d0ca5124e121845c881b11346538477094a0cc4445436986ca30ba198c34f06a2221201cc039016e0d6419883e506d22d3c5af8b4504d22d740268c8716b50da61b483a1889a298c23b8ca686d33174611826911222e92198c35906621134447433198262f846118c31066214fc2f1836518b10bae1348890816f00e41ac80b7181a2d5c62882eb07ca124c53142eb8be20a1c15585231b720da461582eb0486087c15a840c86d30da41be837b165a23d462543698a6a313a05bc3a1065200e41ac80b707ca317439486d6816f17c41b48329016e0a1c15588151b720bec121821e816f17c41b48a150a8e0ca41ac8b950afa2bec5bb832b016e057422e44678a4615021d0c03906b217c41d0844d009a1f3465389cf08ee0ffc233830907c2126e4aa833c88cf273c1ff83590be20fcc2528ab70902108c60388451645108e14382ab062601cc4b580be874300e41d043e194c62d421d0cc3106f317c460983319052051e11a8c54807300e40a38b5706620de43614331828e1134627414780720d640a38b4517c62e4443f83a107c902de2f8843d088a209405b83ff06610e861d086c3122e0fca1d0c44d17c1051e1ac80390be2051c1f283e1139e0c241ff8ca5067a25541d043e1889a0f8220dc243142a1174195857c87c32e9432e8b5c87432e64619887f16a1051e01c814707660e8446486c2874300e419d814787e6113422285f1029e0d640a3834d142a02dc12184670af9051e1f9844b088a0d640a786c90a8a1bd420d857d01e617541a785650ad2194423a814708460bfc0e181c9021a0f841d0837513e60ac21f9c9cf0d860cf423584a509360fca364c4450896113419c86c901e6119c3a1882718a91d0e0a787930c4e30b2364c49b1102208205bc74309361b2201cc87d06b2224c1f28265016e00e45a28be311222e4205bcb9f16ae2244628403984ca221c5d38b41092600e405b488784ee1974443804d16b5225e5a2874517c50f0e0f583c2912721f44448b570e8a3142444c8891126329412f83b306ea0d72449c359110e223e2f48cb5009a1f341fc8477094a105c442834f111724543a64889889a221e62e82670c1a2d72442c0f309360fdc440c4df0a71106e24d841a90ff09ac448487d984621e665a8379169d0f2629083c890e703bc0434871841a11ca004c09100110f6e6c483db0ab121b61be8c970e4d219e4aa81ca90c3123c6d7485f819a0e9c1a988c290b30a3442c830290bb11dc3d8485b914a339448e468d86fa1a3242cc91d0e3212ac18f485795461c6442ac4ab12d51f863d88379876a232211ec37904791ec614683030f620c5a20fcd1b096211644978d3d05160d9c24c8245043e1a7c139410f8bda151c194834d021e107c20a845d02020f5c12f47cd889a32d431183f90a5e14246a3473b8cfa00b234cc16d10a9191603783ff0f35155e2f38cc28a6305c42958557025a0ffc32244a786fa2522116c577152200d411640278c0e14c40138316885712cc2898577094d0b962598607051a0c0c18b87cd08560b9434043978a5a0e5a253c5ef051610d42818686886b34f4145896b018d0d0e0b58a7e81d311b421a408d872a15dc04680e9060e015c1a140e981d2069a1cbc4a70df60e5a28ac5470a2a1e6a1b2c1ed06ca321a346c12d03d21c82074c52f0a4e)) (q (ReplayFast.packedGroup 6 0x306201cc22d0bda00042a48cbb0042309c604803918321a3c5da8093187900e60008549004217b465d8c09033e2c045cd80390c322ed45be88b901120ecc21e8146845b008461b404d87160cd421d86c28003000402680b786d60e4c08780b7189d043e19a836b154e0e441c5863b0e9a0c9c159404d8002008402681231879013600080358042043c61b4001809a000401a822d058e2d5a116c04d16b9042e085880b0a020432026c001006a01341638251045a08d43f342a58ae63352116c03500020134128822d0661094616385f1095e118c12e88210d86111422581b10a7212540d0856b068a0a94128865103c609f4119422d858e08b4164830b18b90cc601a8001009a30c4163c22d089a32d44e784970c761d346a384cc809b000401a85f1009a15ec3f3846707ea08d622f825908ee2efc0adcc951749013611a815b009a000401a82c7095e118c410837519110b1e16482c706171d245df42c998260b1e2268cb5092e18ec0a34235809a31420adc04d000200d40ad83f5175217c42bd87e708ce0fd422f82590b3e2f2a0adc79318e2301c0988c31196a12bc5dc404d8002137401a400180422f5c0108b53004200d40ad841f0be230f42268cb5139e12945808c37009a0fcc19887cd0ba60efc55b83d3058e108c2408475034a1ff46048b29000227dc3cb415b806a00845a98c2707ca2e6c0ad8235089a30f211ac5f10615056e61e844d028e0ecc1648625181100d624d8b4f093608d401a815a899b0d3c170415b984a2e5c0ad8bb1095e32d4611415b984632d41fa847702b5126e11a803509362d145f1874517a20fd45f0449b846a00d42668b5116ba11342f48cb507f2125c1ff863b0935133611a8035099a1d14281857b0a4a0fd622685e9196a0fd41fc84a11baa0cf46a380fa8a4b0d9462c8819189d140e281844d0bd232d41fc84970c760cf46a382e1069e3032281c7451825133611a8035099a12bc65a8c5c899b133460a857b06ca316c40c8c50899b1a3c5e044938c1e159a184c1eb16f908d60108bd70042306411a80350042309c61e844d0bd20fe41ff8021187e30dc0268b29187614ac309876f04e70d946044235804200d46138c3d016711342f483f907fe00841928c3706ea0c8c11a833f0e9a12041844035834600d40598579004217b45eb8c19184e2ca461e844d0ade0fe41ff83650a5617da059c02117ae2d4c5948343181100d60d1802116a6124c2268cb5012611dc5cd83e5192a02cc0788259019200d447a86d904e606743b6802a806b068c04983e500422e6c5a98cb508ee02cc0648c950bda11341fc84cd006a12645f6826517c9133607880210ffa22e401d83b300861d34668802a89332d4c60484871871124e0d1841b804230f220ac3490f5110360e4847e87a307bc5ef437996da07b45c243298d521a0211ac1230bd201343e641238652048c2268243065217a465a83f9094a105444284d706921d3435985d305fa195a0adc7a3180902de12180b6820304e4429813a81ef17c430c820301ee14ec0f182d504660c143e187c1026a056c101846707a103561bc812306f2000c22689cf0be218642db8387046a0354080863482b70a54366815a87a305fc07543cd80f60e8609c883902750d5e1048d20865718fc46d430b8612051a178c18b1ad102de1a680b70ac2117419e83d10ac909ce3f483ab07aa0f3419e40f9850e062407c877f1af900e62f8841f1a3619d401c4263939e17c416384bf082e195c17884d6846b17c436189cf067a134c2528d4701e60d241854147939e18bc19e4123906a0d5a00fc91b06fe1b0401b801e8203140c1df4021820200845ab410187420402030c26702aa07540b48060820300846274039926212c4145827309310086010803906b204040878263182e0de461841018072051c09181010a4a051c091810106b208d42f88b9906562e82091c03906b2106c2068493083610342bf8039028e30c42f885490245103601c81470042309460b8329069a02bc12183751842103422e441b828e00e41ac84cd0836124e19483788837051c26685f100720d6420d814f0a6a30c4195c32b092514d62a48d0a883717c41ac85351052106c60345358a9217c46168123869a02bc121812304a215aa266c03900422bf460f8c1706520d3405782430f1211745bc85a50911051e0a3831b00720d6411a8379028e2e9211ac021172d051e010814706f608d42f8817383ee2d3a0a3c31b004200e41ac814706f221e20a3c039028e152429a817316ba16245998191033e0ed40fb803f06ea13322c4c5f110d905ce30c8b071706000c0b98c5303d2103c3fc45358042308a0a3c039063600841ac81470bd20de411a853486f317a42a4861900061f320a3c039004215241bc837b046a14fc2f885e3184a30140a38c2086f3008401c83790a6b30140888c1e804300e42a483590042043c2d88263180e1e4c3168bb3012630c2131c0350bda098c11a8b59033e29fc1da81f703b600fc0b48375099a2cba131c0390a9216c42f6823504c504061948b98804300840808b9906522e92292cba717320d34057824306ea11745d1840d8ba21622080c10100422e9c175c7451681040601080390a9204041bd82350a7e178c5d38b951746051e0af868b0b1904060108039174204445ca40218072) (ReplayFast.packedGroup 6 0x1dc403242c7874e0b1a164c267101102d605a8bee810f0244043423582d61b420adc4930ad1041e2a282c8812f14bc3268355000900f60008bd9007a025c11f823506e20d641f287a11689025e5ec8bd1012e2d145eb87a102b5025e01e83310bde15dc2158319168a2f445ec8bab034a0ec40cf8be11ada2e4408388b901e221bc1d98157055218146a3809704b212743424319807a0cc42bb85ef142a2f6a11ac371046a2f8c5d583b11ae508d65eb833117c60dc42bd8bab09220c6411a83950e750c665a28b1f17220c645b64371866200f41b88be307522f5c3988be087530ec46994371866200f45f18b4506de1c945eb436f850e148c1a280470af636fc05c834b832a2dd2198c33117a10cee3e88b9086630cc45f18bab0e922d12198cbd1007a2db45a28af90c1a09645c8809117c217ac68481e703d20884024808701921cba128c57306e108ee15c84ac807b000401e406b95222f6a020c21b055200dc469403d97a600f4020806b168a02dc1ac81b18f420dbc531406b808200f40d8806b17f62f642bc8bd507620b42035c57915222f5c1f38bd916da00dc0358335175506c6020803d17b60e5c5eb4041847606c45e88af9016e0d645a287a1076a067c531860d00820f9401f847704b203bc06180c904a22db41d887d2836308ec0d88bda84772f6c11d803d17ae0cc42bb860715222db45ea83750b462f7a11dcbdb007a0d342a3823b06632f445a2868f175508ee5eb85130faa2f445a28af907662c7c0cf88a883af07bc3fc4063881213f201ec001007a018c5f78b6f17e60f345a38bad17da12446b98daf09ca0ffc5f58bf10aa2323c59083191725018e5ec8be303ae2db4134849100c635ca0ebc03d175502d605b8bf880c702d4031823a807b00f45e940f599b22f7201ec03d016e2f8c2468a63168900f601e8bd717a60ea42bd80f50372149c1bc83450d4e147c1b98be317c2075c1f3821b05522f745ef803709e503d65ec83a9068a03d41de83bb06e62f841e88477093e03cc0eb83e707d5075e2d4875e81eb0ea46ea8cb708ee12a41f6843d067a075c5ed403d87522f5c01e857b01ea2f6a01ec34517c20cc41e9833b007a2f6a198c33106961e421e9c3bd07a303645688538879b2fbc5f98725168d0ec65b6840717a90ea65e9889717a10e362a88cb8861f0e7c18743798af606141cd87a70ee629d21b7c85d07c90dae2f28466869f149c28f84b4868b15ec17d830703522a7a19ac02705c908d61ca8777030603643fd84f7046a12e2198cdd5196e12a437d432d8ae61ed2193c5b919d62472185c51f0a710b862b985dc85bf34f455188551a750b6e133855e8593193c00242c7885e0492159c4090d6d0a4e32382da84c70e5406d84810e8e230c47583dd0fe1097614388f484b70cdc196425197aa13ac5b6404d844e013211ac0e709b108b62b7871681c70e9407141fd9a6612341ff8ce106bd051e6278147036302dc0d1c25f0f360dd41ff83e9087a0d741d98ca4828f02dc6278c31028e31743928b5c828f02dc1ac81a30af22a440a3806f07ca0c5c0b4812d03da31620d1c0b706b2304c5ae8ba5010a056e06b83e4828f101462c40b780022f640008b55076a041405b872906b9048e0008c46816f00045aa80b7000230a40008c4703ee0dec62185750e72043e1b28c44820b000462040b7816e041407b410b87e2204a082c00101f7035c5aa40f78002302a06bca63076a067c260860c816f00041ac83e518160994000846502ad02ce0f487148127084c1e6408999fe1cf2026c1fd03c500e60b7817117a100de1bc81eb07a100d60b484888043103c4234001804200e401b8001006a013407d40398072000401a8bbe807300dc01084af01121b0a01ac035000300e40108037009a000422682c7196a273c0018497094218ec1318d470c4500d65ae8037004200d43f3845f04b211dc0ad4035800200e401b80f70042042c0d280350126304c3a48ba68127024c3a48c12812703c460a819f0f8e200c5864037806e0084059810f01262d0c01b8b4f006e008405983f5000202dc2a4893b169902de01b8b568127035c04940b396ba00de01b80b7004100de0598021006e0fd407dcbbf01af00842bd8001095e118c12e88d71b921a4c1de853909c604441d840b3804200dc1fa80370002008401c80a7016606040bf816918622ccc62a838501ab251c58540b38af6205c52f82d7088e0a4a01bc0370166024c5c740b3806e2e5c3478b94806f00e40108093016600dc2f4844d196a0fe424b863b0e9a351c170834f177100de04980b3089a17a406a80210072069410e800101e2035c65a83f9092e12841ff863b0e9a351c07d838d05c20dbc1a783dd0a7600dc399852b07521a9401584bf00e6135c08082fd0d6500de435888d006e1e3206bc1a5043a1e4c287886a81ab358c08282df0c7902ce0498bbf18461a3c609409380420004257846304ba02246dd83fd07ee0ef42f186790a72105c06b8ac902760adc10c40898042097423184af0002111422581b1034214e4271825b0a7e0fec1a283a08073068c01040358be211a2010c02116a600e401a8123083500d601a8039800208b42a480890072035420d4089804208b46138089181200e461e844d0bd220bc1fc8c3907fe14ac0598b288113008401c8c3f0e8a))) (q (q (ReplayFast.packedGroup 6 0x154c09d8307020108462a983db026d082e35886da8287082c2a9818708d204ec0a18210860f192c36942d78af61a4c2a4817f14be0c1421c8306837b153c0c081a9902e297c16b81a9037a04da264c54900020e4c22e448b8dbe2b1c396436d82fe1554673836d158e1f3c10c43818a7e14f4349427f800213f213dc0d3009e09343964229861a0e0408041e182de0dfc1ae858b0b8a1b020adc25f08ba056c56f4109840a1e9437585f903c21a6c302866f0dde042426580950286348a0adc549028604dc0e3815a83c317bc13f822903c106ee18f8d5e81db147427d80ed0ac5058e0bf877f04f614ec291848b02c604d40dd84dc84f71dfc0bf8693158e238c29f81610992072404a827b10760b740f34313850e0c4c6dc87008ac70a1c06245359ace013c3a98d5687271e6c12f8097109501962aa839300ca0ccc3fa877a8a4b15cc2e645178f261b02287cd0703bd140e1978d1d06651406048809d0fbd13f62aa8c8f07160e543ea86f71a3905162a481f9028a04e227cc55503f913de2aa834d0f36097c00b87f7156e351a27ac3470b6d13ce01a815489c7346425a44e183fe376226ec1f90129058629182870efe2b1c189883b02c20b7404a44d9845209f40f34231869a08c2266c2691ae61244262c3ff0cd113063238cee897f15cc1c9811889770e144a44307860e0abc28b426f952e2b7c6ea426d840604d40c483010a7a07940f1826f01d609241364301840604d40c486f3060209b20b0c179026e06f40b041358dbe05fc29d853d0a9204d40b18d7703c509b613680ea8603082418081388973147c27a84f88157084c3e487030aa6177c15880aa895f0c1c182820f095d02ae080815d04aa02aa257c18d0a2d12b610180db0d9a1f0466344a181b61f8c48e449d841e345224dc267087d09b61368cc68333070c0cc86e7060a1e940a54497840616da249c37b06fa17fa23ac65b128d11c64868cc688d3061c09b44678a923372231c4271a85113e20a828f0a3e113c35784d6859b1f9455b82cc88c31784230842f02b911862aa842f024e1f241098d30801b04f4006445f82ee1c42225c5ef0895028626180a1114910660bc8628865303646ea841909ee1a54216825a819f033c194444d869a03321a9c1e3107e0792067c39d06a61faa05dc4b7074610bc38181270f92016410987b90176033a225c2030d7e0792166c2cd1949111e1d08cc687071c0c3e483830386171a222c07308fd03fe2b184e101fd10ee1ba811888371e6c216838b0236106a211c13702861eca205c5551275041e297810681130c6c04443c980021daa11bc001046d02d600080b481c714a407143978bd617520a3c121028d01362ef804c8707084c692435780022d5219dc14506ad033e23880ce838305bc2df403980722d12035c51d079100e60008bd9007a070401c833b0af201aa19dc039038215e45ef833b17ae111c1cb8bda86772f7c0e0803906762f54202806f064a2eac1be8859163d0cee1ac803915f2102c1f28383163e1e5419d440b8072070418b885902d22c7c4a3837f0675070601c81c108162f5c2bb806a88172f442058bd5076a07dc53f894d06ea05a435a8bdc8817049c1a68bda838300e45ef81c117ae15dc2238577081507065e88bdf03822f542028423064a01bc1ba8bab19c60c9a211cbd5108a2c7a0e0c35908462f4c5e8803917c2155c5ee8b91003e2c7c0e083e5091e1662211c42317a10e0e01c835907062f6a211c0390f422eac16f8b1f003e0cee5ee855717c100e601c842306762f5c2bd85f317b61bb4382433b8072108c5f1848d08762f5419d8ae5076634cc1af872707fe0dec58f87dd17ba039406d84c511e90cee1ac80390846006414383e504b20cec5f1442380722f7c2118bd70af61114223c6f117a9111601c842317ae15ec205c51517b500e65f18bd1007211145e8819f0816006221dccaf00b100e65f18bd117be00e45ea843b088b1d145e9443b97c210140cf815707d6197c207403988462f5c5f183f917ba2e445e887db14fe2eac01c8263163d108e3928be2874715341d14289851200621f3c0db0d9a092466342f1819a0e9c06d802b05e216e21d2c571193d0b7e69e828b10ad075e20481d68383036c16f80db07a207041f3438384be0e943cd8427073e03cc1ba834d019a151c2b584750706107e15f83e4870712ac366891d15460ab41c1441b8e1e32921d1c3a3085a0cca207c15704b219cc68643fd892223ba1fcc033072616cc12f85d700ca0c1c3f9436b8bd6119a1adc5eb14290ca614c84bb01e50ae66b983e481c3330c19440d1925e038415c8d3b01a2360a18cc5e519710b962bd836a858f13ec08642838fb21f42032c0650ffe0c620f9c47703e6251a0e0c3a7019a0b1c06d83d11ad200aa061c1c90e35026617281c10c0e0e6428984b30aee026414682830d5218aa01dc477008a22a401d835b01de007406480c287ef130c38488a487eb10bc09388a510e2130a1f9c4b50a52135446143ed8efa00b21f3c7b307a7065c230881c87a30c342998cc680f307a403c42f785ee04b2116c59504590f3638983e4824b03341d3885f06aa049406d883287630e4c30343a98aee12cc30387bd01890dc61da88a8866312cc28980c10a0a14e203cc3ff00f601e4064808f003a0c7400543198a12) (ReplayFast.packedGroup 6 0x10145d082d1173d0bae2bd8d51174905761758ba7045a2e541bb8b9900022e745cd815d091a04fc3938b1485d708b45ca8377173e354c5d2422d86ee08b417543799ada313a175c2eb17362e9c2bb8b9f08ce2e92116c37700022e741ac815d06f22e8c1168ba710c62e921bcc54f045635645d3415d97360ddc5cc8001173a2e841bd815d113e2e9a0aecba500022e742f38cd907fe101c2028b691746057410986ea86ef2e441e38ba706f20ddc5d043c7839e01dc1758b9486f32e7c1518ba486ef073c03b8b9502da29fc5a04369839e01da168c52b0a921a4c58a422d845a085610a8b9e845b19545cc4215842a2e545a0822d17360a5458a819f06861b045c884bf174108b600081a3173908560008b9d042a068c5cd42158af614541c68ba4812f01dc1168215012e0da416840978002048404b8c0c86d304841fa80db18220f440f684bd0f650b465ca800118162ebc5a687a10e2630240468c14842b01dc1168afb172a08546038c0f169a0b441908c08842b30340908b77042a07ac3fc42d180ee08b460682d10242036c1b481690b721c6c3d9838f10a21d442ac83d086d330341688369182204a409e855907b6214438d436983da04b2168c0010336302a116c22d17420b44616836916b20004621874518ae1e6461c81a318950da65dd868f16b10b465ac8001188602145dd874518ae035c62585e7187203f42cb8c52845b08b40b6800114fe2d541688b5303462d5a168c29516ad08b60b6800114fe2d445aa8b57045a2d4c66c84f10dc508b611682a7053e35b45af422d8b2e0a7c5af419b975e2e540428c0682e70a9c5a84077813201dc60c8173182e307412f8b4f06ea07da03bc09902e6305c03b857b183a14541c64173813201dc0008c1b045a30640b98b2505a2307c39c819a85a3000460d8171183a092c0cdc735184105ce04c822d1832000460d8173183e2d3c39287a1033630920b9cc1906f605ca116c09900ee15ec0008c1b045a1c2c3788c20845b307404cc077013215d42bf82d10cb20a8c1b2822c85a301e4090833500ee026439c857506ca043a0d8c8451669043e1b18b5a80f3000403b80990e7215d402382d1013201dc023837900021ce42ba810f03620da439c85750ec62d6c03c8b3083632bfc3b18b08813301dc090806901320cd41e381b102420cd40008377012f0d344188547012e005a1e3c12101320cd40348077078e06c62bc85e7142a04845ab81b1186d0f1e034812101320cd403b83c710620fcc1e6879b07fe097c1ba8121066a068c61f8c3b16a607b40ea85b51ae60fac12c8b2912ae2ed21f9cb010b422c321e3c12101320cd41bbcb57186e1c94628436398761c9462d409980d201dc2bd809906ee0d8c1c6c09900020d342a3852d002d0dde03b8069013215ec28a836386ca313204cc5df071901a603b812101320cd41b18377042a01a4613841f1a6630ca034c121066a0f1c2bc856f152200dc1f98cd914ce2c1c5c18595004201a21f9cdb516f90f1e090833507e633641e38c5687e72c045be81eb049b1fe45cd421580020ffc40986eb042a191c2a2824d061a182a1bbc121066a0ddc61383f31866107e0d88b5087e7309c3928b5086ef048419a83770af22a441f98c3903622d621f9c121066a0fcc1bd86bd03ee2d6a1f9c57906ca30ea1bbc121066a0ddc1e6cc5718720f1e3928b5886ef048419a837706f60f1c2988b350e4a2c421e3c373083d0dde0908335160230fc5a985c116520dcc1e68b9a86c702641b18c2b02420cd461b8b570fc20f1a1b1c12101320cd46158363189630dc4a88b8086c702641b1837318962cb40b8868d186d0dce00080db00d60fcc29b436382420cd41bb83e4866b000405b8c34813301dc000857b01320cd438582d190260dcc1688368813301dc2bd8001066a1c2c1b18d6d021e0da409080990ec62ef4042864086c70d141b983690af604843b18c5b18a62d6c58485c116622e8c389836317790dce2bd8001021d0d8e1fb81b90cf6147c6a383630a6d0cd6000812106e60cd462083c718550dce082837318561d8c6264373820a01dc1b9842518562d5c62585c1160910966158b2d0af606e41e3c37717710dce2ef8cb90a3e11241b9851086ef02145cf42f784b2321a117cc5b0e16314203bc0771845066e3d68bb080ef01dc0a38c3c80ef01dc611410786a2041a03bc19b0af601dc62a822f170e07ac62782950ab62cca117c515189d01de000857b1862311c17b819b0002311c618876318b231542bd8b0b078e2ccc5d2808506ee2efc0dc80db0cf6147c21480770a720d8c11743c78b822d721bbc001188e1d8c62c857b010a2efc5ae85c1166606e421488a48337048c023819b0af630c417bc7d7170d066e1bc8b33079e15ec6188b5d161601e602282d100f20bda0a6c799011900ce1c583f9029a066c01943698af60da214ac39504bd01ee452807b01ca0a52108c00102860bfc29a8553042235b41188603056204bc23f80ad0eb6137c6a389ee85bb0e2c50a879b0c021d52149c553013e1e6c1a686df082a18440024113846230f2034c40707d62524241847906ee044c03483e908ae110a111c5530dbe1e041c0814305fe191c11182931075027e000879b069a097c21287e5013e114433c8ca485270b741e342238bbe088c14943078bbe)) (q (ReplayFast.packedGroup 6 0x3240f48d2b10d1075e0eb8b0082cb110461d8449176a111429e853f0be610fc12c8269187e179c61b834d08ba0594658832e887f0f8c22b8c3f0e4610fa23cc68b12591126604844917ae30f42ef85e71876184c61f44498892115e2f38c3c889330242228061187d1116613844516fa02145da827317ae110461d84050a7a24e41928c3d067e0dd42f38933187e10f4115833d181212040888822888b2c0420387f9187a07bc2ef8c3a84e714fc2208c3b187a179c61f861304e511062ef8c3c886701dc5eb418590b20dcc06d87a7030a10ca21ccc3d009a1104103843907fe1bac61b4439824210e2220c001186a01340908b7d080e10e661b88670de910960008c3487f730e41f88c3e87e730f427f8001024a30d21e6c545187a1e942c7855887972ca42af8c38878f0964133801918310e4e10382c918310a9e2228ce6854308ac60c424d98322c040008c350512053c12681ef061230ea126c001186a093458042899602000461a805b05120936203824c824b2f5c0928c3f0aae30e4150823f181104962f58125142a30da092cbd7186e2c042f5879b04be02cc1ff83751ae62ed40928b29109a16d43b74125906214ec1f18125054e08c21c4c48701650e1e61b811105250c260598c0917ae0c245be870306a305a453f430994fe2f5c1848c27080e05a42a9813b03d20932184c061187e11845be8a7f02d212245cd42c7858e2f5c370855304261c0c6048169126e0fbc12c82db90b62ed2163c0b306d23024160c1cf187a177c61b8705012e1d142b88c3e85732c0437082130e06133c594816901660036006894684a717ac26c41df81b6080c25681390d9a04ec129818704fa11040ef423184620e4a153c79b07b60ffc15c42a18bd6028a05fc0c5058e02fa0bac17518690a261848c1882eb0dec6214173858a06b430e40b382e62d4415380b316be05d42b88a9116ad02ce0008b5500f62d3c0ba857f02e62d440598b53091a0fec15083870c2a00e40a383690bbe2d3413384c51a6501ee0b98b5101662d4c03d8b5b05120e245af428982e62d440008b5500f62d6c2028289167e02cc5a9884516220b7c1a8407b85122cfc0ba817316a202cc5a9801900f610e2144c17316a20a241e38b5c851302cc5a9828916be05cc5a8838916b50a260b98b5101660f345a9417582e62d440598b5300022d545ac837b05b60b045a7800116aa02cc5a9817316a205d45ad84e7168632442468b5f051611dc202891d108a2c420bac2c1169e05cc5a88b5901662d4c1bd800116aa05d414482db92922cfa144c17316a202cc5a98289003201ec5af417581662d4c5a682c1169e17940008b5502e62d445ac8cd9080e2cfc00c867702ea028c01c42c196b20b045ab83cb007205cc5a880b316a60da416d8146879705cc5a880b316a600045aa8cd907fe101c59f82130dd62d72160c17316a20a9e05982a116a505ce5ab80b307e62d4a07fc7c9042610bc19980ff024d02ce5ae8b57054e2d4416080b302e50ac606d88a50d9a11bc218851d093e14e2153c425054e0ac41fc800108922d741c98b5685632d5c5ae876104610a9e5ae82a70aee179c15882c116a10a9e5ae85ef0aee0a9c158ca1516ad0a9e32c8b5107960a9a084c109040a0ac2228c5df0f4a17e46ec892f0d4d11265ab8547069a049c1f98b530887106c20f443987e22d7a212c54716ad107e1c5834d10ee08521fdc5f305422d445ab83f38002068c5aa43db869a33c42168547065e118c187870f194a18843c342a196ba2d6c1c48b5f00022d542028b5705460a821a8c65906a22d4c153859716ad0d4618d800116aa1d745a1800116aa1964273835116b50f360008b5512a22d645ab82a316b90f2e16083c781662d5a153cb5f16ba0a9c6b6438780022d54246838707122d6c0008b55078e2cfc10980d30ed22d621e3c0010e9e2d521c4c0010caa2d5203dcb5d0cee0b54103800116aa123403d83e7070d01ee0008b55168634cc1ff807b0e720f2c5ac407b80022d54246865900f60e1e3938b1086a300045aa8b5f06a22cfc4a98b43091e0fc46418b5886a300045aa840716be0fc415042db89e22d32059c2db0a8a0004026831b0bca1c141c38b530ae602a43ac8b59169a000c01c81cb02da0d44059812c870f00045aa83871a662d7a1c3c57105410b6e0008b5507fe101c3758207167d05ce5ae800116aa2d6c5ab840505c22d640b985770af62d7c5a6868b0bf618fc28581e916821a2c2f5800116aa078c0f2822104b210dc2af866309222c443558b4307ce18d45788b3f087a022a0b9c31b02e6327a160c00116aa0b045ae82db0de22d6a16dc70b16ad0b065ae82c10a7615cc2bb8b5f0af62d345a7826716b20b6c0ea8b57162207a404b803912760cec3328b42858315cc5ac857b169a15dc5af8b4f167e0a7c3d7803916b60b6c5ab8211162102a617085450032081c36380a884331274250418f96a20114593414b820208a410c814b1575037634f818f041e037416042eb849e094c09c42d189661ec2006c01106ea208c0578d23067e0032074c2e901d10a5e6298171166108b62f6822d070e0fea116c5ed07f62ba41c482968027004c3ce88ce842b11743aa85d9061a15843294131984a30140988bb082bb08540008b9d17320ddc1168b9502ba15ec1758ba3037a) (ReplayFast.packedGroup 6 0x302c6098173180e0d342a3805b000221dc1184173881214ac3788573181d03be29b80db0a3a147c1de823710d103161fb83c51149021e68c8696809b096406280c7019203bc02481d1010d001e62a80011886299c532804d00d206640ce8c57091a05cc6998ae510ea227c2018401078213b4003419d9742066461685eb033a0ffc3cd8c4a833b000462183eb00de11dc5dd892f109a07a45838b2f0ff22a8c5c14199809a01a40008c430bd61954202819d18ae09640cc81e7044e01a40008c43080a2114597812100de0f145dd82df043d067630680b283330004621892f00de2eea026c00118860664616804d0242312c37a81cb067e13ac5c18323040e206a0ccc1211062312a0b9c4e51706053c00883eb07fe1014616817317ba05ac45b85eb18a905ce2aa8203074222f209bcc15109a2f8a09ac2eb197d0236000881119b101a6626808d17be04d40348c110166067c306862d14fe09ac610816d18b6210c6294135977a01a46088137011a2f7c5de813500d230440b98c5b0c1206620b9cc59011a2f7c0348c1102e606661c48c5282e705cc61082e1189905ce0348c1102a71d140594135966201a4608808d17be043e0b581e481ff086c469408d821e0234006857718b2179c07f408d821e0234629886318b10236059808d064230ba046c10f00d230442aa8001011a308409a8153001a2c2462c886318a602cc2d58b31189a0f6c1184165833e0dc20a9c10f0aaa35b462c413580d230442058bbc81bf107c627408d821e17bc33a8153177a043c2258b8502ca0034046857701be04d45984165800231140b1c48f02af298c0594153821e01a4608842b026f02cc06b800c826b10ec63d410f8166316c0348c1114fe18343a2826b184231345de854902d231642f58253159204dc27083b680d3043c0008c4500ee2f7c034800d161202cc1da81350af20d8a09ac069001a02cc1b082cb15ca2ef462d828d060635940ce803b1661043e0348001188a08fc0874069826a2f7c2bd806916620e0407fcd27189901a60008153185e03fc03488130a55054e07f857f026a2f7c2aa811d023e32c46268443099104d603b8001188a3164094c5c918b615ec2f5836b00462ef45d182590fa202ca092c1630227080c09a4069961201a407fcc5301fe30842ca875918b103fe0e781bd00f22f7a034c31b0afe0e1407f8c2100d22f7c059894702d231342a481a881ff09b45ef80fd8b6a02ca06fcb3118a605a414b816f17be047c608401b8a3205b41dc400d884a03f460c8c37001a2f5c06f8c3b03da03fc604801b0aba2ca200dcc370036309c2268c3701fa30640068bd7012e30f207fcc37001a03fc5eb40df8036309c61b800d17ae037c60480ff80ee03f607e8bd7001a30da07ec01b184e0484092401b986e00345eb80fd022603fc61d801b16fa07c45cd87f9160103fe07e8c37001a10e45eb40fd81fa2df461b800d05122f5a07ecc19186e00345eb80ff187630f413980fc81ff30dc60c8153181204a40b28157187e335c07f4165858e30620abcc09078e00345eb8b290726375c1e5813d079904a618d812882a730dc0068432825311145cd4113986e101461d8545080e2df41ff8019040e19dc02e86eb05aa194411940ff9872016c0068bd702da02cc52d8a5702aa04b412c81e9053604a40a981ad04720b1438681730b82337c59480ff18760b040fa40ff82ae0b6a006c4251736003461e40a78a92118407f400d8a92029c151800d187e044c613819916fa125c15041138a920f8c0898c3b09ee08ac00d8c18814f15241f181d718120594613823101660fcc60c84490a8215f40538b2907b61a3c5da416583ae3024580854902ca2df424b8c190456021461f8bb5014e2ca405983510845075e61c8d5303ae30641268c27010a2ed41558b7d080e15242958b290446122a155cc2718720ae461d8373080a14ac594424d9aa630fc61c8549069a1e6c12f829307fe15ac1958c3a83af15241f184e903ae08c461341d796fa0c6c0b1882312910596203816483332c042a48407001a059627a824c801b15fc2a48c090ede1ce45498c9f1876003460c40a79812000461a8c19014e2df41268c2702ca13da053cc090022000461a80a71876075c3e482130e06066461e40a7814e335c61c824382de079653f80b283c7251c05941d783ae000461a81211602000c1848c1883af1ce461e41138486059461a40df986e044c594816b02aa037c5be81d718320964441812c83af044c59482c90a1a0fea06fc2590226095c0938059078e30641ea8355187e09941f886fd176a0ebc06f80c482cb2c04090800318320e1c1844113986e044c066834d186d04960928c3c82af006c60c80851735006e0b28bd70406055c5da801b03c607943678c3682cb0fcc6138c37080a0f8c1f581570e4608fc421849882af05940eb82ab03ca096460487fd02ad0c9e1f381e283af0fcc613840502ca075c06d8783017e0a1c1f58325181211dc1ba832683af2ca41f98c2704062f5c0f485310aba30f43b7836b181105962f58c3c8037006c61f85e10bde30ec60c80a7801a2e6a00dc0a70cb2006c60c81651735006e61f85e507e630ec23e8c26801b1114580853d0a7e11240a781d716fa118c059836517ae30f437f811102be179c0228c3902d230fc00d868b001a)))) (q (q (q (ReplayFast.packedGroup 6 0x15c438c82e705e201c42f08d6e80e30bf417d80250002014410b81c280d70094013802b05f60bfc07a81968057009c02880db017e0abc1488331004a014406d802700560bc41fa81b48057036c0288001004e02fc157829100d60dd4006835f08ee14e428f851d0182141c01583ab0316160c218886480d700ac025c0db118500ae000802500a2036c05f82af004e0a4429485210a5e14e423b804b0ce212cc006835f06ea00ac0e283df07ba065c2d787eb10d2152c218404f804e000402884b509410096013800100a2036c0278025005200ac0c684a100d61354290838f096901ae06d8025005602540148191004e0144027818d094213541d580db004a00ac0138051009e00a40c684a109520684000871d1a8e1f72012c04f012a009c000805101b601ac1ec80250e06074426a81c3041e01c417f805680d7071402b85210a5e0282027c09501b601ac06185270a5e230c29c84b307560644027840d0e35030e03580a1812a000406d88690a72134c21882130f7e1f22035c0950002036c28e851f0956030428288690a2610c43ab806a812b155424e810d0142147c255891d050a04d43668209030e025406184688143036c0ac8299014105661cf802b07ba02ba086c26300a2155424e80270002036c25084e30a42230c1ba8477017b0d7c00640278002036c01380bd021a10b40b3871901820a340ac84b4830701dc01c4167817a009c00080db10b2079c25181598a42056465187510fd9056601c805100ed043605e805109862294127810d08e607741fa86cb03060fda086c0270002036c38c80c1051a0d3c43440bd804e061204dc52709b621a2013c0db004e24740608cb705b2141408640278af6009c05e8167098e0bca013c719050215ec13a849f004e00040ac881702f6025433d826303721c7404d84c3085208da0acc71902b206fa0dac3d107a5055638d83d90b7101c614880be80a3000406d8051050e158c0eb871909f60c7c05c405180e2014407ac573073619ea028c051001903be1e7800c80e303bc03882fb060a0804138850e81df0144006842b01de077c0da87190c2e096413e803901ea071c158806903d207ec04a81c506ea05540e48c2d1aba310a0e4c16d086e30520e3c207064d070e4528dcf0d9906d60da82b10bca0c9a0dac1b50f6606d40f684c3040e16e41cc81c9086106d60f684c3040e08040f481df02d2065c0da81c50386071c24f84fb08621254236856d025a2f6a0f6c1df040207ec06d81dd032e06d417f894b017d077606d847f197e072617f859a81df036c23b891d04e201c407785b903920e6407a832703f6081c0ee84c3061632fa0eec477123a036c06084310a3e128a0e4c0ef0e3616e41ec8477123a09c4038827d01b603041d5851d021903be028800d08ee247413881df032e0c343328477123a09c4038820701dd06d648e827102d201c412c8aa301ea0c9c0f4820700d205560aa8c0b182a303c2858c0681eb17940ee82b080e301440ef80db001a0e54106405183be03d41ac81b503ae014449781e704e201c40cb87b280e30d640da807105e207b20dac0f500a21b3406d85f1100e0bbc3c18249012903d6028830d0cc901c6193805186b2036c0fd820101ea01c43c18051012901c62f781dd03cd014617f80f506b2036c028851f021a147c2938d3b1009014602880710327036c43440f580a201c406d85f108b5014610081fb01b6130c0c985f1082e1e0c04a81c500a206d418a84a50181014610081fb01b6064c2f88783012a0714261841d08420ffc0f4835903be0eac028802902d204b407a8bd48327130c1ac81c903ae08040fd81df01b610b426d81ed0b7207143c18193032d072626183ff040e072421882f103e9083601781c5032d07d60ef803906b2075c16f81e704b207d46058683188507d60e686831a6630520e6c007181d07261ac84c3040207ec06d852f084e11b423588c303da0dd41d587830326025438d81c9039a15b46158c890985071606d802b038a16e20f6c5ef0bca079c0ee827d114a1b3423784310a3a14a4269810d1091079e06d891d0e3213ec25a852709a621a20ebc0db0a360a1c2b1871909f612d426984d5098622942dc824f040205ec18980950a7e0b8c6af41d1843212842a484ae8397073c1f181b7012e304a0dbcc0b035b2c8c0b9cc0d013f027c0b9800d03322ddc0d684a7180d06b65e8834d035a06dc03441ad95f610240f887f9172905ce04f81ad180e151c1c581cb00d205cc5bb83cf083608520e5c34d036f091c60941ad813e2f440d68c0f0166170457d419d8de201a204fc09f15f601fc603819d070a303c0d6c5730de201a43b08c1280ff15241a6879b04be0e2c43b800501660dd41c8846d128e03cc0b483bd19ce20f4652807f0c221d943878410813f0f8c008800d033206dc60384f70b4206b404f41b7801a06642538b76835b0fc460a419d816606744a48b76833b2bec4a381690e0635740344199801a06b45e8819d15f601a4381819902d2301c1be81e2835b00340d68199180d06b6090800d0002302c1be81ad180a051c42283ff080a01a42ef87050dd608340db81ca835b00341be80110002302c0d6889f182906b60008c0b1086303c00d8d5d00d2092c609419d801a000460581990e6a301a0ccc0010346302a0b9cc0d0002) (ReplayFast.packedGroup 6 0x260598aff182e0004614818f00122dec618800b00d2029461681110aea0d945ea40a5964e1dd467f84751865002e39c80990d5a02aa004c001185202440048c3100c6002c09e8069067e3624615409d82ba2e5a04ccbd50132305a03cc01300ab2ecc24783e0805f00bc616405380a62f5460b807900aa01a203cc269092210da02ac5531862177c2664053982e00bc04c8c06805f05b42c98c170da21a6461940259862000461480530bd62e640128c070e6217245d980b3050630ca012cc3100a600945ea802f164e30ac1708c2d02e20792029c02f164e00945ea8c1700f2043c603402f804a2f540008c29186230ac0178c1700f2025c603832d0b860a8c0348477093630ca017c02517aa00046148c3118560b842f58c2d173200bc0138bb3016603c42438c07047e008c1fe8c32805f30ac61882e1185a00945ea8b7b005e30cc2e4859700d21d9c603402f804a2dec0008c3118560b846168bd5005e15143ac8389180d00be03488130d16365a012c001186230ac2a48d6d15fe30cc0128c17092e0b845bd8c2d173202440298b27028a042404e806910260aa434587ef0d4602b4350818d073200ba029cc2b186215240128c170eb2301c1708517185900966188c2b0a9235b46198aff0002029401280c3180e15ec6a8818f035201a40de881308320af4616826f0676014c345861b0f6e16ec3dd4025814a30c461585491ada30cc0008c29042201a4409802517660154248849b180d02966188c2b000230a406380a5042201a2063c001185230ac57f8549164e030c603857b016606a40b481f307d5030e6158c310a9235b40a98c32814b031c60380a518660fac3d784910185031e05283e307020fac35d857b1a4e30aa061cb7b004a2eca052c0a50aee30c42338c2a814b00340378bb318622bfc0008c29004e2dec5cc809100c601a405283ff07d230ac21e820b0285029606180a51861030e2f081e91862074c1108c2b0982050a052c0a50aa6178430f82550dd60402024cc49080e30ca021c02d005e010c064800900ae012409e87cb102502fe0cf83b514fe07dc268803e806b00d453f403b891a123c586803b15ed02de00080b7183502f600983e4816b30742bf8147012e078459640a18a921554615855300d200042a4857b0de2310202ac57b05ae05fc0898260802700ec009857100aa150c66e8c2280ab004c60e803b80aa15c42bf80bd0076179c43182a30f6a150403485ff0142003419a87351855028601d85710bce150443187b500d212cc30385a700720bdc342403b800201541f880690076042c0508b7b15fe07bc3fc8b98814302f401d805501420034000810b019d028600080550076042c3038375064a0154618403b87e201a400080bd00aa15c401d851309660ecc3d880b3017e1bc4623403b817a015400983f100d2000400681470186150c06380d1016a2cac581833b022202840cc80b306fa251c393893702a200ea068c405019f211459940c7817a01545938aff17aa044460380c582ca02ca061c00d00d230c40008c410e6a2cb205fcb2715fe1e4c45440bd8c12003405e814700260fc45f0802704f502f602a80270002042c2b8886305461ed401b8b8106ee1fe458240558762155c0068055028e004c2ab8c2280ab00e43e2805510c6313a02ac0550746153419d80cf0956028406e845f0206031a050c279050a117a02ac05506920c4202ac8630762004c25b854d0ae21ba427b814b04522cb456485db02d201542d7837501aa02ca02ac54d0d3a16b428140138bde330c00988431855004e00980270856003402a84930bde333202ac01306ce0a2c6a6802712a601a428d892f03d215c402a8bd5180e157459340558a3610ac006892f03d217bc145835f08ee1a143448d0d17b22cac686884d1815004e2b880bf0a96153c009892f1a7a0914068821e802724bc69e8245017e153c2b8854b043e0ad415b80a1055215fc2ff80bd0b3a01540858012817b15c405f854f017a24bc69e82450a96087c11d8d83056a10ac2f781b3150a0eb431083d503b218cc19e40bf9a7a15c42f7892f048a0be411d83a503b102f62b8892f1a7a09142f7828b1b8e1a1c342869f043e031c431874a814317bc1458459096208b4342409b8a9a0d241ce832e812b0dec038c1f70165013e1c0804f027e00940b0836d05263102035c55502fe238c1f680ae80cf00341be8175027e2caa02bc09100cd01461bf81e2809f15545db817f0f02047c62486d70019012e59582f502e900ae0138189050e2cac5ec802b188e1c1c684402b82d205c420985751885009e027805100ae00ac02585b900e2055426a80f3004e13ec04a8718809700ac012805105da012c261842900d5012e04d87190056012c176409b80ae00ac176802700a2025640682ff0f6501c602b802700a2247415684a080af00ac0aa805709560094028807105320fd40624071805616e401280570966055426a84ab01e60bb402883ab07e201ae29987b280af00ac0aa85b90e36009402880db009e14dc02b88510136147c29983c3034e0fd41d5404f8056055438d86cd05da015c1868cbe8097093c0ee402b804e014401582fb0096247414284a0809701ac23b804b06ea02f2025c04f0a42012a027c04f0a4e134c0c9404f80d60094013802b05f60bfc0cb804f050a)) (q (ReplayFast.packedGroup 6 0x2e0203acc9f170d01ae035823f00660e2c03a8215189d01d62a8831880d708fc00c857b06d60d6c0188069081235cc5dc40578306012609080490af6053c00284bf00ae000c16e8c1c80af053c09080050166047c0b4857b023232c41ba85550d2612fc02480570602145460e40578992015a024c3e30af6053c024812100d601d4002838b0f361d5428a82dd01d101d6088804880d701ac024857b00ea155408f869302d2015c0594075809204840a7800480d70124090814f06ea04740024057965a251c582404986d200e2007c13b027204f4007808f00ea0aec06980ea806b2cac0138b7e8033000400ac035001a312400c801517c6155406780ac802b012459a8019016601ec60a80151619012602b80199866312400c8b89080e00d40068049036100666198035001a00645f18049166a0df405d806901661c0c0b489471619006600c8035001a309409081470156314200ccc49003200d439180ed006a1c9c00640198242009c59a807f00d2037400c4035800231240358c33017e101c5c48035166a030460a8099014a01da060c001189201ac61980bf080e2e2405d806901a203045f140d1806a043c59a406b806a01ac0688be280d702cc0238c57090e01ec60a4035806a0124619403580ae0004624804918662f8c2aa83e3006a000c03540ed80922cd2052c001189202ec0348207105617940528bc1050e213460a40dd8bca0a1c09b40c18e0605a40f240bf817601a40248b3518ba0cb42958c56817700046248049080a0302052c049166a01fc03485e5014a2f8c05d8b890032096405f8809182902fe0248b3500fe01a440f8c57070a0afc006857b0e0a314205dc049166a01fc03485e5080e14ac4228c57001a0a9462840a5809201fc03480a500063092052c085174d01fe202807e8093314401a80b30092003462e85eb014a336462b8829017e3052052c00118920ffc202840700d208bc5c48647040e1a42024cc5d006a000462482e118ae012401c84e9014a2e22024c03505c2315c58680b300023124024848717123054054857b0de204a2053c0bb014d03562a3841a81770fc405d40c386f608f2060cc4900ff2cd439a800d07d60c9423b8375070a094462b406b989201a41c583f918a2085414a8b0d08362cd45d38b8900fe13bc5f1404980d63054024807b81863142035c04900ae2cd400ac01506ea097c628404980d600340008c49186601244228b35006a01ec0378bc081231794034406b974e01ac59a8057006a30cc6288c5d05c2315c2438c150af60084117406b974e31440008c4909de0d0c0348c150af61bd403b405781aa2f040138ba7171200d45868001189201ac1ff809100ae1fe41f58c5d019207a423b8c9d0182088443940d5800202cc5868c510a8e030c1a6825f01aa30541ba800d002a1f5459a40d58c8a3122067c0b30002155462480cf161a01a45d380d501ba009c01a8b89081213d462e40dd801a2c3459a80db18ae04440b28c1481b70dfc0fb40d581a2009c13f40d1961a034459a40cf961a000c01a8b35019e0034068c07f18a1033e0008c4903463142063cc8f072a0ba422a40c38186003400081a31891030e2bd8515071a3172056c081178102ae586803517c62cd40008c49015a01a439a800d018602ac62b40c38ae61bc2056cbe3166a177c0568c5710520a9460a800d10f60df42e5835c815b2f8c59a80ab8b8202ca01ac035015630ca01ac035171202b42a38c50815b009c5e08001189202040068c8f0716046c14a8195085e0a646db853f0972313a01ac0ad006a00e2056cba7184a000462481eb01060ffc035c79b18a100d65d38b0d0166155401a8c15070201ac65c837503ee0032055cb0d184a0004624831b015a2e2420380ab007202641f5847718a2152449d8937178201345d340ad800231240138bc1010a0572055cc250002312420381eb01060572052c4070636048404c8ba7014a3094059800314fe067c03483250b0e103a052cb0d080e02cc347860d07d62f0423b804c8133001460a407b92a2315c12e8c1501ae01ea002c05300720264002826d000a05f40bf8179014a000411f800310220fac19284770c921c8a052c0f901da0c4c29f81ba800b05fc0598169030202940bc826f0af602ac04e80ad01862c945978085162e0b4459a8b331aa201a4202868b059e17ec59683bb066e18fc2a480048187251c378838500d2354462a40ad82d22c1c5778385112a1c8419f8b05026604bc2b440ab816602ac5838aef09762bca055c0ab128e0dd41c280d90e822e0a055c57b164a2c4c5978b2d166615242b78d51166a0acc03440a5801a02240fb4099807202cc04c80a5001a02ac3818069080a044404483248157003405680ab062e030c1be889f171225440888c5681872c4c3a78b34815b123c3938861162502ae00681db162d029605081a8813300e4000813f024a026400680a50f0a2c1c013895115e5029601c81250132003409f80a5012a307a052c039027e00040ae808501320034038837506f62eec0138043170502662bd80a10d25014e0128008801708fc03b4009973200346038009047e30cc03d80010e4a30a2004c00d180e00245d98c31013200046148111185a014c6198d53185500260598aff182e00046148009004e2dec048806300d2026435687251865) (ReplayFast.packedGroup 6 0x14600080a900da014403487db01131bc42bb801480db2e841528b9e80ab0004014805b17b201545db8035188e17ac4264055800200a45ec80b300aa00346238c41090e0b846214055800200a45ec8105173a0004059887f002a210c2f780a3188500a6044806d092e14ec00180690012101401486f100de0032014c06d09d20154014406d989e152437c801900aa000c03480091666022401384051ae62efa02ac00300d2080c0048055001a02240368c4f06760d4c29f86f080db015400685eb09d2199c292806d189502260008c4709d2310202ac001000601a4101800900aa153c2db8735188d0156000800300d2002439a8c410022080c002833b0a92111a004c04f004a003402f8055009e00940068aff00a6016c062800880bf00046144059802a096400983a880a3016c01182e1165e009c5dd404f80be02245ed8089009e00142aa8c4f1ada13fc00c8c1d04563032027c00100b2013c0068051069a097c3cd86450b42049c2168015013611741eb83af00262efa04dc79b07fe097c02785570599014602f803900a213fc627405180020034027800501362cb46098c1d00c2102c00a8b051772004c028409b801a013c60e8005181a02560008061002a155c5828b2d00a3312c0b7805080bf017c044c073001a068c02c407381aa0d34093841e80bf013c0028b2d021e303202cc001188200040278b2b1606001409180d5016611941b8800c809f013c04a8bdb189e009c050800500b2155c2f38c4b00be028c044405f989e025c60e4059809e02540508027003201641d3805e80b3013c04a80270142006402f809b1082109c2a680cd00b20ce403988c280bf2f6c5dc80051896017c0444059809e0164034809517b6313c0138bb9193e0292039c0e5009e01640348019012a2f6c62780271772001429d853f0666135c039884f1a1202961208c1c8143000404a8027072a0164627838b029a230c07384550a7614fc08d807d051d02560278027012a0a541f24095812a0a540064095809e00e405980050c8a03dc0cf834d016e0334313800680bf05b4368404f809e0cec2aa849d0e560bfc25b830f0bb20cec2aa849d0e560bfc013879b04be36a415388f908e1013e2aa804f189e017c2f3844e80bf000462784ff009e01a425b8555093a009c00c86a300be1f540638c8f03560cdc29f829900fb12e46db405f8002001410e805f0e4601f40308baf181e09a423c407d80021c8c02f8005180a001410e807d125a1a2c60f408f81ee02245bb8027035902260008c0b1812058c5d7407f800601a203ec26704d62ec203dc01300ad01de2a9806880cf004c00c405784560062027c0a70705012e1bd8089004e2e0a011c029170100265bd8027164d0016011800d001202cc002800b8e4a0062002c005001600e2016c0c90fb9008604a8b82801300841ba8009000200ae12f8c408043008c02440098046003400280b700022f640a78023001200040068357047e2e745818019005a2edc0158b7f004201a403e817503ed00b60008023001a224436b8277009500160168001029e008c0048121000a019c024c0710019010e2a48c40805b02cc0218001004600340168b7f0f42015c5b5402d8aaa013c2b7804908c215fc016404f809e02cc011800d076a00043918360809f015c03b402d80ee1554016856f009e0cec0ad40578166008c02b800c80ef00b4059800100460034595811101b6310a027c023001a02cc596837f160a008c0068947010205a418b8bb88093044462a402d804600342aa800102fe1fb420a87810ea200640168375113e013a021c121004600340a78043000a1554024878100eb07f400c4049804600340a7812100860014059804900af298c39284770f620062024c023001a07dc1ba871f00920dfc3d08b1680931e845dd40438002010c5958023001a012405983b503ee246c1ba871f188501260a78023001200040218b2b001a076c05940438002016c011800d02fe2c0c0598b9d091207dc1ba804280532cb40138bb880470004024857b00ee2cac03a8c1b00ae009c5db8357173a03c462385eb004609641cb80b102f6032433e802880af0124620857b009201d460d86f5009201ec6148077165601d460d812517b22dfc02b8c43047e00646cc806880f7012403a8c1b00ee2cac03d823f0af60b942a880c680f7012403b8b2b072a03642bd88eb00ea306c11f807b044a096a03ac1cf009201dc595857b00fe1a4c03a407f8092028403a40778092023c5ec8077009201fc5bf8057188602941c28c2906ea0ca2052c04900ae310c0478bd901fa2c0a047c0b30092023c2bd80a102be05a4055407f809201fc5ec808f014a30a408f8169016602ae4a38b02814b012403f8bd9011e15ec6238d510133168c034408f8092015c6218375070a0474614407f80ee012403d8bb70196311c2f58023173a02cc12c863080f701243988c4680af012400080570a86310202bc049000201ec60d857b00ad01ee024800102220da45ec407580ee2f6202bcc9f188d012602b823f003201ec14382590166012403a8bb88093012402b857b0dea067203dc057009215ec011806b8bca0672024c057004a08fc1ac806b01de15ec00c80490a2a0dbc0598345177201d412c802314be02e429e834a80eb124464a8b9e80d715ec03580750a8e))) (q (q (ReplayFast.packedGroup 6 0x2e540028389002200be0148c04802300040028389181600440348afb001213bc5bb4011800200141c48c0b00222c8c0178baf004e2ddc203857f15f600d41a38450805f00040178019000a0e246058491006a02a46d78b76805f0c6c2bf802e807b00245bc402f8b2e00ba01bc029183500c60048b7e802300441c281c1006d00be0028c0d001200bc0188c1c805f04142bb842b005e1f5c5c0402f805e2eca01dc12d116e07c40484035800a3032014c009001e00c400c802900be014c5bd802504ce00344078bd50f3e01dc1154029800200c400c8005006a00ec6058407005234cc00640298002001401d80351816101c41b8028807700c40a98018805300a4018801902a600de0008005036d00a600080350062006400281cf0052302c6078951001a304c04b8c0d17a2084403481ef0a1500a601b8035006200640048c4b189e1ebc14f802900d100de01a80310032002401b8c550f5e0a7c034803d0aa608aa01bc031003200240e78097007a1524115403580620064002800902a62dda018c009006a003401b8041006200841f8801300d2139c5b54031806a003401b803b0082073c021804519b2012c583806f07d6312c5dd84770a9200c2025c035001a00dc020804310c60fc4009806909ce2efa022c00500de25445d78013181d010e0208037039e00d4035800d007633645838bdd03d6010a020c00f001200d40298b7b00822f540f5850d05a602f46164041800200240078c3110c630ac0208069008a07a40838714808b073c007800900762dec0218afe8083003c00481cf00762dec57f81ef008500ee0008037001e00240e78035001a0ffc409810b0076014c57f8b7b185a14345ea8923185630c42f0875b0c8e19ac36d8637087a0884045809c8077101c01040378002003c0048035001a30a401b810b02ea01c201bc001039e00d400680b7001e30a4623886302ea0c9201ac001001e00140e780090aee069401a8b7f020a11945488c4700d2204c15485e703de349c07f40358002003c0128009006e00d420388110b2e2e0201bc577000a002460985e7181a349c66b81cb007900d600281a5016615dc0e78009006a00f401b81eb0106027201bc001001e073c0048b81033e2e1c3858040806b15dc007802500371cfc0ce400f806a00e400480350036003419a81a3001e00dc034812d0256074c0ea829d170206bc16184090bfa0524031401b807600040e78009001e00d401b803d0036313c002801907f2025c0db829f189500ee0008009001e00d401b803d003600140a681b70aba2cb200dc005052a04b40b4801b0a1200cc0a0866d054900d601d8001001e01a401a81ef000a073c0258c0b008a2bea025c001001e01a401a81ef0aaa073c0048061002a179c6618231160a0414022c409008500ee000800f00d200d40f781cf007631042048b0500871fe404e403b839e1e6c1ff809d0ff22c2a01ac00f002f0004004855507922e045c3834d0f3608c400b87f7008e00b61df8d46801f00240078b8100462e1a007c001039e0024007802d002a0fc42fa800d006a00f40a38023016a312a01ac001005a00542fa800d006a313c12f837500e100d60008551039e003c01680150bea00340118b05012a102c6a284151772021c018c09d009a24da016c00f001200b40188061007900c662781470592003414a8b32805b15440188023005a15cc00681fd020900b60118659001e0024625829f005300f418381e90f1d008e0188551069a20c432380af0b0216442b5400f8aa2001400e8019001e00341c58c13065a30343238754803b00142a883f1182630341a68778801f000400281fd18150026002805b001e023c0008005001e302c004804f1826303404f8b23004e2ebc0cd8c05015201a423e8088801f02cc0078343001e00a4002801d004602cc60e819f184604c431382a3183d008e00e80230166003c014868f00022ee45df80970e8a0a8c00a4023800200740048b2b162e021458a401d8166000402d8029004e2c94004800f009e0074306874500b10076000803500020034090872503ee0054035804a801f007401c8029000a016c007800d016600ec0118c1d033e15246118d6d0261008e00087450d1e2efc01680228077000401c80b3003a00a40138b25165a2ccc3a2802d8a9235b400a400f80e200a400e80390012016c007802700962c94249807a801f0004004837b005200e400e800f17622eec2a7822b002a218c5df400f86f600b42738069022a084c3818169001e2bbc3ab8b06801f0dec03783ef063a003c60f402d8002016c60d8035176e09940218936803b00e4016801d016500b600080290072014400680110012001457e8b03108a1cd439383ff00d200ec2a98092803b0144006804500120df41ae884507660ffc016801c80a300040048029048601442b980551836308c196819c80ab00a4004824300a200042a7857300ae08ac02a83790029015e00080b3188e218c3a2801880ab000411586f1002a165c0344051983e315462585491ada015a014c029007201440068055001201b42f785e500321954034406d80a2003402a80090052001405980a3039a002c035c00d00260fc41f284e700d10146014803900aa0024028853f00d5014642680b30146014462782a518a9014602a800900a2312c19685730339) (ReplayFast.packedGroup 5 0x4e0008039005600540168013001a15dc00d4013800200e40158015003a00840168013005e00a401e402f880e00a40378bb0803b00e40158021005a002400e802912a22de2010c009000200bc0168015006224c440980210002005449880691b5e33642d184eb09062c1c5328341018500c603f85f309ce02345dd402f80020be400a402d800200540168001001200a45bf8c1b0bde19d40ba8003013100b60008015000200dc2bb85ef1a4e0412015c039005600140078001001200a460d800310260aa45bf8b0306ae04140d2819f173a0514280402b8012000401c802900560ffc203881116f2154c102805d1702191c5c3402b801e0fac1f48323064a11ec242843d08a60cfc19e80b30766183453f819f0cc2173c01f8585022d009e0148c1c801f00140038039001e00240148c0501ee2ddc2038c13006a2e542a485b7068e2bea007c001001e302a00cc5730f6a0192008c0470075003e603800717a200c402184b71645002e3fb802c800f0014003802f005202cc013800d000e00640078011183e004c0054027816600a4003800f0032004460f802706862c92013c0130066305c2b980270fae2de200cc001000e00da007c001000e00dc015800f005600640038bb1000e00146028011183e08d459283a704be3072015c019000e00a460b8bb1092200246d78b788033001c008801d0032001c01480410546307200ec029183d001e00380450022007459785ff0ae6327c599401d800e00ac004801d0022012c5c18c4b160e315414a8c2d1742101c059860d04b219cc3fc404b808e170c01284771b5e2e041708b86805700240038045003a00440028c0f16462ddc02385c30e82301a003c011000a00ac0038c0e80570074006802b02ad001e0068011000d011600e810f006300140b9402b801a0484247848d00ce0f9200ec0010022310c00e800d188e0b84082401d80020114614801d0002004462183a7005500760008b2b000a302c0b5801d00d234d4018401d80020014605816b008a007461440458002001460580fb00020c6c02283590e46055a022c04500020044621884318810116022812106b2012c035801100122e0a025c40706b200440908daf091e0f94009892f03d22c1c3fc8ba0808b00040088c2d00f230a2020c029184500460598487002100ee000838b0a8e01cc1188214803b095c01d8b7e802300040028c0b035a00140088c07000a01040068b95003a2bea021c0010012001460980350a8e08c2020c005052a303200ec001000a302c0048b7709de01a42a8801d00e9004600080050712302c008800d001225445bb40118712001460980050712)) (q (ReplayFast.packedGroup 3 0x2dfc08280030aaa001400a884304610016002800100060414009835b1606002c32c857d173a003c00080390026000c279806104b209ac60d8d09176e07e412981770911002e00580030026008c008400b8072002c00cc0290035002e0078013000600e42aa8d6d003202cc005819f18961b04596400b80260e2c00180390aaa06543ea827f051e14fc19b807c800700e4009800b01be000c020401b80063072005c0130016000c013825f06ea0122005c0130016097c627400b8026313c22e83d700021e6c004800b1095004e009801b004a003200dc013007200a460b8003001200040078c29102602cc03780d71765) (q (ReplayFast.packedGroup 2 0x13e400a86751896007c5964011802600e40088017000200e4009801100d20014204802900061554004800b001a1e7c04083eb002a11dc2f38c1d177216dc0ff828b01c610d435780e0802300e400c80098002000c00280390026002c00685550b4200542f38cd7001208c2002c009000200dc00080130072) (ReplayFast.packedGroup 0 0x1c0048029183a000400780030bd600e4008801300120014005800d0166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31063 : (runProg 6 (evenMask 217) (s31063,get4 s31063 0) p31063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h55 h57 h67 h99 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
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
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s31063 := ⟨⟨⟨⟨⟨⟨Z158,Z5063,Z158,Z158⟩,⟨Z1339,(R Z6238 u75 75),Z1339,Z1339⟩,⟨Z2139,(R Z7554 u52 52),Z2139,Z2139⟩,Z2975⟩,⟨⟨Z519,Z5247,Z519,Z519⟩,⟨Z1506,Z6474,Z1506,Z1506⟩,Z2305,Z3154⟩,⟨⟨Z749,Z5603,Z749,Z749⟩,⟨(R u96 Z1646 96),(R (R (R Z6810 u19 19) u68 68) u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2434 112),Z3564⟩,⟨⟨Z1128,(R (R Z6008 u52 52) u68 68),Z1128,Z1128⟩,⟨Z1937,(R (R (R Z7221 u19 19) u52 52) u83 83),Z1937,Z1937⟩,Z2748,Z4757⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5097,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1360,(R (R Z6300 u19 19) u83 83),Z1360,Z1360⟩,⟨Z2171,(R (R Z7585 u19 19) u83 83),Z2171,Z2171⟩,Z2997⟩,⟨⟨(R Z614 u75 75),Z5278,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1523 32),Z6550,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2332,Z3205⟩,⟨⟨Z883,Z5720,Z883,Z883⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6948,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2474 112),Z3672⟩,⟨⟨(R (R Z1195 u71 71) u83 83),Z6062,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1966,(R (R (R Z7327 u19 19) u75 75) u83 83),Z1966,Z1966⟩,Z2774,Z4817⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5143,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1431 32),Z6370,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2202,(R (R (R Z7612 u19 19) u52 52) u83 83),Z2202,Z2202⟩,(R Z3075 u59 59)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5389,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1570,Z6626,Z1570,Z1570⟩,(R u48 Z2349 48),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z1015 u52 52),Z5811,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1833,(R (R (R (R Z7055 u19 19) u71 71) u75 75) u83 83),Z1833,Z1833⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3826⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z6120 u19 19) u71 71) u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2032 48),(R (R Z7422 u19 19) u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u55 Z2795 55),Z4912⟩⟩,⟨⟨⟨Z475,Z5197,Z475,Z475⟩,⟨Z1480,(R (R (R Z6426 u19 19) u52 52) u83 83),Z1480,Z1480⟩,⟨(R u48 Z2261 48),Z7638,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3121⟩,⟨⟨Z705,Z5564,Z705,Z705⟩,⟨(R u96 Z1605 96),(R Z6684 u59 59),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2388 112),Z3434⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5923,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7115 u71 71),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2673,Z3876⟩,⟨⟨(R Z1302 u81 81),(R (R Z6182 u19 19) u83 83),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2079,(R (R (R Z7499 u19 19) u59 59) u83 83),Z2079,Z2079⟩,(R u113 Z2924 113),Z4979⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5067,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1347,(R Z6250 u75 75),Z1347,Z1347⟩,⟨Z2146,(R (R Z7570 u19 19) u83 83),Z2146,Z2146⟩,Z2982⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5258,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1510,Z6494,Z1510,Z1510⟩,Z2310,Z3158⟩,⟨⟨(R Z773 u75 75),Z5658,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1650 96),(R (R (R Z6815 u19 19) u68 68) u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2456 48),Z3614⟩,⟨⟨Z1134,(R Z6020 u68 68),Z1134,Z1134⟩,⟨Z1950,(R (R Z7226 u19 19) u83 83),Z1950,Z1950⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z4768⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5107,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1399,Z6318,Z1399,Z1399⟩,⟨Z2178,(R (R Z7590 u19 19) u83 83),Z2178,Z2178⟩,Z3029⟩,⟨⟨Z621,Z5291,Z621,Z621⟩,⟨(R u32 Z1534 32),(R Z6564 u59 59),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2336,Z3210⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5743,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1755,(R (R Z6963 u19 19) u83 83),Z1755,Z1755⟩,(R u112 Z2478 112),Z3684⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R Z6078 u52 52),(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨Z1970,(R (R Z7360 u59 59) u75 75),Z1970,Z1970⟩,Z2778,Z4848⟩⟩,⟨⟨⟨Z374,Z5147,Z374,Z374⟩,⟨(R u96 Z1445 96),Z6390,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u99 Z2223 99),(R (R Z7617 u19 19) u83 83),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3081⟩,⟨⟨Z671,Z5453,Z671,Z671⟩,⟨(R u32 Z1576 32),Z6636,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2360 48),Z3331⟩,⟨⟨(R Z1037 u83 83),Z5816,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u99 Z1845 99),(R Z7088 u71 71),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u113 Z2552 113),Z3830⟩,⟨⟨(R u96 Z1244 96),(R Z6138 u71 71),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z7439,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u55 (R u51 Z2805 51) 55),Z4924⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5217,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1485,(R (R Z6432 u19 19) u83 83),Z1485,Z1485⟩,⟨(R u112 Z2275 112),Z7679,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3132⟩,⟨⟨Z720,Z5570,Z720,Z720⟩,⟨(R u32 Z1627 32),Z6708,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u48 Z2404 48),Z3452⟩,⟨⟨Z1095,(R (R Z5958 u68 68) u71 71),Z1095,Z1095⟩,⟨Z1911,(R (R (R Z7175 u19 19) u75 75) u83 83),Z1911,Z1911⟩,(R Z2677 u115 115),Z3880⟩,⟨⟨Z1307,Z6194,Z1307,Z1307⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7509,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R u113 Z2933 113),Z5022⟩⟩⟩,⟨⟨⟨⟨Z247,Z5071,Z247,Z247⟩,⟨Z1351,(R (R Z6272 u52 52) u75 75),Z1351,Z1351⟩,⟨Z2159,(R (R Z7575 u19 19) u83 83),Z2159,Z2159⟩,Z2988⟩,⟨⟨Z567,Z5262,Z567,Z567⟩,⟨Z1514,(R Z6512 u52 52),Z1514,Z1514⟩,Z2314,Z3180⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5686,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),(R (R (R Z6888 u19 19) u71 71) u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u48 Z2462 48),Z3618⟩,⟨⟨Z1140,Z6034,Z1140,Z1140⟩,⟨Z1955,(R (R (R Z7307 u19 19) u75 75) u83 83),Z1955,Z1955⟩,Z2763,Z4775⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5127,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1410 u75 75) u83 83),Z6338,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨Z2183,(R (R (R Z7595 u19 19) u59 59) u83 83),Z2183,Z2183⟩,Z3037⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5304,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1548 96),(R Z6606 u52 52),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2340,Z3250⟩,⟨⟨Z924,Z5785,Z924,Z924⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6968 u19 19) u83 83),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u112 Z2482 112),Z3735⟩,⟨⟨(R u32 Z1215 32),Z6092,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1976,(R (R Z7412 u19 19) u83 83),Z1976,Z1976⟩,Z2782,Z4875⟩⟩,⟨⟨⟨Z395,Z5164,Z395,Z395⟩,⟨(R u96 Z1452 96),(R (R Z6406 u19 19) u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u75 75),(R (R (R Z7622 u19 19) u52 52) u83 83),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3093⟩,⟨⟨Z679,Z5480,Z679,Z679⟩,⟨(R u32 Z1581 32),(R Z6648 u59 59),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2364 48),Z3339⟩,⟨⟨Z1044,Z5834,Z1044,Z1044⟩,⟨(R u99 Z1852 99),(R (R (R Z7097 u19 19) u71 71) u83 83),(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u113 Z2556 113),Z3860⟩,⟨⟨Z1255,(R Z6150 u71 71),Z1255,Z1255⟩,⟨(R u112 Z2064 112),(R (R Z7489 u19 19) u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2840,Z4932⟩⟩,⟨⟨⟨Z501,Z5230,Z501,Z501⟩,⟨Z1498,(R (R (R Z6444 u19 19) u59 59) u83 83),Z1498,Z1498⟩,⟨(R u112 Z2285 112),(R Z7758 u52 52),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3141⟩,⟨⟨Z735,Z5581,Z735,Z735⟩,⟨(R u32 Z1633 32),(R (R (R (R Z6735 u19 19) u68 68) u71 71) u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u48 Z2408 48),Z3465⟩,⟨⟨Z1114,(R Z5970 u68 68),Z1114,Z1114⟩,⟨(R (R Z1922 u69 69) u97 97),Z7205,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u113 Z2712 113),Z4734⟩,⟨⟨Z1327,(R Z6210 u52 52),Z1327,Z1327⟩,⟨Z2112,Z7519,Z2112,Z2112⟩,(R u113 Z2939 113),Z5053⟩⟩⟩,⟨⟨⟨⟨Z267,Z5089,Z267,Z267⟩,⟨Z1356,(R (R Z6286 u59 59) u75 75),Z1356,Z1356⟩,⟨Z2167,(R (R Z7580 u19 19) u83 83),Z2167,Z2167⟩,Z2993⟩,⟨⟨Z591,Z5266,Z591,Z591⟩,⟨Z1518,Z6530,Z1518,Z1518⟩,Z2327,Z3189⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5704,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z6934,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u48 Z2468 48),Z3654⟩,⟨⟨Z1145,Z6048,Z1145,Z1145⟩,⟨Z1959,(R (R (R Z7322 u19 19) u75 75) u83 83),Z1959,Z1959⟩,Z2770,Z4802⟩⟩,⟨⟨⟨Z320,Z5139,Z320,Z320⟩,⟨(R u32 Z1424 32),(R (R Z6350 u19 19) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2187,(R (R Z7607 u19 19) u83 83),Z2187,Z2187⟩,(R Z3049 u115 115)⟩,⟨⟨Z647,Z5312,Z647,Z647⟩,⟨(R u96 Z1558 96),Z6618,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2344,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5798,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u99 (R u67 Z1800 67) 99),Z6979,(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,(R u112 Z2487 112),Z3761⟩,⟨⟨(R u32 Z1221 32),(R (R Z6108 u71 71) u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1999 u35 35),(R (R (R Z7417 u19 19) u52 52) u83 83),(R Z1999 u35 35),(R Z1999 u35 35)⟩,Z2786,Z4900⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5183,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1466,(R (R Z6418 u19 19) u83 83),Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R (R (R Z7630 u19 19) u59 59) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3105⟩,⟨⟨Z697,Z5537,Z697,Z697⟩,⟨(R u96 Z1601 96),(R (R Z6668 u52 52) u59 59),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2378 112),Z3395⟩,⟨⟨Z1070,(R Z5875 u68 68),Z1070,Z1070⟩,⟨Z1871,(R (R (R Z7102 u19 19) u71 71) u83 83),Z1871,Z1871⟩,Z2668,Z3864⟩,⟨⟨Z1281,(R (R Z6162 u59 59) u71 71),Z1281,Z1281⟩,⟨(R u112 Z2071 112),(R (R Z7494 u19 19) u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z2890 u119 119),Z4961⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5236,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1502,Z6454,Z1502,Z1502⟩,Z2300,Z3150⟩,⟨⟨Z739,Z5586,Z739,Z739⟩,⟨(R u32 Z1642 32),(R (R (R Z6793 u19 19) u68 68) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2430 112),Z3515⟩,⟨⟨Z1122,(R Z5990 u68 68),Z1122,Z1122⟩,⟨Z1929,(R (R Z7216 u19 19) u83 83),Z1929,Z1929⟩,(R u113 Z2725 113),Z4745⟩,⟨⟨Z1335,Z6222,Z1335,Z1335⟩,⟨(R (R Z2133 u73 73) u97 97),Z7539,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z2965,Z5059⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5064,Z159,Z159⟩,⟨Z1341,(R (R (R Z6242 u19 19) u75 75) u83 83),Z1341,Z1341⟩,⟨Z2142,Z7558,Z2142,Z2142⟩,Z2976⟩,⟨⟨Z522,Z5253,Z522,Z522⟩,⟨Z1507,Z6482,Z1507,Z1507⟩,Z2306,Z3155⟩,⟨⟨Z766,Z5621,Z766,Z766⟩,⟨(R u96 Z1647 96),(R (R (R Z6811 u19 19) u68 68) u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2435 112),Z3566⟩,⟨⟨Z1129,(R Z6010 u68 68),Z1129,Z1129⟩,⟨Z1942,(R (R Z7222 u19 19) u83 83),Z1942,Z1942⟩,Z2749,Z4760⟩⟩,⟨⟨⟨Z287,Z5100,Z287,Z287⟩,⟨Z1363,Z6302,Z1363,Z1363⟩,⟨Z2172,(R (R (R Z7586 u19 19) u59 59) u83 83),Z2172,Z2172⟩,Z2998⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5280,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1531 32),Z6552,(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2333,Z3206⟩,⟨⟨Z894,Z5724,Z894,Z894⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6959 u19 19) u83 83),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2475 112),Z3675⟩,⟨⟨(R (R Z1196 u83 83) u119 119),Z6070,(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨Z1967,(R (R (R Z7329 u19 19) u75 75) u83 83),Z1967,Z1967⟩,Z2775,Z4821⟩⟩,⟨⟨⟨Z353,Z5144,Z353,Z353⟩,⟨(R u32 Z1432 32),Z6374,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2214 u35 35) u59 59),(R (R Z7613 u19 19) u83 83),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨(R Z668 u69 69),Z5414,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1573 32),Z6628,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2350 48),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1028,Z5812,Z1028,Z1028⟩,⟨(R (R Z1839 u35 35) u52 52),(R (R (R Z7069 u19 19) u71 71) u83 83),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u113 Z2549 113),Z3827⟩,⟨⟨(R u96 Z1238 96),(R Z6122 u71 71),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z7424,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u55 Z2796 55),Z4916⟩⟩,⟨⟨⟨Z478,Z5203,Z478,Z478⟩,⟨Z1482,(R (R (R Z6428 u19 19) u52 52) u83 83),Z1482,Z1482⟩,⟨(R u112 Z2269 112),Z7651,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨Z706,Z5565,Z706,Z706⟩,⟨(R u96 Z1606 96),Z6686,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2389 112),Z3436⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5943,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1899,(R (R Z7158 u52 52) u71 71),Z1899,Z1899⟩,Z2674,Z3877⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z6184 u19 19) u83 83),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2083,(R (R Z7500 u19 19) u83 83),Z2083,Z2083⟩,(R u113 Z2927 113),Z4985⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5068,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1348,(R Z6254 u75 75),Z1348,Z1348⟩,⟨Z2151,(R (R Z7571 u19 19) u83 83),Z2151,Z2151⟩,Z2983⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5259,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1511,Z6496,Z1511,Z1511⟩,Z2311,Z3163⟩,⟨⟨(R Z774 u71 71),Z5662,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1651 96),(R (R (R (R Z6816 u19 19) u59 59) u68 68) u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2457 48),Z3615⟩,⟨⟨Z1137,(R (R Z6022 u59 59) u68 68),Z1137,Z1137⟩,⟨Z1951,Z7247,Z1951,Z1951⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z4769⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5110,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1407 u75 75) u83 83),Z6322,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2179,(R (R (R Z7591 u19 19) u52 52) u83 83),Z2179,Z2179⟩,Z3031⟩,⟨⟨Z622,Z5293,Z622,Z622⟩,⟨(R u32 Z1535 32),Z6566,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2337,Z3211⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5744,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1759 u97 97),(R (R Z6964 u19 19) u83 83),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u112 Z2479 112),Z3708⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u119 119),Z6082,(R (R (R Z1200 u71 71) u83 83) u119 119),(R (R (R Z1200 u71 71) u83 83) u119 119)⟩,⟨Z1971,(R (R Z7398 u19 19) u83 83),Z1971,Z1971⟩,Z2779,Z4854⟩⟩,⟨⟨⟨Z377,Z5152,Z377,Z377⟩,⟨(R u96 Z1446 96),Z6392,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u99 Z2226 99),(R (R (R Z7618 u19 19) u52 52) u83 83),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3082⟩,⟨⟨Z676,Z5455,Z676,Z676⟩,⟨(R u32 Z1578 32),Z6642,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2361 48),Z3333⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5819,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R u99 Z1846 99),(R Z7092 u71 71),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u113 Z2553 113),Z3831⟩,⟨⟨(R u96 Z1245 96),(R Z6142 u71 71),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R Z7451 u59 59),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u55 (R u51 Z2806 51) 55),Z4926⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5224,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1486,(R (R Z6438 u19 19) u83 83),Z1486,Z1486⟩,⟨(R u112 Z2279 112),Z7681,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3133⟩,⟨⟨Z721,Z5571,Z721,Z721⟩,⟨(R u32 Z1628 32),(R Z6710 u59 59),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2405 48),Z3454⟩,⟨⟨Z1101,(R (R Z5960 u68 68) u71 71),Z1101,Z1101⟩,⟨(R Z1918 u97 97),(R (R Z7189 u19 19) u83 83),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R Z2678 u115 115),Z3881⟩,⟨⟨Z1315,Z6202,Z1315,Z1315⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7512,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R u113 Z2934 113),Z5028⟩⟩⟩,⟨⟨⟨⟨Z261,Z5072,Z261,Z261⟩,⟨Z1353,(R Z6274 u75 75),Z1353,Z1353⟩,⟨Z2162,(R (R (R Z7576 u19 19) u59 59) u83 83),Z2162,Z2162⟩,Z2989⟩,⟨⟨Z568,Z5263,Z568,Z568⟩,⟨Z1515,Z6516,Z1515,Z1515⟩,Z2315,Z3181⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5692,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),(R (R Z6904 u19 19) u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u48 Z2465 48),Z3619⟩,⟨⟨Z1141,(R Z6038 u75 75),Z1141,Z1141⟩,⟨Z1956,(R Z7309 u75 75),Z1956,Z1956⟩,Z2764,Z4779⟩⟩,⟨⟨⟨Z308,Z5133,Z308,Z308⟩,⟨(R (R Z1411 u75 75) u83 83),Z6340,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2184,(R (R Z7596 u19 19) u83 83),Z2184,Z2184⟩,Z3044⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5305,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1549 96),(R Z6608 u52 52),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2341,(R Z3261 u119 119)⟩,⟨⟨Z927,Z5788,Z927,Z927⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z6969 u19 19) u59 59) u83 83),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u112 Z2483 112),Z3758⟩,⟨⟨(R u32 Z1216 32),(R Z6094 u59 59),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,(R (R Z7413 u19 19) u83 83),Z1977,Z1977⟩,Z2783,Z4878⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5167,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u96 Z1456 96),(R (R Z6410 u19 19) u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R (R Z7624 u19 19) u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3101⟩,⟨⟨Z680,Z5514,Z680,Z680⟩,⟨(R u32 Z1582 32),Z6650,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2375 112),Z3392⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5837,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1856,(R (R (R Z7099 u19 19) u71 71) u83 83),Z1856,Z1856⟩,(R u113 Z2557 113),Z3861⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6152 u71 71),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2065 112),(R (R Z7490 u19 19) u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z2866 u52 52),Z4938⟩⟩,⟨⟨⟨Z504,Z5231,Z504,Z504⟩,⟨Z1499,(R (R Z6446 u19 19) u83 83),Z1499,Z1499⟩,⟨(R u112 Z2286 112),(R Z7834 u52 52),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3145⟩,⟨⟨Z736,Z5582,Z736,Z736⟩,⟨(R u32 Z1636 32),(R (R (R Z6751 u19 19) u68 68) u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 Z2411 48),Z3510⟩,⟨⟨Z1115,(R Z5974 u68 68),Z1115,Z1115⟩,⟨(R (R Z1923 u69 69) u97 97),Z7208,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u113 Z2713 113),Z4736⟩,⟨⟨Z1329,(R Z6212 u52 52),Z1329,Z1329⟩,⟨Z2121,Z7521,Z2121,Z2121⟩,Z2946,Z5056⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5091,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1357,(R Z6290 u75 75),Z1357,Z1357⟩,⟨Z2168,(R (R Z7581 u19 19) u83 83),Z2168,Z2168⟩,Z2994⟩,⟨⟨Z607,Z5267,Z607,Z607⟩,⟨(R u32 Z1520 32),Z6538,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2328,Z3191⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5706,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,Z6935,Z1712,Z1712⟩,(R u48 Z2471 48),Z3656⟩,⟨⟨Z1147,(R (R Z6050 u19 19) u83 83),Z1147,Z1147⟩,⟨Z1960,(R (R (R Z7324 u19 19) u75 75) u83 83),Z1960,Z1960⟩,Z2771,Z4805⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5140,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1425 32),Z6354,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2188,(R (R Z7609 u19 19) u83 83),Z2188,Z2188⟩,(R Z3050 u115 115)⟩,⟨⟨Z648,Z5330,Z648,Z648⟩,⟨(R u96 Z1559 96),Z6620,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2345,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5801,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u99 (R u67 Z1809 67) 99),Z6981,(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,(R u113 Z2507 113),Z3762⟩,⟨⟨(R u96 Z1229 96),(R Z6110 u71 71),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u99 Z2004 99),(R (R Z7418 u19 19) u83 83),(R u99 Z2004 99),(R u99 Z2004 99)⟩,(R u55 (R u51 Z2792 51) 55),Z4903⟩⟩,⟨⟨⟨Z459,Z5184,Z459,Z459⟩,⟨Z1474,(R (R Z6419 u19 19) u83 83),Z1474,Z1474⟩,⟨(R u48 Z2255 48),(R (R Z7631 u19 19) u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3108⟩,⟨⟨Z702,Z5558,Z702,Z702⟩,⟨(R u96 Z1602 96),(R Z6670 u52 52),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2385 112),Z3397⟩,⟨⟨Z1072,Z5879,Z1072,Z1072⟩,⟨Z1873,(R (R (R Z7104 u19 19) u71 71) u83 83),Z1873,Z1873⟩,Z2670,Z3873⟩,⟨⟨Z1284,(R (R Z6164 u59 59) u71 71),Z1284,Z1284⟩,⟨(R u112 Z2073 112),(R (R (R Z7495 u19 19) u52 52) u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2891 u119 119),Z4969⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5240,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1503,Z6462,Z1503,Z1503⟩,Z2301,Z3151⟩,⟨⟨Z740,Z5592,Z740,Z740⟩,⟨(R u96 Z1643 96),(R (R (R Z6806 u19 19) u68 68) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2431 112),Z3528⟩,⟨⟨Z1124,(R Z5998 u68 68),Z1124,Z1124⟩,⟨Z1930,(R (R Z7217 u19 19) u83 83),Z1930,Z1930⟩,(R u113 Z2726 113),Z4746⟩,⟨⟨Z1336,Z6224,Z1336,Z1336⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7540 u52 52),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5060⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5065,Z160,Z160⟩,⟨Z1342,(R (R (R Z6244 u19 19) u75 75) u83 83),Z1342,Z1342⟩,⟨Z2144,(R (R Z7567 u19 19) u83 83),Z2144,Z2144⟩,Z2978⟩,⟨⟨Z531,Z5254,Z531,Z531⟩,⟨Z1508,Z6484,Z1508,Z1508⟩,Z2307,Z3156⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5624,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u96 Z1648 96),(R (R (R (R Z6812 u19 19) u52 52) u68 68) u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2436 112),Z3572⟩,⟨⟨Z1131,(R Z6012 u68 68),Z1131,Z1131⟩,⟨Z1943,(R (R Z7224 u19 19) u83 83),Z1943,Z1943⟩,Z2750,Z4761⟩⟩,⟨⟨⟨Z289,Z5104,Z289,Z289⟩,⟨(R Z1383 u59 59),Z6306,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2176,(R (R Z7587 u19 19) u83 83),Z2176,Z2176⟩,Z3026⟩,⟨⟨(R Z617 u68 68),Z5284,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u32 Z1532 32),Z6558,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2334,Z3207⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5727,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z6960 u19 19) u83 83),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2476 112),Z3677⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u119 119),Z6074,(R (R (R Z1197 u71 71) u83 83) u119 119),(R (R (R Z1197 u71 71) u83 83) u119 119)⟩,⟨Z1968,(R (R (R (R Z7330 u19 19) u59 59) u75 75) u83 83),Z1968,Z1968⟩,Z2776,Z4822⟩⟩,⟨⟨⟨Z354,Z5145,Z354,Z354⟩,⟨(R u96 Z1440 96),(R Z6380 u52 52),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u99 Z2217 99),(R (R Z7615 u19 19) u83 83),(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R Z3078 u52 52)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5422,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),(R Z6630 u52 52),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2351 48),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1030,Z5813,Z1030,Z1030⟩,⟨(R (R Z1843 u35 35) u52 52),(R (R (R Z7082 u19 19) u71 71) u83 83),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,(R u113 Z2550 113),Z3828⟩,⟨⟨(R u96 Z1241 96),(R Z6126 u71 71),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z7429,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u55 Z2797 55),Z4921⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5211,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1483,(R (R Z6429 u19 19) u83 83),Z1483,Z1483⟩,⟨(R u112 Z2273 112),(R Z7673 u52 52),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z714,Z5567,Z714,Z714⟩,⟨(R u96 Z1607 96),Z6688,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2390 112),Z3437⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5951,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1900,(R (R Z7160 u52 52) u71 71),Z1900,Z1900⟩,(R Z2675 u115 115),Z3878⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z6186,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2084,Z7504,Z2084,Z2084⟩,(R u113 Z2928 113),Z5001⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5069,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1349,(R Z6266 u75 75),Z1349,Z1349⟩,⟨Z2154,(R (R (R Z7572 u19 19) u52 52) u83 83),Z2154,Z2154⟩,Z2984⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5260,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1512,Z6502,Z1512,Z1512⟩,Z2312,Z3176⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5671,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1652 96),(R (R (R Z6817 u19 19) u68 68) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2458 48),Z3616⟩,⟨⟨Z1138,(R Z6026 u68 68),Z1138,Z1138⟩,⟨Z1953,Z7291,Z1953,Z1953⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z4773⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5116,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1408 u83 83),Z6324,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2180,(R (R Z7592 u19 19) u83 83),Z2180,Z2180⟩,Z3032⟩,⟨⟨Z628,Z5298,Z628,Z628⟩,⟨(R u96 Z1546 96),Z6602,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2338,(R Z3234 u59 59)⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5745,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z6965 u19 19) u52 52) u83 83),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u112 Z2480 112),Z3715⟩,⟨⟨(R u32 Z1206 32),Z6084,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1972,Z7400,Z1972,Z1972⟩,Z2780,Z4868⟩⟩,⟨⟨⟨Z378,Z5158,Z378,Z378⟩,⟨(R u96 Z1450 96),(R (R Z6402 u19 19) u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u99 Z2229 99),(R (R (R Z7620 u19 19) u52 52) u83 83),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3086⟩,⟨⟨Z677,Z5459,Z677,Z677⟩,⟨(R u32 Z1579 32),Z6644,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2362 48),Z3335⟩,⟨⟨(R Z1041 u68 68),Z5832,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u99 Z1847 99),(R (R (R Z7095 u19 19) u71 71) u83 83),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u113 Z2554 113),Z3832⟩,⟨⟨(R u96 Z1247 96),(R (R Z6146 u52 52) u71 71),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z7452,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u55 Z2807 55),Z4928⟩⟩,⟨⟨⟨Z497,Z5227,Z497,Z497⟩,⟨Z1488,(R (R Z6440 u19 19) u83 83),Z1488,Z1488⟩,⟨(R u112 Z2280 112),Z7696,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3137⟩,⟨⟨Z723,Z5577,Z723,Z723⟩,⟨(R u32 Z1629 32),(R Z6712 u59 59),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2406 48),Z3455⟩,⟨⟨Z1102,(R Z5962 u68 68),Z1102,Z1102⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7202 u19 19) u83 83),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R Z2679 u115 115),Z3885⟩,⟨⟨Z1316,Z6206,Z1316,Z1316⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7514,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R u113 Z2936 113),Z5030⟩⟩⟩,⟨⟨⟨⟨Z262,Z5077,Z262,Z262⟩,⟨Z1354,(R Z6276 u75 75),Z1354,Z1354⟩,⟨Z2164,(R (R Z7577 u19 19) u83 83),Z2164,Z2164⟩,Z2990⟩,⟨⟨Z588,Z5264,Z588,Z588⟩,⟨Z1516,Z6522,Z1516,Z1516⟩,Z2319,Z3182⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5697,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),(R (R (R Z6919 u19 19) u75 75) u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u48 Z2466 48),Z3620⟩,⟨⟨Z1142,Z6042,Z1142,Z1142⟩,⟨Z1957,(R (R (R Z7320 u19 19) u75 75) u83 83),Z1957,Z1957⟩,Z2768,Z4785⟩⟩,⟨⟨⟨Z309,Z5137,Z309,Z309⟩,⟨(R (R Z1412 u75 75) u83 83),(R Z6342 u59 59),(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨Z2185,(R (R Z7605 u19 19) u83 83),Z2185,Z2185⟩,(R Z3046 u115 115)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5306,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1556 96),Z6610,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2342,(R Z3262 u119 119)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5792,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u99 Z1796 99),(R (R Z6970 u19 19) u83 83),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u112 Z2484 112),Z3759⟩,⟨⟨(R u32 Z1218 32),Z6098,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u55 Z1993 55),(R (R Z7415 u19 19) u83 83),(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z2784,Z4882⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5173,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1457 96),(R (R Z6412 u19 19) u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z7625 u19 19) u59 59) u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3103⟩,⟨⟨Z694,Z5524,Z694,Z694⟩,⟨(R u96 Z1599 96),(R Z6656 u52 52),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2376 112),Z3393⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5848,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1858,(R (R (R Z7100 u19 19) u71 71) u83 83),Z1858,Z1858⟩,(R u113 Z2558 113),Z3862⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6158 u71 71),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2067 112),(R (R Z7491 u19 19) u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2878,Z4953⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5234,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1500,(R (R Z6448 u19 19) u83 83),Z1500,Z1500⟩,⟨(R u112 Z2287 112),(R Z7836 u52 52),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3146⟩,⟨⟨Z737,Z5583,Z737,Z737⟩,⟨(R u32 Z1638 32),(R (R (R (R Z6766 u19 19) u68 68) u75 75) u83 83),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2428 112),Z3512⟩,⟨⟨Z1119,(R (R (R Z5978 u19 19) u68 68) u83 83),Z1119,Z1119⟩,⟨Z1924,Z7212,Z1924,Z1924⟩,(R u113 Z2714 113),Z4737⟩,⟨⟨Z1330,Z6214,Z1330,Z1330⟩,⟨(R Z2130 u97 97),Z7524,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z2958,Z5057⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5093,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1358,Z6294,Z1358,Z1358⟩,⟨Z2169,(R (R (R Z7582 u19 19) u52 52) u83 83),Z2169,Z2169⟩,Z2995⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5272,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u32 Z1521 32),Z6542,(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2329,Z3192⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5707,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,Z6945,Z1723,Z1723⟩,(R u112 Z2472 112),Z3658⟩,⟨⟨Z1148,Z6054,Z1148,Z1148⟩,⟨Z1962,(R (R (R Z7325 u19 19) u75 75) u83 83),Z1962,Z1962⟩,Z2772,Z4806⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5141,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1426 32),Z6358,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,(R (R (R Z7610 u19 19) u59 59) u83 83),Z2189,Z2189⟩,(R Z3051 u115 115)⟩,⟨⟨Z660,Z5362,Z660,Z660⟩,⟨(R u96 Z1560 96),(R Z6622 u59 59),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2346,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z989,Z5807,Z989,Z989⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6991,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,(R u113 Z2508 113),Z3763⟩,⟨⟨(R u96 Z1232 96),(R Z6114 u71 71),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u99 Z2014 99),(R (R Z7420 u19 19) u83 83),(R u99 Z2014 99),(R u99 Z2014 99)⟩,(R u55 (R u51 Z2793 51) 55),Z4904⟩⟩,⟨⟨⟨Z471,Z5185,Z471,Z471⟩,⟨Z1476,(R (R Z6422 u19 19) u83 83),Z1476,Z1476⟩,⟨(R u48 Z2259 48),(R (R (R Z7632 u19 19) u59 59) u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3109⟩,⟨⟨Z703,Z5559,Z703,Z703⟩,⟨(R u96 Z1603 96),(R Z6672 u52 52),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2386 112),Z3399⟩,⟨⟨Z1077,Z5887,Z1077,Z1077⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z7105 u19 19) u59 59) u71 71) u83 83),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2671,Z3874⟩,⟨⟨Z1287,(R Z6166 u71 71),Z1287,Z1287⟩,⟨(R u112 Z2074 112),(R (R Z7496 u19 19) u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2892,Z4971⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5241,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1504,(R Z6470 u52 52),Z1504,Z1504⟩,Z2302,Z3152⟩,⟨⟨Z741,Z5597,Z741,Z741⟩,⟨(R u96 Z1644 96),(R (R (R Z6807 u19 19) u68 68) u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2432 112),Z3533⟩,⟨⟨Z1126,(R Z6002 u68 68),Z1126,Z1126⟩,⟨Z1931,(R (R Z7219 u19 19) u83 83),Z1931,Z1931⟩,(R Z2731 u119 119),Z4751⟩,⟨⟨Z1337,(R Z6226 u59 59),Z1337,Z1337⟩,⟨(R (R Z2135 u73 73) u97 97),Z7549,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5061⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5066,Z161,Z161⟩,⟨Z1343,(R Z6246 u75 75),Z1343,Z1343⟩,⟨Z2145,(R (R Z7568 u19 19) u83 83),Z2145,Z2145⟩,Z2979⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5257,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1509,Z6490,Z1509,Z1509⟩,Z2308,Z3157⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5636,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u96 Z1649 96),(R (R (R Z6813 u19 19) u68 68) u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2437 112),Z3589⟩,⟨⟨Z1133,(R Z6018 u68 68),Z1133,Z1133⟩,⟨Z1948,(R (R (R Z7225 u19 19) u59 59) u83 83),Z1948,Z1948⟩,Z2754,Z4763⟩⟩,⟨⟨⟨Z293,Z5106,Z293,Z293⟩,⟨Z1390,Z6310,Z1390,Z1390⟩,⟨Z2177,(R (R Z7589 u19 19) u83 83),Z2177,Z2177⟩,Z3028⟩,⟨⟨Z618,Z5287,Z618,Z618⟩,⟨(R u32 Z1533 32),Z6560,(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2335,Z3208⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5733,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1749,(R (R Z6961 u19 19) u83 83),Z1749,Z1749⟩,(R u112 Z2477 112),Z3679⟩,⟨⟨(R (R Z1198 u71 71) u119 119),Z6076,(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨Z1969,(R (R (R Z7331 u19 19) u75 75) u83 83),Z1969,Z1969⟩,Z2777,Z4825⟩⟩,⟨⟨⟨Z366,Z5146,Z366,Z366⟩,⟨(R u96 Z1444 96),Z6382,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2218,(R (R (R Z7616 u19 19) u59 59) u83 83),Z2218,Z2218⟩,Z3080⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5436,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),(R Z6632 u52 52),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2352 48),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5815,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R Z1844 u52 52),(R Z7084 u71 71),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u113 Z2551 113),Z3829⟩,⟨⟨(R u96 Z1242 96),(R Z6130 u71 71),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z7434,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u55 (R u51 Z2804 51) 55),Z4923⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5213,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1484,(R (R Z6431 u19 19) u83 83),Z1484,Z1484⟩,⟨(R u112 Z2274 112),(R Z7675 u52 52),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z715,Z5568,Z715,Z715⟩,⟨(R u96 Z1608 96),(R Z6704 u59 59),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2402 48),Z3439⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z5954 u68 68),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1905,(R Z7164 u71 71),Z1905,Z1905⟩,(R Z2676 u115 115),Z3879⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z6190,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7506 u52 52),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R u113 Z2930 113),Z5007⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5070,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1350,(R (R Z6270 u52 52) u75 75),Z1350,Z1350⟩,⟨Z2156,(R (R Z7573 u19 19) u83 83),Z2156,Z2156⟩,Z2985⟩,⟨⟨Z565,Z5261,Z565,Z565⟩,⟨Z1513,Z6506,Z1513,Z1513⟩,Z2313,Z3179⟩,⟨⟨Z777,Z5679,Z777,Z777⟩,⟨(R u96 Z1653 96),(R Z6826 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2461 48),Z3617⟩,⟨⟨Z1139,(R Z6030 u71 71),Z1139,Z1139⟩,⟨Z1954,(R (R (R Z7294 u19 19) u75 75) u83 83),Z1954,Z1954⟩,Z2762,Z4774⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5122,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1409 u75 75),(R Z6326 u52 52),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2182,(R (R Z7594 u19 19) u83 83),Z2182,Z2182⟩,Z3035⟩,⟨⟨Z634,Z5303,Z634,Z634⟩,⟨(R u96 Z1547 96),Z6604,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2339,Z3249⟩,⟨⟨Z920,Z5746,Z920,Z920⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6966 u19 19) u83 83),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u112 Z2481 112),Z3716⟩,⟨⟨(R u32 Z1212 32),Z6090,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1974,(R (R Z7411 u19 19) u83 83),Z1974,Z1974⟩,Z2781,Z4869⟩⟩,⟨⟨⟨Z379,Z5160,Z379,Z379⟩,⟨(R u96 Z1451 96),(R (R Z6404 u19 19) u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u99 Z2232 99),(R (R (R (R Z7621 u19 19) u52 52) u59 59) u83 83),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3092⟩,⟨⟨Z678,Z5474,Z678,Z678⟩,⟨(R u32 Z1580 32),(R Z6646 u59 59),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2363 48),Z3337⟩,⟨⟨Z1042,Z5833,Z1042,Z1042⟩,⟨(R u99 Z1850 99),(R (R (R Z7096 u19 19) u71 71) u83 83),(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u113 Z2555 113),Z3859⟩,⟨⟨Z1254,(R (R Z6148 u52 52) u71 71),Z1254,Z1254⟩,⟨(R u112 Z2061 112),Z7482,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R u55 (R Z2811 u53 53) 55) u183 183),Z4931⟩⟩,⟨⟨⟨Z498,Z5228,Z498,Z498⟩,⟨Z1497,(R (R (R Z6442 u19 19) u59 59) u83 83),Z1497,Z1497⟩,⟨(R u112 Z2281 112),Z7726,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3140⟩,⟨⟨Z724,Z5580,Z724,Z724⟩,⟨(R u32 Z1632 32),(R (R (R Z6718 u19 19) u68 68) u83 83),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u48 Z2407 48),Z3456⟩,⟨⟨Z1105,(R (R Z5966 u68 68) u75 75),Z1105,Z1105⟩,⟨(R (R Z1920 u69 69) u97 97),Z7204,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2680,Z3886⟩,⟨⟨Z1317,Z6208,Z1317,Z1317⟩,⟨Z2110,Z7515,Z2110,Z2110⟩,(R u113 Z2937 113),Z5040⟩⟩⟩,⟨⟨⟨⟨Z263,Z5083,Z263,Z263⟩,⟨Z1355,(R Z6282 u75 75),Z1355,Z1355⟩,⟨Z2166,(R (R Z7578 u19 19) u83 83),Z2166,Z2166⟩,Z2991⟩,⟨⟨Z590,Z5265,Z590,Z590⟩,⟨Z1517,Z6524,Z1517,Z1517⟩,Z2326,Z3184⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5701,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),(R (R Z6933 u19 19) u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u48 Z2467 48),Z3653⟩,⟨⟨Z1143,Z6046,Z1143,Z1143⟩,⟨Z1958,(R (R (R Z7321 u19 19) u75 75) u83 83),Z1958,Z1958⟩,Z2769,Z4799⟩⟩,⟨⟨⟨Z310,Z5138,Z310,Z310⟩,⟨(R u32 Z1419 32),Z6346,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2186,(R (R (R Z7606 u19 19) u52 52) u83 83),Z2186,Z2186⟩,(R Z3047 u115 115)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5309,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1557 96),Z6612,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2343,Z3264⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5795,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u99 (R u67 Z1798 67) 99),Z6971,(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,(R u112 Z2485 112),Z3760⟩,⟨⟨(R u32 Z1219 32),(R Z6102 u71 71),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u55 Z1997 55),(R (R Z7416 u19 19) u83 83),(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z2785,Z4899⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5178,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1458 96),(R (R Z6417 u19 19) u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R (R Z7626 u19 19) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3104⟩,⟨⟨Z695,Z5531,Z695,Z695⟩,⟨(R u96 Z1600 96),(R Z6664 u52 52),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2377 112),Z3394⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5859,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1870 u68 68),(R (R (R (R Z7101 u19 19) u52 52) u71 71) u83 83),(R Z1870 u68 68),(R Z1870 u68 68)⟩,Z2574,Z3863⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6160 u71 71),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2070 112),(R (R Z7493 u19 19) u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z2888 u119 119),Z4957⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5235,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1501,Z6450,Z1501,Z1501⟩,⟨Z2295,(R Z7841 u52 52),Z2295,Z2295⟩,Z3147⟩,⟨⟨Z738,Z5585,Z738,Z738⟩,⟨(R u32 Z1640 32),(R (R (R Z6780 u19 19) u68 68) u83 83),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2429 112),Z3514⟩,⟨⟨Z1121,(R Z5986 u68 68),Z1121,Z1121⟩,⟨Z1925,(R (R Z7215 u19 19) u83 83),Z1925,Z1925⟩,(R u113 Z2724 113),Z4742⟩,⟨⟨Z1333,Z6216,Z1333,Z1333⟩,⟨(R (R Z2131 u73 73) u97 97),Z7528,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z2959,Z5058⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5095,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1359,(R (R Z6298 u19 19) u83 83),Z1359,Z1359⟩,⟨Z2170,(R (R Z7583 u19 19) u83 83),Z2170,Z2170⟩,Z2996⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5277,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u32 Z1522 32),(R Z6548 u52 52),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2330,Z3193⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5712,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R Z6946 u19 19) u83 83),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,(R u112 Z2473 112),Z3660⟩,⟨⟨(R u55 Z1164 55),Z6058,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z1963,(R (R (R (R Z7326 u19 19) u52 52) u75 75) u83 83),Z1963,Z1963⟩,Z2773,Z4816⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5142,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1430 32),Z6362,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2193,(R (R Z7611 u19 19) u83 83),Z2193,Z2193⟩,Z3052⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5368,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1561 96),(R Z6624 u59 59),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2347,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5810,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1818,(R (R (R Z7040 u19 19) u71 71) u83 83),Z1818,Z1818⟩,(R u113 Z2515 113),Z3764⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z6118 u19 19) u71 71) u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2027 u71 71) u119 119),(R (R (R Z7421 u19 19) u59 59) u83 83),(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,(R u55 (R u51 Z2794 51) 55),Z4910⟩⟩,⟨⟨⟨Z472,Z5186,Z472,Z472⟩,⟨Z1479,(R (R Z6424 u19 19) u83 83),Z1479,Z1479⟩,⟨(R u48 Z2260 48),Z7633,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3115⟩,⟨⟨Z704,Z5561,Z704,Z704⟩,⟨(R u96 Z1604 96),Z6680,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2387 112),Z3433⟩,⟨⟨Z1083,Z5907,Z1083,Z1083⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R Z7106 u19 19) u71 71) u83 83),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2672,Z3875⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6174,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2076 112),(R (R Z7498 u19 19) u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u113 Z2921 113),Z4972⟩⟩,⟨⟨⟨Z518,Z5242,Z518,Z518⟩,⟨Z1505,(R Z6472 u52 52),Z1505,Z1505⟩,Z2304,Z3153⟩,⟨⟨Z743,Z5601,Z743,Z743⟩,⟨(R u96 Z1645 96),(R (R (R Z6808 u19 19) u68 68) u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2433 112),Z3534⟩,⟨⟨Z1127,(R (R Z6006 u52 52) u68 68),Z1127,Z1127⟩,⟨Z1934,(R (R Z7220 u19 19) u83 83),Z1934,Z1934⟩,Z2734,Z4754⟩,⟨⟨Z1338,Z6230,Z1338,Z1338⟩,⟨Z2136,(R Z7552 u52 52),Z2136,Z2136⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31063 ok31063)
